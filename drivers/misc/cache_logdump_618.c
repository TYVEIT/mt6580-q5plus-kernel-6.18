// SPDX-License-Identifier: GPL-2.0
/*
 * cache_logdump_618.c - Dump the kernel log (pstore ramoops) into the CACHE
 * partition at boot time, entirely from kernel context.
 *
 * Why: on this board recovery is locked by the vendor and adb does not come
 * up when the kernel hangs at the logo.  The kernel printk log is in the
 * ramoops console buffer at RAM 0x83fbf000 (64 KiB) and is lost on power cut.
 * This module snapshots that buffer and raw-writes it into the CACHE partition
 * at a fixed offset (1 MiB).  After a hang, read back CACHE with the MTK flash
 * tool and skip 1 MiB to recover dmesg.
 *
 * Design notes for Linux 6.18 (no MTK raw-dump helpers):
 *  - open the whole eMMC disk by dev_t MKDEV(MMC_BLOCK_MAJOR,0), which the
 *    block layer creates at probe time (no dependency on udev /dev nodes)
 *  - parse the standard UEFI GPT (LBA 1) to locate the partition named "cache"
 *  - use synchronous bio (submit_bio_wait) to read GPT and write the log
 *
 * Written layout at CACHE+0x100000:
 *   magic[8]="CLDUMP01"; u32 len; u32 seq; u32 r0; u32 r1;
 *   u8 snap[0x10000]  raw dump of ramoops region 0x83fbf000..0x83fc0000
 */

#include <linux/init.h>
#include <linux/module.h>
#include <linux/kernel.h>
#include <linux/delay.h>
#include <linux/workqueue.h>
#include <linux/slab.h>
#include <linux/io.h>
#include <linux/errno.h>
#include <linux/blkdev.h>
#include <linux/bio.h>
#include <linux/uio.h>
#include <linux/major.h>

#define RAMOOPS_PHYS       (0x83fbf000UL)
#define RAMOOPS_SIZE       (0x10000)      /* console-size from DTS */
#define SNAP_BYTES         RAMOOPS_SIZE

#define CACHE_LOG_OFFSET   (0x100000ULL)  /* 1 MiB into CACHE */
#define SECTOR_SHIFT       9
#define SECTOR_SIZE        (1U << SECTOR_SHIFT)   /* 512 */

#define DUMP_MAGIC  "CLDUMP01"
#define DUMP_INTERVAL_MS   2000
#define DUMP_FIRST_MS      6000       /* let mmcblk0 + GPT settle */

static void __iomem *ramoops_va;
static unsigned char *dump_buf;      /* 24 + SNAP_BYTES */
static unsigned char *gpt_buf;       /* one 4 KiB page */
static struct delayed_work dump_work;
static u32 dump_seq;
static sector_t cache_start_sect;    /* 0 = not found yet */
static bool cache_located;

/* ---- minimal GPT parser (standard UEFI layout, on-disk little endian) ---- */
#define GPT_SIG_OFF        0         /* "EFI PART" */
#define GPT_PTENT_LBA_OFF  0x28      /* u64: LBA of partition entry array */
#define GPT_NPTENT_OFF     0x50      /* u32: number of entries */
#define GPT_PTENTSZ_OFF    0x54      /* u32: size of one entry (128) */
#define PT_NAME_OFF        0x38      /* UTF-16LE name, 72 bytes */
#define PT_START_LBA_OFF   0x20      /* u64 */
#define PT_END_LBA_OFF     0x28      /* u64 */

static u64 le64_at(const void *p)
{
	return le64_to_cpu(*(const __le64 *)p);
}
static u32 le32_at(const void *p)
{
	return le32_to_cpu(*(const __le32 *)p);
}

/* UTF-16LE partition entry name -> compare against ASCII 'cache' */
static bool pte_name_is_cache(const unsigned char *ent)
{
	const u8 *n = ent + PT_NAME_OFF;
	static const char want[] = "cache";
	int i;

	for (i = 0; i < (int)sizeof(want) - 1; i++) {
		if (n[i * 2] != (u8)want[i] || n[i * 2 + 1] != 0)
			return false;
	}
	/* next char must be NUL */
	if (n[i * 2] != 0 || n[i * 2 + 1] != 0)
		return false;
	return true;
}

/* synchronous bio read/write of nsects sectors at 'sector' into buf */
static int bio_rw_sectors(struct block_device *bdev, sector_t sector,
			  unsigned char *buf, unsigned int nsects, bool write)
{
	struct bio *bio;
	struct page *page = virt_to_page(buf);
	unsigned int off = offset_in_page(buf);
	int ret;

	bio = bio_alloc(bdev, 1, write ? REQ_OP_WRITE : REQ_OP_READ, GFP_KERNEL);
	if (!bio)
		return -ENOMEM;
	if (!bio_add_page(bio, page, nsects * SECTOR_SIZE, off)) {
		bio_put(bio);
		return -EINVAL;
	}
	bio->bi_iter.bi_sector = sector;
	ret = submit_bio_wait(bio);
	bio_put(bio);
	return ret;
}

/* Open whole eMMC by dev_t and locate the "cache" GPT partition. */
static int locate_cache_partition(void)
{
	dev_t dev = MKDEV(MMC_BLOCK_MAJOR, 0);
	struct file *bdev_file;
	struct block_device *bdev;
	u64 pt_lba, ent_lba;
	u32 nent, entsz, i;
	int ret = -ENOENT;

	bdev_file = bdev_file_open_by_dev(dev, BLK_OPEN_READ, NULL, NULL);
	if (IS_ERR(bdev_file)) {
		pr_warn("cache_logdump: open mmcblk0 failed (%ld)\n",
			PTR_ERR(bdev_file));
		return PTR_ERR(bdev_file);
	}
	bdev = file_bdev(bdev_file);

	/* GPT header @ LBA 1 */
	memset(gpt_buf, 0, SECTOR_SIZE);
	ret = bio_rw_sectors(bdev, 1, gpt_buf, 1, false);
	if (ret || memcmp(gpt_buf + GPT_SIG_OFF, "EFI PART", 8)) {
		pr_warn("cache_logdump: no GPT header (ret=%d)\n", ret);
		ret = -ENOENT;
		goto out;
	}
	pt_lba  = le64_at(gpt_buf + GPT_PTENT_LBA_OFF);
	nent    = le32_at(gpt_buf + GPT_NPTENT_OFF);
	entsz   = le32_at(gpt_buf + GPT_PTENTSZ_OFF);
	if (!nent || nent > 1024 || entsz < 128) {
		pr_warn("cache_logdump: bad GPT entry params n=%u sz=%u\n",
			nent, entsz);
		ret = -EINVAL;
		goto out;
	}

	/* Read entries in chunks and look for "cache". */
	for (i = 0; i < nent; ) {
		unsigned int chunk = min_t(unsigned int, nent - i,
					   SECTOR_SIZE / entsz);
		unsigned int j;
		memset(gpt_buf, 0, SECTOR_SIZE);
		ent_lba = pt_lba + i * entsz / SECTOR_SIZE;
		ret = bio_rw_sectors(bdev, ent_lba, gpt_buf, 1, false);
		if (ret)
			goto out;
		for (j = 0; j < chunk; j++) {
			const unsigned char *ent = gpt_buf + j * entsz;
			if (pte_name_is_cache(ent)) {
				cache_start_sect = le64_at(ent + PT_START_LBA_OFF);
				cache_located = true;
				pr_info("cache_logdump: cache partition at LBA %llu\n",
					(unsigned long long)cache_start_sect);
				ret = 0;
				goto out;
			}
		}
		i += chunk;
	}
	ret = -ENOENT;
out:
	fput(bdev_file);
	return ret;
}

static int write_log_to_cache(void)
{
	dev_t dev = MKDEV(MMC_BLOCK_MAJOR, 0);
	struct file *bdev_file;
	struct block_device *bdev;
	sector_t sector;
	unsigned int nsects;
	int ret;

	bdev_file = bdev_file_open_by_dev(dev, BLK_OPEN_WRITE, NULL, NULL);
	if (IS_ERR(bdev_file))
		return PTR_ERR(bdev_file);
	bdev = file_bdev(bdev_file);

	sector = cache_start_sect + (CACHE_LOG_OFFSET >> SECTOR_SHIFT);
	nsects = (24 + SNAP_BYTES) / SECTOR_SIZE;
	ret = bio_rw_sectors(bdev, sector, dump_buf, nsects, true);
	fput(bdev_file);
	return ret;
}

static void cache_dump_workfn(struct work_struct *work)
{
	unsigned char *p = dump_buf;
	int ret;

	if (!cache_located) {
		ret = locate_cache_partition();
		if (ret)
			goto resched;   /* retry: eMMC/GPT not ready yet */
	}

	memcpy_fromio(p + 24, ramoops_va, SNAP_BYTES);
	memcpy(p, DUMP_MAGIC, 8);
	*(u32 *)(p + 8)  = SNAP_BYTES;
	*(u32 *)(p + 12) = dump_seq++;
	*(u32 *)(p + 16) = 0;
	*(u32 *)(p + 20) = 0;

	ret = write_log_to_cache();
	if (ret)
		pr_warn("cache_logdump: write failed (%d)\n", ret);
	else if (dump_seq <= 3 || dump_seq % 15 == 0)
		pr_info("cache_logdump: dumped %d bytes to CACHE+0x%llx (seq %u)\n",
			24 + SNAP_BYTES, CACHE_LOG_OFFSET, dump_seq - 1);

resched:
	schedule_delayed_work(&dump_work, msecs_to_jiffies(DUMP_INTERVAL_MS));
}

static int __init cache_logdump_init(void)
{
	ramoops_va = ioremap(RAMOOPS_PHYS, RAMOOPS_SIZE);
	if (!ramoops_va) {
		pr_err("cache_logdump: ioremap 0x%lx failed\n", RAMOOPS_PHYS);
		return -ENOMEM;
	}
	dump_buf = kzalloc(24 + SNAP_BYTES, GFP_KERNEL);
	gpt_buf  = kmalloc(SECTOR_SIZE, GFP_KERNEL);
	if (!dump_buf || !gpt_buf) {
		if (dump_buf) kfree(dump_buf);
		if (gpt_buf) kfree(gpt_buf);
		iounmap(ramoops_va);
		return -ENOMEM;
	}

	INIT_DELAYED_WORK(&dump_work, cache_dump_workfn);
	schedule_delayed_work(&dump_work, msecs_to_jiffies(DUMP_FIRST_MS));
	pr_info("cache_logdump: init OK, src=0x%lx -> CACHE+0x%llx\n",
		RAMOOPS_PHYS, CACHE_LOG_OFFSET);
	return 0;
}

static void __exit cache_logdump_exit(void)
{
	cancel_delayed_work_sync(&dump_work);
	kfree(dump_buf);
	kfree(gpt_buf);
	if (ramoops_va)
		iounmap(ramoops_va);
}

module_init(cache_logdump_init);
module_exit(cache_logdump_exit);

MODULE_LICENSE("GPL v2");
MODULE_DESCRIPTION("Dump kernel log to CACHE partition for post-mortem (6.18)");
