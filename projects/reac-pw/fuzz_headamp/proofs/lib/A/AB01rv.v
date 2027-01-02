(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: 1 comment reworded. *)
From Stdlib Require Import ZArith List.
Import ListNotations.

(* The instructions that the start-up run visits, at both values of CONFIG_RSEQ, as runs of (first
   address, number of instructions); AB01rb.v makes the checker's table from this list.  Two runs with
   fewer than 16 instructions between them are written as one.  WHY: a table of these instructions
   is much smaller than a table of the whole text.  The list needs no proof.  At an instruction that
   is not in it only the block run ends, without an error, and the checker goes on with the next step
   of the plan from there; a later step then fails, and there is no certificate. *)
Definition startup_visited : list (Z * nat) :=
[(0x306e4, 47%nat); (0x30830, 15%nat); (0x309dc, 81%nat); (0x329e8, 25%nat); (0x32b0c, 6%nat);
(0x32c18, 47%nat); (0x32d80, 45%nat); (0x32ec4, 40%nat); (0x32fb8, 19%nat); (0x33bf8, 20%nat);
(0x33ce8, 9%nat); (0x37288, 9%nat); (0x3733c, 6%nat); (0x37840, 28%nat); (0x37908, 8%nat);
(0x3c4b8, 46%nat); (0x3cc7c, 12%nat); (0x3cfb4, 875%nat); (0x3ddb4, 12%nat); (0x3de38, 47%nat);
(0x3e6ec, 108%nat); (0x3e918, 49%nat); (0x3ea6c, 65%nat); (0x3ec54, 2%nat); (0x3ed80, 8%nat);
(0x3ef34, 27%nat); (0x3f098, 31%nat); (0x3f1dc, 77%nat); (0x3fad4, 20%nat); (0x40228, 37%nat);
(0x40330, 106%nat); (0x40708, 13%nat); (0x40f14, 11%nat); (0x41a80, 51%nat); (0x41bf4, 1%nat);
(0x46a38, 31%nat); (0x47b1c, 81%nat); (0x48a10, 6622%nat); (0x516e8, 87%nat); (0x51d04, 2%nat);
(0x523e8, 71%nat); (0x5258c, 25%nat); (0x526d8, 99%nat); (0x52cc8, 21%nat); (0x52ef0, 21%nat);
(0x53028, 9%nat); (0x5345c, 1%nat); (0x53edc, 48%nat); (0x54060, 5%nat); (0x54130, 35%nat);
(0x54268, 14%nat); (0x543fc, 27%nat); (0x54888, 73%nat); (0x549ec, 16%nat); (0x54fec, 15%nat);
(0x55068, 23%nat); (0x5516c, 7%nat); (0x551e8, 14%nat); (0x58e0c, 6%nat); (0x595a4, 25%nat);
(0x59a68, 149%nat); (0x59d1c, 13%nat); (0x59f88, 53%nat); (0x5a1f8, 2%nat); (0x5a284, 6%nat);
(0x5a560, 2%nat); (0x5a5ac, 104%nat); (0x5a78c, 35%nat); (0x5aa14, 12%nat); (0x5aa94, 50%nat);
(0x5abcc, 14%nat); (0x5b6e8, 14%nat); (0x5b9c8, 31%nat); (0x5bf80, 3%nat); (0x5c10c, 96%nat);
(0x5c51c, 49%nat); (0x5c6a8, 96%nat); (0x5c8fc, 29%nat); (0x5c9c0, 82%nat); (0x5cbc4, 18%nat);
(0x5ccc8, 29%nat); (0x5cdb4, 59%nat); (0x5cef4, 47%nat); (0x5d004, 24%nat); (0x5e0f8, 42%nat);
(0x5e210, 77%nat); (0x5e8dc, 70%nat); (0x5ea34, 37%nat); (0x600d8, 3%nat); (0x6077c, 26%nat);
(0x60a38, 36%nat); (0x60e8c, 1%nat); (0x60ed4, 1%nat); (0x6119c, 42%nat); (0x61380, 10%nat);
(0x619d8, 89%nat); (0x61e84, 1202%nat); (0x63600, 60%nat); (0x6378c, 68%nat); (0x63910, 17%nat);
(0x639f8, 84%nat); (0x63cdc, 40%nat); (0x6414c, 13%nat); (0x641ec, 24%nat); (0x64450, 10%nat);
(0x64878, 14%nat); (0x64b60, 21%nat); (0x656ac, 11%nat); (0x65794, 14%nat); (0x65ae0, 23%nat);
(0x65d04, 2%nat); (0x65f58, 60%nat); (0x660e8, 26%nat); (0x664a0, 132%nat); (0x66c44, 17%nat);
(0x66d94, 10%nat); (0x67408, 3%nat); (0x69004, 32%nat); (0x69240, 7%nat); (0x6929c, 64%nat);
(0x694ec, 15%nat); (0x69b60, 26%nat); (0x69c30, 71%nat); (0x69df8, 34%nat); (0x69f1c, 29%nat);
(0x6a1cc, 86%nat); (0x6a394, 2%nat); (0x6a3dc, 130%nat); (0x6a68c, 9%nat); (0x6afa8, 39%nat);
(0x6b0d4, 83%nat); (0x6b2d4, 46%nat); (0x6bb88, 22%nat); (0x6bd94, 3%nat); (0x6c4b0, 33%nat);
(0x6c8fc, 8%nat); (0x6c95c, 1%nat); (0x6c9ac, 40%nat); (0x6cab8, 8%nat); (0x6cc94, 32%nat);
(0x6cf08, 61%nat); (0x6d088, 52%nat); (0x6d53c, 1%nat); (0x6d804, 114%nat); (0x6dd5c, 24%nat);
(0x6de48, 1%nat); (0x6dfd4, 38%nat); (0x6e0d8, 5%nat); (0x6e6e8, 42%nat); (0x6e934, 4%nat);
(0x7013c, 17%nat); (0x705e4, 103%nat); (0x70814, 3%nat); (0x710f0, 38%nat); (0x728f8, 18%nat);
(0x72be0, 81%nat); (0x72d78, 67%nat); (0x73374, 87%nat); (0x73564, 25%nat); (0x7360c, 33%nat);
(0x73bc8, 31%nat); (0x73ca8, 14%nat); (0x7a664, 261%nat); (0x7ad48, 9%nat); (0x7adcc, 6%nat);
(0x7d51c, 3%nat); (0x8047c, 169%nat); (0x84544, 14%nat); (0x8b930, 24%nat); (0x8b9d4, 21%nat);
(0x8bb38, 87%nat); (0x8bd70, 66%nat); (0x8bf54, 196%nat); (0x8c460, 49%nat); (0x8c8d0, 119%nat);
(0x8d1ac, 1%nat); (0x8d864, 211%nat); (0x8dc18, 6%nat); (0x8dd30, 16%nat); (0x8ddf4, 71%nat);
(0x8e08c, 158%nat); (0x8e428, 151%nat); (0x8e70c, 101%nat); (0x903f8, 77%nat); (0x95ddc, 3%nat);
(0x95fd4, 1%nat); (0x96064, 3%nat); (0x96100, 56%nat); (0x971b4, 7%nat); (0x9755c, 53%nat);
(0x978d4, 25%nat); (0x97978, 14%nat); (0x97a74, 51%nat); (0x98170, 20%nat)]%Z.
