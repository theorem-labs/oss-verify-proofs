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
[(0x3126c, 47%nat); (0x313b8, 15%nat); (0x31564, 81%nat); (0x33650, 25%nat); (0x33774, 6%nat);
(0x33880, 47%nat); (0x339e8, 45%nat); (0x33b2c, 40%nat); (0x33c20, 19%nat); (0x34860, 20%nat);
(0x34950, 9%nat); (0x37ef0, 9%nat); (0x37fa4, 6%nat); (0x384a8, 28%nat); (0x38570, 8%nat);
(0x3d120, 46%nat); (0x3d8e4, 12%nat); (0x3e460, 875%nat); (0x3f260, 12%nat); (0x3f2e4, 47%nat);
(0x3fb98, 108%nat); (0x3fdc4, 49%nat); (0x3ff18, 65%nat); (0x40100, 2%nat); (0x4022c, 8%nat);
(0x403e0, 27%nat); (0x40544, 31%nat); (0x40688, 77%nat); (0x40f80, 20%nat); (0x416d4, 37%nat);
(0x417dc, 106%nat); (0x41bb4, 13%nat); (0x423c0, 11%nat); (0x42f2c, 51%nat); (0x430a4, 1%nat);
(0x47fa8, 31%nat); (0x49048, 81%nat); (0x49f3c, 6622%nat); (0x52c14, 89%nat); (0x53454, 71%nat);
(0x535f8, 25%nat); (0x53744, 99%nat); (0x53d34, 21%nat); (0x53f5c, 21%nat); (0x54094, 9%nat);
(0x54704, 1%nat); (0x55184, 48%nat); (0x55308, 5%nat); (0x553d8, 35%nat); (0x55510, 14%nat);
(0x556a4, 27%nat); (0x55b30, 73%nat); (0x55c94, 16%nat); (0x56294, 15%nat); (0x56310, 23%nat);
(0x56414, 7%nat); (0x56490, 14%nat); (0x5a304, 6%nat); (0x5aa9c, 25%nat); (0x5af60, 149%nat);
(0x5b214, 13%nat); (0x5b480, 53%nat); (0x5b6f0, 2%nat); (0x5b77c, 6%nat); (0x5ba58, 2%nat);
(0x5baa4, 104%nat); (0x5bc84, 35%nat); (0x5bf0c, 12%nat); (0x5bf8c, 50%nat); (0x5c0c4, 14%nat);
(0x5cbe0, 14%nat); (0x5cec0, 31%nat); (0x5d478, 3%nat); (0x5d604, 96%nat); (0x5da14, 49%nat);
(0x5dba0, 96%nat); (0x5ddf4, 29%nat); (0x5deb8, 82%nat); (0x5e0bc, 18%nat); (0x5e1c0, 29%nat);
(0x5e2ac, 59%nat); (0x5e3ec, 47%nat); (0x5e4fc, 24%nat); (0x5f5f0, 42%nat); (0x5f708, 77%nat);
(0x5fee8, 70%nat); (0x60040, 37%nat); (0x616e4, 3%nat); (0x61d88, 26%nat); (0x62044, 36%nat);
(0x62498, 1%nat); (0x624e0, 1%nat); (0x627a8, 42%nat); (0x6298c, 10%nat); (0x62fe4, 89%nat);
(0x63490, 1202%nat); (0x64c0c, 60%nat); (0x64d98, 68%nat); (0x64f1c, 17%nat); (0x65004, 84%nat);
(0x652e8, 40%nat); (0x65758, 13%nat); (0x657f8, 24%nat); (0x65a5c, 10%nat); (0x65e84, 14%nat);
(0x6616c, 21%nat); (0x66cb8, 11%nat); (0x66da0, 14%nat); (0x670ec, 23%nat); (0x67310, 2%nat);
(0x67564, 60%nat); (0x676f4, 26%nat); (0x67aac, 132%nat); (0x68250, 17%nat); (0x683a0, 10%nat);
(0x68a14, 3%nat); (0x6a610, 32%nat); (0x6a84c, 7%nat); (0x6a8a8, 64%nat); (0x6aaf8, 15%nat);
(0x6b16c, 26%nat); (0x6b23c, 71%nat); (0x6b404, 34%nat); (0x6b528, 29%nat); (0x6b7d8, 86%nat);
(0x6b9a0, 2%nat); (0x6b9e8, 130%nat); (0x6bc98, 9%nat); (0x6c5b4, 39%nat); (0x6c6e0, 83%nat);
(0x6c8e0, 46%nat); (0x6d194, 22%nat); (0x6d3a0, 3%nat); (0x6dabc, 33%nat); (0x6df08, 8%nat);
(0x6df68, 1%nat); (0x6dfb8, 40%nat); (0x6e0c4, 8%nat); (0x6e2a0, 32%nat); (0x6e514, 61%nat);
(0x6e694, 52%nat); (0x6eb48, 1%nat); (0x6ee10, 114%nat); (0x6f368, 24%nat); (0x6f454, 1%nat);
(0x6f5e0, 38%nat); (0x6f6e4, 5%nat); (0x6fcf4, 42%nat); (0x6ff40, 4%nat); (0x71748, 17%nat);
(0x71bf0, 103%nat); (0x71e20, 3%nat); (0x726fc, 38%nat); (0x73f04, 18%nat); (0x741ec, 81%nat);
(0x74384, 67%nat); (0x74980, 87%nat); (0x74b70, 25%nat); (0x74c18, 33%nat); (0x751d4, 31%nat);
(0x752b4, 14%nat); (0x7bc70, 261%nat); (0x7c354, 9%nat); (0x7c3d8, 6%nat); (0x7eb28, 3%nat);
(0x81a88, 169%nat); (0x88614, 14%nat); (0x90140, 24%nat); (0x901e4, 21%nat); (0x90348, 87%nat);
(0x90580, 66%nat); (0x90764, 196%nat); (0x90c70, 49%nat); (0x910e0, 119%nat); (0x919bc, 1%nat);
(0x92074, 211%nat); (0x92428, 6%nat); (0x92540, 16%nat); (0x92604, 71%nat); (0x9289c, 158%nat);
(0x92c38, 151%nat); (0x92f1c, 101%nat); (0x954e8, 77%nat); (0x9b4d4, 3%nat); (0x9b6cc, 1%nat);
(0x9b75c, 3%nat); (0x9b7f8, 56%nat); (0x9c8ac, 7%nat); (0x9cc54, 53%nat); (0x9cfcc, 25%nat);
(0x9d070, 14%nat); (0x9d16c, 51%nat); (0x9d868, 20%nat)]%Z.
