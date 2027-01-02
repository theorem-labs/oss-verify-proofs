(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
From Stdlib Require Import ZArith List.
Import ListNotations.

(* The instructions that the start-up run visits, at both values of CONFIG_RSEQ, as runs of (first
   address, number of instructions); AB01rb.v makes the checker's table from this list.  Two runs with
   fewer than 16 instructions between them are written as one.  WHY: a table of these instructions
   is much smaller than a table of the whole text.  The list needs no proof.  At an instruction that
   is not in it only the block run ends, without an error, and the checker goes on with the next step
   of the plan from there; a later step then fails, and there is no certificate. *)
Definition startup_visited : list (Z * nat) :=
[(0x30b34, 47%nat); (0x30c80, 15%nat); (0x30e2c, 81%nat); (0x32e38, 25%nat); (0x32f5c, 6%nat);
(0x33068, 47%nat); (0x331d0, 45%nat); (0x33314, 40%nat); (0x33408, 19%nat); (0x34048, 20%nat);
(0x34138, 9%nat); (0x376d8, 9%nat); (0x3778c, 6%nat); (0x37c90, 28%nat); (0x37d58, 8%nat);
(0x3c908, 46%nat); (0x3d0cc, 12%nat); (0x3d6e8, 875%nat); (0x3e4e8, 12%nat); (0x3e56c, 47%nat);
(0x3ee20, 108%nat); (0x3f04c, 49%nat); (0x3f1a0, 65%nat); (0x3f388, 2%nat); (0x3f4b4, 8%nat);
(0x3f668, 27%nat); (0x3f7cc, 31%nat); (0x3f910, 77%nat); (0x40208, 20%nat); (0x4095c, 37%nat);
(0x40a64, 106%nat); (0x40e3c, 13%nat); (0x41648, 11%nat); (0x421b4, 51%nat); (0x42328, 1%nat);
(0x46c48, 31%nat); (0x47c68, 81%nat); (0x48b5c, 6622%nat); (0x51834, 89%nat); (0x52074, 71%nat);
(0x52218, 25%nat); (0x52364, 99%nat); (0x52954, 21%nat); (0x52b7c, 21%nat); (0x52cb4, 9%nat);
(0x530e8, 1%nat); (0x53b68, 48%nat); (0x53cec, 5%nat); (0x53dbc, 35%nat); (0x53ef4, 14%nat);
(0x54088, 27%nat); (0x54514, 73%nat); (0x54678, 16%nat); (0x54c78, 15%nat); (0x54cf4, 23%nat);
(0x54df8, 7%nat); (0x54e74, 14%nat); (0x58a98, 6%nat); (0x59230, 25%nat); (0x596f4, 149%nat);
(0x599a8, 13%nat); (0x59c14, 53%nat); (0x59e84, 2%nat); (0x59f10, 6%nat); (0x5a1ec, 2%nat);
(0x5a238, 104%nat); (0x5a418, 35%nat); (0x5a6a0, 12%nat); (0x5a720, 50%nat); (0x5a858, 14%nat);
(0x5b374, 14%nat); (0x5b654, 31%nat); (0x5bc0c, 3%nat); (0x5bd98, 96%nat); (0x5c1a8, 49%nat);
(0x5c334, 96%nat); (0x5c588, 29%nat); (0x5c64c, 82%nat); (0x5c850, 18%nat); (0x5c954, 29%nat);
(0x5ca40, 59%nat); (0x5cb80, 47%nat); (0x5cc90, 24%nat); (0x5dd84, 42%nat); (0x5de9c, 77%nat);
(0x5e568, 70%nat); (0x5e6c0, 37%nat); (0x5fd64, 3%nat); (0x60408, 26%nat); (0x606c4, 36%nat);
(0x60b18, 1%nat); (0x60b60, 1%nat); (0x60e28, 42%nat); (0x6100c, 10%nat); (0x61664, 89%nat);
(0x61b10, 1202%nat); (0x6328c, 60%nat); (0x63418, 68%nat); (0x6359c, 17%nat); (0x63684, 84%nat);
(0x63968, 40%nat); (0x63dd8, 13%nat); (0x63e78, 24%nat); (0x640dc, 10%nat); (0x64504, 14%nat);
(0x647ec, 21%nat); (0x65338, 11%nat); (0x65420, 14%nat); (0x6576c, 23%nat); (0x65990, 2%nat);
(0x65be4, 60%nat); (0x65d74, 26%nat); (0x6612c, 132%nat); (0x668d0, 17%nat); (0x66a20, 10%nat);
(0x67094, 3%nat); (0x68c90, 32%nat); (0x68ecc, 7%nat); (0x68f28, 64%nat); (0x69178, 15%nat);
(0x697ec, 26%nat); (0x698bc, 71%nat); (0x69a84, 34%nat); (0x69ba8, 29%nat); (0x69e58, 86%nat);
(0x6a020, 2%nat); (0x6a068, 130%nat); (0x6a318, 9%nat); (0x6ac34, 39%nat); (0x6ad60, 83%nat);
(0x6af60, 46%nat); (0x6b814, 22%nat); (0x6ba20, 3%nat); (0x6c13c, 33%nat); (0x6c588, 8%nat);
(0x6c5e8, 1%nat); (0x6c638, 40%nat); (0x6c744, 8%nat); (0x6c920, 32%nat); (0x6cb94, 61%nat);
(0x6cd14, 52%nat); (0x6d1c8, 1%nat); (0x6d490, 114%nat); (0x6d9e8, 24%nat); (0x6dad4, 1%nat);
(0x6dc60, 38%nat); (0x6dd64, 5%nat); (0x6e374, 42%nat); (0x6e5c0, 4%nat); (0x6fdc8, 17%nat);
(0x70270, 103%nat); (0x704a0, 3%nat); (0x70d7c, 38%nat); (0x72584, 18%nat); (0x7286c, 81%nat);
(0x72a04, 67%nat); (0x73000, 87%nat); (0x731f0, 25%nat); (0x73298, 33%nat); (0x73854, 31%nat);
(0x73934, 14%nat); (0x7a2f0, 261%nat); (0x7a9d4, 9%nat); (0x7aa58, 6%nat); (0x7d1a8, 3%nat);
(0x80108, 169%nat); (0x84774, 14%nat); (0x8c698, 24%nat); (0x8c73c, 21%nat); (0x8c8a0, 87%nat);
(0x8cad8, 66%nat); (0x8ccbc, 196%nat); (0x8d1c8, 49%nat); (0x8d638, 119%nat); (0x8df14, 1%nat);
(0x8e5cc, 211%nat); (0x8e980, 6%nat); (0x8ea98, 16%nat); (0x8eb5c, 71%nat); (0x8edf4, 158%nat);
(0x8f190, 151%nat); (0x8f474, 101%nat); (0x91a40, 77%nat); (0x973c8, 3%nat); (0x975c0, 1%nat);
(0x97650, 3%nat); (0x976ec, 56%nat); (0x987a0, 7%nat); (0x98b48, 53%nat); (0x98ec0, 25%nat);
(0x98f64, 14%nat); (0x99060, 51%nat); (0x9975c, 20%nat)]%Z.
