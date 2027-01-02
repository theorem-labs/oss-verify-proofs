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
[(0x30404, 47%nat); (0x30550, 15%nat); (0x306fc, 81%nat); (0x32708, 25%nat); (0x3282c, 6%nat);
(0x32938, 47%nat); (0x32aa0, 45%nat); (0x32be4, 40%nat); (0x32cd8, 19%nat); (0x33918, 20%nat);
(0x33a08, 9%nat); (0x36fa8, 9%nat); (0x3705c, 6%nat); (0x37560, 28%nat); (0x37628, 8%nat);
(0x3c1d8, 46%nat); (0x3c6b4, 887%nat); (0x3d4e4, 12%nat); (0x3d568, 47%nat); (0x3de1c, 108%nat);
(0x3e048, 49%nat); (0x3e19c, 65%nat); (0x3e384, 2%nat); (0x3e4b0, 8%nat); (0x3e664, 27%nat);
(0x3e7c8, 31%nat); (0x3e90c, 77%nat); (0x3f204, 20%nat); (0x3f958, 37%nat); (0x3fa60, 106%nat);
(0x3fe38, 13%nat); (0x40644, 11%nat); (0x411b0, 51%nat); (0x41330, 1%nat); (0x46d18, 31%nat);
(0x47d38, 81%nat); (0x48c2c, 6622%nat); (0x51904, 89%nat); (0x52144, 71%nat); (0x522e8, 25%nat);
(0x52434, 99%nat); (0x52a24, 21%nat); (0x52c4c, 21%nat); (0x52d84, 9%nat); (0x531b8, 1%nat);
(0x53c38, 48%nat); (0x53dbc, 5%nat); (0x53e8c, 35%nat); (0x53fc4, 14%nat); (0x54158, 27%nat);
(0x545e4, 73%nat); (0x54748, 16%nat); (0x54d48, 15%nat); (0x54dc4, 23%nat); (0x54ec8, 7%nat);
(0x54f44, 14%nat); (0x58b68, 6%nat); (0x59300, 25%nat); (0x597c4, 149%nat); (0x59a78, 13%nat);
(0x59ce4, 53%nat); (0x59f54, 2%nat); (0x59fe0, 6%nat); (0x5a2bc, 2%nat); (0x5a308, 104%nat);
(0x5a4e8, 35%nat); (0x5a770, 12%nat); (0x5a7f0, 50%nat); (0x5a928, 14%nat); (0x5b444, 14%nat);
(0x5b724, 31%nat); (0x5bcdc, 3%nat); (0x5be68, 96%nat); (0x5c278, 49%nat); (0x5c404, 96%nat);
(0x5c658, 29%nat); (0x5c71c, 82%nat); (0x5c920, 18%nat); (0x5ca24, 29%nat); (0x5cb10, 59%nat);
(0x5cc50, 47%nat); (0x5cd60, 24%nat); (0x5de54, 42%nat); (0x5df6c, 77%nat); (0x5e638, 70%nat);
(0x5e790, 37%nat); (0x5fe34, 3%nat); (0x604d8, 26%nat); (0x60794, 36%nat); (0x60be8, 1%nat);
(0x60c30, 1%nat); (0x60ef8, 42%nat); (0x610dc, 10%nat); (0x61734, 89%nat); (0x61be0, 1202%nat);
(0x6335c, 60%nat); (0x634e8, 68%nat); (0x6366c, 17%nat); (0x63754, 84%nat); (0x63a38, 40%nat);
(0x63ea8, 13%nat); (0x63f48, 24%nat); (0x641ac, 10%nat); (0x645d4, 14%nat); (0x648bc, 21%nat);
(0x65408, 11%nat); (0x654f0, 14%nat); (0x6583c, 23%nat); (0x65a60, 2%nat); (0x65cb4, 60%nat);
(0x65e44, 26%nat); (0x661fc, 132%nat); (0x669a0, 17%nat); (0x66af0, 10%nat); (0x67164, 3%nat);
(0x68d60, 32%nat); (0x68f9c, 7%nat); (0x68ff8, 64%nat); (0x69248, 15%nat); (0x698bc, 26%nat);
(0x6998c, 71%nat); (0x69b54, 34%nat); (0x69c78, 29%nat); (0x69f28, 86%nat); (0x6a0f0, 2%nat);
(0x6a138, 130%nat); (0x6a3e8, 9%nat); (0x6ad04, 39%nat); (0x6ae30, 83%nat); (0x6b030, 46%nat);
(0x6b8e4, 22%nat); (0x6baf0, 3%nat); (0x6c20c, 33%nat); (0x6c658, 8%nat); (0x6c6b8, 1%nat);
(0x6c708, 40%nat); (0x6c814, 8%nat); (0x6c9f0, 32%nat); (0x6cc64, 61%nat); (0x6cde4, 52%nat);
(0x6d298, 1%nat); (0x6d560, 114%nat); (0x6dab8, 24%nat); (0x6dba4, 1%nat); (0x6dd30, 38%nat);
(0x6de34, 5%nat); (0x6e444, 42%nat); (0x6e690, 4%nat); (0x6fe98, 17%nat); (0x70340, 103%nat);
(0x70570, 3%nat); (0x70e4c, 38%nat); (0x72654, 18%nat); (0x7293c, 81%nat); (0x72ad4, 67%nat);
(0x730d0, 87%nat); (0x732c0, 25%nat); (0x73368, 33%nat); (0x73924, 31%nat); (0x73a04, 14%nat);
(0x7a3c0, 261%nat); (0x7aaa4, 9%nat); (0x7ab28, 6%nat); (0x7d278, 3%nat); (0x801d8, 169%nat);
(0x818d4, 14%nat); (0x88128, 24%nat); (0x881cc, 21%nat); (0x88330, 94%nat); (0x88584, 66%nat);
(0x88768, 196%nat); (0x88c74, 49%nat); (0x890e4, 119%nat); (0x899c0, 1%nat); (0x8a078, 211%nat);
(0x8a42c, 6%nat); (0x8a544, 16%nat); (0x8a608, 71%nat); (0x8a8a0, 158%nat); (0x8ac3c, 151%nat);
(0x8af20, 101%nat); (0x8d4ec, 77%nat); (0x935ac, 3%nat); (0x937a4, 1%nat); (0x93834, 3%nat);
(0x938d0, 56%nat); (0x94984, 7%nat); (0x94d2c, 53%nat); (0x950a4, 25%nat); (0x95148, 14%nat);
(0x95244, 51%nat); (0x95940, 20%nat)]%Z.
