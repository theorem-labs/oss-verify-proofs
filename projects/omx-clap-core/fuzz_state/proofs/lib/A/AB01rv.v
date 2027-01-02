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
[(0x30cb0, 47%nat); (0x30dfc, 15%nat); (0x30fa8, 81%nat); (0x331c0, 25%nat); (0x332e4, 6%nat);
(0x333f0, 47%nat); (0x33558, 45%nat); (0x3369c, 40%nat); (0x33790, 19%nat); (0x343d0, 20%nat);
(0x344c0, 9%nat); (0x37a60, 9%nat); (0x37b14, 6%nat); (0x38018, 28%nat); (0x380e0, 8%nat);
(0x3cc90, 46%nat); (0x3d454, 12%nat); (0x3da70, 875%nat); (0x3e870, 12%nat); (0x3e8f4, 47%nat);
(0x3f1a8, 108%nat); (0x3f3d4, 49%nat); (0x3f528, 65%nat); (0x3f710, 2%nat); (0x3f83c, 8%nat);
(0x3f9f0, 27%nat); (0x3fb54, 31%nat); (0x3fc98, 77%nat); (0x40590, 20%nat); (0x40ce4, 37%nat);
(0x40dec, 106%nat); (0x411c4, 13%nat); (0x419d0, 11%nat); (0x4253c, 51%nat); (0x426b0, 1%nat);
(0x46fd0, 31%nat); (0x47ff0, 81%nat); (0x48ee4, 6622%nat); (0x51bbc, 89%nat); (0x523fc, 71%nat);
(0x525a0, 25%nat); (0x526ec, 99%nat); (0x52cdc, 21%nat); (0x52f04, 21%nat); (0x5303c, 9%nat);
(0x537b8, 1%nat); (0x54238, 48%nat); (0x543bc, 5%nat); (0x5448c, 35%nat); (0x545c4, 14%nat);
(0x54758, 27%nat); (0x54be4, 73%nat); (0x54d48, 16%nat); (0x55348, 15%nat); (0x553c4, 23%nat);
(0x554c8, 7%nat); (0x55544, 14%nat); (0x59168, 6%nat); (0x59900, 25%nat); (0x59dc4, 149%nat);
(0x5a078, 13%nat); (0x5a2e4, 53%nat); (0x5a554, 2%nat); (0x5a5e0, 6%nat); (0x5a8bc, 2%nat);
(0x5a908, 104%nat); (0x5aae8, 35%nat); (0x5ad70, 12%nat); (0x5adf0, 50%nat); (0x5af28, 14%nat);
(0x5ba44, 14%nat); (0x5bd24, 31%nat); (0x5c2dc, 3%nat); (0x5c468, 96%nat); (0x5c878, 49%nat);
(0x5ca04, 96%nat); (0x5cc58, 29%nat); (0x5cd1c, 82%nat); (0x5cf20, 18%nat); (0x5d024, 29%nat);
(0x5d110, 59%nat); (0x5d250, 47%nat); (0x5d360, 24%nat); (0x5e454, 42%nat); (0x5e56c, 77%nat);
(0x5ec38, 70%nat); (0x5ed90, 37%nat); (0x60434, 3%nat); (0x60ad8, 26%nat); (0x60d94, 36%nat);
(0x611e8, 1%nat); (0x61230, 1%nat); (0x614f8, 42%nat); (0x616dc, 10%nat); (0x61d34, 89%nat);
(0x621e0, 1202%nat); (0x6395c, 60%nat); (0x63ae8, 68%nat); (0x63c6c, 17%nat); (0x63d54, 84%nat);
(0x64038, 40%nat); (0x644a8, 13%nat); (0x64548, 24%nat); (0x647ac, 10%nat); (0x64bd4, 14%nat);
(0x64ebc, 21%nat); (0x65a08, 11%nat); (0x65af0, 14%nat); (0x65e3c, 23%nat); (0x66060, 2%nat);
(0x662b4, 60%nat); (0x66444, 26%nat); (0x667fc, 132%nat); (0x66fa0, 17%nat); (0x670f0, 10%nat);
(0x67764, 3%nat); (0x69360, 32%nat); (0x6959c, 7%nat); (0x695f8, 64%nat); (0x69848, 15%nat);
(0x69ebc, 26%nat); (0x69f8c, 71%nat); (0x6a154, 34%nat); (0x6a278, 29%nat); (0x6a528, 86%nat);
(0x6a6f0, 2%nat); (0x6a738, 130%nat); (0x6a9e8, 9%nat); (0x6b304, 39%nat); (0x6b430, 83%nat);
(0x6b630, 46%nat); (0x6bee4, 22%nat); (0x6c0f0, 3%nat); (0x6c80c, 33%nat); (0x6cc58, 8%nat);
(0x6ccb8, 1%nat); (0x6cd08, 40%nat); (0x6ce14, 8%nat); (0x6cff0, 32%nat); (0x6d264, 61%nat);
(0x6d3e4, 52%nat); (0x6d898, 1%nat); (0x6db60, 114%nat); (0x6e0b8, 24%nat); (0x6e1a4, 1%nat);
(0x6e330, 38%nat); (0x6e434, 5%nat); (0x6ea44, 42%nat); (0x6ec90, 4%nat); (0x70498, 17%nat);
(0x70940, 103%nat); (0x70b70, 3%nat); (0x7144c, 38%nat); (0x72c54, 18%nat); (0x72f3c, 81%nat);
(0x730d4, 67%nat); (0x736d0, 87%nat); (0x738c0, 25%nat); (0x73968, 33%nat); (0x73f24, 31%nat);
(0x74004, 14%nat); (0x7a9c0, 261%nat); (0x7b0a4, 9%nat); (0x7b128, 6%nat); (0x7d878, 3%nat);
(0x807d8, 169%nat); (0x82844, 14%nat); (0x8be08, 24%nat); (0x8beac, 21%nat); (0x8c010, 87%nat);
(0x8c248, 66%nat); (0x8c42c, 196%nat); (0x8c938, 49%nat); (0x8cda8, 119%nat); (0x8d684, 1%nat);
(0x8dd3c, 211%nat); (0x8e0f0, 6%nat); (0x8e208, 16%nat); (0x8e2cc, 71%nat); (0x8e564, 158%nat);
(0x8e900, 151%nat); (0x8ebe4, 101%nat); (0x91454, 77%nat); (0x992f0, 3%nat); (0x994e8, 1%nat);
(0x99578, 3%nat); (0x99614, 56%nat); (0x9a6c8, 7%nat); (0x9aa70, 53%nat); (0x9ade8, 25%nat);
(0x9ae8c, 14%nat); (0x9af88, 51%nat); (0x9b684, 20%nat)]%Z.
