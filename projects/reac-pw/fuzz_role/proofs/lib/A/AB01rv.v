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
[(0x30634, 47%nat); (0x30780, 15%nat); (0x3092c, 81%nat); (0x32938, 25%nat); (0x32a5c, 6%nat);
(0x32b68, 47%nat); (0x32cd0, 45%nat); (0x32e14, 40%nat); (0x32f08, 19%nat); (0x33b48, 20%nat);
(0x33c38, 9%nat); (0x371d8, 9%nat); (0x3728c, 6%nat); (0x37790, 28%nat); (0x37858, 8%nat);
(0x3c408, 46%nat); (0x3cbcc, 12%nat); (0x3cee4, 875%nat); (0x3dce4, 12%nat); (0x3dd68, 47%nat);
(0x3e61c, 108%nat); (0x3e848, 49%nat); (0x3e99c, 65%nat); (0x3eb84, 2%nat); (0x3ecb0, 8%nat);
(0x3ee64, 27%nat); (0x3efc8, 31%nat); (0x3f10c, 77%nat); (0x3fa04, 20%nat); (0x40158, 37%nat);
(0x40260, 106%nat); (0x40638, 13%nat); (0x40e44, 11%nat); (0x419b0, 51%nat); (0x41b20, 1%nat);
(0x46384, 31%nat); (0x473a4, 81%nat); (0x48298, 6622%nat); (0x50f70, 89%nat); (0x517b0, 71%nat);
(0x51954, 25%nat); (0x51aa0, 99%nat); (0x52090, 21%nat); (0x522b8, 21%nat); (0x523f0, 9%nat);
(0x52824, 1%nat); (0x532a4, 48%nat); (0x53428, 5%nat); (0x534f8, 35%nat); (0x53630, 14%nat);
(0x537c4, 27%nat); (0x53c50, 73%nat); (0x53db4, 16%nat); (0x543b4, 15%nat); (0x54430, 23%nat);
(0x54534, 7%nat); (0x545b0, 14%nat); (0x581d4, 6%nat); (0x5896c, 25%nat); (0x58e30, 149%nat);
(0x590e4, 13%nat); (0x59350, 53%nat); (0x595c0, 2%nat); (0x5964c, 6%nat); (0x59928, 2%nat);
(0x59974, 104%nat); (0x59b54, 35%nat); (0x59ddc, 12%nat); (0x59e5c, 50%nat); (0x59f94, 14%nat);
(0x5aab0, 14%nat); (0x5ad90, 31%nat); (0x5b348, 3%nat); (0x5b4d4, 96%nat); (0x5b8e4, 49%nat);
(0x5ba70, 96%nat); (0x5bcc4, 29%nat); (0x5bd88, 82%nat); (0x5bf8c, 18%nat); (0x5c090, 29%nat);
(0x5c17c, 59%nat); (0x5c2bc, 47%nat); (0x5c3cc, 24%nat); (0x5d4c0, 42%nat); (0x5d5d8, 77%nat);
(0x5dca4, 70%nat); (0x5ddfc, 37%nat); (0x5f4a0, 3%nat); (0x5fb44, 26%nat); (0x5fe00, 36%nat);
(0x60254, 1%nat); (0x6029c, 1%nat); (0x60564, 42%nat); (0x60748, 10%nat); (0x60da0, 89%nat);
(0x6124c, 1202%nat); (0x629c8, 60%nat); (0x62b54, 68%nat); (0x62cd8, 17%nat); (0x62dc0, 84%nat);
(0x630a4, 40%nat); (0x63514, 13%nat); (0x635b4, 24%nat); (0x63818, 10%nat); (0x63c40, 14%nat);
(0x63f28, 21%nat); (0x64a74, 11%nat); (0x64b5c, 14%nat); (0x64ea8, 23%nat); (0x650cc, 2%nat);
(0x65320, 60%nat); (0x654b0, 26%nat); (0x65868, 132%nat); (0x6600c, 17%nat); (0x6615c, 10%nat);
(0x667d0, 3%nat); (0x683cc, 32%nat); (0x68608, 7%nat); (0x68664, 64%nat); (0x688b4, 15%nat);
(0x68f28, 26%nat); (0x68ff8, 71%nat); (0x691c0, 34%nat); (0x692e4, 29%nat); (0x69594, 86%nat);
(0x6975c, 2%nat); (0x697a4, 130%nat); (0x69a54, 9%nat); (0x6a370, 39%nat); (0x6a49c, 83%nat);
(0x6a69c, 46%nat); (0x6af50, 22%nat); (0x6b15c, 3%nat); (0x6b878, 33%nat); (0x6bcc4, 8%nat);
(0x6bd24, 1%nat); (0x6bd74, 40%nat); (0x6be80, 8%nat); (0x6c05c, 32%nat); (0x6c2d0, 61%nat);
(0x6c450, 52%nat); (0x6c904, 1%nat); (0x6cbcc, 114%nat); (0x6d124, 24%nat); (0x6d210, 1%nat);
(0x6d39c, 38%nat); (0x6d4a0, 5%nat); (0x6dab0, 42%nat); (0x6dcfc, 4%nat); (0x6f504, 17%nat);
(0x6f9ac, 103%nat); (0x6fbdc, 3%nat); (0x704b8, 38%nat); (0x71cc0, 18%nat); (0x71fa8, 81%nat);
(0x72140, 67%nat); (0x7273c, 87%nat); (0x7292c, 25%nat); (0x729d4, 33%nat); (0x72f90, 31%nat);
(0x73070, 14%nat); (0x79a2c, 261%nat); (0x7a110, 9%nat); (0x7a194, 6%nat); (0x7c8e4, 3%nat);
(0x7f844, 169%nat); (0x82e04, 14%nat); (0x89e30, 24%nat); (0x89ed4, 21%nat); (0x8a038, 87%nat);
(0x8a270, 66%nat); (0x8a454, 196%nat); (0x8a960, 49%nat); (0x8add0, 119%nat); (0x8b6ac, 1%nat);
(0x8bd64, 211%nat); (0x8c118, 6%nat); (0x8c230, 16%nat); (0x8c2f4, 71%nat); (0x8c58c, 158%nat);
(0x8c928, 151%nat); (0x8cc0c, 101%nat); (0x8e8f8, 77%nat); (0x9427c, 3%nat); (0x94474, 1%nat);
(0x94504, 3%nat); (0x945a0, 56%nat); (0x95654, 7%nat); (0x959fc, 53%nat); (0x95d74, 25%nat);
(0x95e18, 14%nat); (0x95f14, 51%nat); (0x96610, 20%nat)]%Z.
