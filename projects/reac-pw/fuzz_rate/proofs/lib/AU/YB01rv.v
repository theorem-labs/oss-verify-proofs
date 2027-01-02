(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: 1 comment reworded. *)
From Stdlib Require Import ZArith List.
Import ListNotations.

(* The instructions that the start-up run visits, at both values of CONFIG_RSEQ, as runs of (first
   address, number of instructions); YB01rb.v makes the checker's table from this list.  Two runs with
   fewer than 16 instructions between them are written as one.  WHY: a table of these instructions
   is much smaller than a table of the whole text.  The list needs no proof.  At an instruction that
   is not in it only the block run ends, without an error, and the checker goes on with the next step
   of the plan from there; a later step then fails, and there is no certificate. *)
Definition startup_visited : list (Z * nat) :=
[(0x30a0c, 47%nat); (0x30b58, 15%nat); (0x30d04, 81%nat); (0x32d10, 25%nat); (0x32e34, 6%nat);
(0x32f40, 47%nat); (0x330a8, 45%nat); (0x331ec, 40%nat); (0x332e0, 19%nat); (0x33f20, 20%nat);
(0x34010, 9%nat); (0x375b0, 9%nat); (0x37664, 6%nat); (0x37b68, 28%nat); (0x37c30, 8%nat);
(0x3c7e0, 46%nat); (0x3cfa4, 12%nat); (0x3d608, 875%nat); (0x3e408, 12%nat); (0x3e48c, 47%nat);
(0x3ed40, 108%nat); (0x3ef6c, 49%nat); (0x3f0c0, 65%nat); (0x3f2a8, 2%nat); (0x3f3d4, 8%nat);
(0x3f588, 27%nat); (0x3f6ec, 31%nat); (0x3f830, 77%nat); (0x40128, 20%nat); (0x4087c, 37%nat);
(0x40984, 106%nat); (0x40d5c, 13%nat); (0x41568, 11%nat); (0x420d4, 51%nat); (0x42248, 1%nat);
(0x46b68, 31%nat); (0x47b88, 81%nat); (0x48a7c, 6622%nat); (0x51754, 89%nat); (0x51f94, 71%nat);
(0x52138, 25%nat); (0x52284, 99%nat); (0x52874, 21%nat); (0x52a9c, 21%nat); (0x52bd4, 9%nat);
(0x53008, 1%nat); (0x53a88, 48%nat); (0x53c0c, 5%nat); (0x53cdc, 35%nat); (0x53e14, 14%nat);
(0x53fa8, 27%nat); (0x54434, 73%nat); (0x54598, 16%nat); (0x54b98, 15%nat); (0x54c14, 23%nat);
(0x54d18, 7%nat); (0x54d94, 14%nat); (0x589b8, 6%nat); (0x59150, 25%nat); (0x59614, 149%nat);
(0x598c8, 13%nat); (0x59b34, 53%nat); (0x59da4, 2%nat); (0x59e30, 6%nat); (0x5a10c, 2%nat);
(0x5a158, 104%nat); (0x5a338, 35%nat); (0x5a5c0, 12%nat); (0x5a640, 50%nat); (0x5a778, 14%nat);
(0x5b294, 14%nat); (0x5b574, 31%nat); (0x5bb2c, 3%nat); (0x5bcb8, 96%nat); (0x5c0c8, 49%nat);
(0x5c254, 96%nat); (0x5c4a8, 29%nat); (0x5c56c, 82%nat); (0x5c770, 18%nat); (0x5c874, 29%nat);
(0x5c960, 59%nat); (0x5caa0, 47%nat); (0x5cbb0, 24%nat); (0x5dca4, 42%nat); (0x5ddbc, 77%nat);
(0x5e488, 70%nat); (0x5e5e0, 37%nat); (0x5fc84, 3%nat); (0x60328, 26%nat); (0x605e4, 36%nat);
(0x60a38, 1%nat); (0x60a80, 1%nat); (0x60d48, 42%nat); (0x60f2c, 10%nat); (0x61584, 89%nat);
(0x61a30, 1202%nat); (0x631ac, 60%nat); (0x63338, 68%nat); (0x634bc, 17%nat); (0x635a4, 84%nat);
(0x63888, 40%nat); (0x63cf8, 13%nat); (0x63d98, 24%nat); (0x63ffc, 10%nat); (0x64424, 14%nat);
(0x6470c, 21%nat); (0x65258, 11%nat); (0x65340, 14%nat); (0x6568c, 23%nat); (0x658b0, 2%nat);
(0x65b04, 60%nat); (0x65c94, 26%nat); (0x6604c, 132%nat); (0x667f0, 17%nat); (0x66940, 10%nat);
(0x66fb4, 3%nat); (0x68bb0, 32%nat); (0x68dec, 7%nat); (0x68e48, 64%nat); (0x69098, 15%nat);
(0x6970c, 26%nat); (0x697dc, 71%nat); (0x699a4, 34%nat); (0x69ac8, 29%nat); (0x69d78, 86%nat);
(0x69f40, 2%nat); (0x69f88, 130%nat); (0x6a238, 9%nat); (0x6ab54, 39%nat); (0x6ac80, 83%nat);
(0x6ae80, 46%nat); (0x6b734, 22%nat); (0x6b940, 3%nat); (0x6c05c, 33%nat); (0x6c4a8, 8%nat);
(0x6c508, 1%nat); (0x6c558, 40%nat); (0x6c664, 8%nat); (0x6c840, 32%nat); (0x6cab4, 61%nat);
(0x6cc34, 52%nat); (0x6d0e8, 1%nat); (0x6d3b0, 114%nat); (0x6d908, 24%nat); (0x6d9f4, 1%nat);
(0x6db80, 38%nat); (0x6dc84, 5%nat); (0x6e294, 42%nat); (0x6e4e0, 4%nat); (0x6fce8, 17%nat);
(0x70190, 103%nat); (0x703c0, 3%nat); (0x70c9c, 38%nat); (0x724a4, 18%nat); (0x7278c, 81%nat);
(0x72924, 67%nat); (0x72f20, 87%nat); (0x73110, 25%nat); (0x731b8, 33%nat); (0x73774, 31%nat);
(0x73854, 14%nat); (0x7a210, 261%nat); (0x7a8f4, 9%nat); (0x7a978, 6%nat); (0x7d0c8, 3%nat);
(0x80028, 169%nat); (0x8414c, 14%nat); (0x8b6dc, 24%nat); (0x8b780, 21%nat); (0x8b8e4, 87%nat);
(0x8bb1c, 66%nat); (0x8bd00, 196%nat); (0x8c20c, 49%nat); (0x8c67c, 119%nat); (0x8cf58, 1%nat);
(0x8d610, 211%nat); (0x8d9c4, 6%nat); (0x8dadc, 16%nat); (0x8dba0, 71%nat); (0x8de38, 158%nat);
(0x8e1d4, 151%nat); (0x8e4b8, 101%nat); (0x901a4, 77%nat); (0x95b2c, 3%nat); (0x95d24, 1%nat);
(0x95db4, 3%nat); (0x95e50, 56%nat); (0x96f04, 7%nat); (0x972ac, 53%nat); (0x97624, 25%nat);
(0x976c8, 14%nat); (0x977c4, 51%nat); (0x97ec0, 20%nat)]%Z.
