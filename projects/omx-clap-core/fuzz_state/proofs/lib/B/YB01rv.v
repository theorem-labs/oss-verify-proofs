(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
From Stdlib Require Import ZArith List.
Import ListNotations.

(* The instructions that the start-up run visits, at both values of CONFIG_RSEQ, as runs of (first
   address, number of instructions); YB01rb.v makes the checker's table from this list.  Two runs with
   fewer than 16 instructions between them are written as one.  WHY: a table of these instructions
   is much smaller than a table of the whole text.  The list needs no proof.  At an instruction that
   is not in it only the block run ends, without an error, and the checker goes on with the next step
   of the plan from there; a later step then fails, and there is no certificate. *)
Definition startup_visited : list (Z * nat) :=
[(0x30d20, 47%nat); (0x30e6c, 15%nat); (0x31018, 81%nat); (0x33230, 25%nat); (0x33354, 6%nat);
(0x33460, 47%nat); (0x335c8, 45%nat); (0x3370c, 40%nat); (0x33800, 19%nat); (0x34440, 20%nat);
(0x34530, 9%nat); (0x37ad0, 9%nat); (0x37b84, 6%nat); (0x38088, 28%nat); (0x38150, 8%nat);
(0x3cd00, 46%nat); (0x3d4c4, 12%nat); (0x3dae0, 875%nat); (0x3e8e0, 12%nat); (0x3e964, 47%nat);
(0x3f218, 108%nat); (0x3f444, 49%nat); (0x3f598, 65%nat); (0x3f780, 2%nat); (0x3f8ac, 8%nat);
(0x3fa60, 27%nat); (0x3fbc4, 31%nat); (0x3fd08, 77%nat); (0x40600, 20%nat); (0x40d54, 37%nat);
(0x40e5c, 106%nat); (0x41234, 13%nat); (0x41a40, 11%nat); (0x425ac, 51%nat); (0x42720, 1%nat);
(0x47040, 31%nat); (0x48060, 81%nat); (0x48f54, 6622%nat); (0x51c2c, 89%nat); (0x5246c, 71%nat);
(0x52610, 25%nat); (0x5275c, 99%nat); (0x52d4c, 21%nat); (0x52f74, 21%nat); (0x530ac, 9%nat);
(0x53828, 1%nat); (0x542a8, 48%nat); (0x5442c, 5%nat); (0x544fc, 35%nat); (0x54634, 14%nat);
(0x547c8, 27%nat); (0x54c54, 73%nat); (0x54db8, 16%nat); (0x553b8, 15%nat); (0x55434, 23%nat);
(0x55538, 7%nat); (0x555b4, 14%nat); (0x591d8, 6%nat); (0x59970, 25%nat); (0x59e34, 149%nat);
(0x5a0e8, 13%nat); (0x5a354, 53%nat); (0x5a5c4, 2%nat); (0x5a650, 6%nat); (0x5a92c, 2%nat);
(0x5a978, 104%nat); (0x5ab58, 35%nat); (0x5ade0, 12%nat); (0x5ae60, 50%nat); (0x5af98, 14%nat);
(0x5bab4, 14%nat); (0x5bd94, 31%nat); (0x5c34c, 3%nat); (0x5c4d8, 96%nat); (0x5c8e8, 49%nat);
(0x5ca74, 96%nat); (0x5ccc8, 29%nat); (0x5cd8c, 82%nat); (0x5cf90, 18%nat); (0x5d094, 29%nat);
(0x5d180, 59%nat); (0x5d2c0, 47%nat); (0x5d3d0, 24%nat); (0x5e4c4, 42%nat); (0x5e5dc, 77%nat);
(0x5eca8, 70%nat); (0x5ee00, 37%nat); (0x604a4, 3%nat); (0x60b48, 26%nat); (0x60e04, 36%nat);
(0x61258, 1%nat); (0x612a0, 1%nat); (0x61568, 42%nat); (0x6174c, 10%nat); (0x61da4, 89%nat);
(0x62250, 1202%nat); (0x639cc, 60%nat); (0x63b58, 68%nat); (0x63cdc, 17%nat); (0x63dc4, 84%nat);
(0x640a8, 40%nat); (0x64518, 13%nat); (0x645b8, 24%nat); (0x6481c, 10%nat); (0x64c44, 14%nat);
(0x64f2c, 21%nat); (0x65a78, 11%nat); (0x65b60, 14%nat); (0x65eac, 23%nat); (0x660d0, 2%nat);
(0x66324, 60%nat); (0x664b4, 26%nat); (0x6686c, 132%nat); (0x67010, 17%nat); (0x67160, 10%nat);
(0x677d4, 3%nat); (0x693d0, 32%nat); (0x6960c, 7%nat); (0x69668, 64%nat); (0x698b8, 15%nat);
(0x69f2c, 26%nat); (0x69ffc, 71%nat); (0x6a1c4, 34%nat); (0x6a2e8, 29%nat); (0x6a598, 86%nat);
(0x6a760, 2%nat); (0x6a7a8, 130%nat); (0x6aa58, 9%nat); (0x6b374, 39%nat); (0x6b4a0, 83%nat);
(0x6b6a0, 46%nat); (0x6bf54, 22%nat); (0x6c160, 3%nat); (0x6c87c, 33%nat); (0x6ccc8, 8%nat);
(0x6cd28, 1%nat); (0x6cd78, 40%nat); (0x6ce84, 8%nat); (0x6d060, 32%nat); (0x6d2d4, 61%nat);
(0x6d454, 52%nat); (0x6d908, 1%nat); (0x6dbd0, 114%nat); (0x6e128, 24%nat); (0x6e214, 1%nat);
(0x6e3a0, 38%nat); (0x6e4a4, 5%nat); (0x6eab4, 42%nat); (0x6ed00, 4%nat); (0x70508, 17%nat);
(0x709b0, 103%nat); (0x70be0, 3%nat); (0x714bc, 38%nat); (0x72cc4, 18%nat); (0x72fac, 81%nat);
(0x73144, 67%nat); (0x73740, 87%nat); (0x73930, 25%nat); (0x739d8, 33%nat); (0x73f94, 31%nat);
(0x74074, 14%nat); (0x7aa30, 261%nat); (0x7b114, 9%nat); (0x7b198, 6%nat); (0x7d8e8, 3%nat);
(0x80848, 169%nat); (0x829f0, 14%nat); (0x8c324, 24%nat); (0x8c3c8, 21%nat); (0x8c52c, 87%nat);
(0x8c764, 66%nat); (0x8c948, 196%nat); (0x8ce54, 49%nat); (0x8d2c4, 119%nat); (0x8dba0, 1%nat);
(0x8e258, 211%nat); (0x8e60c, 6%nat); (0x8e724, 16%nat); (0x8e7e8, 71%nat); (0x8ea80, 158%nat);
(0x8ee1c, 151%nat); (0x8f100, 101%nat); (0x91970, 77%nat); (0x9980c, 3%nat); (0x99a04, 1%nat);
(0x99a94, 3%nat); (0x99b30, 56%nat); (0x9abe4, 7%nat); (0x9af8c, 53%nat); (0x9b304, 25%nat);
(0x9b3a8, 14%nat); (0x9b4a4, 51%nat); (0x9bba0, 20%nat)]%Z.
