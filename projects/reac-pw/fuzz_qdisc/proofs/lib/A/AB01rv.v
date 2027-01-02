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
[(0x2f9e4, 47%nat); (0x2fb30, 15%nat); (0x2fcdc, 81%nat); (0x31ce8, 25%nat); (0x31e0c, 6%nat);
(0x31f18, 47%nat); (0x32080, 45%nat); (0x321c4, 40%nat); (0x322b8, 19%nat); (0x32ef8, 20%nat);
(0x32fe8, 9%nat); (0x36588, 9%nat); (0x3663c, 6%nat); (0x36b40, 28%nat); (0x36c08, 8%nat);
(0x3b7b8, 46%nat); (0x3bc94, 887%nat); (0x3cac4, 12%nat); (0x3cb48, 47%nat); (0x3d3fc, 108%nat);
(0x3d628, 49%nat); (0x3d77c, 65%nat); (0x3d964, 2%nat); (0x3da90, 8%nat); (0x3dc44, 25%nat);
(0x3ddd0, 21%nat); (0x3deec, 77%nat); (0x3e7e4, 20%nat); (0x3ef38, 37%nat); (0x3f040, 106%nat);
(0x3f418, 13%nat); (0x3fc24, 11%nat); (0x40790, 51%nat); (0x40900, 1%nat); (0x45164, 31%nat);
(0x46184, 81%nat); (0x47078, 6622%nat); (0x4fd50, 160%nat); (0x50058, 25%nat); (0x501a4, 99%nat);
(0x50794, 21%nat); (0x509bc, 21%nat); (0x50af4, 9%nat); (0x50f28, 1%nat); (0x519a8, 48%nat);
(0x51b2c, 5%nat); (0x51bfc, 35%nat); (0x51d34, 14%nat); (0x51ec8, 27%nat); (0x52354, 73%nat);
(0x524b8, 16%nat); (0x52ab8, 15%nat); (0x52b34, 23%nat); (0x52c38, 7%nat); (0x52cb4, 14%nat);
(0x568d8, 6%nat); (0x57070, 25%nat); (0x57534, 149%nat); (0x577e8, 13%nat); (0x57a54, 53%nat);
(0x57cc4, 2%nat); (0x57d50, 6%nat); (0x5802c, 2%nat); (0x58078, 104%nat); (0x58258, 35%nat);
(0x584e0, 12%nat); (0x58560, 50%nat); (0x58698, 14%nat); (0x591b4, 14%nat); (0x59494, 31%nat);
(0x59a4c, 3%nat); (0x59bd8, 96%nat); (0x59fe8, 49%nat); (0x5a174, 96%nat); (0x5a3c8, 29%nat);
(0x5a48c, 82%nat); (0x5a690, 18%nat); (0x5a794, 29%nat); (0x5a880, 59%nat); (0x5a9c0, 47%nat);
(0x5aad0, 24%nat); (0x5bbc4, 42%nat); (0x5bcdc, 77%nat); (0x5c3a8, 70%nat); (0x5c500, 37%nat);
(0x5dba4, 3%nat); (0x5e248, 26%nat); (0x5e504, 36%nat); (0x5e958, 1%nat); (0x5e9a0, 1%nat);
(0x5ec68, 42%nat); (0x5ee4c, 10%nat); (0x5f4a4, 89%nat); (0x5f950, 1202%nat); (0x610cc, 60%nat);
(0x61258, 68%nat); (0x613dc, 17%nat); (0x614c4, 84%nat); (0x617a8, 40%nat); (0x61c18, 13%nat);
(0x61cb8, 24%nat); (0x61f1c, 10%nat); (0x62344, 14%nat); (0x6262c, 21%nat); (0x63178, 11%nat);
(0x63260, 14%nat); (0x635ac, 23%nat); (0x637d0, 2%nat); (0x63a24, 60%nat); (0x63bb4, 26%nat);
(0x63f6c, 132%nat); (0x64710, 17%nat); (0x64860, 10%nat); (0x64ed4, 3%nat); (0x66ad0, 32%nat);
(0x66d0c, 7%nat); (0x66d68, 64%nat); (0x66fb8, 15%nat); (0x6762c, 26%nat); (0x676fc, 71%nat);
(0x678c4, 34%nat); (0x679e8, 29%nat); (0x67c98, 86%nat); (0x67e60, 2%nat); (0x67ea8, 130%nat);
(0x68158, 9%nat); (0x68a74, 39%nat); (0x68ba0, 83%nat); (0x68da0, 46%nat); (0x69654, 22%nat);
(0x69860, 3%nat); (0x69f7c, 33%nat); (0x6a3c8, 8%nat); (0x6a428, 1%nat); (0x6a478, 40%nat);
(0x6a584, 8%nat); (0x6a760, 32%nat); (0x6a9d4, 61%nat); (0x6ab54, 52%nat); (0x6b008, 1%nat);
(0x6b2d0, 114%nat); (0x6b828, 24%nat); (0x6b914, 1%nat); (0x6baa0, 38%nat); (0x6bba4, 5%nat);
(0x6c1b4, 42%nat); (0x6c400, 4%nat); (0x6dc08, 17%nat); (0x6e0b0, 103%nat); (0x6e2e0, 3%nat);
(0x6ebbc, 38%nat); (0x703c4, 18%nat); (0x706ac, 81%nat); (0x70844, 67%nat); (0x70e40, 87%nat);
(0x71030, 25%nat); (0x710d8, 33%nat); (0x71694, 31%nat); (0x71774, 14%nat); (0x78130, 261%nat);
(0x78814, 9%nat); (0x78898, 6%nat); (0x7afe8, 3%nat); (0x7df48, 169%nat); (0x7e8e4, 14%nat);
(0x8479c, 24%nat); (0x84840, 21%nat); (0x849a4, 87%nat); (0x84bdc, 66%nat); (0x84dc0, 196%nat);
(0x852cc, 49%nat); (0x8573c, 119%nat); (0x86018, 1%nat); (0x866d0, 211%nat); (0x86a84, 6%nat);
(0x86b9c, 16%nat); (0x86c60, 71%nat); (0x86ef8, 158%nat); (0x87294, 151%nat); (0x87578, 101%nat);
(0x89b44, 77%nat); (0x8f4c8, 3%nat); (0x8f6c0, 1%nat); (0x8f750, 3%nat); (0x8f7ec, 56%nat);
(0x908a0, 7%nat); (0x90c48, 53%nat); (0x90fc0, 25%nat); (0x91064, 14%nat); (0x91160, 51%nat);
(0x9185c, 20%nat)]%Z.
