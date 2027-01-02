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
[(0x30c84, 47%nat); (0x30dd0, 15%nat); (0x30f7c, 81%nat); (0x32f88, 25%nat); (0x330ac, 6%nat);
(0x331b8, 47%nat); (0x33320, 45%nat); (0x33464, 40%nat); (0x33558, 19%nat); (0x34198, 20%nat);
(0x34288, 9%nat); (0x37828, 9%nat); (0x378dc, 6%nat); (0x37de0, 28%nat); (0x37ea8, 8%nat);
(0x3ca58, 46%nat); (0x3d21c, 12%nat); (0x3d838, 875%nat); (0x3e638, 12%nat); (0x3e6bc, 47%nat);
(0x3ef70, 108%nat); (0x3f19c, 49%nat); (0x3f2f0, 65%nat); (0x3f4d8, 2%nat); (0x3f604, 8%nat);
(0x3f7b8, 27%nat); (0x3f91c, 31%nat); (0x3fa60, 77%nat); (0x40358, 20%nat); (0x40aac, 37%nat);
(0x40bb4, 106%nat); (0x40f8c, 13%nat); (0x41798, 11%nat); (0x42304, 51%nat); (0x42478, 1%nat);
(0x46d98, 31%nat); (0x47db8, 81%nat); (0x48cac, 6622%nat); (0x51984, 89%nat); (0x521c4, 71%nat);
(0x52368, 25%nat); (0x524b4, 99%nat); (0x52aa4, 21%nat); (0x52ccc, 21%nat); (0x52e04, 9%nat);
(0x53238, 1%nat); (0x53cb8, 48%nat); (0x53e3c, 5%nat); (0x53f0c, 35%nat); (0x54044, 14%nat);
(0x541d8, 27%nat); (0x54664, 73%nat); (0x547c8, 16%nat); (0x54dc8, 15%nat); (0x54e44, 23%nat);
(0x54f48, 7%nat); (0x54fc4, 14%nat); (0x58be8, 6%nat); (0x59380, 25%nat); (0x59844, 149%nat);
(0x59af8, 13%nat); (0x59d64, 53%nat); (0x59fd4, 2%nat); (0x5a060, 6%nat); (0x5a33c, 2%nat);
(0x5a388, 104%nat); (0x5a568, 35%nat); (0x5a7f0, 12%nat); (0x5a870, 50%nat); (0x5a9a8, 14%nat);
(0x5b4c4, 14%nat); (0x5b7a4, 31%nat); (0x5bd5c, 3%nat); (0x5bee8, 96%nat); (0x5c2f8, 49%nat);
(0x5c484, 96%nat); (0x5c6d8, 29%nat); (0x5c79c, 82%nat); (0x5c9a0, 18%nat); (0x5caa4, 29%nat);
(0x5cb90, 59%nat); (0x5ccd0, 47%nat); (0x5cde0, 24%nat); (0x5ded4, 42%nat); (0x5dfec, 77%nat);
(0x5e6b8, 70%nat); (0x5e810, 37%nat); (0x5feb4, 3%nat); (0x60558, 26%nat); (0x60814, 36%nat);
(0x60c68, 1%nat); (0x60cb0, 1%nat); (0x60f78, 42%nat); (0x6115c, 10%nat); (0x617b4, 89%nat);
(0x61c60, 1202%nat); (0x633dc, 60%nat); (0x63568, 68%nat); (0x636ec, 17%nat); (0x637d4, 84%nat);
(0x63ab8, 40%nat); (0x63f28, 13%nat); (0x63fc8, 24%nat); (0x6422c, 10%nat); (0x64654, 14%nat);
(0x6493c, 21%nat); (0x65488, 11%nat); (0x65570, 14%nat); (0x658bc, 23%nat); (0x65ae0, 2%nat);
(0x65d34, 60%nat); (0x65ec4, 26%nat); (0x6627c, 132%nat); (0x66a20, 17%nat); (0x66b70, 10%nat);
(0x671e4, 3%nat); (0x68de0, 32%nat); (0x6901c, 7%nat); (0x69078, 64%nat); (0x692c8, 15%nat);
(0x6993c, 26%nat); (0x69a0c, 71%nat); (0x69bd4, 34%nat); (0x69cf8, 29%nat); (0x69fa8, 86%nat);
(0x6a170, 2%nat); (0x6a1b8, 130%nat); (0x6a468, 9%nat); (0x6ad84, 39%nat); (0x6aeb0, 83%nat);
(0x6b0b0, 46%nat); (0x6b964, 22%nat); (0x6bb70, 3%nat); (0x6c28c, 33%nat); (0x6c6d8, 8%nat);
(0x6c738, 1%nat); (0x6c788, 40%nat); (0x6c894, 8%nat); (0x6ca70, 32%nat); (0x6cce4, 61%nat);
(0x6ce64, 52%nat); (0x6d318, 1%nat); (0x6d5e0, 114%nat); (0x6db38, 24%nat); (0x6dc24, 1%nat);
(0x6ddb0, 38%nat); (0x6deb4, 5%nat); (0x6e4c4, 42%nat); (0x6e710, 4%nat); (0x6ff18, 17%nat);
(0x703c0, 103%nat); (0x705f0, 3%nat); (0x70ecc, 38%nat); (0x726d4, 18%nat); (0x729bc, 81%nat);
(0x72b54, 67%nat); (0x73150, 87%nat); (0x73340, 25%nat); (0x733e8, 33%nat); (0x739a4, 31%nat);
(0x73a84, 14%nat); (0x7a440, 261%nat); (0x7ab24, 9%nat); (0x7aba8, 6%nat); (0x7d2f8, 3%nat);
(0x80258, 169%nat); (0x85028, 14%nat); (0x8cfd0, 24%nat); (0x8d074, 21%nat); (0x8d1d8, 87%nat);
(0x8d410, 66%nat); (0x8d5f4, 196%nat); (0x8db00, 49%nat); (0x8df70, 119%nat); (0x8e84c, 1%nat);
(0x8ef04, 211%nat); (0x8f2b8, 6%nat); (0x8f3d0, 16%nat); (0x8f494, 71%nat); (0x8f72c, 158%nat);
(0x8fac8, 151%nat); (0x8fdac, 101%nat); (0x92378, 77%nat); (0x97d00, 3%nat); (0x97ef8, 1%nat);
(0x97f88, 3%nat); (0x98024, 56%nat); (0x990d8, 7%nat); (0x99480, 53%nat); (0x997f8, 25%nat);
(0x9989c, 14%nat); (0x99998, 51%nat); (0x9a094, 20%nat)]%Z.
