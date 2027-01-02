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
[(0x31374, 47%nat); (0x314c0, 15%nat); (0x3166c, 81%nat); (0x33884, 25%nat); (0x339a8, 6%nat);
(0x33ab4, 47%nat); (0x33c1c, 45%nat); (0x33d60, 40%nat); (0x33e54, 19%nat); (0x34a94, 20%nat);
(0x34b84, 9%nat); (0x38124, 9%nat); (0x381d8, 6%nat); (0x386dc, 28%nat); (0x387a4, 8%nat);
(0x3d354, 46%nat); (0x3db18, 12%nat); (0x3e134, 875%nat); (0x3ef34, 12%nat); (0x3efb8, 47%nat);
(0x3f86c, 108%nat); (0x3fa98, 49%nat); (0x3fbec, 65%nat); (0x3fdd4, 2%nat); (0x3ff00, 8%nat);
(0x400b4, 27%nat); (0x40218, 31%nat); (0x4035c, 77%nat); (0x40c54, 20%nat); (0x413a8, 37%nat);
(0x414b0, 106%nat); (0x41888, 13%nat); (0x42094, 11%nat); (0x42c00, 51%nat); (0x42d74, 1%nat);
(0x47694, 31%nat); (0x486b4, 81%nat); (0x495a8, 6622%nat); (0x52280, 89%nat); (0x52ac0, 71%nat);
(0x52c64, 25%nat); (0x52db0, 99%nat); (0x533a0, 21%nat); (0x535c8, 21%nat); (0x53700, 9%nat);
(0x53e7c, 1%nat); (0x548fc, 48%nat); (0x54a80, 5%nat); (0x54b50, 35%nat); (0x54c88, 14%nat);
(0x54e1c, 27%nat); (0x552a8, 73%nat); (0x5540c, 16%nat); (0x55a0c, 15%nat); (0x55a88, 23%nat);
(0x55b8c, 7%nat); (0x55c08, 14%nat); (0x5982c, 6%nat); (0x59fc4, 25%nat); (0x5a488, 149%nat);
(0x5a73c, 13%nat); (0x5a9a8, 53%nat); (0x5ac18, 2%nat); (0x5aca4, 6%nat); (0x5af80, 2%nat);
(0x5afcc, 104%nat); (0x5b1ac, 35%nat); (0x5b434, 12%nat); (0x5b4b4, 50%nat); (0x5b5ec, 14%nat);
(0x5c108, 14%nat); (0x5c3e8, 31%nat); (0x5c9a0, 3%nat); (0x5cb2c, 96%nat); (0x5cf3c, 49%nat);
(0x5d0c8, 96%nat); (0x5d31c, 29%nat); (0x5d3e0, 82%nat); (0x5d5e4, 18%nat); (0x5d6e8, 29%nat);
(0x5d7d4, 59%nat); (0x5d914, 47%nat); (0x5da24, 24%nat); (0x5eb18, 42%nat); (0x5ec30, 77%nat);
(0x5f2fc, 70%nat); (0x5f454, 37%nat); (0x60af8, 3%nat); (0x6119c, 26%nat); (0x61458, 36%nat);
(0x618ac, 1%nat); (0x618f4, 1%nat); (0x61bbc, 42%nat); (0x61da0, 10%nat); (0x623f8, 89%nat);
(0x628a4, 1202%nat); (0x64020, 60%nat); (0x641ac, 68%nat); (0x64330, 17%nat); (0x64418, 84%nat);
(0x646fc, 40%nat); (0x64b6c, 13%nat); (0x64c0c, 24%nat); (0x64e70, 10%nat); (0x65298, 14%nat);
(0x65580, 21%nat); (0x660cc, 11%nat); (0x661b4, 14%nat); (0x66500, 23%nat); (0x66724, 2%nat);
(0x66978, 60%nat); (0x66b08, 26%nat); (0x66ec0, 132%nat); (0x67664, 17%nat); (0x677b4, 10%nat);
(0x67e28, 3%nat); (0x69a24, 32%nat); (0x69c60, 7%nat); (0x69cbc, 64%nat); (0x69f0c, 15%nat);
(0x6a580, 26%nat); (0x6a650, 71%nat); (0x6a818, 34%nat); (0x6a93c, 29%nat); (0x6abec, 86%nat);
(0x6adb4, 2%nat); (0x6adfc, 130%nat); (0x6b0ac, 9%nat); (0x6b9c8, 39%nat); (0x6baf4, 83%nat);
(0x6bcf4, 46%nat); (0x6c5a8, 22%nat); (0x6c7b4, 3%nat); (0x6ced0, 33%nat); (0x6d31c, 8%nat);
(0x6d37c, 1%nat); (0x6d3cc, 40%nat); (0x6d4d8, 8%nat); (0x6d6b4, 32%nat); (0x6d928, 61%nat);
(0x6daa8, 52%nat); (0x6df5c, 1%nat); (0x6e224, 114%nat); (0x6e77c, 24%nat); (0x6e868, 1%nat);
(0x6e9f4, 38%nat); (0x6eaf8, 5%nat); (0x6f108, 42%nat); (0x6f354, 4%nat); (0x70b5c, 17%nat);
(0x71004, 103%nat); (0x71234, 3%nat); (0x71b10, 38%nat); (0x73318, 18%nat); (0x73600, 81%nat);
(0x73798, 67%nat); (0x73d94, 87%nat); (0x73f84, 25%nat); (0x7402c, 33%nat); (0x745e8, 31%nat);
(0x746c8, 14%nat); (0x7b084, 261%nat); (0x7b768, 9%nat); (0x7b7ec, 6%nat); (0x7df3c, 3%nat);
(0x80e9c, 169%nat); (0x856c0, 14%nat); (0x8e69c, 24%nat); (0x8e740, 21%nat); (0x8e8a4, 87%nat);
(0x8eadc, 66%nat); (0x8ecc0, 196%nat); (0x8f1cc, 49%nat); (0x8f63c, 119%nat); (0x8ff18, 1%nat);
(0x905d0, 211%nat); (0x90984, 6%nat); (0x90a9c, 16%nat); (0x90b60, 71%nat); (0x90df8, 158%nat);
(0x91194, 151%nat); (0x91478, 101%nat); (0x93ce8, 77%nat); (0x9bb84, 3%nat); (0x9bd7c, 1%nat);
(0x9be0c, 3%nat); (0x9bea8, 56%nat); (0x9cf5c, 7%nat); (0x9d304, 53%nat); (0x9d67c, 25%nat);
(0x9d720, 14%nat); (0x9d81c, 51%nat); (0x9df18, 20%nat)]%Z.
