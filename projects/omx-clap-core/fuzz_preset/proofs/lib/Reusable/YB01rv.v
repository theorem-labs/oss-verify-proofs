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
[(0x31460, 47%nat); (0x315ac, 15%nat); (0x31758, 81%nat); (0x33970, 25%nat); (0x33a94, 6%nat);
(0x33ba0, 47%nat); (0x33d08, 45%nat); (0x33e4c, 40%nat); (0x33f40, 19%nat); (0x34b80, 20%nat);
(0x34c70, 9%nat); (0x38210, 9%nat); (0x382c4, 6%nat); (0x387c8, 28%nat); (0x38890, 8%nat);
(0x3d440, 46%nat); (0x3dc04, 12%nat); (0x3e220, 875%nat); (0x3f020, 12%nat); (0x3f0a4, 47%nat);
(0x3f958, 108%nat); (0x3fb84, 49%nat); (0x3fcd8, 65%nat); (0x3fec0, 2%nat); (0x3ffec, 8%nat);
(0x401a0, 27%nat); (0x40304, 31%nat); (0x40448, 77%nat); (0x40d40, 20%nat); (0x41494, 37%nat);
(0x4159c, 106%nat); (0x41974, 13%nat); (0x42180, 11%nat); (0x42cec, 51%nat); (0x42e60, 1%nat);
(0x47780, 31%nat); (0x487a0, 81%nat); (0x49694, 6622%nat); (0x5236c, 89%nat); (0x52bac, 71%nat);
(0x52d50, 25%nat); (0x52e9c, 99%nat); (0x5348c, 21%nat); (0x536b4, 21%nat); (0x537ec, 9%nat);
(0x53f68, 1%nat); (0x549e8, 48%nat); (0x54b6c, 5%nat); (0x54c3c, 35%nat); (0x54d74, 14%nat);
(0x54f08, 27%nat); (0x55394, 73%nat); (0x554f8, 16%nat); (0x55af8, 15%nat); (0x55b74, 23%nat);
(0x55c78, 7%nat); (0x55cf4, 14%nat); (0x59918, 6%nat); (0x5a0b0, 25%nat); (0x5a574, 149%nat);
(0x5a828, 13%nat); (0x5aa94, 53%nat); (0x5ad04, 2%nat); (0x5ad90, 6%nat); (0x5b06c, 2%nat);
(0x5b0b8, 104%nat); (0x5b298, 35%nat); (0x5b520, 12%nat); (0x5b5a0, 50%nat); (0x5b6d8, 14%nat);
(0x5c1f4, 14%nat); (0x5c4d4, 31%nat); (0x5ca8c, 3%nat); (0x5cc18, 96%nat); (0x5d028, 49%nat);
(0x5d1b4, 96%nat); (0x5d408, 29%nat); (0x5d4cc, 82%nat); (0x5d6d0, 18%nat); (0x5d7d4, 29%nat);
(0x5d8c0, 59%nat); (0x5da00, 47%nat); (0x5db10, 24%nat); (0x5ec04, 42%nat); (0x5ed1c, 77%nat);
(0x5f3e8, 70%nat); (0x5f540, 37%nat); (0x60be4, 3%nat); (0x61288, 26%nat); (0x61544, 36%nat);
(0x61998, 1%nat); (0x619e0, 1%nat); (0x61ca8, 42%nat); (0x61e8c, 10%nat); (0x624e4, 89%nat);
(0x62990, 1202%nat); (0x6410c, 60%nat); (0x64298, 68%nat); (0x6441c, 17%nat); (0x64504, 84%nat);
(0x647e8, 40%nat); (0x64c58, 13%nat); (0x64cf8, 24%nat); (0x64f5c, 10%nat); (0x65384, 14%nat);
(0x6566c, 21%nat); (0x661b8, 11%nat); (0x662a0, 14%nat); (0x665ec, 23%nat); (0x66810, 2%nat);
(0x66a64, 60%nat); (0x66bf4, 26%nat); (0x66fac, 132%nat); (0x67750, 17%nat); (0x678a0, 10%nat);
(0x67f14, 3%nat); (0x69b10, 32%nat); (0x69d4c, 7%nat); (0x69da8, 64%nat); (0x69ff8, 15%nat);
(0x6a66c, 26%nat); (0x6a73c, 71%nat); (0x6a904, 34%nat); (0x6aa28, 29%nat); (0x6acd8, 86%nat);
(0x6aea0, 2%nat); (0x6aee8, 130%nat); (0x6b198, 9%nat); (0x6bab4, 39%nat); (0x6bbe0, 83%nat);
(0x6bde0, 46%nat); (0x6c694, 22%nat); (0x6c8a0, 3%nat); (0x6cfbc, 33%nat); (0x6d408, 8%nat);
(0x6d468, 1%nat); (0x6d4b8, 40%nat); (0x6d5c4, 8%nat); (0x6d7a0, 32%nat); (0x6da14, 61%nat);
(0x6db94, 52%nat); (0x6e048, 1%nat); (0x6e310, 114%nat); (0x6e868, 24%nat); (0x6e954, 1%nat);
(0x6eae0, 38%nat); (0x6ebe4, 5%nat); (0x6f1f4, 42%nat); (0x6f440, 4%nat); (0x70c48, 17%nat);
(0x710f0, 103%nat); (0x71320, 3%nat); (0x71bfc, 38%nat); (0x73404, 18%nat); (0x736ec, 81%nat);
(0x73884, 67%nat); (0x73e80, 87%nat); (0x74070, 25%nat); (0x74118, 33%nat); (0x746d4, 31%nat);
(0x747b4, 14%nat); (0x7b170, 261%nat); (0x7b854, 9%nat); (0x7b8d8, 6%nat); (0x7e028, 3%nat);
(0x80f88, 169%nat); (0x85ca0, 14%nat); (0x8eeec, 24%nat); (0x8ef90, 21%nat); (0x8f0f4, 87%nat);
(0x8f32c, 66%nat); (0x8f510, 196%nat); (0x8fa1c, 49%nat); (0x8fe8c, 119%nat); (0x90768, 1%nat);
(0x90e20, 211%nat); (0x911d4, 6%nat); (0x912ec, 16%nat); (0x913b0, 71%nat); (0x91648, 158%nat);
(0x919e4, 151%nat); (0x91cc8, 101%nat); (0x94538, 77%nat); (0x9c3d4, 3%nat); (0x9c5cc, 1%nat);
(0x9c65c, 3%nat); (0x9c6f8, 56%nat); (0x9d7ac, 7%nat); (0x9db54, 53%nat); (0x9decc, 25%nat);
(0x9df70, 14%nat); (0x9e06c, 51%nat); (0x9e768, 20%nat)]%Z.
