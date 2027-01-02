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
[(0x3112c, 47%nat); (0x31278, 15%nat); (0x31424, 81%nat); (0x33430, 25%nat); (0x33554, 6%nat);
(0x33660, 47%nat); (0x337c8, 45%nat); (0x3390c, 40%nat); (0x33a00, 19%nat); (0x34640, 20%nat);
(0x34730, 9%nat); (0x37cd0, 9%nat); (0x37d84, 6%nat); (0x38288, 28%nat); (0x38350, 8%nat);
(0x3cf00, 46%nat); (0x3d6c4, 12%nat); (0x3e13c, 875%nat); (0x3ef3c, 12%nat); (0x3efc0, 47%nat);
(0x3f874, 108%nat); (0x3faa0, 49%nat); (0x3fbf4, 65%nat); (0x3fddc, 2%nat); (0x3ff08, 8%nat);
(0x400bc, 27%nat); (0x40220, 31%nat); (0x40364, 77%nat); (0x40c5c, 20%nat); (0x413b0, 37%nat);
(0x414b8, 106%nat); (0x41890, 13%nat); (0x4209c, 11%nat); (0x42c08, 51%nat); (0x42d7c, 1%nat);
(0x4769c, 31%nat); (0x486bc, 81%nat); (0x495b0, 6622%nat); (0x52288, 89%nat); (0x52ac8, 71%nat);
(0x52c6c, 25%nat); (0x52db8, 99%nat); (0x533a8, 21%nat); (0x535d0, 21%nat); (0x53708, 9%nat);
(0x53b3c, 1%nat); (0x545bc, 48%nat); (0x54740, 5%nat); (0x54810, 35%nat); (0x54948, 14%nat);
(0x54adc, 27%nat); (0x54f68, 73%nat); (0x550cc, 16%nat); (0x556cc, 15%nat); (0x55748, 23%nat);
(0x5584c, 7%nat); (0x558c8, 14%nat); (0x594ec, 6%nat); (0x59c84, 25%nat); (0x5a148, 149%nat);
(0x5a3fc, 13%nat); (0x5a668, 53%nat); (0x5a8d8, 2%nat); (0x5a964, 6%nat); (0x5ac40, 2%nat);
(0x5ac8c, 104%nat); (0x5ae6c, 35%nat); (0x5b0f4, 12%nat); (0x5b174, 50%nat); (0x5b2ac, 14%nat);
(0x5bdc8, 14%nat); (0x5c0a8, 31%nat); (0x5c660, 3%nat); (0x5c7ec, 96%nat); (0x5cbfc, 49%nat);
(0x5cd88, 96%nat); (0x5cfdc, 29%nat); (0x5d0a0, 82%nat); (0x5d2a4, 18%nat); (0x5d3a8, 29%nat);
(0x5d494, 59%nat); (0x5d5d4, 47%nat); (0x5d6e4, 24%nat); (0x5e7d8, 42%nat); (0x5e8f0, 77%nat);
(0x5efbc, 70%nat); (0x5f114, 37%nat); (0x607b8, 3%nat); (0x60e5c, 26%nat); (0x61118, 36%nat);
(0x6156c, 1%nat); (0x615b4, 1%nat); (0x6187c, 42%nat); (0x61a60, 10%nat); (0x620b8, 89%nat);
(0x62564, 1202%nat); (0x63ce0, 60%nat); (0x63e6c, 68%nat); (0x63ff0, 17%nat); (0x640d8, 84%nat);
(0x643bc, 40%nat); (0x6482c, 13%nat); (0x648cc, 24%nat); (0x64b30, 10%nat); (0x64f58, 14%nat);
(0x65240, 21%nat); (0x65d8c, 11%nat); (0x65e74, 14%nat); (0x661c0, 23%nat); (0x663e4, 2%nat);
(0x66638, 60%nat); (0x667c8, 26%nat); (0x66b80, 132%nat); (0x67324, 17%nat); (0x67474, 10%nat);
(0x67ae8, 3%nat); (0x696e4, 32%nat); (0x69920, 7%nat); (0x6997c, 64%nat); (0x69bcc, 15%nat);
(0x6a240, 26%nat); (0x6a310, 71%nat); (0x6a4d8, 34%nat); (0x6a5fc, 29%nat); (0x6a8ac, 86%nat);
(0x6aa74, 2%nat); (0x6aabc, 130%nat); (0x6ad6c, 9%nat); (0x6b688, 39%nat); (0x6b7b4, 83%nat);
(0x6b9b4, 46%nat); (0x6c268, 22%nat); (0x6c474, 3%nat); (0x6cb90, 33%nat); (0x6cfdc, 8%nat);
(0x6d03c, 1%nat); (0x6d08c, 40%nat); (0x6d198, 8%nat); (0x6d374, 32%nat); (0x6d5e8, 61%nat);
(0x6d768, 52%nat); (0x6dc1c, 1%nat); (0x6dee4, 114%nat); (0x6e43c, 24%nat); (0x6e528, 1%nat);
(0x6e6b4, 38%nat); (0x6e7b8, 5%nat); (0x6edc8, 42%nat); (0x6f014, 4%nat); (0x7081c, 17%nat);
(0x70cc4, 103%nat); (0x70ef4, 3%nat); (0x717d0, 38%nat); (0x72fd8, 18%nat); (0x732c0, 81%nat);
(0x73458, 67%nat); (0x73a54, 87%nat); (0x73c44, 25%nat); (0x73cec, 33%nat); (0x742a8, 31%nat);
(0x74388, 14%nat); (0x7ad44, 261%nat); (0x7b428, 9%nat); (0x7b4ac, 6%nat); (0x7dbfc, 3%nat);
(0x80b5c, 169%nat); (0x8658c, 14%nat); (0x92a0c, 24%nat); (0x92ab0, 21%nat); (0x92c14, 87%nat);
(0x92e4c, 66%nat); (0x93030, 196%nat); (0x9353c, 49%nat); (0x939ac, 119%nat); (0x94288, 1%nat);
(0x94940, 211%nat); (0x94cf4, 6%nat); (0x94e0c, 16%nat); (0x94ed0, 71%nat); (0x95168, 158%nat);
(0x95504, 151%nat); (0x957e8, 101%nat); (0x97db4, 77%nat); (0x9d73c, 3%nat); (0x9d934, 1%nat);
(0x9d9c4, 3%nat); (0x9da60, 56%nat); (0x9eb14, 7%nat); (0x9eebc, 53%nat); (0x9f234, 25%nat);
(0x9f2d8, 14%nat); (0x9f3d4, 51%nat); (0x9fad0, 20%nat)]%Z.
