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
[(0x31f60, 47%nat); (0x320ac, 15%nat); (0x32258, 81%nat); (0x34344, 25%nat); (0x34468, 6%nat);
(0x34574, 47%nat); (0x346dc, 45%nat); (0x34820, 40%nat); (0x34914, 19%nat); (0x35554, 20%nat);
(0x35644, 9%nat); (0x38be4, 9%nat); (0x38c98, 6%nat); (0x3919c, 28%nat); (0x39264, 8%nat);
(0x3de14, 46%nat); (0x3e5d8, 12%nat); (0x3eeb4, 875%nat); (0x3fcb4, 12%nat); (0x3fd38, 47%nat);
(0x405ec, 108%nat); (0x40818, 49%nat); (0x4096c, 65%nat); (0x40b54, 2%nat); (0x40c80, 9%nat);
(0x40db4, 59%nat); (0x40f98, 31%nat); (0x410a4, 91%nat); (0x419d4, 20%nat); (0x42128, 37%nat);
(0x42230, 106%nat); (0x42608, 13%nat); (0x426a0, 5%nat); (0x42700, 4%nat); (0x427ac, 19%nat);
(0x42840, 4%nat); (0x428ac, 85%nat); (0x42ac0, 6%nat); (0x42b40, 18%nat); (0x42c08, 104%nat);
(0x42e14, 11%nat); (0x43980, 51%nat); (0x43b0c, 1%nat); (0x4a168, 31%nat); (0x4b77c, 81%nat);
(0x4c670, 6622%nat); (0x55348, 87%nat); (0x55964, 2%nat); (0x56048, 71%nat); (0x561ec, 25%nat);
(0x56338, 99%nat); (0x56928, 21%nat); (0x56b50, 21%nat); (0x56c88, 9%nat); (0x572f8, 1%nat);
(0x57d78, 48%nat); (0x57efc, 5%nat); (0x57fcc, 35%nat); (0x58104, 14%nat); (0x58298, 27%nat);
(0x58724, 73%nat); (0x58888, 16%nat); (0x58e88, 15%nat); (0x58f04, 23%nat); (0x59008, 7%nat);
(0x59084, 14%nat); (0x5cef8, 6%nat); (0x5d690, 25%nat); (0x5db54, 149%nat); (0x5de08, 13%nat);
(0x5e074, 53%nat); (0x5e2e4, 2%nat); (0x5e370, 6%nat); (0x5e64c, 2%nat); (0x5e698, 104%nat);
(0x5e878, 35%nat); (0x5eb00, 12%nat); (0x5eb80, 50%nat); (0x5ecb8, 14%nat); (0x5f7d4, 14%nat);
(0x5fab4, 31%nat); (0x6006c, 3%nat); (0x601f8, 96%nat); (0x60608, 49%nat); (0x60794, 96%nat);
(0x609e8, 29%nat); (0x60aac, 82%nat); (0x60cb0, 18%nat); (0x60db4, 29%nat); (0x60ea0, 59%nat);
(0x60fe0, 47%nat); (0x610f0, 24%nat); (0x621e4, 42%nat); (0x622fc, 77%nat); (0x62adc, 70%nat);
(0x62c34, 37%nat); (0x642d8, 3%nat); (0x6497c, 26%nat); (0x64c38, 36%nat); (0x6508c, 1%nat);
(0x650d4, 1%nat); (0x6539c, 42%nat); (0x65580, 10%nat); (0x65bd8, 89%nat); (0x66084, 1202%nat);
(0x67800, 60%nat); (0x6798c, 68%nat); (0x67b10, 17%nat); (0x67bf8, 84%nat); (0x67edc, 40%nat);
(0x6834c, 13%nat); (0x683ec, 24%nat); (0x68650, 10%nat); (0x68a78, 14%nat); (0x68d60, 21%nat);
(0x698ac, 11%nat); (0x69994, 14%nat); (0x69ce0, 23%nat); (0x69f04, 2%nat); (0x6a158, 60%nat);
(0x6a2e8, 26%nat); (0x6a6a0, 132%nat); (0x6ae44, 17%nat); (0x6af94, 10%nat); (0x6b608, 3%nat);
(0x6d204, 32%nat); (0x6d440, 7%nat); (0x6d49c, 64%nat); (0x6d6ec, 15%nat); (0x6dd60, 26%nat);
(0x6de30, 71%nat); (0x6dff8, 34%nat); (0x6e11c, 29%nat); (0x6e3cc, 86%nat); (0x6e594, 2%nat);
(0x6e5dc, 130%nat); (0x6e88c, 9%nat); (0x6f1a8, 39%nat); (0x6f2d4, 83%nat); (0x6f4d4, 46%nat);
(0x6fd88, 22%nat); (0x6ff94, 3%nat); (0x706b0, 33%nat); (0x70afc, 8%nat); (0x70b5c, 1%nat);
(0x70bac, 40%nat); (0x70cb8, 8%nat); (0x70e94, 32%nat); (0x71108, 61%nat); (0x71288, 52%nat);
(0x7173c, 1%nat); (0x71a04, 114%nat); (0x71f5c, 24%nat); (0x72048, 1%nat); (0x721d4, 38%nat);
(0x722d8, 5%nat); (0x728e8, 42%nat); (0x72b34, 4%nat); (0x7433c, 17%nat); (0x747e4, 103%nat);
(0x74a14, 3%nat); (0x752f0, 38%nat); (0x76af8, 18%nat); (0x76de0, 81%nat); (0x76f78, 67%nat);
(0x77574, 87%nat); (0x77764, 25%nat); (0x7780c, 33%nat); (0x77dc8, 31%nat); (0x77ea8, 14%nat);
(0x7e864, 261%nat); (0x7ef48, 9%nat); (0x7efcc, 6%nat); (0x8171c, 3%nat); (0x8467c, 169%nat);
(0x87dac, 14%nat); (0x90724, 24%nat); (0x907c8, 21%nat); (0x9092c, 94%nat); (0x90b80, 66%nat);
(0x90d64, 196%nat); (0x91270, 49%nat); (0x916e0, 119%nat); (0x91fbc, 1%nat); (0x92674, 211%nat);
(0x92a28, 6%nat); (0x92b40, 16%nat); (0x92c04, 71%nat); (0x92e9c, 158%nat); (0x93238, 151%nat);
(0x9351c, 101%nat); (0x95ae8, 77%nat); (0x9bdac, 3%nat); (0x9bfa4, 1%nat); (0x9c034, 3%nat);
(0x9c0d0, 56%nat); (0x9d184, 7%nat); (0x9d52c, 53%nat); (0x9d8a4, 25%nat); (0x9d948, 14%nat);
(0x9da44, 51%nat); (0x9e140, 20%nat)]%Z.
