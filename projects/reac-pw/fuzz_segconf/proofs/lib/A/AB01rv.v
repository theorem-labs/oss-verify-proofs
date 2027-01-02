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
[(0x31ed4, 47%nat); (0x32020, 15%nat); (0x321cc, 81%nat); (0x342b8, 25%nat); (0x343dc, 6%nat);
(0x344e8, 47%nat); (0x34650, 45%nat); (0x34794, 40%nat); (0x34888, 19%nat); (0x354c8, 20%nat);
(0x355b8, 9%nat); (0x38b58, 9%nat); (0x38c0c, 6%nat); (0x39110, 28%nat); (0x391d8, 8%nat);
(0x3dd88, 46%nat); (0x3e54c, 12%nat); (0x3ee28, 875%nat); (0x3fc28, 12%nat); (0x3fcac, 47%nat);
(0x40560, 108%nat); (0x4078c, 49%nat); (0x408e0, 65%nat); (0x40ac8, 2%nat); (0x40bf4, 9%nat);
(0x40d28, 59%nat); (0x40f0c, 31%nat); (0x41018, 91%nat); (0x41948, 20%nat); (0x4209c, 37%nat);
(0x421a4, 106%nat); (0x4257c, 13%nat); (0x42614, 5%nat); (0x42674, 4%nat); (0x42720, 19%nat);
(0x427b4, 4%nat); (0x42820, 85%nat); (0x42a34, 6%nat); (0x42ab4, 18%nat); (0x42b7c, 104%nat);
(0x42d88, 11%nat); (0x438f4, 51%nat); (0x43a80, 1%nat); (0x4a0dc, 31%nat); (0x4b6f0, 81%nat);
(0x4c5e4, 6622%nat); (0x552bc, 87%nat); (0x558d8, 2%nat); (0x55fbc, 71%nat); (0x56160, 25%nat);
(0x562ac, 99%nat); (0x5689c, 21%nat); (0x56ac4, 21%nat); (0x56bfc, 9%nat); (0x5726c, 1%nat);
(0x57cec, 48%nat); (0x57e70, 5%nat); (0x57f40, 35%nat); (0x58078, 14%nat); (0x5820c, 27%nat);
(0x58698, 73%nat); (0x587fc, 16%nat); (0x58dfc, 15%nat); (0x58e78, 23%nat); (0x58f7c, 7%nat);
(0x58ff8, 14%nat); (0x5ce6c, 6%nat); (0x5d604, 25%nat); (0x5dac8, 149%nat); (0x5dd7c, 13%nat);
(0x5dfe8, 53%nat); (0x5e258, 2%nat); (0x5e2e4, 6%nat); (0x5e5c0, 2%nat); (0x5e60c, 104%nat);
(0x5e7ec, 35%nat); (0x5ea74, 12%nat); (0x5eaf4, 50%nat); (0x5ec2c, 14%nat); (0x5f748, 14%nat);
(0x5fa28, 31%nat); (0x5ffe0, 3%nat); (0x6016c, 96%nat); (0x6057c, 49%nat); (0x60708, 96%nat);
(0x6095c, 29%nat); (0x60a20, 82%nat); (0x60c24, 18%nat); (0x60d28, 29%nat); (0x60e14, 59%nat);
(0x60f54, 47%nat); (0x61064, 24%nat); (0x62158, 42%nat); (0x62270, 77%nat); (0x62a50, 70%nat);
(0x62ba8, 37%nat); (0x6424c, 3%nat); (0x648f0, 26%nat); (0x64bac, 36%nat); (0x65000, 1%nat);
(0x65048, 1%nat); (0x65310, 42%nat); (0x654f4, 10%nat); (0x65b4c, 89%nat); (0x65ff8, 1202%nat);
(0x67774, 60%nat); (0x67900, 68%nat); (0x67a84, 17%nat); (0x67b6c, 84%nat); (0x67e50, 40%nat);
(0x682c0, 13%nat); (0x68360, 24%nat); (0x685c4, 10%nat); (0x689ec, 14%nat); (0x68cd4, 21%nat);
(0x69820, 11%nat); (0x69908, 14%nat); (0x69c54, 23%nat); (0x69e78, 2%nat); (0x6a0cc, 60%nat);
(0x6a25c, 26%nat); (0x6a614, 132%nat); (0x6adb8, 17%nat); (0x6af08, 10%nat); (0x6b57c, 3%nat);
(0x6d178, 32%nat); (0x6d3b4, 7%nat); (0x6d410, 64%nat); (0x6d660, 15%nat); (0x6dcd4, 26%nat);
(0x6dda4, 71%nat); (0x6df6c, 34%nat); (0x6e090, 29%nat); (0x6e340, 86%nat); (0x6e508, 2%nat);
(0x6e550, 130%nat); (0x6e800, 9%nat); (0x6f11c, 39%nat); (0x6f248, 83%nat); (0x6f448, 46%nat);
(0x6fcfc, 22%nat); (0x6ff08, 3%nat); (0x70624, 33%nat); (0x70a70, 8%nat); (0x70ad0, 1%nat);
(0x70b20, 40%nat); (0x70c2c, 8%nat); (0x70e08, 32%nat); (0x7107c, 61%nat); (0x711fc, 52%nat);
(0x716b0, 1%nat); (0x71978, 114%nat); (0x71ed0, 24%nat); (0x71fbc, 1%nat); (0x72148, 38%nat);
(0x7224c, 5%nat); (0x7285c, 42%nat); (0x72aa8, 4%nat); (0x742b0, 17%nat); (0x74758, 103%nat);
(0x74988, 3%nat); (0x75264, 38%nat); (0x76a6c, 18%nat); (0x76d54, 81%nat); (0x76eec, 67%nat);
(0x774e8, 87%nat); (0x776d8, 25%nat); (0x77780, 33%nat); (0x77d3c, 31%nat); (0x77e1c, 14%nat);
(0x7e7d8, 261%nat); (0x7eebc, 9%nat); (0x7ef40, 6%nat); (0x81690, 3%nat); (0x845f0, 169%nat);
(0x879ec, 14%nat); (0x8ff78, 24%nat); (0x9001c, 21%nat); (0x90180, 94%nat); (0x903d4, 66%nat);
(0x905b8, 196%nat); (0x90ac4, 49%nat); (0x90f34, 119%nat); (0x91810, 1%nat); (0x91ec8, 211%nat);
(0x9227c, 6%nat); (0x92394, 16%nat); (0x92458, 71%nat); (0x926f0, 158%nat); (0x92a8c, 151%nat);
(0x92d70, 101%nat); (0x9533c, 77%nat); (0x9b600, 3%nat); (0x9b7f8, 1%nat); (0x9b888, 3%nat);
(0x9b924, 56%nat); (0x9c9d8, 7%nat); (0x9cd80, 53%nat); (0x9d0f8, 25%nat); (0x9d19c, 14%nat);
(0x9d298, 51%nat); (0x9d994, 20%nat)]%Z.
