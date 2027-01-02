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
[(0x30764, 47%nat); (0x308b0, 15%nat); (0x30a5c, 81%nat); (0x32a68, 25%nat); (0x32b8c, 6%nat);
(0x32c98, 47%nat); (0x32e00, 45%nat); (0x32f44, 40%nat); (0x33038, 19%nat); (0x33c78, 20%nat);
(0x33d68, 9%nat); (0x37308, 9%nat); (0x373bc, 6%nat); (0x378c0, 28%nat); (0x37988, 8%nat);
(0x3c538, 46%nat); (0x3ccfc, 12%nat); (0x3d034, 875%nat); (0x3de34, 12%nat); (0x3deb8, 47%nat);
(0x3e76c, 108%nat); (0x3e998, 49%nat); (0x3eaec, 65%nat); (0x3ecd4, 2%nat); (0x3ee00, 8%nat);
(0x3efb4, 27%nat); (0x3f118, 31%nat); (0x3f25c, 77%nat); (0x3fb54, 20%nat); (0x402a8, 37%nat);
(0x403b0, 106%nat); (0x40788, 13%nat); (0x40f94, 11%nat); (0x41b00, 51%nat); (0x41c74, 1%nat);
(0x46ab8, 31%nat); (0x47b9c, 81%nat); (0x48a90, 6622%nat); (0x51768, 87%nat); (0x51d84, 2%nat);
(0x52468, 71%nat); (0x5260c, 25%nat); (0x52758, 99%nat); (0x52d48, 21%nat); (0x52f70, 21%nat);
(0x530a8, 9%nat); (0x534dc, 1%nat); (0x53f5c, 48%nat); (0x540e0, 5%nat); (0x541b0, 35%nat);
(0x542e8, 14%nat); (0x5447c, 27%nat); (0x54908, 73%nat); (0x54a6c, 16%nat); (0x5506c, 15%nat);
(0x550e8, 23%nat); (0x551ec, 7%nat); (0x55268, 14%nat); (0x58e8c, 6%nat); (0x59624, 25%nat);
(0x59ae8, 149%nat); (0x59d9c, 13%nat); (0x5a008, 53%nat); (0x5a278, 2%nat); (0x5a304, 6%nat);
(0x5a5e0, 2%nat); (0x5a62c, 104%nat); (0x5a80c, 35%nat); (0x5aa94, 12%nat); (0x5ab14, 50%nat);
(0x5ac4c, 14%nat); (0x5b768, 14%nat); (0x5ba48, 31%nat); (0x5c000, 3%nat); (0x5c18c, 96%nat);
(0x5c59c, 49%nat); (0x5c728, 96%nat); (0x5c97c, 29%nat); (0x5ca40, 82%nat); (0x5cc44, 18%nat);
(0x5cd48, 29%nat); (0x5ce34, 59%nat); (0x5cf74, 47%nat); (0x5d084, 24%nat); (0x5e178, 42%nat);
(0x5e290, 77%nat); (0x5e95c, 70%nat); (0x5eab4, 37%nat); (0x60158, 3%nat); (0x607fc, 26%nat);
(0x60ab8, 36%nat); (0x60f0c, 1%nat); (0x60f54, 1%nat); (0x6121c, 42%nat); (0x61400, 10%nat);
(0x61a58, 89%nat); (0x61f04, 1202%nat); (0x63680, 60%nat); (0x6380c, 68%nat); (0x63990, 17%nat);
(0x63a78, 84%nat); (0x63d5c, 40%nat); (0x641cc, 13%nat); (0x6426c, 24%nat); (0x644d0, 10%nat);
(0x648f8, 14%nat); (0x64be0, 21%nat); (0x6572c, 11%nat); (0x65814, 14%nat); (0x65b60, 23%nat);
(0x65d84, 2%nat); (0x65fd8, 60%nat); (0x66168, 26%nat); (0x66520, 132%nat); (0x66cc4, 17%nat);
(0x66e14, 10%nat); (0x67488, 3%nat); (0x69084, 32%nat); (0x692c0, 7%nat); (0x6931c, 64%nat);
(0x6956c, 15%nat); (0x69be0, 26%nat); (0x69cb0, 71%nat); (0x69e78, 34%nat); (0x69f9c, 29%nat);
(0x6a24c, 86%nat); (0x6a414, 2%nat); (0x6a45c, 130%nat); (0x6a70c, 9%nat); (0x6b028, 39%nat);
(0x6b154, 83%nat); (0x6b354, 46%nat); (0x6bc08, 22%nat); (0x6be14, 3%nat); (0x6c530, 33%nat);
(0x6c97c, 8%nat); (0x6c9dc, 1%nat); (0x6ca2c, 40%nat); (0x6cb38, 8%nat); (0x6cd14, 32%nat);
(0x6cf88, 61%nat); (0x6d108, 52%nat); (0x6d5bc, 1%nat); (0x6d884, 114%nat); (0x6dddc, 24%nat);
(0x6dec8, 1%nat); (0x6e054, 38%nat); (0x6e158, 5%nat); (0x6e768, 42%nat); (0x6e9b4, 4%nat);
(0x701bc, 17%nat); (0x70664, 103%nat); (0x70894, 3%nat); (0x71170, 38%nat); (0x72978, 18%nat);
(0x72c60, 81%nat); (0x72df8, 67%nat); (0x733f4, 87%nat); (0x735e4, 25%nat); (0x7368c, 33%nat);
(0x73c48, 31%nat); (0x73d28, 14%nat); (0x7a6e4, 261%nat); (0x7adc8, 9%nat); (0x7ae4c, 6%nat);
(0x7d59c, 3%nat); (0x804fc, 169%nat); (0x8493c, 14%nat); (0x8bda8, 24%nat); (0x8be4c, 21%nat);
(0x8bfb0, 87%nat); (0x8c1e8, 66%nat); (0x8c3cc, 196%nat); (0x8c8d8, 49%nat); (0x8cd48, 119%nat);
(0x8d624, 1%nat); (0x8dcdc, 211%nat); (0x8e090, 6%nat); (0x8e1a8, 16%nat); (0x8e26c, 71%nat);
(0x8e504, 158%nat); (0x8e8a0, 151%nat); (0x8eb84, 101%nat); (0x90870, 77%nat); (0x96254, 3%nat);
(0x9644c, 1%nat); (0x964dc, 3%nat); (0x96578, 56%nat); (0x9762c, 7%nat); (0x979d4, 53%nat);
(0x97d4c, 25%nat); (0x97df0, 14%nat); (0x97eec, 51%nat); (0x985e8, 20%nat)]%Z.
