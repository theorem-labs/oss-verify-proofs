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
[(0x306ac, 47%nat); (0x307f8, 15%nat); (0x309a4, 81%nat); (0x329b0, 25%nat); (0x32ad4, 6%nat);
(0x32be0, 47%nat); (0x32d48, 45%nat); (0x32e8c, 40%nat); (0x32f80, 19%nat); (0x33bc0, 20%nat);
(0x33cb0, 9%nat); (0x37250, 9%nat); (0x37304, 6%nat); (0x37808, 28%nat); (0x378d0, 8%nat);
(0x3c480, 46%nat); (0x3cc44, 12%nat); (0x3cf7c, 875%nat); (0x3dd7c, 12%nat); (0x3de00, 47%nat);
(0x3e6b4, 108%nat); (0x3e8e0, 49%nat); (0x3ea34, 65%nat); (0x3ec1c, 2%nat); (0x3ed48, 8%nat);
(0x3eefc, 27%nat); (0x3f060, 31%nat); (0x3f1a4, 77%nat); (0x3fa9c, 20%nat); (0x401f0, 37%nat);
(0x402f8, 106%nat); (0x406d0, 13%nat); (0x40edc, 11%nat); (0x41a48, 51%nat); (0x41bb8, 1%nat);
(0x4641c, 31%nat); (0x4743c, 81%nat); (0x48330, 6622%nat); (0x51008, 89%nat); (0x51848, 71%nat);
(0x519ec, 25%nat); (0x51b38, 99%nat); (0x52128, 21%nat); (0x52350, 21%nat); (0x52488, 9%nat);
(0x528bc, 1%nat); (0x5333c, 48%nat); (0x534c0, 5%nat); (0x53590, 35%nat); (0x536c8, 14%nat);
(0x5385c, 27%nat); (0x53ce8, 73%nat); (0x53e4c, 16%nat); (0x5444c, 15%nat); (0x544c8, 23%nat);
(0x545cc, 7%nat); (0x54648, 14%nat); (0x5826c, 6%nat); (0x58a04, 25%nat); (0x58ec8, 149%nat);
(0x5917c, 13%nat); (0x593e8, 53%nat); (0x59658, 2%nat); (0x596e4, 6%nat); (0x599c0, 2%nat);
(0x59a0c, 104%nat); (0x59bec, 35%nat); (0x59e74, 12%nat); (0x59ef4, 50%nat); (0x5a02c, 14%nat);
(0x5ab48, 14%nat); (0x5ae28, 31%nat); (0x5b3e0, 3%nat); (0x5b56c, 96%nat); (0x5b97c, 49%nat);
(0x5bb08, 96%nat); (0x5bd5c, 29%nat); (0x5be20, 82%nat); (0x5c024, 18%nat); (0x5c128, 29%nat);
(0x5c214, 59%nat); (0x5c354, 47%nat); (0x5c464, 24%nat); (0x5d558, 42%nat); (0x5d670, 77%nat);
(0x5dd3c, 70%nat); (0x5de94, 37%nat); (0x5f538, 3%nat); (0x5fbdc, 26%nat); (0x5fe98, 36%nat);
(0x602ec, 1%nat); (0x60334, 1%nat); (0x605fc, 42%nat); (0x607e0, 10%nat); (0x60e38, 89%nat);
(0x612e4, 1202%nat); (0x62a60, 60%nat); (0x62bec, 68%nat); (0x62d70, 17%nat); (0x62e58, 84%nat);
(0x6313c, 40%nat); (0x635ac, 13%nat); (0x6364c, 24%nat); (0x638b0, 10%nat); (0x63cd8, 14%nat);
(0x63fc0, 21%nat); (0x64b0c, 11%nat); (0x64bf4, 14%nat); (0x64f40, 23%nat); (0x65164, 2%nat);
(0x653b8, 60%nat); (0x65548, 26%nat); (0x65900, 132%nat); (0x660a4, 17%nat); (0x661f4, 10%nat);
(0x66868, 3%nat); (0x68464, 32%nat); (0x686a0, 7%nat); (0x686fc, 64%nat); (0x6894c, 15%nat);
(0x68fc0, 26%nat); (0x69090, 71%nat); (0x69258, 34%nat); (0x6937c, 29%nat); (0x6962c, 86%nat);
(0x697f4, 2%nat); (0x6983c, 130%nat); (0x69aec, 9%nat); (0x6a408, 39%nat); (0x6a534, 83%nat);
(0x6a734, 46%nat); (0x6afe8, 22%nat); (0x6b1f4, 3%nat); (0x6b910, 33%nat); (0x6bd5c, 8%nat);
(0x6bdbc, 1%nat); (0x6be0c, 40%nat); (0x6bf18, 8%nat); (0x6c0f4, 32%nat); (0x6c368, 61%nat);
(0x6c4e8, 52%nat); (0x6c99c, 1%nat); (0x6cc64, 114%nat); (0x6d1bc, 24%nat); (0x6d2a8, 1%nat);
(0x6d434, 38%nat); (0x6d538, 5%nat); (0x6db48, 42%nat); (0x6dd94, 4%nat); (0x6f59c, 17%nat);
(0x6fa44, 103%nat); (0x6fc74, 3%nat); (0x70550, 38%nat); (0x71d58, 18%nat); (0x72040, 81%nat);
(0x721d8, 67%nat); (0x727d4, 87%nat); (0x729c4, 25%nat); (0x72a6c, 33%nat); (0x73028, 31%nat);
(0x73108, 14%nat); (0x79ac4, 261%nat); (0x7a1a8, 9%nat); (0x7a22c, 6%nat); (0x7c97c, 3%nat);
(0x7f8dc, 169%nat); (0x83034, 14%nat); (0x8a0d0, 24%nat); (0x8a174, 21%nat); (0x8a2d8, 87%nat);
(0x8a510, 66%nat); (0x8a6f4, 196%nat); (0x8ac00, 49%nat); (0x8b070, 119%nat); (0x8b94c, 1%nat);
(0x8c004, 211%nat); (0x8c3b8, 6%nat); (0x8c4d0, 16%nat); (0x8c594, 71%nat); (0x8c82c, 158%nat);
(0x8cbc8, 151%nat); (0x8ceac, 101%nat); (0x8eb98, 77%nat); (0x9451c, 3%nat); (0x94714, 1%nat);
(0x947a4, 3%nat); (0x94840, 56%nat); (0x958f4, 7%nat); (0x95c9c, 53%nat); (0x96014, 25%nat);
(0x960b8, 14%nat); (0x961b4, 51%nat); (0x968b0, 20%nat)]%Z.
