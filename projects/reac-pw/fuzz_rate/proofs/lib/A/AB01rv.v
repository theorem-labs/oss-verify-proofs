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
[(0x309d4, 47%nat); (0x30b20, 15%nat); (0x30ccc, 81%nat); (0x32cd8, 25%nat); (0x32dfc, 6%nat);
(0x32f08, 47%nat); (0x33070, 45%nat); (0x331b4, 40%nat); (0x332a8, 19%nat); (0x33ee8, 20%nat);
(0x33fd8, 9%nat); (0x37578, 9%nat); (0x3762c, 6%nat); (0x37b30, 28%nat); (0x37bf8, 8%nat);
(0x3c7a8, 46%nat); (0x3cf6c, 12%nat); (0x3d5b0, 875%nat); (0x3e3b0, 12%nat); (0x3e434, 47%nat);
(0x3ece8, 108%nat); (0x3ef14, 49%nat); (0x3f068, 65%nat); (0x3f250, 2%nat); (0x3f37c, 8%nat);
(0x3f530, 27%nat); (0x3f694, 31%nat); (0x3f7d8, 77%nat); (0x400d0, 20%nat); (0x40824, 37%nat);
(0x4092c, 106%nat); (0x40d04, 13%nat); (0x41510, 11%nat); (0x4207c, 51%nat); (0x421f0, 1%nat);
(0x46b10, 31%nat); (0x47b30, 81%nat); (0x48a24, 6622%nat); (0x516fc, 89%nat); (0x51f3c, 71%nat);
(0x520e0, 25%nat); (0x5222c, 99%nat); (0x5281c, 21%nat); (0x52a44, 21%nat); (0x52b7c, 9%nat);
(0x52fb0, 1%nat); (0x53a30, 48%nat); (0x53bb4, 5%nat); (0x53c84, 35%nat); (0x53dbc, 14%nat);
(0x53f50, 27%nat); (0x543dc, 73%nat); (0x54540, 16%nat); (0x54b40, 15%nat); (0x54bbc, 23%nat);
(0x54cc0, 7%nat); (0x54d3c, 14%nat); (0x58960, 6%nat); (0x590f8, 25%nat); (0x595bc, 149%nat);
(0x59870, 13%nat); (0x59adc, 53%nat); (0x59d4c, 2%nat); (0x59dd8, 6%nat); (0x5a0b4, 2%nat);
(0x5a100, 104%nat); (0x5a2e0, 35%nat); (0x5a568, 12%nat); (0x5a5e8, 50%nat); (0x5a720, 14%nat);
(0x5b23c, 14%nat); (0x5b51c, 31%nat); (0x5bad4, 3%nat); (0x5bc60, 96%nat); (0x5c070, 49%nat);
(0x5c1fc, 96%nat); (0x5c450, 29%nat); (0x5c514, 82%nat); (0x5c718, 18%nat); (0x5c81c, 29%nat);
(0x5c908, 59%nat); (0x5ca48, 47%nat); (0x5cb58, 24%nat); (0x5dc4c, 42%nat); (0x5dd64, 77%nat);
(0x5e430, 70%nat); (0x5e588, 37%nat); (0x5fc2c, 3%nat); (0x602d0, 26%nat); (0x6058c, 36%nat);
(0x609e0, 1%nat); (0x60a28, 1%nat); (0x60cf0, 42%nat); (0x60ed4, 10%nat); (0x6152c, 89%nat);
(0x619d8, 1202%nat); (0x63154, 60%nat); (0x632e0, 68%nat); (0x63464, 17%nat); (0x6354c, 84%nat);
(0x63830, 40%nat); (0x63ca0, 13%nat); (0x63d40, 24%nat); (0x63fa4, 10%nat); (0x643cc, 14%nat);
(0x646b4, 21%nat); (0x65200, 11%nat); (0x652e8, 14%nat); (0x65634, 23%nat); (0x65858, 2%nat);
(0x65aac, 60%nat); (0x65c3c, 26%nat); (0x65ff4, 132%nat); (0x66798, 17%nat); (0x668e8, 10%nat);
(0x66f5c, 3%nat); (0x68b58, 32%nat); (0x68d94, 7%nat); (0x68df0, 64%nat); (0x69040, 15%nat);
(0x696b4, 26%nat); (0x69784, 71%nat); (0x6994c, 34%nat); (0x69a70, 29%nat); (0x69d20, 86%nat);
(0x69ee8, 2%nat); (0x69f30, 130%nat); (0x6a1e0, 9%nat); (0x6aafc, 39%nat); (0x6ac28, 83%nat);
(0x6ae28, 46%nat); (0x6b6dc, 22%nat); (0x6b8e8, 3%nat); (0x6c004, 33%nat); (0x6c450, 8%nat);
(0x6c4b0, 1%nat); (0x6c500, 40%nat); (0x6c60c, 8%nat); (0x6c7e8, 32%nat); (0x6ca5c, 61%nat);
(0x6cbdc, 52%nat); (0x6d090, 1%nat); (0x6d358, 114%nat); (0x6d8b0, 24%nat); (0x6d99c, 1%nat);
(0x6db28, 38%nat); (0x6dc2c, 5%nat); (0x6e23c, 42%nat); (0x6e488, 4%nat); (0x6fc90, 17%nat);
(0x70138, 103%nat); (0x70368, 3%nat); (0x70c44, 38%nat); (0x7244c, 18%nat); (0x72734, 81%nat);
(0x728cc, 67%nat); (0x72ec8, 87%nat); (0x730b8, 25%nat); (0x73160, 33%nat); (0x7371c, 31%nat);
(0x737fc, 14%nat); (0x7a1b8, 261%nat); (0x7a89c, 9%nat); (0x7a920, 6%nat); (0x7d070, 3%nat);
(0x7ffd0, 169%nat); (0x83ef8, 14%nat); (0x8b3d4, 24%nat); (0x8b478, 21%nat); (0x8b5dc, 87%nat);
(0x8b814, 66%nat); (0x8b9f8, 196%nat); (0x8bf04, 49%nat); (0x8c374, 119%nat); (0x8cc50, 1%nat);
(0x8d308, 211%nat); (0x8d6bc, 6%nat); (0x8d7d4, 16%nat); (0x8d898, 71%nat); (0x8db30, 158%nat);
(0x8decc, 151%nat); (0x8e1b0, 101%nat); (0x8fe9c, 77%nat); (0x95824, 3%nat); (0x95a1c, 1%nat);
(0x95aac, 3%nat); (0x95b48, 56%nat); (0x96bfc, 7%nat); (0x96fa4, 53%nat); (0x9731c, 25%nat);
(0x973c0, 14%nat); (0x974bc, 51%nat); (0x97bb8, 20%nat)]%Z.
