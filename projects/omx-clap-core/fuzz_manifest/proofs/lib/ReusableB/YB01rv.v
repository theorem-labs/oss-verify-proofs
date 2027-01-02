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
[(0x30464, 47%nat); (0x305b0, 15%nat); (0x3075c, 81%nat); (0x32768, 25%nat); (0x3288c, 6%nat);
(0x32998, 47%nat); (0x32b00, 45%nat); (0x32c44, 40%nat); (0x32d38, 19%nat); (0x33978, 20%nat);
(0x33a68, 9%nat); (0x37008, 9%nat); (0x370bc, 6%nat); (0x375c0, 28%nat); (0x37688, 8%nat);
(0x3c238, 46%nat); (0x3c714, 887%nat); (0x3d544, 12%nat); (0x3d5c8, 47%nat); (0x3de7c, 108%nat);
(0x3e0a8, 49%nat); (0x3e1fc, 65%nat); (0x3e3e4, 2%nat); (0x3e510, 8%nat); (0x3e6c4, 27%nat);
(0x3e828, 31%nat); (0x3e96c, 77%nat); (0x3f264, 20%nat); (0x3f9b8, 37%nat); (0x3fac0, 106%nat);
(0x3fe98, 13%nat); (0x406a4, 11%nat); (0x41210, 51%nat); (0x41390, 1%nat); (0x46d78, 31%nat);
(0x47d98, 81%nat); (0x48c8c, 6622%nat); (0x51964, 89%nat); (0x521a4, 71%nat); (0x52348, 25%nat);
(0x52494, 99%nat); (0x52a84, 21%nat); (0x52cac, 21%nat); (0x52de4, 9%nat); (0x53218, 1%nat);
(0x53c98, 48%nat); (0x53e1c, 5%nat); (0x53eec, 35%nat); (0x54024, 14%nat); (0x541b8, 27%nat);
(0x54644, 73%nat); (0x547a8, 16%nat); (0x54da8, 15%nat); (0x54e24, 23%nat); (0x54f28, 7%nat);
(0x54fa4, 14%nat); (0x58bc8, 6%nat); (0x59360, 25%nat); (0x59824, 149%nat); (0x59ad8, 13%nat);
(0x59d44, 53%nat); (0x59fb4, 2%nat); (0x5a040, 6%nat); (0x5a31c, 2%nat); (0x5a368, 104%nat);
(0x5a548, 35%nat); (0x5a7d0, 12%nat); (0x5a850, 50%nat); (0x5a988, 14%nat); (0x5b4a4, 14%nat);
(0x5b784, 31%nat); (0x5bd3c, 3%nat); (0x5bec8, 96%nat); (0x5c2d8, 49%nat); (0x5c464, 96%nat);
(0x5c6b8, 29%nat); (0x5c77c, 82%nat); (0x5c980, 18%nat); (0x5ca84, 29%nat); (0x5cb70, 59%nat);
(0x5ccb0, 47%nat); (0x5cdc0, 24%nat); (0x5deb4, 42%nat); (0x5dfcc, 77%nat); (0x5e698, 70%nat);
(0x5e7f0, 37%nat); (0x5fe94, 3%nat); (0x60538, 26%nat); (0x607f4, 36%nat); (0x60c48, 1%nat);
(0x60c90, 1%nat); (0x60f58, 42%nat); (0x6113c, 10%nat); (0x61794, 89%nat); (0x61c40, 1202%nat);
(0x633bc, 60%nat); (0x63548, 68%nat); (0x636cc, 17%nat); (0x637b4, 84%nat); (0x63a98, 40%nat);
(0x63f08, 13%nat); (0x63fa8, 24%nat); (0x6420c, 10%nat); (0x64634, 14%nat); (0x6491c, 21%nat);
(0x65468, 11%nat); (0x65550, 14%nat); (0x6589c, 23%nat); (0x65ac0, 2%nat); (0x65d14, 60%nat);
(0x65ea4, 26%nat); (0x6625c, 132%nat); (0x66a00, 17%nat); (0x66b50, 10%nat); (0x671c4, 3%nat);
(0x68dc0, 32%nat); (0x68ffc, 7%nat); (0x69058, 64%nat); (0x692a8, 15%nat); (0x6991c, 26%nat);
(0x699ec, 71%nat); (0x69bb4, 34%nat); (0x69cd8, 29%nat); (0x69f88, 86%nat); (0x6a150, 2%nat);
(0x6a198, 130%nat); (0x6a448, 9%nat); (0x6ad64, 39%nat); (0x6ae90, 83%nat); (0x6b090, 46%nat);
(0x6b944, 22%nat); (0x6bb50, 3%nat); (0x6c26c, 33%nat); (0x6c6b8, 8%nat); (0x6c718, 1%nat);
(0x6c768, 40%nat); (0x6c874, 8%nat); (0x6ca50, 32%nat); (0x6ccc4, 61%nat); (0x6ce44, 52%nat);
(0x6d2f8, 1%nat); (0x6d5c0, 114%nat); (0x6db18, 24%nat); (0x6dc04, 1%nat); (0x6dd90, 38%nat);
(0x6de94, 5%nat); (0x6e4a4, 42%nat); (0x6e6f0, 4%nat); (0x6fef8, 17%nat); (0x703a0, 103%nat);
(0x705d0, 3%nat); (0x70eac, 38%nat); (0x726b4, 18%nat); (0x7299c, 81%nat); (0x72b34, 67%nat);
(0x73130, 87%nat); (0x73320, 25%nat); (0x733c8, 33%nat); (0x73984, 31%nat); (0x73a64, 14%nat);
(0x7a420, 261%nat); (0x7ab04, 9%nat); (0x7ab88, 6%nat); (0x7d2d8, 3%nat); (0x80238, 169%nat);
(0x81b20, 14%nat); (0x88410, 24%nat); (0x884b4, 21%nat); (0x88618, 94%nat); (0x8886c, 66%nat);
(0x88a50, 196%nat); (0x88f5c, 49%nat); (0x893cc, 119%nat); (0x89ca8, 1%nat); (0x8a360, 211%nat);
(0x8a714, 6%nat); (0x8a82c, 16%nat); (0x8a8f0, 71%nat); (0x8ab88, 158%nat); (0x8af24, 151%nat);
(0x8b208, 101%nat); (0x8d7d4, 77%nat); (0x93894, 3%nat); (0x93a8c, 1%nat); (0x93b1c, 3%nat);
(0x93bb8, 56%nat); (0x94c6c, 7%nat); (0x95014, 53%nat); (0x9538c, 25%nat); (0x95430, 14%nat);
(0x9552c, 51%nat); (0x95c28, 20%nat)]%Z.
