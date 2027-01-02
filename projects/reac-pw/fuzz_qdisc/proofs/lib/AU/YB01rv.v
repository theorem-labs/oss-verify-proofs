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
[(0x2f9ec, 47%nat); (0x2fb38, 15%nat); (0x2fce4, 81%nat); (0x31cf0, 25%nat); (0x31e14, 6%nat);
(0x31f20, 47%nat); (0x32088, 45%nat); (0x321cc, 40%nat); (0x322c0, 19%nat); (0x32f00, 20%nat);
(0x32ff0, 9%nat); (0x36590, 9%nat); (0x36644, 6%nat); (0x36b48, 28%nat); (0x36c10, 8%nat);
(0x3b7c0, 46%nat); (0x3bc9c, 887%nat); (0x3cacc, 12%nat); (0x3cb50, 47%nat); (0x3d404, 108%nat);
(0x3d630, 49%nat); (0x3d784, 65%nat); (0x3d96c, 2%nat); (0x3da98, 8%nat); (0x3dc4c, 25%nat);
(0x3ddd8, 21%nat); (0x3def4, 77%nat); (0x3e7ec, 20%nat); (0x3ef40, 37%nat); (0x3f048, 106%nat);
(0x3f420, 13%nat); (0x3fc2c, 11%nat); (0x40798, 51%nat); (0x40908, 1%nat); (0x4516c, 31%nat);
(0x4618c, 81%nat); (0x47080, 6622%nat); (0x4fd58, 160%nat); (0x50060, 25%nat); (0x501ac, 99%nat);
(0x5079c, 21%nat); (0x509c4, 21%nat); (0x50afc, 9%nat); (0x50f30, 1%nat); (0x519b0, 48%nat);
(0x51b34, 5%nat); (0x51c04, 35%nat); (0x51d3c, 14%nat); (0x51ed0, 27%nat); (0x5235c, 73%nat);
(0x524c0, 16%nat); (0x52ac0, 15%nat); (0x52b3c, 23%nat); (0x52c40, 7%nat); (0x52cbc, 14%nat);
(0x568e0, 6%nat); (0x57078, 25%nat); (0x5753c, 149%nat); (0x577f0, 13%nat); (0x57a5c, 53%nat);
(0x57ccc, 2%nat); (0x57d58, 6%nat); (0x58034, 2%nat); (0x58080, 104%nat); (0x58260, 35%nat);
(0x584e8, 12%nat); (0x58568, 50%nat); (0x586a0, 14%nat); (0x591bc, 14%nat); (0x5949c, 31%nat);
(0x59a54, 3%nat); (0x59be0, 96%nat); (0x59ff0, 49%nat); (0x5a17c, 96%nat); (0x5a3d0, 29%nat);
(0x5a494, 82%nat); (0x5a698, 18%nat); (0x5a79c, 29%nat); (0x5a888, 59%nat); (0x5a9c8, 47%nat);
(0x5aad8, 24%nat); (0x5bbcc, 42%nat); (0x5bce4, 77%nat); (0x5c3b0, 70%nat); (0x5c508, 37%nat);
(0x5dbac, 3%nat); (0x5e250, 26%nat); (0x5e50c, 36%nat); (0x5e960, 1%nat); (0x5e9a8, 1%nat);
(0x5ec70, 42%nat); (0x5ee54, 10%nat); (0x5f4ac, 89%nat); (0x5f958, 1202%nat); (0x610d4, 60%nat);
(0x61260, 68%nat); (0x613e4, 17%nat); (0x614cc, 84%nat); (0x617b0, 40%nat); (0x61c20, 13%nat);
(0x61cc0, 24%nat); (0x61f24, 10%nat); (0x6234c, 14%nat); (0x62634, 21%nat); (0x63180, 11%nat);
(0x63268, 14%nat); (0x635b4, 23%nat); (0x637d8, 2%nat); (0x63a2c, 60%nat); (0x63bbc, 26%nat);
(0x63f74, 132%nat); (0x64718, 17%nat); (0x64868, 10%nat); (0x64edc, 3%nat); (0x66ad8, 32%nat);
(0x66d14, 7%nat); (0x66d70, 64%nat); (0x66fc0, 15%nat); (0x67634, 26%nat); (0x67704, 71%nat);
(0x678cc, 34%nat); (0x679f0, 29%nat); (0x67ca0, 86%nat); (0x67e68, 2%nat); (0x67eb0, 130%nat);
(0x68160, 9%nat); (0x68a7c, 39%nat); (0x68ba8, 83%nat); (0x68da8, 46%nat); (0x6965c, 22%nat);
(0x69868, 3%nat); (0x69f84, 33%nat); (0x6a3d0, 8%nat); (0x6a430, 1%nat); (0x6a480, 40%nat);
(0x6a58c, 8%nat); (0x6a768, 32%nat); (0x6a9dc, 61%nat); (0x6ab5c, 52%nat); (0x6b010, 1%nat);
(0x6b2d8, 114%nat); (0x6b830, 24%nat); (0x6b91c, 1%nat); (0x6baa8, 38%nat); (0x6bbac, 5%nat);
(0x6c1bc, 42%nat); (0x6c408, 4%nat); (0x6dc10, 17%nat); (0x6e0b8, 103%nat); (0x6e2e8, 3%nat);
(0x6ebc4, 38%nat); (0x703cc, 18%nat); (0x706b4, 81%nat); (0x7084c, 67%nat); (0x70e48, 87%nat);
(0x71038, 25%nat); (0x710e0, 33%nat); (0x7169c, 31%nat); (0x7177c, 14%nat); (0x78138, 261%nat);
(0x7881c, 9%nat); (0x788a0, 6%nat); (0x7aff0, 3%nat); (0x7df50, 169%nat); (0x7e91c, 14%nat);
(0x847d4, 24%nat); (0x84878, 21%nat); (0x849dc, 87%nat); (0x84c14, 66%nat); (0x84df8, 196%nat);
(0x85304, 49%nat); (0x85774, 119%nat); (0x86050, 1%nat); (0x86708, 211%nat); (0x86abc, 6%nat);
(0x86bd4, 16%nat); (0x86c98, 71%nat); (0x86f30, 158%nat); (0x872cc, 151%nat); (0x875b0, 101%nat);
(0x89b7c, 77%nat); (0x8f500, 3%nat); (0x8f6f8, 1%nat); (0x8f788, 3%nat); (0x8f824, 56%nat);
(0x908d8, 7%nat); (0x90c80, 53%nat); (0x90ff8, 25%nat); (0x9109c, 14%nat); (0x91198, 51%nat);
(0x91894, 20%nat)]%Z.
