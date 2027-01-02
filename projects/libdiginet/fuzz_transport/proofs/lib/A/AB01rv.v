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
[(0x310d0, 47%nat); (0x3121c, 15%nat); (0x313c8, 81%nat); (0x333d4, 25%nat); (0x334f8, 6%nat);
(0x33604, 47%nat); (0x3376c, 45%nat); (0x338b0, 40%nat); (0x339a4, 19%nat); (0x345e4, 20%nat);
(0x346d4, 9%nat); (0x37c74, 9%nat); (0x37d28, 6%nat); (0x3822c, 28%nat); (0x382f4, 8%nat);
(0x3cea4, 46%nat); (0x3d668, 12%nat); (0x3e100, 875%nat); (0x3ef00, 12%nat); (0x3ef84, 47%nat);
(0x3f838, 108%nat); (0x3fa64, 49%nat); (0x3fbb8, 65%nat); (0x3fda0, 2%nat); (0x3fecc, 8%nat);
(0x40080, 27%nat); (0x401e4, 31%nat); (0x40328, 77%nat); (0x40c20, 20%nat); (0x41374, 37%nat);
(0x4147c, 106%nat); (0x41854, 13%nat); (0x42060, 11%nat); (0x42bcc, 51%nat); (0x42d40, 1%nat);
(0x47660, 31%nat); (0x48680, 81%nat); (0x49574, 6622%nat); (0x5224c, 89%nat); (0x52a8c, 71%nat);
(0x52c30, 25%nat); (0x52d7c, 99%nat); (0x5336c, 21%nat); (0x53594, 21%nat); (0x536cc, 9%nat);
(0x53b00, 1%nat); (0x54580, 48%nat); (0x54704, 5%nat); (0x547d4, 35%nat); (0x5490c, 14%nat);
(0x54aa0, 27%nat); (0x54f2c, 73%nat); (0x55090, 16%nat); (0x55690, 15%nat); (0x5570c, 23%nat);
(0x55810, 7%nat); (0x5588c, 14%nat); (0x594b0, 6%nat); (0x59c48, 25%nat); (0x5a10c, 149%nat);
(0x5a3c0, 13%nat); (0x5a62c, 53%nat); (0x5a89c, 2%nat); (0x5a928, 6%nat); (0x5ac04, 2%nat);
(0x5ac50, 104%nat); (0x5ae30, 35%nat); (0x5b0b8, 12%nat); (0x5b138, 50%nat); (0x5b270, 14%nat);
(0x5bd8c, 14%nat); (0x5c06c, 31%nat); (0x5c624, 3%nat); (0x5c7b0, 96%nat); (0x5cbc0, 49%nat);
(0x5cd4c, 96%nat); (0x5cfa0, 29%nat); (0x5d064, 82%nat); (0x5d268, 18%nat); (0x5d36c, 29%nat);
(0x5d458, 59%nat); (0x5d598, 47%nat); (0x5d6a8, 24%nat); (0x5e79c, 42%nat); (0x5e8b4, 77%nat);
(0x5ef80, 70%nat); (0x5f0d8, 37%nat); (0x6077c, 3%nat); (0x60e20, 26%nat); (0x610dc, 36%nat);
(0x61530, 1%nat); (0x61578, 1%nat); (0x61840, 42%nat); (0x61a24, 10%nat); (0x6207c, 89%nat);
(0x62528, 1202%nat); (0x63ca4, 60%nat); (0x63e30, 68%nat); (0x63fb4, 17%nat); (0x6409c, 84%nat);
(0x64380, 40%nat); (0x647f0, 13%nat); (0x64890, 24%nat); (0x64af4, 10%nat); (0x64f1c, 14%nat);
(0x65204, 21%nat); (0x65d50, 11%nat); (0x65e38, 14%nat); (0x66184, 23%nat); (0x663a8, 2%nat);
(0x665fc, 60%nat); (0x6678c, 26%nat); (0x66b44, 132%nat); (0x672e8, 17%nat); (0x67438, 10%nat);
(0x67aac, 3%nat); (0x696a8, 32%nat); (0x698e4, 7%nat); (0x69940, 64%nat); (0x69b90, 15%nat);
(0x6a204, 26%nat); (0x6a2d4, 71%nat); (0x6a49c, 34%nat); (0x6a5c0, 29%nat); (0x6a870, 86%nat);
(0x6aa38, 2%nat); (0x6aa80, 130%nat); (0x6ad30, 9%nat); (0x6b64c, 39%nat); (0x6b778, 83%nat);
(0x6b978, 46%nat); (0x6c22c, 22%nat); (0x6c438, 3%nat); (0x6cb54, 33%nat); (0x6cfa0, 8%nat);
(0x6d000, 1%nat); (0x6d050, 40%nat); (0x6d15c, 8%nat); (0x6d338, 32%nat); (0x6d5ac, 61%nat);
(0x6d72c, 52%nat); (0x6dbe0, 1%nat); (0x6dea8, 114%nat); (0x6e400, 24%nat); (0x6e4ec, 1%nat);
(0x6e678, 38%nat); (0x6e77c, 5%nat); (0x6ed8c, 42%nat); (0x6efd8, 4%nat); (0x707e0, 17%nat);
(0x70c88, 103%nat); (0x70eb8, 3%nat); (0x71794, 38%nat); (0x72f9c, 18%nat); (0x73284, 81%nat);
(0x7341c, 67%nat); (0x73a18, 87%nat); (0x73c08, 25%nat); (0x73cb0, 33%nat); (0x7426c, 31%nat);
(0x7434c, 14%nat); (0x7ad08, 261%nat); (0x7b3ec, 9%nat); (0x7b470, 6%nat); (0x7dbc0, 3%nat);
(0x80b20, 169%nat); (0x86250, 14%nat); (0x92db0, 24%nat); (0x92e54, 21%nat); (0x92fb8, 87%nat);
(0x931f0, 66%nat); (0x933d4, 196%nat); (0x938e0, 49%nat); (0x93d50, 119%nat); (0x9462c, 1%nat);
(0x94ce4, 211%nat); (0x95098, 6%nat); (0x951b0, 16%nat); (0x95274, 71%nat); (0x9550c, 158%nat);
(0x958a8, 151%nat); (0x95b8c, 101%nat); (0x98158, 77%nat); (0x9dae0, 3%nat); (0x9dcd8, 1%nat);
(0x9dd68, 3%nat); (0x9de04, 56%nat); (0x9eeb8, 7%nat); (0x9f260, 53%nat); (0x9f5d8, 25%nat);
(0x9f67c, 14%nat); (0x9f778, 51%nat); (0x9fe74, 20%nat)]%Z.
