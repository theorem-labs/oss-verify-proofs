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
[(0x3031c, 47%nat); (0x30468, 15%nat); (0x30614, 81%nat); (0x32620, 25%nat); (0x32744, 6%nat);
(0x32850, 47%nat); (0x329b8, 45%nat); (0x32afc, 40%nat); (0x32bf0, 19%nat); (0x33830, 20%nat);
(0x33920, 9%nat); (0x36ec0, 9%nat); (0x36f74, 6%nat); (0x37478, 28%nat); (0x37540, 8%nat);
(0x3c0f0, 46%nat); (0x3c8b4, 12%nat); (0x3cd24, 875%nat); (0x3db24, 12%nat); (0x3dba8, 47%nat);
(0x3e45c, 108%nat); (0x3e688, 49%nat); (0x3e7dc, 65%nat); (0x3e9c4, 2%nat); (0x3eaf0, 9%nat);
(0x3ec24, 59%nat); (0x3ee08, 31%nat); (0x3ef14, 91%nat); (0x3f844, 20%nat); (0x3ff98, 37%nat);
(0x400a0, 106%nat); (0x40478, 13%nat); (0x40510, 5%nat); (0x40570, 4%nat); (0x4061c, 19%nat);
(0x406b0, 4%nat); (0x4071c, 85%nat); (0x40930, 6%nat); (0x409b0, 18%nat); (0x40a78, 104%nat);
(0x40c84, 11%nat); (0x417f0, 51%nat); (0x4196c, 1%nat); (0x46cf0, 31%nat); (0x47d10, 81%nat);
(0x48c04, 6622%nat); (0x518dc, 89%nat); (0x51edc, 71%nat); (0x52080, 25%nat); (0x521cc, 99%nat);
(0x527bc, 21%nat); (0x529e4, 21%nat); (0x52b1c, 9%nat); (0x52f50, 1%nat); (0x539d0, 48%nat);
(0x53b54, 5%nat); (0x53c24, 35%nat); (0x53d5c, 14%nat); (0x53ef0, 27%nat); (0x5437c, 73%nat);
(0x544e0, 16%nat); (0x54ae0, 15%nat); (0x54b5c, 23%nat); (0x54c60, 7%nat); (0x54cdc, 14%nat);
(0x58900, 6%nat); (0x59098, 25%nat); (0x5955c, 149%nat); (0x59810, 13%nat); (0x59a7c, 53%nat);
(0x59cec, 2%nat); (0x59d78, 6%nat); (0x5a054, 2%nat); (0x5a0a0, 104%nat); (0x5a280, 35%nat);
(0x5a508, 12%nat); (0x5a588, 50%nat); (0x5a6c0, 14%nat); (0x5b1dc, 14%nat); (0x5b4bc, 31%nat);
(0x5ba74, 3%nat); (0x5bc00, 96%nat); (0x5c010, 49%nat); (0x5c19c, 96%nat); (0x5c3f0, 29%nat);
(0x5c4b4, 82%nat); (0x5c6b8, 18%nat); (0x5c7bc, 29%nat); (0x5c8a8, 59%nat); (0x5c9e8, 47%nat);
(0x5caf8, 24%nat); (0x5dbec, 42%nat); (0x5dd04, 77%nat); (0x5e3d0, 70%nat); (0x5e528, 37%nat);
(0x5fbcc, 3%nat); (0x60270, 26%nat); (0x6052c, 36%nat); (0x60980, 1%nat); (0x609c8, 1%nat);
(0x60c90, 42%nat); (0x60e74, 10%nat); (0x614cc, 89%nat); (0x61978, 1202%nat); (0x630f4, 60%nat);
(0x63280, 68%nat); (0x63404, 17%nat); (0x634ec, 84%nat); (0x637d0, 40%nat); (0x63c40, 13%nat);
(0x63ce0, 24%nat); (0x63f44, 10%nat); (0x6436c, 14%nat); (0x64654, 21%nat); (0x651a0, 11%nat);
(0x65288, 14%nat); (0x655d4, 23%nat); (0x657f8, 2%nat); (0x65a4c, 60%nat); (0x65bdc, 26%nat);
(0x65f94, 132%nat); (0x66738, 17%nat); (0x66888, 10%nat); (0x66efc, 3%nat); (0x68af8, 32%nat);
(0x68d34, 7%nat); (0x68d90, 64%nat); (0x68fe0, 15%nat); (0x69654, 26%nat); (0x69724, 71%nat);
(0x698ec, 34%nat); (0x69a10, 29%nat); (0x69cc0, 86%nat); (0x69e88, 2%nat); (0x69ed0, 130%nat);
(0x6a180, 9%nat); (0x6aa9c, 39%nat); (0x6abc8, 83%nat); (0x6adc8, 46%nat); (0x6b67c, 22%nat);
(0x6b888, 3%nat); (0x6bfa4, 33%nat); (0x6c3f0, 8%nat); (0x6c450, 1%nat); (0x6c4a0, 40%nat);
(0x6c5ac, 8%nat); (0x6c788, 32%nat); (0x6c9fc, 61%nat); (0x6cb7c, 52%nat); (0x6d030, 1%nat);
(0x6d2f8, 114%nat); (0x6d850, 24%nat); (0x6d93c, 1%nat); (0x6dac8, 38%nat); (0x6dbcc, 5%nat);
(0x6e1dc, 42%nat); (0x6e428, 4%nat); (0x6fc30, 17%nat); (0x700d8, 103%nat); (0x70308, 3%nat);
(0x70be4, 38%nat); (0x723ec, 18%nat); (0x726d4, 81%nat); (0x7286c, 67%nat); (0x72e68, 87%nat);
(0x73058, 25%nat); (0x73100, 33%nat); (0x736bc, 31%nat); (0x7379c, 14%nat); (0x7a158, 261%nat);
(0x7a83c, 9%nat); (0x7a8c0, 6%nat); (0x7d010, 3%nat); (0x7ff70, 169%nat); (0x80b6c, 14%nat);
(0x86ec0, 24%nat); (0x86f64, 21%nat); (0x870c8, 87%nat); (0x87300, 66%nat); (0x874e4, 196%nat);
(0x879f0, 49%nat); (0x87e60, 119%nat); (0x8873c, 1%nat); (0x88df4, 211%nat); (0x891a8, 6%nat);
(0x892c0, 16%nat); (0x89384, 71%nat); (0x8961c, 158%nat); (0x899b8, 151%nat); (0x89c9c, 101%nat);
(0x8c268, 77%nat); (0x91d68, 3%nat); (0x91f60, 1%nat); (0x91ff0, 3%nat); (0x9208c, 56%nat);
(0x93140, 7%nat); (0x934e8, 53%nat); (0x93860, 25%nat); (0x93904, 14%nat); (0x93a00, 51%nat);
(0x940fc, 20%nat)]%Z.
