(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. No Anthropic licence header is applied to this file. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the run's CONFIG_RSEQ flag RZ added as a section variable and passed to x_stmt; the proofs are unchanged; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanSmear.v, lines 232-243, 264. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanSmear.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 12 of its 270 lines of code are new or changed and 16 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/AS/AsanSmear.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: made from AS/AsanSmear.v of this library: its instruction words SW, with sw, which gives the word at an index, moved here unchanged, and the decode facts SD0-SD27 about them, with their statements unchanged and proved here by computation. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
Import ListNotations.
Open Scope Z_scope.

Definition SW : list (bv 32) :=
  [0x00155593%bv; 0x55555637%bv; 0x333336b7%bv; 0x0f0f1737%bv; 0x010107b7%bv; 0x00b56533%bv; 0x5556059b%bv; 0x3336861b%bv;
   0xf0f7069b%bv; 0x1017871b%bv; 0x00255793%bv; 0x00f56533%bv; 0x02059793%bv; 0x00f585b3%bv; 0x02061793%bv; 0x00f60633%bv;
   0x02069793%bv; 0x00f686b3%bv; 0x02071793%bv; 0x00f70733%bv; 0x00455793%bv; 0x00f56533%bv; 0x00855793%bv; 0x00f56533%bv;
   0x01055793%bv; 0x00f56533%bv; 0x02055793%bv; 0x00f56533%bv].
Definition sw (i : nat) : bv 32 := nth i SW 0%bv.

Lemma SD0  : decode_any (sw 0)  = Some (ShiftImm ALU_SRL 11 10 1, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD1  : decode_any (sw 1)  = Some (Lui 12 349525, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD2  : decode_any (sw 2)  = Some (Lui 13 209715, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD3  : decode_any (sw 3)  = Some (Lui 14 61681, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD4  : decode_any (sw 4)  = Some (Lui 15 4112, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD5  : decode_any (sw 5)  = Some (Op ALU_OR 10 10 11, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD6  : decode_any (sw 6)  = Some (OpImm32 11 12 1365, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD7  : decode_any (sw 7)  = Some (OpImm32 12 13 819, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD8  : decode_any (sw 8)  = Some (OpImm32 13 14 3855, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD9  : decode_any (sw 9)  = Some (OpImm32 14 15 257, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD10 : decode_any (sw 10) = Some (ShiftImm ALU_SRL 15 10 2, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD11 : decode_any (sw 11) = Some (Op ALU_OR 10 10 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD12 : decode_any (sw 12) = Some (ShiftImm ALU_SLL 15 11 32, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD13 : decode_any (sw 13) = Some (Op ALU_ADD 11 11 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD14 : decode_any (sw 14) = Some (ShiftImm ALU_SLL 15 12 32, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD15 : decode_any (sw 15) = Some (Op ALU_ADD 12 12 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD16 : decode_any (sw 16) = Some (ShiftImm ALU_SLL 15 13 32, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD17 : decode_any (sw 17) = Some (Op ALU_ADD 13 13 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD18 : decode_any (sw 18) = Some (ShiftImm ALU_SLL 15 14 32, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD19 : decode_any (sw 19) = Some (Op ALU_ADD 14 14 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD20 : decode_any (sw 20) = Some (ShiftImm ALU_SRL 15 10 4, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD21 : decode_any (sw 21) = Some (Op ALU_OR 10 10 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD22 : decode_any (sw 22) = Some (ShiftImm ALU_SRL 15 10 8, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD23 : decode_any (sw 23) = Some (Op ALU_OR 10 10 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD24 : decode_any (sw 24) = Some (ShiftImm ALU_SRL 15 10 16, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD25 : decode_any (sw 25) = Some (Op ALU_OR 10 10 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD26 : decode_any (sw 26) = Some (ShiftImm ALU_SRL 15 10 32, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma SD27 : decode_any (sw 27) = Some (Op ALU_OR 10 10 15, 4).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
