(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. No Anthropic licence header is applied to this file. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanPopFree.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 47 of its 215 lines of code are new or changed and 190 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from AS/AsanPopFree.v of this library: its instruction words PW0-PW7, moved here unchanged, and the decode facts PD0-PD7 about them, with their statements unchanged and proved here by computation. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
Open Scope bv_scope.

Definition PW0 : bv 32 := 0x00465713.
Definition PW1 : bv 32 := 0xfff54793.
Definition PW2 : bv 32 := 0x00150513.
Definition PW3 : bv 32 := 0x00279793.
Definition PW4 : bv 32 := 0x00f587b3.
Definition PW5 : bv 32 := 0x00e7a023.
Definition PW6 : bv 32 := 0x01560633.
Definition PW7 : bv 32 := 0xff3562e3.

Lemma PD0 : decode_any PW0 = Some (ShiftImm ALU_SRL 14 12 4, 4%Z).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma PD1 : decode_any PW1 = Some (OpImm ALU_XOR 15 10 4095, 4%Z).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma PD2 : decode_any PW2 = Some (OpImm ALU_ADD 10 10 1, 4%Z).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma PD3 : decode_any PW3 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma PD4 : decode_any PW4 = Some (Op ALU_ADD 15 11 15, 4%Z).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma PD5 : decode_any PW5 = Some (Store SZ4 15 14 0, 4%Z).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma PD6 : decode_any PW6 = Some (Op ALU_ADD 12 12 21, 4%Z).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
Lemma PD7 : decode_any PW7 = Some (Branch BC_LTU 10 19 8164, 4%Z).
Proof. apply (bool_decide_eq_true_1 _). vm_compute. reflexivity. Qed.
