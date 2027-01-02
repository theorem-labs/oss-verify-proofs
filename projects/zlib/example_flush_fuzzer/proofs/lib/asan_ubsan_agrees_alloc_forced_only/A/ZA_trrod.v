(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 28 lemmas that no proof uses are taken out; comments that say nothing about the
   proof are taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_EXTRA_BLBITS : Z := 0x237c0.
Definition Z_DIST_CODE : Z := 0x22c80.
Definition Z_LENGTH_CODE : Z := 0x22f00.
Definition Z_STATIC_LTREE : Z := 0x23040.
Definition Z_STATIC_DTREE : Z := 0x235e0.
Definition Z_EXTRA_LBITS : Z := 0x23680.
Definition Z_EXTRA_DBITS : Z := 0x23720.
Definition Z_BL_ORDER : Z := 0x23840.
Definition Z_BASE_LENGTH : Z := 0x23880.
Definition Z_BASE_DIST : Z := 0x23920.

Ltac rod_tac := intros m MI; apply ro_bytes_at; [exact MI| unfold Z_DIST_CODE, Z_LENGTH_CODE, Z_STATIC_LTREE, Z_STATIC_DTREE, Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_EXTRA_BLBITS, Z_BL_ORDER, Z_BASE_LENGTH, Z_BASE_DIST; lia
  | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].

Lemma zforall_lt : forall (P : Z -> bool) n, forallb P (zseq n) = true -> forall i, 0 <= i < n -> P i = true.
Proof.
  intros P n H i Hi. rewrite forallb_forall in H. apply H. eapply nth_error_In. apply (zseq_nth n i Hi).
Qed.

Ltac ztab_tac n P H :=
  let X := fresh "X" in
  pose proof (zforall_lt P n ltac:(vm_compute; reflexivity) _ H) as X; cbv beta in X;
  repeat (apply andb_true_iff in X; let Y := fresh "Y" in destruct X as [X Y]);
  repeat match goal with
  | Y : (_ <=? _) = true |- _ => apply Z.leb_le in Y
  | Y : (_ <? _) = true |- _ => apply Z.ltb_lt in Y
  | Y : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in Y
  end.

Tactic Notation "acc_lits_at" integer(n) := unfold ACC_LITS; repeat (first [ left; reflexivity | right ]).
