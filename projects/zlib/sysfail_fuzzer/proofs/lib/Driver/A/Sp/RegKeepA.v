(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate RegKeepA to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/CalleeKits6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Tac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition all_regs : list reg :=
  [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Lemma reg_enum_nat : forall k : nat, (k < 32)%nat -> In (Z_to_bv 5 (Z.of_nat k)) all_regs.
Proof.
  intros k Hk. unfold all_regs.
  do 32 (destruct k as [|k];
    [ cbn [In]; repeat first [ left; apply bv_eq; vm_compute; reflexivity | right ] | ]).
  lia.
Qed.
Lemma reg_enum : forall r : reg, In r all_regs.
Proof.
  intros r. rewrite <- (Z_to_bv_bv_unsigned 5 r).
  pose proof (bv_unsigned_in_range 5 r) as Hr. change (bv_modulus 5) with 32 in Hr.
  rewrite <- (Z2Nat.id (bv_unsigned r)) by lia. apply reg_enum_nat. lia.
Qed.
Lemma reg_in_true_In : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn; [discriminate|].
  intros H. apply Bool.orb_true_iff in H. destruct H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. exact (IH H).
Qed.
Lemma frame_of_keeps : forall (kept clob : list reg) (regs regs' : bvmap 5 word),
  (forall r : reg, In r kept -> getr regs' r = getr regs r) ->
  forallb (fun r : reg => reg_in r clob || bv_eqb r 0%bv || reg_in r kept) all_regs = true ->
  forall r : reg, reg_in r clob = false -> getr regs' r = getr regs r.
Proof.
  intros kept clob regs regs' Hk Hall r Hr.
  pose proof (proj1 (forallb_forall _ _) Hall r (reg_enum r)) as H. cbn beta in H.
  rewrite Hr in H. cbn [orb] in H.
  destruct (bv_eqb r 0%bv) eqn:E0.
  - unfold getr. rewrite E0. reflexivity.
  - cbn [orb] in H. apply Hk. apply reg_in_true_In. exact H.
Qed.
End FXG.
