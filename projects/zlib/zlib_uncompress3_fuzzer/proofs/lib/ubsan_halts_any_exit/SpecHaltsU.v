(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/plain_halts_any_exit/SpecHalts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; its lemma no_terminal_W, and its lemmas on the ends of the specification restated for the specification of lib/ubsan_agrees_alloc_forced_only and for any exit set that holds the statuses 0 and 2. *)
(** * ubsan_halts_any_exit.SpecHaltsU: every end of the memory-forced-only specification exits with status 0 or 2

    [ubsan_agrees_alloc_forced_only.Spec.spec] (the specification the UBSan walk of that library realizes under
    [alloc_forced_cfg]) ends only by [t_exit] with [exit_code 0] or [exit_code 2], so it ends in every exit set that
    holds both: [AnyExit.codes] and [Exits.ok_or_refused].  The case split is the one of
    plain_halts_any_exit/SpecHalts.v, on that library's specification. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ShapeAlg Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_halts_any_exit Require Import ShapeHaltsU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma no_terminal_W : forall ch s, no_terminal (W ch s).
Proof.
  intros ch s e Hin. unfold W in Hin. apply in_map_iff in Hin.
  destruct Hin as (b & <- & _). exact I.
Qed.

Section Ends.
Variable S : list word.
Hypothesis H0 : In (exit_code 0) S.
Hypothesis H2 : In (exit_code 2) S.

Lemma u_die : forall msg fs, ends_in S (t_die msg fs).
Proof.
  intros msg fs. unfold t_die. apply ends_in_emit; [apply no_terminal_W|]. apply ends_in_exit. exact H2.
Qed.

Lemma u_body : forall data fs, ends_in S (t_body data fs).
Proof.
  intros data fs. unfold t_body.
  destruct (MAX_INPUT <=? Z.of_nat (length data)); [apply u_die|].
  destruct (length data <? 6)%nat; [apply u_die|].
  destruct (length data <? 6 + Z.to_nat ((bv_unsigned (nth 0 data (Z_to_bv 8 0)) + 256 * bv_unsigned (nth 1 data (Z_to_bv 8 0))) mod 32768))%nat; [apply u_die|].
  assert (HS : forall calls, ends_in S (t_emit (W 1 (zero_lines calls)) (t_exit (exit_code 0) fs))).
  { intros calls. apply ends_in_emit; [apply no_terminal_W|]. apply ends_in_exit. exact H0. }
  destruct (length data - 6 - Z.to_nat ((bv_unsigned (nth 0 data (Z_to_bv 8 0)) + 256 * bv_unsigned (nth 1 data (Z_to_bv 8 0))) mod 32768))%nat;
    apply HS.
Qed.

Theorem u_spec_ends_in : forall argv fs0, ends_in S (spec argv fs0).
Proof.
  intros argv fs0. unfold spec.
  destruct argv as [|a0 [|path [|x l]]]; try apply u_die.
  destruct (4096 <=? length path)%nat; [apply u_die|].
  destruct (list_byte_eqb path []); [apply u_die|].
  destruct (list_byte_eqb path dot_path).
  - apply ends_in_alt2; [apply u_die|]. unfold t_opened_dir. apply u_die.
  - destruct (fs_lookup fs0 path) as [data|]; [| apply u_die].
    apply ends_in_alt2; [apply u_die|]. unfold t_opened. apply u_body.
Qed.

End Ends.

Lemma any_0 : In (exit_code 0) AnyExit.codes.
Proof. unfold exit_code, AnyExit.codes. apply in_byte_codes. lia. Qed.

Lemma any_2 : In (exit_code 2) AnyExit.codes.
Proof. unfold exit_code, AnyExit.codes. apply in_byte_codes. lia. Qed.

Lemma okr_0 : In (exit_code 0) OSSVerify.Core.Shapes.Exits.ok_or_refused.
Proof. unfold OSSVerify.Core.Shapes.Exits.ok_or_refused, exit_code. cbn [In]. left. reflexivity. Qed.

Lemma okr_2 : In (exit_code 2) OSSVerify.Core.Shapes.Exits.ok_or_refused.
Proof. unfold OSSVerify.Core.Shapes.Exits.ok_or_refused, exit_code. cbn [In]. right. left. reflexivity. Qed.
