(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimMr —                   (LimMono, the mremap arm, table index 82, sys 216).  NEW.
    FORWARD only: raising the limit keeps every outcome.  The two budget gates sit inside [mremap_inplace_grow_b] and
    [mremap_fresh_b] (each ends in [mremap_final_budget_b], the post-state's charge against the limit), so both are
    monotone in the limit; the source / uniform guards do not read it.
    The REVERSE (ArmOK's second conjunct) is NOT here: it is false on states whose vm_maps carry an entry ending past
    2^64 (LM/ZzMrCex: the mark is silent, the move to one destination passes its gate at the raised limit and fails it
    at the input's).
                       (lps         ): the table gained four arms (sys 34 / 99 / 114 / 287), so mremap (sys 216) moved from table index 79 to 82; every index of this file (statements and names) follows it. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mremap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimComm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimBrk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMm.
Import ListNotations.

(** ** the gates across setlim *)
Lemma mrn_setlim : forall L m o on d nn,
  mremap_model_next (setlim L m) o on d nn = setlim L (mremap_model_next m o on d nn).
Proof. reflexivity. Qed.

Lemma mrn_limit : forall m o on d nn, vm_limit (m_vmmaps (mremap_model_next m o on d nn)) = vm_limit (m_vmmaps m).
Proof. reflexivity. Qed.

Lemma mr_final_setlim : forall L m o on d nn,
  mremap_final_budget_b (setlim L m) o on d nn = Z.leb (vm_backing_used (mremap_model_next m o on d nn)) L.
Proof. reflexivity. Qed.

Lemma mr_move_setlim : forall L m o on nn,
  mremap_move_budget_b (setlim L m) o on nn = Z.leb (mremap_move_charge m o on nn) L.
Proof. reflexivity. Qed.

Lemma mr_src_setlim : forall L m o on z,
  mremap_source_b (m_vmmaps (setlim L m)) o on z = mremap_source_b (m_vmmaps m) o on z.
Proof. reflexivity. Qed.

Lemma mr_unif_setlim : forall L m o on, mremap_backing_uniform_b (setlim L m) o on = mremap_backing_uniform_b m o on.
Proof. reflexivity. Qed.

Lemma mr_final_mono : forall L m o on d nn, vm_limit (m_vmmaps m) <= L ->
  mremap_final_budget_b m o on d nn = true -> mremap_final_budget_b (setlim L m) o on d nn = true.
Proof.
  intros L m o on d nn HL H. rewrite mr_final_setlim.
  unfold mremap_final_budget_b, vm_backing_within_limit in H. rewrite mrn_limit in H.
  apply Z.leb_le in H. apply Z.leb_le. lia.
Qed.

Lemma mr_inplace_mono : forall L m o on nn a b, vm_limit (m_vmmaps m) <= L ->
  mremap_inplace_grow_b m o on nn a b = true -> mremap_inplace_grow_b (setlim L m) o on nn a b = true.
Proof.
  intros L m o on nn a b HL H. unfold mremap_inplace_grow_b in *. cbv zeta in *.
  apply andb_true_iff in H as [H H3]. apply andb_true_iff. split; [exact H|].
  exact (mr_final_mono L m o on o nn HL H3).
Qed.

Lemma mr_fresh_mono : forall L m a b o on d nn, vm_limit (m_vmmaps m) <= L ->
  mremap_fresh_b m a b o on d nn = true -> mremap_fresh_b (setlim L m) a b o on d nn = true.
Proof.
  intros L m a b o on d nn HL H. unfold mremap_fresh_b in *. cbv zeta in *.
  apply andb_true_iff in H as [H H3]. apply andb_true_iff. split; [exact H|].
  exact (mr_final_mono L m o on d nn HL H3).
Qed.

(**         (lps         ): a move's destination is chosen by [mremap_dst_ok] (lps's [linux_place], which reads the
    maps and the search bounds only, so it holds at [setlim L m] by conversion, and [mremap_fresh_b]) *)
Lemma mr_dst_mono : forall L m a b o on d nn, vm_limit (m_vmmaps m) <= L ->
  mremap_dst_ok m a b o on d nn -> mremap_dst_ok (setlim L m) a b o on d nn.
Proof.
  intros L m a b o on d nn HL [Hp Hf]. split; [exact Hp|]. exact (mr_fresh_mono L m a b o on d nn HL Hf).
Qed.

(** ** the forward pass: lim_auto_m, then each gate of the input model lifted and the resolution re-chosen at the
    setlim model (an in-place grow is still offered; a move is offered whichever way the in-place gate reads there) *)
Ltac mr_gates HL :=
  repeat match goal with
  | H : mremap_inplace_grow_b ?m ?a ?b ?c ?d ?e = true |- _ =>
      let H' := fresh "Hg" in pose proof (mr_inplace_mono _ m a b c d e HL H) as H'; clear H
  | H : mremap_fresh_b ?m ?a ?b ?c ?d ?e ?f = true |- _ =>
      let H' := fresh "Hf" in pose proof (mr_fresh_mono _ m a b c d e f HL H) as H'; clear H
  | H : mremap_dst_ok ?m ?a ?b ?c ?d ?e ?f |- _ =>
      lazymatch m with
      | setlim _ _ => fail
      | _ => let H' := fresh "Hd" in pose proof (mr_dst_mono _ m a b c d e f HL H) as H'; clear H
      end
  (*         (lps         ): the in-place grow asks [mremap_inplace_room_b] and the bare final budget apart *)
  | H : mremap_final_budget_b ?m ?a ?b ?c ?d = true |- _ =>
      lazymatch m with
      | setlim _ _ => fail
      | _ => let H' := fresh "Hb" in pose proof (mr_final_mono _ m a b c d HL H) as H'; clear H
      end
  end.

Ltac mr_close :=
  lazymatch goal with HL : vm_limit (m_vmmaps ?m) <= ?L |- _ =>
    mr_gates HL;
    exists (setlim L m), (setlim L m), (@nil event), (@nil event); split; [reflexivity|];
    split; [|reflexivity];
    rewrite ?mr_src_setlim, ?mr_unif_setlim; lim_follow; right;
    first
      [ solve [lim_fin3]
      | match goal with |- context [mremap_inplace_grow_b (setlim L m) ?a ?b ?c ?d ?e] =>
          destruct (mremap_inplace_grow_b (setlim L m) a b c d e); cbv beta iota;
          [right | ]; solve [lim_fin3] end ]
  end.

Lemma limFm_82 : LimFm (sa_spec (nth 82 spec_table (mkSpecArm 0%Z unmodeled))).
Proof.
  unfold spec_table; cbn [nth sa_spec]; unfold LimFm.
  lim_auto_m.
  all: mr_close.
  Unshelve. all: exact tt.
Qed.
