(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallRH — J2-M4/M5 at Z_HUFFMAN_ONLY / Z_RLE: RT's block states (            ,           ; WIP)

    RT's [deflate_huff] / [deflate_rle] (D16's strategies) in the shape IRelCallB / IRelCallD / IRelCallM5R read for the
    fast / slow paths: every early return of a trip is need_more (a flush_block 0 without room); at Z_NO_FLUSH the loop
    never breaks; and a loop that breaks ends at lookahead 0.  (The room facts for the marker flushes are in
    IRelCallM5R, beside the fast / slow ones.) *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.BrDFlush.
Import ListNotations.
Local Open Scope Z_scope.

(* This file is about RT's own huff / rle loop bodies ([dh_body], [dr_body] of RtDeflate14), whose FLUSH_BLOCK calls are
  PngModel.Deflate.flush_block 0, not the 1.4 twin's. *)

Lemma rt_fb0_some : forall t bs t', PngModel.Deflate.flush_block 0 t = (Some bs, t') -> bs = RtDeflate14.NeedMore.
Proof.
  intros t bs t' H. unfold PngModel.Deflate.flush_block in H. cbv zeta in H.
  destruct (Z.eqb _ 0); inversion H; reflexivity.
Qed.

Lemma rt_fb_none_avail : forall last t t', PngModel.Deflate.flush_block last t = (None, t') ->
  RtDeflate14.zs_availout (RtDeflate14.d_strm t') <> 0.
Proof.
  intros last t t' H. unfold PngModel.Deflate.flush_block in H. cbv zeta in H.
  revert H. destruct (Z.eqb_spec (RtDeflate14.zs_availout (RtDeflate14.d_strm (RtDeflate14.flush_block_only last t))) 0)
    as [E|E]; intros H;
    [discriminate H|]. injection H as <-. exact E.
Qed.

Ltac rh_cases H :=
  repeat match type of H with
  | context [match PngModel.Deflate.flush_block 0 ?x with _ => _ end] =>
      let E := fresh "E" in destruct (PngModel.Deflate.flush_block 0 x) as [[?b|] ?s4] eqn:E
  | context [if ?c then _ else _] => let C := fresh "C" in destruct c eqn:C
  end.

(* ------------------------------------------------------------------------- *)
(* 1.  Bodies and steps                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma rt_dh_body_ret : forall f p t' bs, RtDeflate14.dh_body f p = RtDeflate14.DsRet bs t' -> bs = RtDeflate14.NeedMore.
Proof.
  intros f p t' bs H. unfold RtDeflate14.dh_body in H. cbv zeta in H. rh_cases H.
  all: try discriminate H.
  all: injection H as <- _; eapply rt_fb0_some; eassumption.
Qed.

Lemma rt_dr_body_ret : forall f p t' bs, RtDeflate14.dr_body f p = RtDeflate14.DsRet bs t' -> bs = RtDeflate14.NeedMore.
Proof.
  intros f p t' bs H. unfold RtDeflate14.dr_body in H. cbv zeta in H. rh_cases H.
  all: try discriminate H.
  all: injection H as <- _; eapply rt_fb0_some; eassumption.
Qed.

Lemma rt_dh_body_nobreak : forall f p t', RtDeflate14.dh_body f p <> RtDeflate14.DsBreak t'.
Proof. intros f p t' H. unfold RtDeflate14.dh_body in H. cbv zeta in H. rh_cases H. all: discriminate H. Qed.

Lemma rt_dr_body_nobreak : forall f p t', RtDeflate14.dr_body f p <> RtDeflate14.DsBreak t'.
Proof. intros f p t' H. unfold RtDeflate14.dr_body in H. cbv zeta in H. rh_cases H. all: discriminate H. Qed.

Lemma rt_dh_step_ret : forall f t t' bs, RtDeflate14.dh_step f t = RtDeflate14.DsRet bs t' -> bs = RtDeflate14.NeedMore.
Proof.
  intros f t t' bs H. unfold RtDeflate14.dh_step in H.
  destruct (RtDeflate14.dh_need t && RtDeflate14.dh_need (RtDeflate14.dh_fill t)).
  - destruct (Z.eqb f Base.Z_NO_FLUSH); [injection H as <- _; reflexivity | discriminate H].
  - exact (rt_dh_body_ret _ _ _ _ H).
Qed.

Lemma rt_dr_step_ret : forall f t t' bs, RtDeflate14.dr_step f t = RtDeflate14.DsRet bs t' -> bs = RtDeflate14.NeedMore.
Proof.
  intros f t t' bs H. unfold RtDeflate14.dr_step in H.
  destruct (RtDeflate14.dr_need t && RtDeflate14.dr_need (RtDeflate14.dr_fill t) && Z.eqb f Base.Z_NO_FLUSH).
  - injection H as <- _. reflexivity.
  - destruct (RtDeflate14.dr_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.dr_fill t))) 0);
    [discriminate H|].
    exact (rt_dr_body_ret _ _ _ _ H).
Qed.

Lemma rt_dh_step_nobreak0 : forall t t', RtDeflate14.dh_step Base.Z_NO_FLUSH t <> RtDeflate14.DsBreak t'.
Proof.
  intros t t' H. unfold RtDeflate14.dh_step in H. change (Z.eqb Base.Z_NO_FLUSH Base.Z_NO_FLUSH) with true in H.
  destruct (RtDeflate14.dh_need t && RtDeflate14.dh_need (RtDeflate14.dh_fill t)); [discriminate H|].
  exact (rt_dh_body_nobreak _ _ _ H).
Qed.

Lemma rt_dr_step_nobreak0 : forall t t', RtDeflate14.dr_step Base.Z_NO_FLUSH t <> RtDeflate14.DsBreak t'.
Proof.
  intros t t' H. unfold RtDeflate14.dr_step in H. change (Z.eqb Base.Z_NO_FLUSH Base.Z_NO_FLUSH) with true in H.
  destruct (RtDeflate14.dr_need t) eqn:N; cbn [andb] in H.
  - destruct (RtDeflate14.dr_need (RtDeflate14.dr_fill t)) eqn:N2; [discriminate H|].
    destruct (Z.eqb_spec (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.dr_fill t))) 0) as [E|E];
      [|exact (rt_dr_body_nobreak _ _ _ H)].
    unfold RtDeflate14.dr_need in N2. rewrite E in N2. discriminate N2.
  - exact (rt_dr_body_nobreak _ _ _ H).
Qed.

Lemma rt_dh_step_break : forall f t t', RtDeflate14.dh_step f t = RtDeflate14.DsBreak t' -> RtDeflate14.ls_lookahead
  (RtDeflate14.d_ls t') = 0.
Proof.
  intros f t t' H. unfold RtDeflate14.dh_step in H.
  destruct (RtDeflate14.dh_need t && RtDeflate14.dh_need (RtDeflate14.dh_fill t)) eqn:E.
  - destruct (Z.eqb f Base.Z_NO_FLUSH); [discriminate H|]. injection H as <-.
    apply andb_true_iff in E. destruct E as [_ E]. unfold RtDeflate14.dh_need in E. apply Z.eqb_eq in E. exact E.
  - exfalso. exact (rt_dh_body_nobreak _ _ _ H).
Qed.

Lemma rt_dr_step_break : forall f t t', RtDeflate14.dr_step f t = RtDeflate14.DsBreak t' -> RtDeflate14.ls_lookahead
  (RtDeflate14.d_ls t') = 0.
Proof.
  intros f t t' H. unfold RtDeflate14.dr_step in H.
  destruct (RtDeflate14.dr_need t && RtDeflate14.dr_need (RtDeflate14.dr_fill t) && Z.eqb f Base.Z_NO_FLUSH);
    [discriminate H|].
  destruct (RtDeflate14.dr_need t && Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.dr_fill t))) 0)
    eqn:E.
  - injection H as <-. apply andb_true_iff in E. destruct E as [_ E]. apply Z.eqb_eq in E. exact E.
  - exfalso. exact (rt_dr_body_nobreak _ _ _ H).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Loops                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma rt_dh_loop_bs : forall n f t, fst (RtDeflate14.dh_loop n f t) = Some RtDeflate14.NeedMore \/ fst
  (RtDeflate14.dh_loop n f t) = None.
Proof.
  induction n as [|n IH]; intros f t; cbn [RtDeflate14.dh_loop]; [left; reflexivity|].
  destruct (RtDeflate14.dh_step f t) as [t'|bs t'|t'] eqn:E; [apply IH | left | right; reflexivity].
  cbn [fst]. rewrite (rt_dh_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_dr_loop_bs : forall n f t, fst (RtDeflate14.dr_loop n f t) = Some RtDeflate14.NeedMore \/ fst
  (RtDeflate14.dr_loop n f t) = None.
Proof.
  induction n as [|n IH]; intros f t; cbn [RtDeflate14.dr_loop]; [left; reflexivity|].
  destruct (RtDeflate14.dr_step f t) as [t'|bs t'|t'] eqn:E; [apply IH | left | right; reflexivity].
  cbn [fst]. rewrite (rt_dr_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_dh_loop0 : forall n t, fst (RtDeflate14.dh_loop n Base.Z_NO_FLUSH t) = Some RtDeflate14.NeedMore.
Proof.
  induction n as [|n IH]; intros t; cbn [RtDeflate14.dh_loop]; [reflexivity|].
  destruct (RtDeflate14.dh_step Base.Z_NO_FLUSH t) as [t'|bs t'|t'] eqn:E;
    [apply IH | | exfalso; exact (rt_dh_step_nobreak0 _ _ E)].
  cbn [fst]. rewrite (rt_dh_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_dr_loop0 : forall n t, fst (RtDeflate14.dr_loop n Base.Z_NO_FLUSH t) = Some RtDeflate14.NeedMore.
Proof.
  induction n as [|n IH]; intros t; cbn [RtDeflate14.dr_loop]; [reflexivity|].
  destruct (RtDeflate14.dr_step Base.Z_NO_FLUSH t) as [t'|bs t'|t'] eqn:E;
    [apply IH | | exfalso; exact (rt_dr_step_nobreak0 _ _ E)].
  cbn [fst]. rewrite (rt_dr_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_dh_loop_none : forall n f t t', RtDeflate14.dh_loop n f t = (None, t') -> RtDeflate14.ls_lookahead
  (RtDeflate14.d_ls t') = 0.
Proof.
  induction n as [|n IH]; intros f t t' H; cbn [RtDeflate14.dh_loop] in H; [discriminate H|].
  revert H. destruct (RtDeflate14.dh_step f t) as [t1|bs t1|t1] eqn:E; intros H; [exact (IH _ _ _ H) | discriminate H
    |].
  injection H as <-. exact (rt_dh_step_break _ _ _ E).
Qed.

Lemma rt_dr_loop_none : forall n f t t', RtDeflate14.dr_loop n f t = (None, t') -> RtDeflate14.ls_lookahead
  (RtDeflate14.d_ls t') = 0.
Proof.
  induction n as [|n IH]; intros f t t' H; cbn [RtDeflate14.dr_loop] in H; [discriminate H|].
  revert H. destruct (RtDeflate14.dr_step f t) as [t1|bs t1|t1] eqn:E; intros H; [exact (IH _ _ _ H) | discriminate H
    |].
  injection H as <-. exact (rt_dr_step_break _ _ _ E).
Qed.
