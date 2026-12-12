(** * Bridge.IRelCallRH — J2-M4/M5 at Z_HUFFMAN_ONLY / Z_RLE: RT's block states (            ,           ; WIP)

    RT's [deflate_huff] / [deflate_rle] (D16's strategies) in the shape IRelCallB / IRelCallD / IRelCallM5R read for the
    fast / slow paths: every early return of a trip is need_more (a flush_block 0 without room); at Z_NO_FLUSH the loop
    never breaks; and a loop that breaks ends at lookahead 0.  (The room facts for the marker flushes are in
    IRelCallM5R, beside the fast / slow ones.) *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import BrDFlush.
Import ListNotations.
Local Open Scope Z_scope.

(* [fb14]                     this file is about RT's own huff / rle loop bodies (RD.dh_body / RD.dr_body are RT's),
   whose FLUSH_BLOCK calls are RT's flush_block 0, not the 1.4 twin's; a NEW alias name, so importers keep RD *)
(* kitfix4 alias stage: Module RDr131 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)

Lemma rt_fb0_some : forall t bs t', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 t = (Some bs, t') -> bs = RD.NeedMore.
Proof.
  intros t bs t' H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block in H. cbv zeta in H.
  destruct (Z.eqb _ 0); inversion H; reflexivity.
Qed.

Lemma rt_fb_none_avail : forall last t t', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block last t = (None, t') ->
  RD.zs_availout (RD.d_strm t') <> 0.
Proof.
  intros last t t' H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block in H. cbv zeta in H.
  revert H. destruct (Z.eqb_spec (RD.zs_availout (RD.d_strm (RD.flush_block_only last t))) 0) as [E|E]; intros H;
    [discriminate H|]. injection H as <-. exact E.
Qed.

Ltac rh_cases H :=
  repeat match type of H with
  | context [match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 ?x with _ => _ end] =>
      let E := fresh "E" in destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0 x) as [[?b|] ?s4] eqn:E
  | context [if ?c then _ else _] => let C := fresh "C" in destruct c eqn:C
  end.

(* ------------------------------------------------------------------------- *)
(* 1.  Bodies and steps                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma rt_dh_body_ret : forall f p t' bs, RD.dh_body f p = RD.DsRet bs t' -> bs = RD.NeedMore.
Proof.
  intros f p t' bs H. unfold RD.dh_body in H. cbv zeta in H. rh_cases H.
  all: try discriminate H.
  all: injection H as <- _; eapply rt_fb0_some; eassumption.
Qed.

Lemma rt_dr_body_ret : forall f p t' bs, RD.dr_body f p = RD.DsRet bs t' -> bs = RD.NeedMore.
Proof.
  intros f p t' bs H. unfold RD.dr_body in H. cbv zeta in H. rh_cases H.
  all: try discriminate H.
  all: injection H as <- _; eapply rt_fb0_some; eassumption.
Qed.

Lemma rt_dh_body_nobreak : forall f p t', RD.dh_body f p <> RD.DsBreak t'.
Proof. intros f p t' H. unfold RD.dh_body in H. cbv zeta in H. rh_cases H. all: discriminate H. Qed.

Lemma rt_dr_body_nobreak : forall f p t', RD.dr_body f p <> RD.DsBreak t'.
Proof. intros f p t' H. unfold RD.dr_body in H. cbv zeta in H. rh_cases H. all: discriminate H. Qed.

Lemma rt_dh_step_ret : forall f t t' bs, RD.dh_step f t = RD.DsRet bs t' -> bs = RD.NeedMore.
Proof.
  intros f t t' bs H. unfold RD.dh_step in H.
  destruct (RD.dh_need t && RD.dh_need (RD.dh_fill t)).
  - destruct (Z.eqb f Base.Z_NO_FLUSH); [injection H as <- _; reflexivity | discriminate H].
  - exact (rt_dh_body_ret _ _ _ _ H).
Qed.

Lemma rt_dr_step_ret : forall f t t' bs, RD.dr_step f t = RD.DsRet bs t' -> bs = RD.NeedMore.
Proof.
  intros f t t' bs H. unfold RD.dr_step in H.
  destruct (RD.dr_need t && RD.dr_need (RD.dr_fill t) && Z.eqb f Base.Z_NO_FLUSH).
  - injection H as <- _. reflexivity.
  - destruct (RD.dr_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.dr_fill t))) 0); [discriminate H|].
    exact (rt_dr_body_ret _ _ _ _ H).
Qed.

Lemma rt_dh_step_nobreak0 : forall t t', RD.dh_step Base.Z_NO_FLUSH t <> RD.DsBreak t'.
Proof.
  intros t t' H. unfold RD.dh_step in H. change (Z.eqb Base.Z_NO_FLUSH Base.Z_NO_FLUSH) with true in H.
  destruct (RD.dh_need t && RD.dh_need (RD.dh_fill t)); [discriminate H|].
  exact (rt_dh_body_nobreak _ _ _ H).
Qed.

Lemma rt_dr_step_nobreak0 : forall t t', RD.dr_step Base.Z_NO_FLUSH t <> RD.DsBreak t'.
Proof.
  intros t t' H. unfold RD.dr_step in H. change (Z.eqb Base.Z_NO_FLUSH Base.Z_NO_FLUSH) with true in H.
  destruct (RD.dr_need t) eqn:N; cbn [andb] in H.
  - destruct (RD.dr_need (RD.dr_fill t)) eqn:N2; [discriminate H|].
    destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.dr_fill t))) 0) as [E|E];
      [|exact (rt_dr_body_nobreak _ _ _ H)].
    unfold RD.dr_need in N2. rewrite E in N2. discriminate N2.
  - exact (rt_dr_body_nobreak _ _ _ H).
Qed.

Lemma rt_dh_step_break : forall f t t', RD.dh_step f t = RD.DsBreak t' -> RD.ls_lookahead (RD.d_ls t') = 0.
Proof.
  intros f t t' H. unfold RD.dh_step in H.
  destruct (RD.dh_need t && RD.dh_need (RD.dh_fill t)) eqn:E.
  - destruct (Z.eqb f Base.Z_NO_FLUSH); [discriminate H|]. injection H as <-.
    apply andb_true_iff in E. destruct E as [_ E]. unfold RD.dh_need in E. apply Z.eqb_eq in E. exact E.
  - exfalso. exact (rt_dh_body_nobreak _ _ _ H).
Qed.

Lemma rt_dr_step_break : forall f t t', RD.dr_step f t = RD.DsBreak t' -> RD.ls_lookahead (RD.d_ls t') = 0.
Proof.
  intros f t t' H. unfold RD.dr_step in H.
  destruct (RD.dr_need t && RD.dr_need (RD.dr_fill t) && Z.eqb f Base.Z_NO_FLUSH); [discriminate H|].
  destruct (RD.dr_need t && Z.eqb (RD.ls_lookahead (RD.d_ls (RD.dr_fill t))) 0) eqn:E.
  - injection H as <-. apply andb_true_iff in E. destruct E as [_ E]. apply Z.eqb_eq in E. exact E.
  - exfalso. exact (rt_dr_body_nobreak _ _ _ H).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Loops                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma rt_dh_loop_bs : forall n f t, fst (RD.dh_loop n f t) = Some RD.NeedMore \/ fst (RD.dh_loop n f t) = None.
Proof.
  induction n as [|n IH]; intros f t; cbn [RD.dh_loop]; [left; reflexivity|].
  destruct (RD.dh_step f t) as [t'|bs t'|t'] eqn:E; [apply IH | left | right; reflexivity].
  cbn [fst]. rewrite (rt_dh_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_dr_loop_bs : forall n f t, fst (RD.dr_loop n f t) = Some RD.NeedMore \/ fst (RD.dr_loop n f t) = None.
Proof.
  induction n as [|n IH]; intros f t; cbn [RD.dr_loop]; [left; reflexivity|].
  destruct (RD.dr_step f t) as [t'|bs t'|t'] eqn:E; [apply IH | left | right; reflexivity].
  cbn [fst]. rewrite (rt_dr_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_dh_loop0 : forall n t, fst (RD.dh_loop n Base.Z_NO_FLUSH t) = Some RD.NeedMore.
Proof.
  induction n as [|n IH]; intros t; cbn [RD.dh_loop]; [reflexivity|].
  destruct (RD.dh_step Base.Z_NO_FLUSH t) as [t'|bs t'|t'] eqn:E;
    [apply IH | | exfalso; exact (rt_dh_step_nobreak0 _ _ E)].
  cbn [fst]. rewrite (rt_dh_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_dr_loop0 : forall n t, fst (RD.dr_loop n Base.Z_NO_FLUSH t) = Some RD.NeedMore.
Proof.
  induction n as [|n IH]; intros t; cbn [RD.dr_loop]; [reflexivity|].
  destruct (RD.dr_step Base.Z_NO_FLUSH t) as [t'|bs t'|t'] eqn:E;
    [apply IH | | exfalso; exact (rt_dr_step_nobreak0 _ _ E)].
  cbn [fst]. rewrite (rt_dr_step_ret _ _ _ _ E). reflexivity.
Qed.

Lemma rt_dh_loop_none : forall n f t t', RD.dh_loop n f t = (None, t') -> RD.ls_lookahead (RD.d_ls t') = 0.
Proof.
  induction n as [|n IH]; intros f t t' H; cbn [RD.dh_loop] in H; [discriminate H|].
  revert H. destruct (RD.dh_step f t) as [t1|bs t1|t1] eqn:E; intros H; [exact (IH _ _ _ H) | discriminate H |].
  injection H as <-. exact (rt_dh_step_break _ _ _ E).
Qed.

Lemma rt_dr_loop_none : forall n f t t', RD.dr_loop n f t = (None, t') -> RD.ls_lookahead (RD.d_ls t') = 0.
Proof.
  induction n as [|n IH]; intros f t t' H; cbn [RD.dr_loop] in H; [discriminate H|].
  revert H. destruct (RD.dr_step f t) as [t1|bs t1|t1] eqn:E; intros H; [exact (IH _ _ _ H) | discriminate H |].
  injection H as <-. exact (rt_dr_step_break _ _ _ E).
Qed.
