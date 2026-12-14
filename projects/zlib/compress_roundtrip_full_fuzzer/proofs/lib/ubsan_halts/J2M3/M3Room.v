(** * J2M3.M3Room — the compression functions pay every byte from the room, class-free (       ,           ; FIN1-3
      route (A) part (a2),           item 2)

    M1QuietW's Part A reads [DispMono] (no new room, the same wrap, every byte written paid from the room).  At M1 it
    came from each class walk's EvChain; M2's walk specs keep only EvChainI, which has no room.  So it is proved here
    on the RT model itself, for every state and every flush:
    - [RC s s']: the same wrap, and from a state with room, room kept non-negative, never grown, and
      [zlen out + room] unchanged;
    - the stream changes only through [fill_window] (out and room untouched: [read_buf]) and [flush_pending] (pays
      [len] bytes from [len] room: M1QuietW's [fp_cons]);
    - so every trip of deflate_slow / _fast / _rle / _huff, their loops, the common tail, and [dispatch] away from
      deflate_stored ([dispatch_rc]) keep [RC]; [dispmono_of] gives M1QuietW's [DispMono].
    Level 0 (deflate_stored) is not covered: its copy writes [zs_out] directly; pc-inflate's M1L0Quiet has its room
    facts. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M1.M1Quiet ubsan_halts.J2M1.M1QuietW.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The relation *)

Definition RC (s s' : DSt) : Prop :=
  d_wrap s' = d_wrap s
  /\ (0 <= zs_availout (d_strm s) ->
      0 <= zs_availout (d_strm s') /\ zs_availout (d_strm s') <= zs_availout (d_strm s)
      /\ zlen (zs_out (d_strm s')) + zs_availout (d_strm s') = zlen (zs_out (d_strm s)) + zs_availout (d_strm s)).

Lemma rc_refl : forall s, RC s s.
Proof. intros s. split; [reflexivity| intros H; lia]. Qed.

Lemma rc_trans : forall a b c, RC a b -> RC b c -> RC a c.
Proof.
  intros a b c (W1 & H1) (W2 & H2). split; [rewrite W2; exact W1|].
  intros Ha. destruct (H1 Ha) as (B0 & B1 & B2). destruct (H2 B0) as (C0 & C1 & C2). lia.
Qed.

Lemma rc_frame : forall s s', d_wrap s' = d_wrap s -> zs_out (d_strm s') = zs_out (d_strm s) ->
  zs_availout (d_strm s') = zs_availout (d_strm s) -> RC s s'.
Proof. intros s s' W O A. split; [exact W|]. intros Ha. rewrite O, A. lia. Qed.

Lemma rc_setls : forall a b l, RC a b -> RC a (setD_ls l b).
Proof. intros a b l H. exact H. Qed.

Lemma rc_setts : forall a b t, RC a b -> RC a (setD_ts t b).
Proof. intros a b t H. exact H. Qed.

Lemma rc_ite : forall a (c : bool) x y, RC a x -> RC a y -> RC a (if c then x else y).
Proof. intros a c x y Hx Hy. destruct c; assumption. Qed.

(** ** 2. The two writers of the stream *)

Lemma rc_fp1 : forall s, RC s (flush_pending s).
Proof.
  intros s. destruct (flush_pending_frame s) as (_ & _ & Ew & _).
  split; [exact Ew|]. intros Ha.
  destruct (M1QuietW.flush_pending_le s Ha) as (A1 & A2).
  pose proof (M1QuietW.fp_cons s Ha) as C. lia.
Qed.

Lemma rc_fp : forall a b, RC a b -> RC a (flush_pending b).
Proof. intros a b H. exact (rc_trans _ _ _ H (rc_fp1 b)). Qed.

Lemma rc_fbo : forall a b k, RC a b -> RC a (flush_block_only k b).
Proof.
  intros a b k H. unfold flush_block_only. cbv zeta. apply rc_fp.
  apply (rc_trans _ b); [exact H|]. apply rc_frame; reflexivity.
Qed.

Lemma rc_fb_of : forall a x k o s, flush_block k x = (o, s) -> RC a x -> RC a s.
Proof.
  intros a x k o s E H. unfold flush_block in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only k x))) 0); injection E as _ <-; exact (rc_fbo _ _ _ H).
Qed.

Lemma rb_out : forall w n st, zs_out (snd (read_buf w n st)) = zs_out st.
Proof. intros w n st. unfold read_buf. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma rb_av : forall w n st, zs_availout (snd (read_buf w n st)) = zs_availout st.
Proof. intros w n st. unfold read_buf. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma fw_step_room : forall g w l st b l' st', fw_step g w l st = (b, l', st') ->
  zs_out st' = zs_out st /\ zs_availout st' = zs_availout st.
Proof.
  intros g w l st b l' st' E. unfold fw_step in E. cbv zeta in E.
  destruct (Z.eqb (zlen (zs_in st)) 0); injection E as _ _ <-; [split; reflexivity|].
  split; [apply rb_out| apply rb_av].
Qed.

Lemma fw_loop_room : forall n g w l st,
  zs_out (snd (fw_loop n g w l st)) = zs_out st /\ zs_availout (snd (fw_loop n g w l st)) = zs_availout st.
Proof.
  induction n as [|n IH]; intros g w l st; cbn [fw_loop]; [split; reflexivity|].
  destruct (fw_step g w l st) as [[b l1] st1] eqn:E.
  destruct (fw_step_room _ _ _ _ _ _ _ E) as (O1 & A1).
  destruct b; [cbn [snd]; split; assumption|].
  destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0));
    [|cbn [snd]; split; assumption].
  destruct (IH g w l1 st1) as (O2 & A2). rewrite O2, A2. split; assumption.
Qed.

Lemma rc_fill : forall b s, RC s (fill_if b s).
Proof.
  intros b s. unfold fill_if. destruct b; [|apply rc_refl].
  destruct (fw_loop_room (Z.to_nat (zlen (zs_in (d_strm s))) + 2) (d_cfg s) (d_wrap s) (d_ls s) (d_strm s))
    as (O & A).
  apply rc_frame; [reflexivity| exact O| exact A].
Qed.

(** ** 3. One trip, any of the four functions *)

Definition StepRC (a : DSt) (r : DsStep) : Prop :=
  match r with DsCont s => RC a s | DsRet _ s => RC a s | DsBreak s => RC a s end.

Lemma steprc_cont : forall a s, RC a s -> StepRC a (DsCont s).
Proof. intros a s H. exact H. Qed.
Lemma steprc_ret : forall a bs s, RC a s -> StepRC a (DsRet bs s).
Proof. intros a bs s H. exact H. Qed.
Lemma steprc_brk : forall a s, RC a s -> StepRC a (DsBreak s).
Proof. intros a s H. exact H. Qed.

Lemma steprc_trans : forall a b r, RC a b -> StepRC b r -> StepRC a r.
Proof. intros a b r H1 H2. destruct r; exact (rc_trans _ _ _ H1 H2). Qed.

(* syntactic dispatch only: an [apply] tried on the wrong head would unfold the RT definitions *)
Ltac rc_build :=
  repeat match goal with
  | |- RC _ (setD_ls _ _) => apply rc_setls
  | |- RC _ (setD_ts _ _) => apply rc_setts
  | |- RC _ (flush_block_only _ _) => apply rc_fbo
  | |- RC _ (flush_pending _) => apply rc_fp
  | |- RC _ (if _ then _ else _) => apply rc_ite
  | |- RC ?a ?a => apply rc_refl
  end.

Ltac steprc_go :=
  repeat match goal with
  | |- StepRC _ (if ?c then _ else _) => destruct c
  | |- StepRC _ (match flush_block ?k ?x with _ => _ end) =>
      let E := fresh "E" in
      destruct (flush_block k x) as [[? | ] ?] eqn:E; cbv beta iota;
      [apply steprc_ret | apply steprc_cont]; apply (rc_fb_of _ _ _ _ _ E)
  | |- StepRC _ (DsCont _) => apply steprc_cont
  | |- StepRC _ (DsRet _ _) => apply steprc_ret
  | |- StepRC _ (DsBreak _) => apply steprc_brk
  end; rc_build.

Lemma ds_body_rc : forall f p0, StepRC p0 (ds_body f p0).
Proof. intros f p0. unfold ds_body. cbv zeta. steprc_go. Qed.

Lemma df_body_rc : forall f p0, StepRC p0 (df_body f p0).
Proof. intros f p0. unfold df_body. cbv zeta. steprc_go. Qed.

Lemma dr_body_rc : forall f p0, StepRC p0 (dr_body f p0).
Proof. intros f p0. unfold dr_body. cbv zeta. steprc_go. Qed.

Lemma dh_body_rc : forall f p0, StepRC p0 (dh_body f p0).
Proof. intros f p0. unfold dh_body. cbv zeta. steprc_go. Qed.

Lemma ds_step_rc : forall f s, StepRC s (ds_step f s).
Proof.
  intros f s. unfold ds_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply steprc_ret; apply rc_fill|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)); [apply steprc_brk; apply rc_fill|].
  exact (steprc_trans _ _ _ (rc_fill _ s) (ds_body_rc f _)).
Qed.

Lemma df_step_rc : forall f s, StepRC s (df_step f s).
Proof.
  intros f s. unfold df_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply steprc_ret; apply rc_fill|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)); [apply steprc_brk; apply rc_fill|].
  exact (steprc_trans _ _ _ (rc_fill _ s) (df_body_rc f _)).
Qed.

Lemma dr_step_rc : forall f s, StepRC s (dr_step f s).
Proof.
  intros f s. unfold dr_step.
  destruct ((dr_need s) && (dr_need (dr_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply steprc_ret; apply rc_fill|].
  destruct ((dr_need s) && (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0)); [apply steprc_brk; apply rc_fill|].
  exact (steprc_trans _ _ _ (rc_fill _ s) (dr_body_rc f _)).
Qed.

Lemma dh_step_rc : forall f s, StepRC s (dh_step f s).
Proof.
  intros f s. unfold dh_step.
  destruct ((dh_need s) && (dh_need (dh_fill s)));
    [destruct (Z.eqb f Z_NO_FLUSH); [apply steprc_ret| apply steprc_brk]; apply rc_fill|].
  exact (steprc_trans _ _ _ (rc_fill _ s) (dh_body_rc f _)).
Qed.

(** ** 4. The loops, the tail, the functions *)

Lemma ds_loop_rc : forall n f s o s', ds_loop n f s = (o, s') -> RC s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [ds_loop] in E; [injection E as _ <-; apply rc_refl|].
  pose proof (ds_step_rc f s) as H. destruct (ds_step f s) as [s1| bs s1| s1].
  - exact (rc_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma df_loop_rc : forall n f s o s', df_loop n f s = (o, s') -> RC s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [df_loop] in E; [injection E as _ <-; apply rc_refl|].
  pose proof (df_step_rc f s) as H. destruct (df_step f s) as [s1| bs s1| s1].
  - exact (rc_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma dr_loop_rc : forall n f s o s', dr_loop n f s = (o, s') -> RC s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [dr_loop] in E; [injection E as _ <-; apply rc_refl|].
  pose proof (dr_step_rc f s) as H. destruct (dr_step f s) as [s1| bs s1| s1].
  - exact (rc_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma dh_loop_rc : forall n f s o s', dh_loop n f s = (o, s') -> RC s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [dh_loop] in E; [injection E as _ <-; apply rc_refl|].
  pose proof (dh_step_rc f s) as H. destruct (dh_step f s) as [s1| bs s1| s1].
  - exact (rc_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma ds_tail_rc' : forall f e i s, RC s (snd (ds_tail f e i s)).
Proof.
  intros f e i s. unfold ds_tail. cbv zeta.
  repeat match goal with
  | |- RC _ (snd (if ?c then _ else _)) => destruct c
  | |- RC _ (snd (match flush_block ?k ?x with _ => _ end)) =>
      let E := fresh "E" in
      destruct (flush_block k x) as [[? | ] ?] eqn:E; cbv beta iota; cbn [snd]; apply (rc_fb_of _ _ _ _ _ E)
  | |- RC _ (snd (_, _)) => cbn [snd]
  end; rc_build.
Qed.

Lemma ds_tail_rc : forall f e i s bs s', ds_tail f e i s = (bs, s') -> RC s s'.
Proof. intros f e i s bs s' E. pose proof (ds_tail_rc' f e i s) as H. rewrite E in H. exact H. Qed.

Lemma deflate_slow_rc : forall f s bs s', deflate_slow f s = (bs, s') -> RC s s'.
Proof.
  intros f s bs s' E. unfold deflate_slow in E.
  destruct (ds_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (ds_loop_rc _ _ _ _ _ El).
  - exact (rc_trans _ _ _ (ds_loop_rc _ _ _ _ _ El) (ds_tail_rc _ _ _ _ _ _ E)).
Qed.

Lemma deflate_fast_rc : forall f s bs s', deflate_fast f s = (bs, s') -> RC s s'.
Proof.
  intros f s bs s' E. unfold deflate_fast in E.
  destruct (df_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (df_loop_rc _ _ _ _ _ El).
  - exact (rc_trans _ _ _ (df_loop_rc _ _ _ _ _ El) (ds_tail_rc _ _ _ _ _ _ E)).
Qed.

Lemma deflate_rle_rc : forall f s bs s', deflate_rle f s = (bs, s') -> RC s s'.
Proof.
  intros f s bs s' E. unfold deflate_rle in E.
  destruct (dr_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (dr_loop_rc _ _ _ _ _ El).
  - exact (rc_trans _ _ _ (dr_loop_rc _ _ _ _ _ El) (ds_tail_rc _ _ _ _ _ _ E)).
Qed.

Lemma deflate_huff_rc : forall f s bs s', deflate_huff f s = (bs, s') -> RC s s'.
Proof.
  intros f s bs s' E. unfold deflate_huff in E.
  destruct (dh_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (dh_loop_rc _ _ _ _ _ El).
  - exact (rc_trans _ _ _ (dh_loop_rc _ _ _ _ _ El) (ds_tail_rc _ _ _ _ _ _ E)).
Qed.

(** ** 5. dispatch away from deflate_stored, and M1QuietW's DispMono *)

Theorem dispatch_rc : forall f s bs sa, dg_level (d_cfg s) <> 0 -> cfg_func (dg_level (d_cfg s)) <> DfStored ->
  dispatch f s = (bs, sa) -> RC s sa.
Proof.
  intros f s bs sa H0 Hst E. unfold dispatch in E. cbv zeta in E.
  replace (Z.eqb (dg_level (d_cfg s)) 0) with false in E by (symmetry; apply Z.eqb_neq; exact H0).
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); [exact (deflate_huff_rc _ _ _ _ E)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); [exact (deflate_rle_rc _ _ _ _ E)|].
  revert E. destruct (cfg_func (dg_level (d_cfg s))) eqn:Ecf; intros E;
    first [exfalso; congruence | exact (deflate_fast_rc _ _ _ _ E) | exact (deflate_slow_rc _ _ _ _ E)].
Qed.

Theorem dispmono_of : forall s, dg_level (d_cfg s) <> 0 -> cfg_func (dg_level (d_cfg s)) <> DfStored ->
  0 <= zs_availout (d_strm s) -> M1QuietW.DispMono s.
Proof.
  intros s H0 Hst Ha bs sa E. destruct (dispatch_rc Z_FINISH s bs sa H0 Hst E) as (W & H).
  destruct (H Ha) as (A0 & A1 & A2). split; [exact A1|]. split; [exact A0|]. split; [exact W| exact A2].
Qed.
