(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D4dRoom —        D4d: one deflate() call takes its input from the front, only appends output, and pays
      every byte it writes from the room, class-free.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [OI s s']: the output of [s'] is the output of [s] with bytes appended; the unread input of [s'] is a suffix of
    that of [s]; and from a state with room, the room stays non-negative, never grows, and pays every byte written.
    The same structural route as        's J2M3/M3Room (which has the room alone, and not for deflate_stored). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.D4dRank Core.ZL2.D4dTrip
  Core.ZL2.D4dStored.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The relation *)

Definition OI (s s' : DSt) : Prop :=
  (exists m, zs_out (d_strm s') = zs_out (d_strm s) ++ m)
  /\ (exists k, zs_in (d_strm s) = k ++ zs_in (d_strm s'))
  /\ (0 <= zs_availout (d_strm s) ->
      0 <= zs_availout (d_strm s') /\ zs_availout (d_strm s') <= zs_availout (d_strm s)
      /\ zlen (zs_out (d_strm s')) + zs_availout (d_strm s') = zlen (zs_out (d_strm s)) + zs_availout (d_strm s)).

Lemma oi_refl : forall s, OI s s.
Proof.
  intros s. split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; reflexivity|]. intros H; lia.
Qed.

Lemma oi_trans : forall a b c, OI a b -> OI b c -> OI a c.
Proof.
  intros a b c ((m1 & M1) & (k1 & K1) & R1) ((m2 & M2) & (k2 & K2) & R2).
  split; [exists (m1 ++ m2); rewrite M2, M1, app_assoc; reflexivity|].
  split; [exists (k1 ++ k2); rewrite K1, K2, app_assoc; reflexivity|].
  intros H. destruct (R1 H) as (A1 & B1 & C1). destruct (R2 A1) as (A2 & B2 & C2). lia.
Qed.

Lemma oi_frame : forall s s', d_strm s' = d_strm s -> OI s s'.
Proof. intros s s' E. unfold OI. rewrite E. exact (oi_refl s). Qed.

Lemma oi_fields : forall s s', zs_out (d_strm s') = zs_out (d_strm s) -> zs_in (d_strm s') = zs_in (d_strm s) ->
  zs_availout (d_strm s') = zs_availout (d_strm s) -> OI s s'.
Proof.
  intros s s' O I A. split; [exists []; rewrite O, app_nil_r; reflexivity|].
  split; [exists []; rewrite I; reflexivity|]. rewrite O, A. intros H; lia.
Qed.

Lemma oi_setls : forall a b l, OI a b -> OI a (setD_ls l b).
Proof. intros a b l H. exact H. Qed.
Lemma oi_setts : forall a b t, OI a b -> OI a (setD_ts t b).
Proof. intros a b t H. exact H. Qed.
Lemma oi_ite : forall a (c : bool) x y, OI a x -> OI a y -> OI a (if c then x else y).
Proof. intros a c x y Hx Hy. destruct c; assumption. Qed.

(** ** 2. The drain, the reader, the fill *)

Lemma oi_fp1 : forall s, OI s (flush_pending s).
Proof.
  intros s. unfold flush_pending. cbv zeta.
  destruct (Z.eqb _ 0) eqn:E0; [apply oi_frame; reflexivity|].
  split; [cbn [d_strm setD_strm setD_ts zs_out setZ_out setZ_availout setZ_totalout]; eexists; reflexivity|].
  split; [cbn [d_strm setD_strm setD_ts zs_in setZ_out setZ_availout setZ_totalout]; exists []; reflexivity|].
  cbn [d_strm setD_strm setD_ts zs_out zs_availout setZ_out setZ_availout setZ_totalout].
  set (pd := bw_out (ts_bw (tr_flush_bits (d_ts s)))).
  intros Ha. rewrite zlen_app_. apply Z.eqb_neq in E0.
  assert (Hl : forall n (l : list Z), zlen (firstn n l) = Z.min (Z.of_nat n) (zlen l))
    by (intros n l; unfold zlen; rewrite length_firstn; lia).
  rewrite Hl. pose proof (zlen_nn pd).
  destruct (Z.ltb_spec (zs_availout (d_strm s)) (zlen pd)); rewrite Z2Nat.id by lia; lia.
Qed.

Lemma oi_fp : forall a b, OI a b -> OI a (flush_pending b).
Proof. intros a b H. exact (oi_trans _ _ _ H (oi_fp1 b)). Qed.

Lemma oi_fbo : forall a b k, OI a b -> OI a (flush_block_only k b).
Proof.
  intros a b k H. unfold flush_block_only. cbv zeta. apply oi_fp. apply oi_setls. apply oi_setts.
  apply (oi_trans _ b); [exact H|]. apply oi_fields; reflexivity.
Qed.

Lemma oi_fb_of : forall a x k o s, flush_block k x = (o, s) -> OI a x -> OI a s.
Proof.
  intros a x k o s E H. destruct (fb_parts _ _ _ _ E) as (-> & _). exact (oi_fbo _ _ _ H).
Qed.

Lemma rb_suffix : forall w n st, exists k, zs_in st = k ++ zs_in (snd (read_buf w n st)).
Proof.
  intros w n st. unfold read_buf. cbv zeta.
  destruct (Z.eqb _ 0); cbn [snd zs_in setZ_totalin setZ_adler setZ_done setZ_in];
    [exists []; reflexivity | eexists; symmetry; apply firstn_skipn].
Qed.

Lemma rb_out' : forall w n st, zs_out (snd (read_buf w n st)) = zs_out st /\ zs_availout (snd (read_buf w n st)) = zs_availout st.
Proof. intros w n st. unfold read_buf. cbv zeta. destruct (Z.eqb _ 0); split; reflexivity. Qed.

Lemma oi_strm_rb : forall s st', (exists k, zs_in (d_strm s) = k ++ zs_in st') -> zs_out st' = zs_out (d_strm s) ->
  zs_availout st' = zs_availout (d_strm s) -> forall x, d_strm x = st' -> OI s x.
Proof.
  intros s st' (k & K) O A x Ex. split; [exists []; rewrite Ex, O, app_nil_r; reflexivity|].
  split; [exists k; rewrite Ex; exact K|]. rewrite Ex, O, A. intros H; lia.
Qed.

Lemma fw_step_oi : forall g w l st b l' st', fw_step g w l st = (b, l', st') ->
  zs_out st' = zs_out st /\ zs_availout st' = zs_availout st /\ exists k, zs_in st = k ++ zs_in st'.
Proof.
  intros g w l st b l' st' E. rewrite fw_step_shape in E.
  destruct (Z.eqb (zlen (zs_in st)) 0); injection E as _ _ <-; [split; [reflexivity|]; split; [reflexivity|]; exists []; reflexivity|].
  destruct (rb_out' w (snd (fwp_pre g l)) st) as (O & A). split; [exact O|]. split; [exact A|]. apply rb_suffix.
Qed.

Lemma fw_loop_oi : forall n g w l st,
  zs_out (snd (fw_loop n g w l st)) = zs_out st /\ zs_availout (snd (fw_loop n g w l st)) = zs_availout st
  /\ exists k, zs_in st = k ++ zs_in (snd (fw_loop n g w l st)).
Proof.
  induction n as [|n IH]; intros g w l st; cbn [fw_loop]; [split; [reflexivity|]; split; [reflexivity|]; exists []; reflexivity|].
  destruct (fw_step g w l st) as [[b l1] st1] eqn:E.
  destruct (fw_step_oi _ _ _ _ _ _ _ E) as (O1 & A1 & (k1 & K1)).
  destruct b; [cbn [snd]; split; [exact O1|]; split; [exact A1 | exists k1; exact K1]|].
  destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0));
    [|cbn [snd]; split; [exact O1|]; split; [exact A1 | exists k1; exact K1]].
  destruct (IH g w l1 st1) as (O2 & A2 & (k2 & K2)).
  split; [congruence|]. split; [congruence|]. exists (k1 ++ k2). rewrite K1, K2, app_assoc. reflexivity.
Qed.

Lemma oi_fill : forall b s, OI s (fill_if b s).
Proof.
  intros b s. unfold fill_if. destruct b; [|apply oi_refl].
  unfold fill_window. cbv zeta.
  destruct (fw_loop_oi (Z.to_nat (zlen (zs_in (d_strm s))) + 2) (d_cfg s) (d_wrap s) (d_ls s) (d_strm s))
    as (O & A & K).
  apply (oi_strm_rb s _ K O A). reflexivity.
Qed.

(** ** 3. The four functions' trips, loops and tail *)

Definition StepOI (a : DSt) (r : DsStep) : Prop :=
  match r with DsCont s => OI a s | DsRet _ s => OI a s | DsBreak s => OI a s end.

Lemma stepoi_trans : forall a b r, OI a b -> StepOI b r -> StepOI a r.
Proof. intros a b r H1 H2. destruct r; exact (oi_trans _ _ _ H1 H2). Qed.

Ltac oi_build :=
  repeat match goal with
  | |- OI _ (setD_ls _ _) => apply oi_setls
  | |- OI _ (setD_ts _ _) => apply oi_setts
  | |- OI _ (flush_block_only _ _) => apply oi_fbo
  | |- OI _ (flush_pending _) => apply oi_fp
  | |- OI _ (if _ then _ else _) => apply oi_ite
  | |- OI ?a ?a => apply oi_refl
  end.

Ltac stepoi_go :=
  repeat match goal with
  | |- StepOI _ (if ?c then _ else _) => destruct c
  | |- StepOI _ (match flush_block ?k ?x with _ => _ end) =>
      let E := fresh "E" in
      destruct (flush_block k x) as [[? | ] ?] eqn:E; cbv beta iota; cbn [StepOI]; apply (oi_fb_of _ _ _ _ _ E)
  | |- StepOI _ (DsCont _) => cbn [StepOI]
  | |- StepOI _ (DsRet _ _) => cbn [StepOI]
  | |- StepOI _ (DsBreak _) => cbn [StepOI]
  end; oi_build.

Lemma ds_body_oi : forall f p0, StepOI p0 (ds_body f p0).
Proof. intros f p0. unfold ds_body. cbv zeta. stepoi_go. Qed.
Lemma df_body_oi : forall f p0, StepOI p0 (df_body f p0).
Proof. intros f p0. unfold df_body. cbv zeta. stepoi_go. Qed.
Lemma dr_body_oi : forall f p0, StepOI p0 (dr_body f p0).
Proof. intros f p0. unfold dr_body. cbv zeta. stepoi_go. Qed.
Lemma dh_body_oi : forall f p0, StepOI p0 (dh_body f p0).
Proof. intros f p0. unfold dh_body. cbv zeta. stepoi_go. Qed.

Lemma ds_step_oi : forall f s, StepOI s (ds_step f s).
Proof.
  intros f s. unfold ds_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply oi_fill|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)); [apply oi_fill|].
  exact (stepoi_trans _ _ _ (oi_fill _ s) (ds_body_oi f _)).
Qed.
Lemma df_step_oi : forall f s, StepOI s (df_step f s).
Proof.
  intros f s. unfold df_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply oi_fill|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)); [apply oi_fill|].
  exact (stepoi_trans _ _ _ (oi_fill _ s) (df_body_oi f _)).
Qed.
Lemma dr_step_oi : forall f s, StepOI s (dr_step f s).
Proof.
  intros f s. unfold dr_step.
  destruct ((dr_need s) && (dr_need (dr_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply oi_fill|].
  destruct ((dr_need s) && (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0)); [apply oi_fill|].
  exact (stepoi_trans _ _ _ (oi_fill _ s) (dr_body_oi f _)).
Qed.
Lemma dh_step_oi : forall f s, StepOI s (dh_step f s).
Proof.
  intros f s. unfold dh_step.
  destruct ((dh_need s) && (dh_need (dh_fill s))); [destruct (Z.eqb f Z_NO_FLUSH); apply oi_fill|].
  exact (stepoi_trans _ _ _ (oi_fill _ s) (dh_body_oi f _)).
Qed.

Lemma ds_loop_oi : forall n f s o s', ds_loop n f s = (o, s') -> OI s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [ds_loop] in E; [injection E as _ <-; apply oi_refl|].
  pose proof (ds_step_oi f s) as H. destruct (ds_step f s) as [s1| bs s1| s1].
  - exact (oi_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.
Lemma df_loop_oi : forall n f s o s', df_loop n f s = (o, s') -> OI s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [df_loop] in E; [injection E as _ <-; apply oi_refl|].
  pose proof (df_step_oi f s) as H. destruct (df_step f s) as [s1| bs s1| s1].
  - exact (oi_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.
Lemma dr_loop_oi : forall n f s o s', dr_loop n f s = (o, s') -> OI s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [dr_loop] in E; [injection E as _ <-; apply oi_refl|].
  pose proof (dr_step_oi f s) as H. destruct (dr_step f s) as [s1| bs s1| s1].
  - exact (oi_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.
Lemma dh_loop_oi : forall n f s o s', dh_loop n f s = (o, s') -> OI s s'.
Proof.
  induction n as [|n IH]; intros f s o s' E; cbn [dh_loop] in E; [injection E as _ <-; apply oi_refl|].
  pose proof (dh_step_oi f s) as H. destruct (dh_step f s) as [s1| bs s1| s1].
  - exact (oi_trans _ _ _ H (IH _ _ _ _ E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma ds_tail_oi' : forall f e i s, OI s (snd (ds_tail f e i s)).
Proof.
  intros f e i s. unfold ds_tail. cbv zeta.
  repeat match goal with
  | |- OI _ (snd (if ?c then _ else _)) => destruct c
  | |- OI _ (snd (match flush_block ?k ?x with _ => _ end)) =>
      let E := fresh "E" in
      destruct (flush_block k x) as [[? | ] ?] eqn:E; cbv beta iota; cbn [snd]; apply (oi_fb_of _ _ _ _ _ E)
  | |- OI _ (snd (_, _)) => cbn [snd]
  end; oi_build.
Qed.

Lemma ds_tail_oi : forall f e i s bs s', ds_tail f e i s = (bs, s') -> OI s s'.
Proof. intros f e i s bs s' E. pose proof (ds_tail_oi' f e i s) as H. rewrite E in H. exact H. Qed.

Lemma deflate_slow_oi : forall f s bs s', deflate_slow f s = (bs, s') -> OI s s'.
Proof.
  intros f s bs s' E. unfold deflate_slow in E.
  destruct (ds_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (ds_loop_oi _ _ _ _ _ El).
  - exact (oi_trans _ _ _ (ds_loop_oi _ _ _ _ _ El) (ds_tail_oi _ _ _ _ _ _ E)).
Qed.
Lemma deflate_fast_oi : forall f s bs s', deflate_fast f s = (bs, s') -> OI s s'.
Proof.
  intros f s bs s' E. unfold deflate_fast in E.
  destruct (df_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (df_loop_oi _ _ _ _ _ El).
  - exact (oi_trans _ _ _ (df_loop_oi _ _ _ _ _ El) (ds_tail_oi _ _ _ _ _ _ E)).
Qed.
Lemma deflate_rle_oi : forall f s bs s', deflate_rle f s = (bs, s') -> OI s s'.
Proof.
  intros f s bs s' E. unfold deflate_rle in E.
  destruct (dr_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (dr_loop_oi _ _ _ _ _ El).
  - exact (oi_trans _ _ _ (dr_loop_oi _ _ _ _ _ El) (ds_tail_oi _ _ _ _ _ _ E)).
Qed.
Lemma deflate_huff_oi : forall f s bs s', deflate_huff f s = (bs, s') -> OI s s'.
Proof.
  intros f s bs s' E. unfold deflate_huff in E.
  destruct (dh_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (dh_loop_oi _ _ _ _ _ El).
  - exact (oi_trans _ _ _ (dh_loop_oi _ _ _ _ _ El) (ds_tail_oi _ _ _ _ _ _ E)).
Qed.
