(** * ZL2.D4dTot —        D4d, the counters: total_in - |done| and total_out - |out| do not change in a call.

    OWNER: g-residue (          ;           s1, D4d). NEW.  Part 1: the primitives, the fill, the four functions.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [TT a b]: from a state with room >= 0, total_out - |out| and total_in - |done| are the same at b as at a (every write
    to out adds its length to total_out; every read appends its bytes to done and its length to total_in).  It is
    carried together with D4dRoom's [OI] ([OT]), whose room clause makes it compose. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts Require RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dRoom.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition TT (a b : DSt) : Prop :=
  0 <= zs_availout (d_strm a) ->
  zs_totalout (d_strm b) - zlen (zs_out (d_strm b)) = zs_totalout (d_strm a) - zlen (zs_out (d_strm a))
  /\ zs_totalin (d_strm b) - zlen (zs_done (d_strm b)) = zs_totalin (d_strm a) - zlen (zs_done (d_strm a)).

Definition OT (a b : DSt) : Prop := OI a b /\ TT a b.

Lemma ot_refl : forall s, OT s s.
Proof. intros s. split; [apply oi_refl | intros _; split; reflexivity]. Qed.

Lemma ot_trans : forall a b c, OT a b -> OT b c -> OT a c.
Proof.
  intros a b c (O1 & T1) (O2 & T2). split; [exact (oi_trans _ _ _ O1 O2)|].
  intros Ha. pose proof O1 as (_ & _ & R). destruct (R Ha) as (Hb & _).
  destruct (T1 Ha) as (A1 & B1). destruct (T2 Hb) as (A2 & B2). split; lia.
Qed.

Lemma ot_setls : forall a b l, OT a b -> OT a (setD_ls l b).
Proof. intros a b l H. exact H. Qed.
Lemma ot_setts : forall a b t, OT a b -> OT a (setD_ts t b).
Proof. intros a b t H. exact H. Qed.
Lemma ot_ite : forall a (c : bool) x y, OT a x -> OT a y -> OT a (if c then x else y).
Proof. intros a c x y Hx Hy. destruct c; assumption. Qed.

Lemma ot_fields : forall s s', zs_out (d_strm s') = zs_out (d_strm s) -> zs_in (d_strm s') = zs_in (d_strm s) ->
  zs_availout (d_strm s') = zs_availout (d_strm s) -> zs_totalout (d_strm s') = zs_totalout (d_strm s) ->
  zs_totalin (d_strm s') = zs_totalin (d_strm s) -> zs_done (d_strm s') = zs_done (d_strm s) -> OT s s'.
Proof.
  intros s s' O I A To Ti D. split; [exact (oi_fields s s' O I A)|]. intros _. rewrite O, To, Ti, D. split; reflexivity.
Qed.

Lemma ot_fp1 : forall s, OT s (flush_pending s).
Proof.
  intros s. split; [apply oi_fp1|]. intros Ha. unfold flush_pending. cbv zeta.
  destruct (Z.eqb _ 0) eqn:E0; [split; reflexivity|].
  cbn [d_strm setD_strm setD_ts zs_out zs_totalout zs_totalin zs_done setZ_out setZ_availout setZ_totalout].
  set (pd := bw_out (ts_bw (tr_flush_bits (d_ts s)))).
  rewrite zlen_app_.
  assert (Hl : forall n (l : list Z), zlen (firstn n l) = Z.min (Z.of_nat n) (zlen l))
    by (intros n l; unfold zlen; rewrite length_firstn; lia).
  rewrite Hl. pose proof (zlen_nn pd).
  destruct (Z.ltb_spec (zs_availout (d_strm s)) (zlen pd)); rewrite Z2Nat.id by lia; split; lia.
Qed.

Lemma ot_fp : forall a b, OT a b -> OT a (flush_pending b).
Proof. intros a b H. exact (ot_trans _ _ _ H (ot_fp1 b)). Qed.

Lemma ot_fbo : forall a b k, OT a b -> OT a (flush_block_only k b).
Proof.
  intros a b k H. unfold flush_block_only. cbv zeta. apply ot_fp. apply ot_setls. apply ot_setts.
  apply (ot_trans _ b); [exact H|]. apply ot_fields; reflexivity.
Qed.

Lemma ot_fb_of : forall a x k o s, flush_block k x = (o, s) -> OT a x -> OT a s.
Proof. intros a x k o s E H. destruct (fb_parts _ _ _ _ E) as (-> & _). exact (ot_fbo _ _ _ H). Qed.

Lemma rb_tot : forall w n st, 0 <= n ->
  zs_totalin (snd (read_buf w n st)) - zlen (zs_done (snd (read_buf w n st))) = zs_totalin st - zlen (zs_done st)
  /\ zs_totalout (snd (read_buf w n st)) = zs_totalout st /\ zs_out (snd (read_buf w n st)) = zs_out st.
Proof.
  intros w n st Hn. unfold read_buf. cbv zeta.
  destruct (Z.ltb_spec n (zlen (zs_in st))) as [L|L]; [destruct (Z.eqb_spec n 0) | destruct (Z.eqb_spec (zlen (zs_in st)) 0)];
    cbn [snd zs_totalin zs_done zs_totalout zs_out setZ_totalin setZ_adler setZ_done setZ_in];
    (split; [|split; reflexivity]); try lia;
    rewrite zlen_app_; unfold zlen in *; rewrite length_map, length_firstn; lia.
Qed.

Lemma ot_strm_rb : forall s st', (exists k, zs_in (d_strm s) = k ++ zs_in st') -> zs_out st' = zs_out (d_strm s) ->
  zs_availout st' = zs_availout (d_strm s) -> zs_totalout st' = zs_totalout (d_strm s) ->
  zs_totalin st' - zlen (zs_done st') = zs_totalin (d_strm s) - zlen (zs_done (d_strm s)) ->
  forall x, d_strm x = st' -> OT s x.
Proof.
  intros s st' K O A To Ti x Ex. split; [exact (oi_strm_rb s st' K O A x Ex)|]. intros _. rewrite Ex, O, To.
  split; [reflexivity | exact Ti].
Qed.

Lemma fw_step_tot : forall g w l st b l' st', 0 <= dg_w_size g -> fw_step g w l st = (b, l', st') ->
  zs_totalout st' = zs_totalout st /\ zs_totalin st' - zlen (zs_done st') = zs_totalin st - zlen (zs_done st).
Proof.
  intros g w l st b l' st' Hw E. rewrite fw_step_shape in E.
  destruct (Z.eqb (zlen (zs_in st)) 0); injection E as _ _ <-; [split; reflexivity|].
  assert (Hm : 0 <= snd (fwp_pre g l)).
  { unfold fwp_pre. cbv zeta. pose proof (Z.mod_pos_bound (ls_windowsize l - ls_lookahead l - ls_strstart l) (2 ^ 32)
                                            ltac:(lia)) as Hu.
    unfold u32 in *. destruct (Z.leb _ _); cbn [snd]; lia. }
  destruct (rb_tot w _ st Hm) as (Ti & To & _). split; [exact To | exact Ti].
Qed.

Lemma fw_loop_tot : forall n g w l st, 0 <= dg_w_size g ->
  zs_totalout (snd (fw_loop n g w l st)) = zs_totalout st
  /\ zs_totalin (snd (fw_loop n g w l st)) - zlen (zs_done (snd (fw_loop n g w l st))) = zs_totalin st - zlen (zs_done st).
Proof.
  induction n as [|n IH]; intros g w l st Hw; cbn [fw_loop]; [split; reflexivity|].
  destruct (fw_step g w l st) as [[b l1] st1] eqn:E.
  destruct (fw_step_tot g w l st b l1 st1 Hw E) as (O1 & T1).
  destruct b; [cbn [snd]; split; [exact O1 | exact T1]|].
  destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0));
    [|cbn [snd]; split; [exact O1 | exact T1]].
  destruct (IH g w l1 st1 Hw) as (O2 & T2). split; lia.
Qed.

Lemma ot_fill : forall b s, 0 <= dg_w_size (d_cfg s) -> OT s (fill_if b s).
Proof.
  intros b s Hw. unfold fill_if. destruct b; [|apply ot_refl].
  unfold fill_window. cbv zeta.
  destruct (fw_loop_oi (Z.to_nat (zlen (zs_in (d_strm s))) + 2) (d_cfg s) (d_wrap s) (d_ls s) (d_strm s)) as (O & A & K).
  destruct (fw_loop_tot (Z.to_nat (zlen (zs_in (d_strm s))) + 2) (d_cfg s) (d_wrap s) (d_ls s) (d_strm s) Hw) as (To & Ti).
  apply (ot_strm_rb s _ K O A To Ti). reflexivity.
Qed.

(** ** The four functions' trips, loops and tail *)

Definition StepOT (a : DSt) (r : DsStep) : Prop :=
  match r with DsCont s => OT a s | DsRet _ s => OT a s | DsBreak s => OT a s end.

Lemma stepot_trans : forall a b r, OT a b -> StepOT b r -> StepOT a r.
Proof. intros a b r H1 H2. destruct r; exact (ot_trans _ _ _ H1 H2). Qed.

Ltac ot_build :=
  repeat match goal with
  | |- OT _ (setD_ls _ _) => apply ot_setls
  | |- OT _ (setD_ts _ _) => apply ot_setts
  | |- OT _ (flush_block_only _ _) => apply ot_fbo
  | |- OT _ (flush_pending _) => apply ot_fp
  | |- OT _ (if _ then _ else _) => apply ot_ite
  | |- OT ?a ?a => apply ot_refl
  end.

Ltac stepot_go :=
  repeat match goal with
  | |- StepOT _ (if ?c then _ else _) => destruct c
  | |- StepOT _ (match flush_block ?k ?x with _ => _ end) =>
      let E := fresh "E" in
      destruct (flush_block k x) as [[? | ] ?] eqn:E; cbv beta iota; cbn [StepOT]; apply (ot_fb_of _ _ _ _ _ E)
  | |- StepOT _ (DsCont _) => cbn [StepOT]
  | |- StepOT _ (DsRet _ _) => cbn [StepOT]
  | |- StepOT _ (DsBreak _) => cbn [StepOT]
  end; ot_build.

Lemma ds_body_ot : forall f p0, StepOT p0 (ds_body f p0).
Proof. intros f p0. unfold ds_body. cbv zeta. stepot_go. Qed.
Lemma df_body_ot : forall f p0, StepOT p0 (df_body f p0).
Proof. intros f p0. unfold df_body. cbv zeta. stepot_go. Qed.
Lemma dr_body_ot : forall f p0, StepOT p0 (dr_body f p0).
Proof. intros f p0. unfold dr_body. cbv zeta. stepot_go. Qed.
Lemma dh_body_ot : forall f p0, StepOT p0 (dh_body f p0).
Proof. intros f p0. unfold dh_body. cbv zeta. stepot_go. Qed.

Lemma ds_step_ot : forall f s, 0 <= dg_w_size (d_cfg s) -> StepOT s (ds_step f s).
Proof.
  intros f s Hw. unfold ds_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply ot_fill; exact Hw|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)); [apply ot_fill; exact Hw|].
  exact (stepot_trans _ _ _ (ot_fill _ s Hw) (ds_body_ot f _)).
Qed.
Lemma df_step_ot : forall f s, 0 <= dg_w_size (d_cfg s) -> StepOT s (df_step f s).
Proof.
  intros f s Hw. unfold df_step.
  destruct ((ds_need s) && (ds_need (ds_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply ot_fill; exact Hw|].
  destruct ((ds_need s) && (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0)); [apply ot_fill; exact Hw|].
  exact (stepot_trans _ _ _ (ot_fill _ s Hw) (df_body_ot f _)).
Qed.
Lemma dr_step_ot : forall f s, 0 <= dg_w_size (d_cfg s) -> StepOT s (dr_step f s).
Proof.
  intros f s Hw. unfold dr_step.
  destruct ((dr_need s) && (dr_need (dr_fill s)) && (Z.eqb f Z_NO_FLUSH)); [apply ot_fill; exact Hw|].
  destruct ((dr_need s) && (Z.eqb (ls_lookahead (d_ls (dr_fill s))) 0)); [apply ot_fill; exact Hw|].
  exact (stepot_trans _ _ _ (ot_fill _ s Hw) (dr_body_ot f _)).
Qed.
Lemma dh_step_ot : forall f s, 0 <= dg_w_size (d_cfg s) -> StepOT s (dh_step f s).
Proof.
  intros f s Hw. unfold dh_step.
  destruct ((dh_need s) && (dh_need (dh_fill s))); [destruct (Z.eqb f Z_NO_FLUSH); apply ot_fill; exact Hw|].
  exact (stepot_trans _ _ _ (ot_fill _ s Hw) (dh_body_ot f _)).
Qed.

Lemma ds_loop_ot : forall n f s o s', 0 <= dg_w_size (d_cfg s) -> ds_loop n f s = (o, s') -> OT s s'.
Proof.
  induction n as [|n IH]; intros f s o s' Hw E; cbn [ds_loop] in E; [injection E as _ <-; apply ot_refl|].
  pose proof (ds_step_ot f s Hw) as H. pose proof (RtParamsFacts.cf_ds_step f s) as Cf.
  destruct (ds_step f s) as [s1| bs s1| s1]; cbn [RtParamsFacts.rp_st] in Cf.
  - exact (ot_trans _ _ _ H (IH _ _ _ _ ltac:(rewrite Cf; exact Hw) E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.
Lemma df_loop_ot : forall n f s o s', 0 <= dg_w_size (d_cfg s) -> df_loop n f s = (o, s') -> OT s s'.
Proof.
  induction n as [|n IH]; intros f s o s' Hw E; cbn [df_loop] in E; [injection E as _ <-; apply ot_refl|].
  pose proof (df_step_ot f s Hw) as H. pose proof (RtParamsFacts.cf_df_step f s) as Cf.
  destruct (df_step f s) as [s1| bs s1| s1]; cbn [RtParamsFacts.rp_st] in Cf.
  - exact (ot_trans _ _ _ H (IH _ _ _ _ ltac:(rewrite Cf; exact Hw) E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.
Lemma dr_loop_ot : forall n f s o s', 0 <= dg_w_size (d_cfg s) -> dr_loop n f s = (o, s') -> OT s s'.
Proof.
  induction n as [|n IH]; intros f s o s' Hw E; cbn [dr_loop] in E; [injection E as _ <-; apply ot_refl|].
  pose proof (dr_step_ot f s Hw) as H. pose proof (RtParamsFacts.cf_dr_step f s) as Cf.
  destruct (dr_step f s) as [s1| bs s1| s1]; cbn [RtParamsFacts.rp_st] in Cf.
  - exact (ot_trans _ _ _ H (IH _ _ _ _ ltac:(rewrite Cf; exact Hw) E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.
Lemma dh_loop_ot : forall n f s o s', 0 <= dg_w_size (d_cfg s) -> dh_loop n f s = (o, s') -> OT s s'.
Proof.
  induction n as [|n IH]; intros f s o s' Hw E; cbn [dh_loop] in E; [injection E as _ <-; apply ot_refl|].
  pose proof (dh_step_ot f s Hw) as H. pose proof (RtParamsFacts.cf_dh_step f s) as Cf.
  destruct (dh_step f s) as [s1| bs s1| s1]; cbn [RtParamsFacts.rp_st] in Cf.
  - exact (ot_trans _ _ _ H (IH _ _ _ _ ltac:(rewrite Cf; exact Hw) E)).
  - injection E as _ <-. exact H.
  - injection E as _ <-. exact H.
Qed.

Lemma ds_tail_ot' : forall f e i s, OT s (snd (ds_tail f e i s)).
Proof.
  intros f e i s. unfold ds_tail. cbv zeta.
  repeat match goal with
  | |- OT _ (snd (if ?c then _ else _)) => destruct c
  | |- OT _ (snd (match flush_block ?k ?x with _ => _ end)) =>
      let E := fresh "E" in
      destruct (flush_block k x) as [[? | ] ?] eqn:E; cbv beta iota; cbn [snd]; apply (ot_fb_of _ _ _ _ _ E)
  | |- OT _ (snd (_, _)) => cbn [snd]
  end; ot_build.
Qed.

Lemma ds_tail_ot : forall f e i s bs s', ds_tail f e i s = (bs, s') -> OT s s'.
Proof. intros f e i s bs s' E. pose proof (ds_tail_ot' f e i s) as H. rewrite E in H. exact H. Qed.

Lemma deflate_slow_ot : forall f s bs s', 0 <= dg_w_size (d_cfg s) -> deflate_slow f s = (bs, s') -> OT s s'.
Proof.
  intros f s bs s' Hw E. unfold deflate_slow in E.
  destruct (ds_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (ds_loop_ot _ _ _ _ _ Hw El).
  - exact (ot_trans _ _ _ (ds_loop_ot _ _ _ _ _ Hw El) (ds_tail_ot _ _ _ _ _ _ E)).
Qed.
Lemma deflate_fast_ot : forall f s bs s', 0 <= dg_w_size (d_cfg s) -> deflate_fast f s = (bs, s') -> OT s s'.
Proof.
  intros f s bs s' Hw E. unfold deflate_fast in E.
  destruct (df_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (df_loop_ot _ _ _ _ _ Hw El).
  - exact (ot_trans _ _ _ (df_loop_ot _ _ _ _ _ Hw El) (ds_tail_ot _ _ _ _ _ _ E)).
Qed.
Lemma deflate_rle_ot : forall f s bs s', 0 <= dg_w_size (d_cfg s) -> deflate_rle f s = (bs, s') -> OT s s'.
Proof.
  intros f s bs s' Hw E. unfold deflate_rle in E.
  destruct (dr_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (dr_loop_ot _ _ _ _ _ Hw El).
  - exact (ot_trans _ _ _ (dr_loop_ot _ _ _ _ _ Hw El) (ds_tail_ot _ _ _ _ _ _ E)).
Qed.
Lemma deflate_huff_ot : forall f s bs s', 0 <= dg_w_size (d_cfg s) -> deflate_huff f s = (bs, s') -> OT s s'.
Proof.
  intros f s bs s' Hw E. unfold deflate_huff in E.
  destruct (dh_loop (ds_fuel s) f s) as [[b0|] s1] eqn:El.
  - injection E as _ <-. exact (dh_loop_ot _ _ _ _ _ Hw El).
  - exact (ot_trans _ _ _ (dh_loop_ot _ _ _ _ _ Hw El) (ds_tail_ot _ _ _ _ _ _ E)).
Qed.
