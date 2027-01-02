(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Fill — two RT facts the marker keep runs on (J2-M2, RT side;             ,           )

    1. FLUSH IRRELEVANCE.  The slow and fast trips read the flush only through [Z.eqb flush Z_NO_FLUSH] ([ds_body] /
       [df_body] never read it).  So at every flush other than Z_NO_FLUSH the trips and the loops ARE the Z_FINISH
       ones ([ds_step_flush], [ds_loop_flush], [df_step_flush], [df_loop_flush]), and SwLoop's [ds_loop_finish] /
       DfLoop's [df_loop_finish] serve the markers unchanged.

    2. A FILL RIGHT AFTER A FILL CHANGES NOTHING ([ds_fill_idem]).  If the first fill stopped short of
       MIN_LOOKAHEAD, the input is drained (SwDrain's [fw_loop_drain]); the first fill's last trip already ran the
       slide test, so [strstart] is below the slide point ([fw_loop_ss]); and the high-water bump is idempotent
       ([fw_highwater_idem]).  Hence a trip from a state equals the trip from its fill ([ds_step_fill],
       [df_step_fill]), and so do the loops ([ds_loop_fill], [df_loop_fill]).  This is what lets a call that starts
       with inserts parked (M2Pend's [DsInvP]) run SwPend's [fill_pend] first and then the plain walk.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwDrain.
Local Open Scope Z_scope.

Local Ltac lsimp :=
  cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen
       ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead
       ls_prevlen ls_insert ls_highwater ls_windowsize
       setL_window setL_prev setL_head setL_insh setL_blockstart
       setL_matchlen setL_prevmatch setL_matchavail setL_strstart
       setL_matchstart setL_lookahead setL_prevlen setL_insert
       setL_highwater setL_windowsize
       d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       fst snd].

(** ** 1. Flush irrelevance *)

Lemma ds_step_flush : forall f s, f <> Z_NO_FLUSH -> ds_step f s = ds_step Z_FINISH s.
Proof.
  intros f s Hf. unfold ds_step.
  replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  reflexivity.
Qed.

Lemma df_step_flush : forall f s, f <> Z_NO_FLUSH -> df_step f s = df_step Z_FINISH s.
Proof.
  intros f s Hf. unfold df_step.
  replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  reflexivity.
Qed.

Lemma ds_loop_flush : forall n f s, f <> Z_NO_FLUSH -> ds_loop n f s = ds_loop n Z_FINISH s.
Proof.
  induction n as [|n IH]; intros f s Hf; cbn [ds_loop]; [reflexivity|].
  rewrite (ds_step_flush f s Hf).
  destruct (ds_step Z_FINISH s) as [s'|bs s'|s']; [apply IH; exact Hf | reflexivity | reflexivity].
Qed.

Lemma df_loop_flush : forall n f s, f <> Z_NO_FLUSH -> df_loop n f s = df_loop n Z_FINISH s.
Proof.
  induction n as [|n IH]; intros f s Hf; cbn [df_loop]; [reflexivity|].
  rewrite (df_step_flush f s Hf).
  destruct (df_step Z_FINISH s) as [s'|bs s'|s']; [apply IH; exact Hf | reflexivity | reflexivity].
Qed.

(** ** 2. The high-water bump is idempotent *)

Lemma fw_highwater_noop : forall l,
  ls_windowsize l <= ls_highwater l \/ ls_strstart l + ls_lookahead l + WIN_INIT <= ls_highwater l ->
  fw_highwater l = l.
Proof.
  intros l H. assert (Hwi : WIN_INIT = 258) by reflexivity.
  unfold fw_highwater. cbv zeta.
  destruct (Z.ltb_spec (ls_highwater l) (ls_windowsize l)); [|reflexivity].
  destruct (Z.ltb_spec (ls_highwater l) (ls_strstart l + ls_lookahead l)); [lia|].
  destruct (Z.ltb_spec (ls_highwater l) (ls_strstart l + ls_lookahead l + WIN_INIT)); [lia | reflexivity].
Qed.

Lemma fw_highwater_post : forall l, ls_strstart l + ls_lookahead l <= ls_windowsize l ->
  ls_windowsize (fw_highwater l) <= ls_highwater (fw_highwater l)
  \/ ls_strstart (fw_highwater l) + ls_lookahead (fw_highwater l) + WIN_INIT <= ls_highwater (fw_highwater l).
Proof.
  intros l Hroom. assert (Hwi : WIN_INIT = 258) by reflexivity.
  unfold fw_highwater. cbv zeta.
  repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end; lsimp; lia.
Qed.

Lemma fw_highwater_idem : forall l, ls_strstart l + ls_lookahead l <= ls_windowsize l ->
  fw_highwater (fw_highwater l) = fw_highwater l.
Proof. intros l Hroom. apply fw_highwater_noop. exact (fw_highwater_post l Hroom). Qed.

Lemma fw_highwater_ls : forall l,
  ls_strstart (fw_highwater l) = ls_strstart l /\ ls_lookahead (fw_highwater l) = ls_lookahead l
  /\ ls_windowsize (fw_highwater l) = ls_windowsize l.
Proof.
  intros l. unfold fw_highwater. cbv zeta.
  repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb a b) end;
    exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

(** ** 3. After a fill, [strstart] is below the slide point *)

Lemma fwp_pre_ss : forall g l, 0 < dg_max_dist g -> dg_max_dist g < dg_w_size g ->
  ls_strstart l <= 2 * dg_w_size g ->
  ls_strstart (fst (fwp_pre g l)) < dg_w_size g + dg_max_dist g.
Proof.
  intros g l H1 H2 Hss. unfold fwp_pre. cbv zeta.
  destruct (Z.leb_spec (dg_w_size g + dg_max_dist g) (ls_strstart l)); cbn [fst].
  - unfold fwp_slide, slide_hash. cbv zeta.
    destruct (Z.ltb _ _); lsimp; lia.
  - lia.
Qed.

Lemma fw_step_ss : forall g wrap l st, GeomOk g -> ls_strstart l <= 2 * dg_w_size g ->
  ls_strstart (snd (fst (fw_step g wrap l st))) < dg_w_size g + dg_max_dist g.
Proof.
  intros g wrap l st Hg Hss. pose proof (go_ws_lo _ Hg). pose proof (go_maxd _ Hg).
  rewrite fw_step_shape. destruct (Z.eqb (zlen (zs_in st)) 0); cbn [fst snd].
  - apply fwp_pre_ss; lia.
  - destruct (fw_seed_frame g (fwp_blit (fst (read_buf wrap (snd (fwp_pre g l)) st)) (fst (fwp_pre g l))))
      as (_ & Ess & _).
    rewrite Ess. unfold fwp_blit. lsimp. apply fwp_pre_ss; lia.
Qed.

Lemma fw_loop_ss : forall fuel g wrap l st, GeomOk g -> ls_strstart l <= 2 * dg_w_size g -> (0 < fuel)%nat ->
  ls_strstart (fst (fw_loop fuel g wrap l st)) < dg_w_size g + dg_max_dist g.
Proof.
  induction fuel as [|f IH]; intros g wrap l st Hg Hss Hf; [lia|].
  pose proof (go_ws_lo _ Hg). pose proof (go_maxd _ Hg).
  cbn [fw_loop].
  pose proof (fw_step_ss g wrap l st Hg Hss) as H1.
  destruct (fw_step g wrap l st) as [[brk l1] st1] eqn:E. cbn [fst snd] in H1.
  destruct brk; [cbn [fst]; exact H1|].
  destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD) && negb (Z.eqb (zlen (zs_in st1)) 0));
    [|cbn [fst]; exact H1].
  destruct f as [|f']; [cbn [fw_loop fst]; exact H1|].
  apply IH; [exact Hg | lia | lia].
Qed.

Lemma fw_loop_empty : forall fuel g wrap l st, GeomOk g -> zs_in st = [] ->
  ls_strstart l < dg_w_size g + dg_max_dist g -> (0 < fuel)%nat ->
  fw_loop fuel g wrap l st = (l, st).
Proof.
  intros [|f] g wrap l st Hg Hin Hss Hf; [lia|].
  cbn [fw_loop]. rewrite fw_step_shape.
  replace (zlen (zs_in st)) with 0 by (rewrite Hin; reflexivity).
  cbn [Z.eqb fst snd].
  unfold fwp_pre. cbv zeta.
  destruct (Z.leb_spec (dg_w_size g + dg_max_dist g) (ls_strstart l)); [lia | reflexivity].
Qed.

(** ** 4. A fill right after a fill changes nothing *)

(** A fill from a drained state below the slide point, with the high-water mark already bumped, is the identity. *)
Lemma fill_if_noop : forall s, GeomOk (d_cfg s) -> zs_in (d_strm s) = [] ->
  ls_strstart (d_ls s) < dg_w_size (d_cfg s) + dg_max_dist (d_cfg s) ->
  (ls_windowsize (d_ls s) <= ls_highwater (d_ls s)
   \/ ls_strstart (d_ls s) + ls_lookahead (d_ls s) + WIN_INIT <= ls_highwater (d_ls s)) ->
  forall b, fill_if b s = s.
Proof.
  intros s Hg Hin Hss Hhw [|]; [|reflexivity].
  unfold fill_if, fill_window. cbv zeta.
  rewrite (fw_loop_empty _ (d_cfg s) (d_wrap s) (d_ls s) (d_strm s) Hg Hin Hss) by lia.
  cbn [fst snd]. rewrite (fw_highwater_noop _ Hhw).
  destruct s. reflexivity.
Qed.

Theorem ds_fill_idem : forall g slid s, GeomOk g -> d_cfg s = g ->
  WinInv g slid (d_ls s) (d_strm s) -> CkInv (d_wrap s) (d_strm s) ->
  ds_fill (ds_fill s) = ds_fill s.
Proof.
  intros g slid s Hg Ecfg HW HK.
  unfold ds_fill at 2 3.
  destruct (ds_need s) eqn:Eneed.
  2: { cbn [fill_if]. unfold ds_fill. rewrite Eneed. reflexivity. }
  set (sf := fill_if true s).
  set (fuel := (Z.to_nat (zlen (zs_in (d_strm s))) + 2)%nat).
  assert (Esf : sf = setD_strm (snd (fw_loop fuel g (d_wrap s) (d_ls s) (d_strm s)))
                       (setD_ls (fw_highwater (fst (fw_loop fuel g (d_wrap s) (d_ls s) (d_strm s)))) s))
    by (unfold sf, fill_if, fill_window, fuel; cbv zeta; rewrite Ecfg; reflexivity).
  destruct (fw_loop_pres fuel g (d_wrap s) (d_ls s) (d_strm s) slid Hg HW HK) as (slid1 & HP & HK1).
  pose proof (fw_loop_ss fuel g (d_wrap s) (d_ls s) (d_strm s) Hg
                ltac:(pose proof (wi_ss _ _ _ _ HW); pose proof (wi_la _ _ _ _ HW);
                      pose proof (wi_room _ _ _ _ HW); pose proof (wi_wsize _ _ _ _ HW); lia)
                ltac:(unfold fuel; lia)) as Hss1.
  assert (Hshort0 : ls_lookahead (d_ls s) < MIN_LOOKAHEAD)
    by (unfold ds_need in Eneed; apply Z.ltb_lt in Eneed; exact Eneed).
  assert (Hfuel0 : zlen (zs_in (d_strm s)) < Z.of_nat fuel)
    by (unfold fuel; pose proof (zlen_nonneg (zs_in (d_strm s))); lia).
  destruct (fw_loop fuel g (d_wrap s) (d_ls s) (d_strm s)) as [l1 st1] eqn:E1.
  pose proof (fw_loop_drain fuel g (d_wrap s) (d_ls s) (d_strm s) slid l1 st1 Hg HW HK Hshort0 Hfuel0 E1)
    as Hdrain.
  cbn [fst snd] in HP, Hss1, Esf.
  pose proof (sp_inv _ _ _ _ _ _ _ HP) as HW1.
  destruct (fw_highwater_ls l1) as (Ehs & Ehl & Ehw).
  assert (Esfl : d_ls sf = fw_highwater l1) by (rewrite Esf; reflexivity).
  assert (Esfs : d_strm sf = st1) by (rewrite Esf; reflexivity).
  assert (Esfc : d_cfg sf = g) by (rewrite Esf; exact Ecfg).
  unfold ds_fill. destruct (ds_need sf) eqn:Enf; [|reflexivity].
  apply fill_if_noop.
  - rewrite Esfc. exact Hg.
  - rewrite Esfs. apply Hdrain. unfold ds_need in Enf. rewrite Esfl, Ehl in Enf. apply Z.ltb_lt. exact Enf.
  - rewrite Esfl, Esfc, Ehs. exact Hss1.
  - rewrite Esfl. apply fw_highwater_post. exact (wi_room _ _ _ _ HW1).
Qed.

(** A trip from a state is the trip from its fill (the fill being idempotent). *)
Lemma ds_step_fill : forall f s, ds_fill (ds_fill s) = ds_fill s -> ds_step f s = ds_step f (ds_fill s).
Proof.
  intros f s Hid. unfold ds_step at 2. rewrite Hid.
  unfold ds_step.
  destruct (ds_need s) eqn:En.
  - destruct (ds_need (ds_fill s)) eqn:Enf.
    + reflexivity.
    + cbn [andb]. replace (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0) with false; [reflexivity|].
      unfold ds_need in Enf. apply Z.ltb_ge in Enf. symmetry. apply Z.eqb_neq. unfold MIN_LOOKAHEAD in Enf. lia.
  - assert (Ef : ds_fill s = s) by (unfold ds_fill; rewrite En; reflexivity).
    rewrite Ef, En. reflexivity.
Qed.

Lemma df_step_fill : forall f s, ds_fill (ds_fill s) = ds_fill s -> df_step f s = df_step f (ds_fill s).
Proof.
  intros f s Hid. unfold df_step at 2. rewrite Hid.
  unfold df_step.
  destruct (ds_need s) eqn:En.
  - destruct (ds_need (ds_fill s)) eqn:Enf.
    + reflexivity.
    + cbn [andb]. replace (Z.eqb (ls_lookahead (d_ls (ds_fill s))) 0) with false; [reflexivity|].
      unfold ds_need in Enf. apply Z.ltb_ge in Enf. symmetry. apply Z.eqb_neq. unfold MIN_LOOKAHEAD in Enf. lia.
  - assert (Ef : ds_fill s = s) by (unfold ds_fill; rewrite En; reflexivity).
    rewrite Ef, En. reflexivity.
Qed.

Lemma ds_loop_fill : forall n f s, ds_fill (ds_fill s) = ds_fill s ->
  ds_loop (S n) f s = ds_loop (S n) f (ds_fill s).
Proof. intros n f s Hid. cbn [ds_loop]. rewrite (ds_step_fill f s Hid). reflexivity. Qed.

Lemma df_loop_fill : forall n f s, ds_fill (ds_fill s) = ds_fill s ->
  df_loop (S n) f s = df_loop (S n) f (ds_fill s).
Proof. intros n f s Hid. cbn [df_loop]. rewrite (df_step_fill f s Hid). reflexivity. Qed.
