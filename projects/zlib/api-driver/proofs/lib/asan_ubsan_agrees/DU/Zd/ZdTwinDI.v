(*              (Part D, the deflate top, F0b,           ): the run invariant of a TWIN. A twin s2 of s1 (DREL) agrees
   with s1 on every scalar (dcoreq), on the arrays' lengths and on the regions the code reads (head, the window below
   high_water, the pending and sym regions, the tree frequencies, prev along the hash chains). With its own cells in
   range (cty, which ZdNormT.normT gives) and its two match pointers in range, it has s1's run invariant: dinv_twin,
   dcfg_twin, DI_twin. Model level (image free): U and P alike. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateDeq Trees
  Deflate DeflateInvHash DeflateInvKeep DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqCore OverlayFBS.
Import ListNotations.
Local Open Scope Z_scope.

Lemma dcfg_twin : forall hb s1 s2, dcfg s1 -> DRELh hb s1 s2 -> dcfg s2.
Proof.
  intros hb s1 s2 C DR.
  pose proof (DeflateDeqCore.deflateStateCheck_rel hb s1 s2 DR) as CK.
  pose proof DR as DR0. unfold DRELh, dcoreq in DR0.
  destruct DR0 as (CORE & _ & _ & (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp) & _).
  injection CORE as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27
    E28 E29 E30 E31 E32 E33 E34 E35 E36 E37 E38 E39 E40 E41 E42 E43 E44 E45.
  destruct C; constructor; unfold OverlayFBS.fbs_tree_lens, cfg_ok in *;
    rewrite ?CK, ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18,
      ?E19, ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E27, ?E28, ?E29, ?E30, ?E31, ?E32, ?E33, ?E34, ?E35, ?E36, ?E37,
      ?E38, ?E39, ?E40, ?E41, ?E42, ?E43, ?E44, ?E45, ?Lw, ?Lp, ?Lh, ?Lb, ?Llf, ?Lld, ?Ldf, ?Ldd, ?Lbf, ?Lbd, ?Lbc, ?Lhp,
      ?Ldp;
    assumption.
Qed.

Lemma dinv_twin : forall rm hb fz s1 s2, dinvR rm hb fz s1 -> DRELh hb s1 s2 -> cty s2 ->
  0 <= ds_match_start s2 < 2 ^ 32 -> 0 <= ds_prev_match s2 < 2 ^ 32 -> dinvR rm hb fz s2.
Proof.
  intros rm hb fz s1 s2 I DR CT MS2 PM2.
  pose proof DR as DR0. unfold DRELh, dcoreq in DR0.
  destruct DR0 as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
  injection CORE as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27
    E28 E29 E30 E31 E32 E33 E34 E35 E36 E37 E38 E39 E40 E41 E42 E43 E44 E45.
  destruct I as [T Istr Ilook Isl Iins Ibs Ibs0 Ihw Iih Ims Ipm Iml Ipl Ima Ima1 Imt Ifast Ifastpl Islow Islow1 Ihash
                 Isyms Iroom Ibv Ibb Ipend Ipout Ipop Ipo0 Ipobv Ilf Ilive Iinit Igz Ineg Ilk0 Isn0 Iinw Ifl Imas Ips].
  unfold fastpl_ok, slow1_ok, init_ok, lz_strat, dhashb in *.
  constructor; unfold fastpl_ok, slow1_ok, init_ok, lz_strat, dhashb;
    rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18,
      ?E19, ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E27, ?E28, ?E29, ?E30, ?E31, ?E32, ?E33, ?E34, ?E35, ?E36, ?E37,
      ?E38, ?E39, ?E40, ?E41, ?E42, ?E43, ?E44, ?E45;
    try assumption.
  (* left: di_slow, di_hash, di_syms (di_cty, di_ms, di_pm are CT, MS2, PM2) *)
  - (* di_slow *) intros a b c d. rewrite (MS (or_introl d)). exact (Islow a b c d).
  - (* di_hash *) intros L0. destruct (PRV L0) as (Ins & (H1 & H2 & H3) & PA). exists Ins.
    split; [exact H1|]. split.
    + intros h Hh. rewrite (HD h Hh). exact (H2 h Hh).
    + intros p Ip Lp. rewrite (PA p Ip Lp). exact (H3 p Ip Lp).
  - (* di_syms *) destruct Isyms as (sy & D & Cv). exists sy. split; [| exact Cv].
    destruct D as [Sn Sv Sd Sb Sl Sdd Sbb So Ss].
    constructor; rewrite ?E9, ?E30, ?E31, ?E33, ?E34; try assumption.
    + intros i d lc Hn. pose proof (Sb i d lc Hn) as (B0 & B1 & B2).
      assert (Hi : (i < length sy)%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      assert (L3 : 3 * Z.of_nat i + 2 < ds_sym_next s1) by (clear - Sn Hi; rewrite Sn; lia).
      unfold agree in SB. rewrite !SB by (clear - L3; lia). exact (conj B0 (conj B1 B2)).
    + intros c Hc. unfold Freq, tree_fc in *. rewrite (FL c Hc). exact (Sl c Hc).
    + intros j Hj. unfold Freq, tree_fc in *. rewrite (FD j Hj). exact (Sdd j Hj).
    + intros j Hj. unfold Freq, tree_fc in *. rewrite (FB j Hj). exact (Sbb j Hj).
Qed.

(** zin empties the input of both; they stay twins *)
Lemma DREL_zin : forall hb s1 s2, DRELh hb s1 s2 -> DRELh hb (zin s1) (zin s2).
Proof.
  intros hb s1 s2 DR.
  assert (ES : ds_strm s2 = ds_strm s1).
  { pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE. intros. assumption. }
  unfold zin. rewrite ES. exact (DeflateDeqCore.set_strm_relh hb s1 s2 _ DR).
Qed.

Lemma zin_ms : forall s, ds_match_start (zin s) = ds_match_start s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma zin_pm : forall s, ds_prev_match (zin s) = ds_prev_match s. Proof. intros s; destruct s; reflexivity. Qed.

(** DI of a twin with its cells and match pointers in range *)
Theorem DI_twin : forall s1 s2, DI s1 -> DREL s1 s2 -> cty (zin s2) ->
  0 <= ds_match_start s2 < 2 ^ 32 -> 0 <= ds_prev_match s2 < 2 ^ 32 -> DI s2.
Proof.
  intros s1 s2 [C I] DR CT MS2 PM2. split.
  - exact (dcfg_twin 0 s1 s2 C DR).
  - apply (dinv_twin 3 0 true (zin s1) (zin s2) I (DREL_zin 0 s1 s2 DR) CT); rewrite ?zin_ms, ?zin_pm; assumption.
Qed.
