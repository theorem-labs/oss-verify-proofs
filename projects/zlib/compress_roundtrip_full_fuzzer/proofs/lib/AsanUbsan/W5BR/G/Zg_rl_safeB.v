(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_rl_safeB.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_rl_safeB.v from live:BOBB/Zg_rl_safeB.v, source md5                                  *)
(* B.Zg_rl_safeB (            , family A,           ): GzUW/UW_Rl_safe at the both image (origin           ), rbs_ok / rfe_ok from GzDAB.DAB_Fe, the plain GzDA.Hf_safe / Rl_model for UW_Hf_safe / UW_Rl_model *)
(** * GzUW.UW_Rl_safe: rle_safe from the model (U-B2 row 15,               ,             the plain GzDA/Rl_safe
    with its GzDA imports made GzUW's: UW_Hf_safe, UW_Rl_model)

    [rle_safe_intro] gives [DA_Model.rle_safe], the premise of [DA_Stmt.deflate_rle_stmtg], from the kit's
    block-function precondition [RefDeflSafeI4.BFPRE] at dmode 2, as [Hf_safe.huff_safe_intro] gives
    [huff_safe]: the per-trip facts come from the kit's own deflate_rle safety proof ([RefDeflSafeL4]: the loop
    invariant [RTI], [rfill_stage], [rtally_stage], [rle_step], [rle_loop], [rle_tail]) with the closed
    [FB_CALL_ok].  [DA_Model]'s [rl_fill], [rl_scan] and [rl_tally] are [DeflateSafe]'s [rl_fill], [rl_run] and
    [rl_tally] by definition; the proofs move between them with instantiated rewrites ([rlfill_eq], [rlrun_eq],
    [rltally_eq]), and every lia runs on a cleared context, as in [Hf_safe]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.SendModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.ZIface ubsan_halts.Z.DeflateState
  ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe
  ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6 ubsan_halts.Z.RefDeflSafeFB
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeL2
  ubsan_halts.Z.RefDeflSafeL3 ubsan_halts.Z.RefDeflSafeL4 ubsan_halts.Z.RefDeflSafeLF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.DAB_Fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Hf_safe Core.GzDA.Rl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2D6.Rl_safeG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rlfill_eq : forall s flush, DeflateSafe.rl_fill s flush = rl_fill s flush.
Proof. intros s flush. reflexivity. Qed.

Lemma rlrun_eq : forall s, DeflateSafe.rl_run s = rl_scan s.
Proof. intros s. reflexivity. Qed.

Lemma rltally_eq : forall s, DeflateSafe.rl_tally s = rl_tally s.
Proof. intros s. reflexivity. Qed.

Lemma trip_inv_smlv : forall s v, trip_inv s -> 0 <= v <= 258 -> trip_inv (set_match_length s v).
Proof.
  intros s v [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17] Hv.
  constructor; dsred; try assumption; unfold MAX_MATCH in *; lia.
Qed.

Section RSAFE.
Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Context `{SZR : szR s0 wsG hsG lbG}.
Hypothesis HC0 : C0OK' c0.
Hypothesis HFB : FB_CALL.
Hypothesis WS0 : ds_w_size s0 = wsG.
Hypothesis HS0 : ds_hash_size s0 = hsG.

Lemma rsf_sizes : forall s, RTI c0 s0 s -> ds_w_size s = wsG /\ ds_hash_size s = hsG.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros s (_ & HK & _). destruct (KV_fields _ _ HK) as (Ews & Ehs & _). rewrite Ews, Ehs. split; assumption.
Qed.

Lemma rsf_trip : forall s, RTI c0 s0 s -> rle_trip_ok wsG hsG s flush.
Proof.
  intros s HI.
  pose proof (RTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (rsf_sizes s HI) as [Ews Ehs].
  destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [HT _].
  unfold rl_trip_ok in HT. destruct HT as (_ & Hfw & Htl).
  pose proof (rfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS.
  destruct FS as (HF1 & _ & _ & Ews1 & Hnone & _ & _ & _ & Hss1).
  rewrite (rlfill_eq s flush) in Htl, HF1, Ews1, Hnone, Hss1.
  rewrite Ews in Ews1, Hss1.
  assert (R0 : 0 <= ds_lookahead s <= 2 * wsG) by (clear - Hlook Hsl Hstr Ews; lia).
  assert (FW0 : ds_lookahead s <= MAX_MATCH -> fw_wf wsG hsG s).
  { intros H0. destruct (Hfw H0) as (W & _). rewrite Ews, Ehs in W. exact W. }
  clear Hfw D XX V Sw Sh Sl Hma Hn Hsn Hse Hstr Hlook Hsl Hext.
  unfold rle_trip_ok. split; [exact R0|]. split; [exact FW0|]. clear R0 FW0.
  destruct (rl_fill s flush) as [X1 o]. cbn [fst snd] in HF1, Ews1, Hnone, Hss1, Htl |- *.
  pose proof (RTI_facts c0 s0 X1 HF1) as (D1 & XX1 & V1 & _ & _ & _ & _ & Hn1 & Hsn1 & _ & Hstr1 & Hlook1 & Hsl1 & _).
  pose proof HF1 as (_ & _ & _ & Hm1 & _).
  split; [clear - Hlook1 Hsl1 Hstr1 Ews1; lia|].
  intros EN. cbv zeta.
  pose proof (Hnone EN) as Hl1.
  rewrite (rlrun_eq X1) in Htl.
  destruct (Htl EN) as [_ TOK]. unfold rl_tally_ok in TOK.
  destruct TOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HFB2).
  rewrite (rltally_eq (rl_scan X1)) in HFB2.
  pose proof (rtally_stage c0 s0 X1 HF1 Hl1) as TS. cbv zeta in TS.
  destruct TS as (_ & _ & Hml2 & Hml2' & (v & Erun)).
  rewrite (rlrun_eq X1) in Hml2, Hml2', Erun.
  assert (Hv : 0 <= v <= ds_lookahead X1 /\ v <= 258).
  { pose proof Hml2 as A. pose proof Hml2' as B. rewrite Erun in A, B.
    change (ds_match_length (set_match_length X1 v)) with v in A, B. unfold MAX_MATCH in B. clear - A B. lia. }
  pose proof (RefDeflSafeL2.cfg_ranges X1 D1 XX1 ltac:(rewrite Hm1; clear; lia)) as (_ & _ & Glz & _).
  assert (TI1 : trip_inv X1).
  { apply (trip_inv_intro X1 D1 (dx_insh _ XX1) ltac:(pose proof (dx_ml _ XX1) as R; unfold MAX_MATCH in R; exact R)
             ltac:(clear - Glz; lia) ltac:(clear - Hsn1 Hn1; lia) ltac:(clear - Hsn1 Hn1; lia));
      intros i; [apply (dx_tfc _ XX1 DeflateState.TL i) | apply (dx_tfc _ XX1 DeflateState.TD i)]. }
  split; [exact TI1|].
  split; [clear - Hl1 Hlook1 Hsl1 Hstr1 Ews1; lia|].
  split; [intros _ _; exact Hss1|].
  split; [rewrite Erun; apply (trip_inv_smlv X1 v TI1); clear - Hv; lia|].
  split.
  { rewrite Erun. change (ds_match_length (set_match_length X1 v)) with v.
    change (ds_lookahead (set_match_length X1 v)) with (ds_lookahead X1).
    change (ds_strstart (set_match_length X1 v)) with (ds_strstart X1).
    intros _. clear - Hv Hsl1 Ews1. lia. }
  intros B. exact (fblk_flush_ok _ _ (HFB2 B)).
Qed.

Lemma rsf_loop : forall fuel s, RTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> rle_loop_ok wsG hsG fuel s flush.
Proof.
  induction fuel as [|f IH]; intros s HI Hmz.
  { exfalso. pose proof (RTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V) as A. pose proof (df_look _ D) as B.
    unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. clear - Hmz A B. lia. }
  rewrite (rle_loop_ok_S wsG hsG f s flush). split; [exact (rsf_trip s HI)|].
  destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
  destruct (snd (deflate_rle_body s flush)); [|exact I|exact I].
  destruct HC as [HI' Hm']. apply IH; [exact HI'| clear - Hmz Hm'; lia].
Qed.

Lemma rsf_tail : forall s, RTI c0 s0 s -> ds_lookahead s = 0 -> hr_tail_ok wsG s flush.
Proof.
  intros s HI Hl0.
  pose proof (RTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (rsf_sizes s HI) as [Ews Ehs].
  destruct (RefDeflSafeL4.rle_tail c0 s0 flush HC0 HFB s HI Hl0) as [T _]. unfold tail0_ok in T. cbv zeta in T.
  destruct T as (_ & T1 & T0).
  unfold hr_tail_ok. split; [clear - Hstr Hsl Hlook Ews; lia|]. split; [clear - Hsn Hn Sl; lia|]. split.
  - intros HF4. exact (fblk_flush_ok _ _ (T1 HF4)).
  - intros NF NS. exact (fblk_flush_ok _ _ (T0 NF NS)).
Qed.

(** [DAB_Fe.rbs_ok] (                ): block_start in range at each trip's start and after its fill, from
    RTI's [0 <= strstart - block_start <= 258 * nsym] *)
Lemma rbs_rng_RTI : forall s, RTI c0 s0 s -> bs_rng s.
Proof.
  intros s HI.
  pose proof (RTI_facts c0 s0 s HI) as (_ & _ & _ & Sw & _ & Sl & _ & Hn & _ & _ & Hstr & Hlook & Hsl & Hext).
  unfold bs_rng. clear - Sw Sl Hn Hstr Hlook Hsl Hext. lia.
Qed.

Lemma rbs_of_RTI : forall fuel s, RTI c0 s0 s -> rbs_ok fuel s flush.
Proof using c0 s0 flush HC0 HFB.
  induction fuel as [|f IH]; intros s HI; [exact I|].
  cbn [rbs_ok]. split; [exact (rbs_rng_RTI s HI)|]. split.
  - pose proof (rfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS. destruct FS as (HF1 & _).
    rewrite (rlfill_eq s flush) in HF1. exact (rbs_rng_RTI _ HF1).
  - destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
    destruct (snd (deflate_rle_body s flush)); [|exact I|exact I].
    destruct HC as [HI' _]. apply IH. exact HI'.
Qed.

(** [DAB_Fe.rfe_ok] (                ): _tr_flush_block's entry facts, from [RefDeflSafeL4.rtrip_end]'s [fb_entry]
    conjunct at each trip's tally and from [RefDeflSafeLF.DC_fb_entry] at the tail (after insert = 0, as L4's
    [rle_tail]) *)
Lemma rfe_trip_RTI : forall s, RTI c0 s0 s -> rtrip_fe s flush.
Proof.
  intros s HI. unfold rtrip_fe. intros EN.
  pose proof (rfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS. destruct FS as (HF1 & _ & _ & _ & Hnone & _).
  rewrite (rlfill_eq s flush) in HF1, Hnone.
  pose proof (Hnone EN) as Hl1.
  pose proof (rtally_stage c0 s0 (fst (rl_fill s flush)) HF1 Hl1) as TS. cbv zeta in TS.
  destruct TS as ((adv & TR & Hadv & Hadv2) & _).
  pose proof (RefDeflSafeL4.rtrip_end c0 s0 HC0 _ _ adv HF1 Hl1 TR Hadv Hadv2) as TE.
  destruct TE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE & _).
  exact FE.
Qed.

Lemma rfe_tail_RTI : forall s, RTI c0 s0 s -> rtail_fe1 s flush.
Proof.
  intros s HI. pose proof HI as (HDC & HK & Hp & Hm & Hst & Ho).
  pose proof (RTI_facts c0 s0 s HI) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (DD_set_insert s 0 D X ltac:(clear - Hstr; lia) ltac:(clear - Sw; lia)) as [Dst Xst].
  assert (Vst : SV c0 (set_insert s 0)) by (apply (SV_strm c0 s (set_insert s 0) eq_refl V)).
  assert (DCst : DC c0 (set_insert s 0)) by (exact (conj (conj Dst Xst) Vst)).
  assert (Hpst : ds_pending (set_insert s 0) = 0) by (exact Hp).
  assert (Hmst : dmode (set_insert s 0) = 2) by (exact Hm).
  split; [intros _ | intros _ _];
    apply (DC_fb_entry c0 (set_insert s 0) _ (c0'_ok _ HC0) DCst Hpst ltac:(rewrite Hmst; lia)); lia.
Qed.

Lemma rfe_of_RTI : forall fuel s, RTI c0 s0 s -> rfe_ok fuel s flush.
Proof using c0 s0 flush HC0 HFB.
  induction fuel as [|f IH]; intros s HI; [exact I|].
  cbn [rfe_ok]. split; [exact (rfe_trip_RTI s HI)|].
  destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
  destruct (snd (deflate_rle_body s flush)).
  - destruct HC as [HI' _]. apply IH. exact HI'.
  - destruct HC as [HI' _]. exact (rfe_tail_RTI _ HI').
  - exact I.
Qed.
End RSAFE.

Theorem rle_safe_intro : forall {wsG hsG lbG : Z} c0 s flush, BFPRE c0 s flush -> dmode s = 2 ->
  ds_w_size s = wsG -> ds_hash_size s = hsG -> rle_safe s flush.
Proof.
  intros wsG hsG lbG c0 s flush PRE Hm _ _.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.Rl_safeG.rle_safe_introG c0 s flush PRE
    Hm).
Qed.

(** [DAB_Fe.deflate_rle_stmtg]'s [rbs_ok] premise from the same precondition (                ) *)
Theorem rbs_ok_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 2 -> rbs_ok (lz_fuel s) s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  exact (rbs_of_RTI c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF).
Qed.

(** [DAB_Fe.deflate_rle_stmtg]'s [rle_fe] premise (_tr_flush_block's entry facts) from the same precondition
    (                ) *)
Theorem rle_fe_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 2 -> rle_fe s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  exact (rfe_of_RTI c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF).
Qed.
