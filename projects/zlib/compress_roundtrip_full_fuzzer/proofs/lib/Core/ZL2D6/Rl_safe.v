(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/Rl_safe.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(*              D3 port (                     ) of live GzDA/Rl_safe.v md5                                  onto rt292 *)
(** * GzDA.Rl_safe: rle_safe from the model (row 6b)

    [rle_safe_intro] gives [DA_Model.rle_safe], the premise of [Rl_stmt.deflate_rle_stmtg], from the kit's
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
  ubsan_halts.Z.RefDeflSafeL3 ubsan_halts.Z.RefDeflSafeL4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_safe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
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
Hypothesis HC0 : C0OK' c0.
Hypothesis HFB : FB_CALL.
Hypothesis WS0 : ds_w_size s0 = 32768.
Hypothesis HS0 : ds_hash_size s0 = 32768.

Lemma rsf_sizes : forall s, RTI c0 s0 s -> ds_w_size s = 32768 /\ ds_hash_size s = 32768.
Proof.
  intros s (_ & HK & _). destruct (KV_fields _ _ HK) as (Ews & Ehs & _). rewrite Ews, Ehs. split; assumption.
Qed.

Lemma rsf_trip : forall s, RTI c0 s0 s -> rle_trip_ok 32768 32768 s flush.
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
  assert (R0 : 0 <= ds_lookahead s <= 2 * 32768) by (clear - Hlook Hsl Hstr Ews; lia).
  assert (FW0 : ds_lookahead s <= MAX_MATCH -> fw_wf 32768 32768 s).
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

Lemma rsf_loop : forall fuel s, RTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> rle_loop_ok 32768 32768 fuel s flush.
Proof using c0 s0 flush HC0 HFB WS0 HS0.
  induction fuel as [|f IH]; intros s HI Hmz.
  { exfalso. pose proof (RTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V) as A. pose proof (df_look _ D) as B.
    unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. clear - Hmz A B. lia. }
  rewrite (rle_loop_ok_S 32768 32768 f s flush). split; [exact (rsf_trip s HI)|].
  destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
  destruct (snd (deflate_rle_body s flush)); [|exact I|exact I].
  destruct HC as [HI' Hm']. apply IH; [exact HI'| clear - Hmz Hm'; lia].
Qed.

Lemma rsf_tail : forall s, RTI c0 s0 s -> ds_lookahead s = 0 -> hr_tail_ok 32768 s flush.
Proof using c0 s0 flush HC0 HFB WS0 HS0.
  intros s HI Hl0.
  pose proof (RTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (rsf_sizes s HI) as [Ews Ehs].
  destruct (RefDeflSafeL4.rle_tail c0 s0 flush HC0 HFB s HI Hl0) as [T _]. unfold tail0_ok in T. cbv zeta in T.
  destruct T as (_ & T1 & T0).
  unfold hr_tail_ok. split; [clear - Hstr Hsl Hlook Ews; lia|]. split; [clear - Hsn Hn Sl; lia|]. split.
  - intros HF4. exact (fblk_flush_ok _ _ (T1 HF4)).
  - intros NF NS. exact (fblk_flush_ok _ _ (T0 NF NS)).
Qed.
End RSAFE.

Theorem rle_safe_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 2 ->
  ds_w_size s = 32768 -> ds_hash_size s = 32768 -> rle_safe s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm WS HS.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s).
  { unfold lz_meas. pose proof (df_look _ D) as A. pose proof (sv_ain _ _ V) as B. clear - A B. lia. }
  pose proof (lz_fuel_meas s Hmz) as Hfuel.
  unfold rle_safe. rewrite WS, HS.
  split; [exact (dwf_DWF s D (SV_aout c0 s (c0'_ok _ HC0) V))|].
  split; [exact (rsf_loop c0 s flush HC0 FB_CALL_ok WS HS (lz_fuel s) s HF Hfuel)|].
  destruct (RefDeflSafeL4.rle_loop c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF Hfuel) as [_ HR].
  destruct (snd (deflate_rle_loop (lz_fuel s) s flush)); [exact I|].
  destruct HR as [HF' Hl']. exact (rsf_tail c0 s flush HC0 FB_CALL_ok WS HS _ HF' Hl').
Qed.
