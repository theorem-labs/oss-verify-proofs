(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Hf_safeG: [DA_Model.huff_safe] from the model at EVERY geometry (                       ,            the
    G path half of D6, rt_deflate at every geometry).

    Live [ZL2D6.Hf_safe] (mine) proves [huff_safe_intro] under [ds_w_size s = 32768] and [ds_hash_size s = 32768].
    [huff_safe] itself is stated at the state's own sizes ([huff_loop_ok (ds_w_size ds) (ds_hash_size ds)],
    [hr_tail_ok (ds_w_size ds)]), and the kit's safety proof it reads ([RefDeflSafeL3]) is size-generic, so the
    pin is only the section's two hypotheses.  This file is Hf_safe's Section HSAFE with the window / hash size as
    the section variables [WS] / [HS] (every 32768 that meant w_size or hash_size, and 2 * 32768 = 2 * WS), and the
    intro with NO size premise: it instantiates WS / HS at the state's own sizes.  The helpers outside the section
    (hf_body_huff, fblk_flush_ok, trip_inv_sml) are reused from Hf_safe by Import.  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.SendModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.ZIface ubsan_halts.Z.DeflateState
  ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe
  ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6 ubsan_halts.Z.RefDeflSafeFB
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeL2
  ubsan_halts.Z.RefDeflSafeL3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_safe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section HSAFEG.
Variables (WS HS : Z) (c0 : cstrm) (s0 : deflate_state) (flush : Z).
Hypothesis HC0 : C0OK' c0.
Hypothesis HFB : FB_CALL.
Hypothesis WS0 : ds_w_size s0 = WS.
Hypothesis HS0 : ds_hash_size s0 = HS.

Lemma hsf_sizesG : forall s, HTI c0 s0 s -> ds_w_size s = WS /\ ds_hash_size s = HS.
Proof.
  intros s (_ & HK & _). destruct (KV_fields _ _ HK) as (Ews & Ehs & _). rewrite Ews, Ehs. split; assumption.
Qed.

Lemma hsf_tripG : forall s, HTI c0 s0 s -> huff_trip_ok WS HS s flush.
Proof.
  intros s HI.
  pose proof (HTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (hsf_sizesG s HI) as [Ews Ehs].
  destruct (huff_step c0 s0 flush HC0 HFB s HI) as [(_ & Hfw & Htally) _].
  pose proof (hfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS.
  destruct FS as (HF1 & _ & _ & _ & Hnone & _).
  rewrite (hf_fill_hu s flush) in HF1, Hnone, Htally.
  assert (R0 : 0 <= ds_lookahead s <= 2 * WS) by (clear - Hlook Hsl Hstr Ews; lia).
  assert (FW0 : ds_lookahead s = 0 -> fw_wf WS HS s).
  { intros H0. destruct (Hfw H0) as (W & _). rewrite Ews, Ehs in W. exact W. }
  clear Hfw D XX V Sw Sh Sl Hma Hn Hsn Hse Hstr Hlook Hsl Hext.
  unfold huff_trip_ok. split; [exact R0|]. split; [exact FW0|]. clear R0 FW0.
  destruct (hu_fill s flush) as [X1 o]. cbn [fst snd] in HF1, Hnone, Htally |- *.
  pose proof (HTI_facts c0 s0 X1 HF1) as (D1 & XX1 & V1 & _ & _ & _ & _ & Hn1 & Hsn1 & _ & Hstr1 & Hlook1 & Hsl1 & _).
  destruct (hsf_sizesG X1 HF1) as [Ews1 _].
  pose proof HF1 as (_ & _ & _ & Hm1 & _).
  split; [clear - Hlook1 Hsl1 Hstr1 Ews1; lia|].
  intros EN. cbv zeta.
  pose proof (Hnone EN) as Hl1.
  pose proof (Htally EN) as T1. unfold hf_tally_ok in T1. destruct T1 as (_ & _ & _ & _ & _ & _ & _ & _ & HFB1).
  rewrite (hf_tally_lit X1) in HFB1.
  pose proof (RefDeflSafeL2.cfg_ranges X1 D1 XX1 ltac:(rewrite Hm1; clear; lia)) as (_ & _ & Glz & _).
  assert (TI1 : trip_inv X1).
  { apply (trip_inv_intro X1 D1 (dx_insh _ XX1) ltac:(pose proof (dx_ml _ XX1) as R; unfold MAX_MATCH in R; exact R)
             ltac:(clear - Glz; lia) ltac:(clear - Hsn1 Hn1; lia) ltac:(clear - Hsn1 Hn1; lia));
      intros i; [apply (dx_tfc _ XX1 DeflateState.TL i) | apply (dx_tfc _ XX1 DeflateState.TD i)]. }
  split; [exact (trip_inv_sml X1 TI1)|].
  split; [change (ds_lookahead (set_match_length X1 0)) with (ds_lookahead X1); clear - Hl1 Hlook1 Hsl1 Hstr1 Ews1; lia|].
  intros B. exact (fblk_flush_ok _ _ (HFB1 B)).
Qed.

Lemma hsf_loopG : forall fuel s, HTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> huff_loop_ok WS HS fuel s flush.
Proof using WS HS c0 s0 flush HC0 HFB WS0 HS0.
  induction fuel as [|f IH]; intros s HI Hmz.
  { exfalso. pose proof (HTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V) as A. pose proof (df_look _ D) as B.
    unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. clear - Hmz A B. lia. }
  rewrite huff_loop_ok_S. split; [exact (hsf_tripG s HI)|].
  destruct (huff_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite (hf_body_huff s flush) in HC.
  destruct (snd (deflate_huff_body s flush)); [|exact I|exact I].
  destruct HC as [HI' Hm']. apply IH; [exact HI'| clear - Hmz Hm'; lia].
Qed.

Lemma hsf_tailG : forall s, HTI c0 s0 s -> ds_lookahead s = 0 -> hr_tail_ok WS s flush.
Proof using WS HS c0 s0 flush HC0 HFB WS0 HS0.
  intros s HI Hl0.
  pose proof (HTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (hsf_sizesG s HI) as [Ews Ehs].
  destruct (huff_tail c0 s0 flush HC0 HFB s HI Hl0) as [T _]. unfold tail0_ok in T. cbv zeta in T. destruct T as (_ & T1 & T0).
  unfold hr_tail_ok. split; [clear - Hstr Hsl Hlook Ews; lia|]. split; [clear - Hsn Hn Sl; lia|]. split.
  - intros HF4. exact (fblk_flush_ok _ _ (T1 HF4)).
  - intros NF NS. exact (fblk_flush_ok _ _ (T0 NF NS)).
Qed.
End HSAFEG.

(** the intro with no size premise: [Hf_safe.huff_safe_intro] without [ds_w_size s = 32768] / [ds_hash_size s = 32768] *)
Theorem huff_safe_introG : forall c0 s flush, BFPRE c0 s flush -> dmode s = 1 -> huff_safe s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : HTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s).
  { unfold lz_meas. pose proof (df_look _ D) as A. pose proof (sv_ain _ _ V) as B. clear - A B. lia. }
  pose proof (lz_fuel_meas s Hmz) as Hfuel.
  unfold huff_safe.
  split; [exact (dwf_DWF s D (SV_aout c0 s (c0'_ok _ HC0) V))|].
  split; [exact (hsf_loopG (ds_w_size s) (ds_hash_size s) c0 s flush HC0 FB_CALL_ok eq_refl eq_refl (lz_fuel s) s HF Hfuel)|].
  destruct (huff_loop c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF Hfuel) as [_ HR].
  destruct (snd (deflate_huff_loop (lz_fuel s) s flush)); [exact I|].
  destruct HR as [HF' Hl']. exact (hsf_tailG (ds_w_size s) (ds_hash_size s) c0 s flush HC0 FB_CALL_ok eq_refl eq_refl _ HF' Hl').
Qed.
