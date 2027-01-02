(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/Hf_safe.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(*              D3 port (                   ) of live GzDA/Hf_safe.v md5                                  onto rt292 *)
(** * GzDA.Hf_safe: huff_safe from the model (row 5b)

    [huff_safe_intro] gives [DA_Model.huff_safe], the premise of [Hf_stmt.deflate_huff_stmtg], from the kit's
    block-function precondition [RefDeflSafeI4.BFPRE] at dmode 1, as [RefDeflSafeL2.fast_bf_spec] gives
    [fast_safe]: the per-trip facts come from the kit's own deflate_huff safety proof ([RefDeflSafeL3]: the loop
    invariant [HTI], [huff_step], [huff_loop], [huff_tail]), read through [hf_body_huff] (its body is
    [deflate_huff_body]) and [fblk_flush_ok] (its flush-block obligation contains [flush_ok]).  The rewrites are
    fully instantiated: [rewrite huff_body_eq] on [hf_body s flush = deflate_huff_body s flush] sent the unifier
    into [hf_body] against [deflate_huff_body] (the same shape) past 2 minutes.  Every lia runs on a cleared
    context, as the kit's own proofs do. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hf_tally_lit : forall s1, hf_tally s1 = st_lit (set_match_length s1 0).
Proof. intros s1. reflexivity. Qed.

Lemma hf_bflush0 : forall s b, st_bflush0 s b = st_bflush s b.
Proof. intros s b. reflexivity. Qed.

Lemma hf_fill_hu : forall s flush, hf_fill s flush = hu_fill s flush.
Proof. intros s flush. reflexivity. Qed.

Lemma hf_body_huff : forall s flush, hf_body s flush = deflate_huff_body s flush.
Proof.
  intros s flush. rewrite (huff_body_eq s flush), (hf_body_eq2 flush s), (hf_fill_hu s flush).
  destruct (snd (hu_fill s flush)); [reflexivity|].
  rewrite (hf_tally_lit (fst (hu_fill s flush))). apply hf_bflush0.
Qed.

Lemma fblk_flush_ok : forall s last, fblk_ok fb_safe s last -> flush_ok s last.
Proof.
  intros s last F. unfold fblk_ok in F. unfold flush_ok. cbv zeta in F |- *.
  destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & G1 & G2 & H1 & H2 & H3 & H4 & _ & _).
  repeat (split; [assumption|]). assumption.
Qed.

Lemma trip_inv_sml : forall s, trip_inv s -> trip_inv (set_match_length s 0).
Proof. intros s [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17]. constructor; dsred; try assumption; lia. Qed.

Section HSAFE.
Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
Hypothesis HC0 : C0OK' c0.
Hypothesis HFB : FB_CALL.
Hypothesis WS0 : ds_w_size s0 = 32768.
Hypothesis HS0 : ds_hash_size s0 = 32768.

Lemma hsf_sizes : forall s, HTI c0 s0 s -> ds_w_size s = 32768 /\ ds_hash_size s = 32768.
Proof.
  intros s (_ & HK & _). destruct (KV_fields _ _ HK) as (Ews & Ehs & _). rewrite Ews, Ehs. split; assumption.
Qed.

Lemma hsf_trip : forall s, HTI c0 s0 s -> huff_trip_ok 32768 32768 s flush.
Proof.
  intros s HI.
  pose proof (HTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (hsf_sizes s HI) as [Ews Ehs].
  destruct (huff_step c0 s0 flush HC0 HFB s HI) as [(_ & Hfw & Htally) _].
  pose proof (hfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS.
  destruct FS as (HF1 & _ & _ & _ & Hnone & _).
  rewrite (hf_fill_hu s flush) in HF1, Hnone, Htally.
  assert (R0 : 0 <= ds_lookahead s <= 2 * 32768) by (clear - Hlook Hsl Hstr Ews; lia).
  assert (FW0 : ds_lookahead s = 0 -> fw_wf 32768 32768 s).
  { intros H0. destruct (Hfw H0) as (W & _). rewrite Ews, Ehs in W. exact W. }
  clear Hfw D XX V Sw Sh Sl Hma Hn Hsn Hse Hstr Hlook Hsl Hext.
  unfold huff_trip_ok. split; [exact R0|]. split; [exact FW0|]. clear R0 FW0.
  destruct (hu_fill s flush) as [X1 o]. cbn [fst snd] in HF1, Hnone, Htally |- *.
  pose proof (HTI_facts c0 s0 X1 HF1) as (D1 & XX1 & V1 & _ & _ & _ & _ & Hn1 & Hsn1 & _ & Hstr1 & Hlook1 & Hsl1 & _).
  destruct (hsf_sizes X1 HF1) as [Ews1 _].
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

Lemma hsf_loop : forall fuel s, HTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> huff_loop_ok 32768 32768 fuel s flush.
Proof using c0 s0 flush HC0 HFB WS0 HS0.
  induction fuel as [|f IH]; intros s HI Hmz.
  { exfalso. pose proof (HTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V) as A. pose proof (df_look _ D) as B.
    unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. clear - Hmz A B. lia. }
  rewrite huff_loop_ok_S. split; [exact (hsf_trip s HI)|].
  destruct (huff_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite (hf_body_huff s flush) in HC.
  destruct (snd (deflate_huff_body s flush)); [|exact I|exact I].
  destruct HC as [HI' Hm']. apply IH; [exact HI'| clear - Hmz Hm'; lia].
Qed.

Lemma hsf_tail : forall s, HTI c0 s0 s -> ds_lookahead s = 0 -> hr_tail_ok 32768 s flush.
Proof using c0 s0 flush HC0 HFB WS0 HS0.
  intros s HI Hl0.
  pose proof (HTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (hsf_sizes s HI) as [Ews Ehs].
  destruct (huff_tail c0 s0 flush HC0 HFB s HI Hl0) as [T _]. unfold tail0_ok in T. cbv zeta in T. destruct T as (_ & T1 & T0).
  unfold hr_tail_ok. split; [clear - Hstr Hsl Hlook Ews; lia|]. split; [clear - Hsn Hn Sl; lia|]. split.
  - intros HF4. exact (fblk_flush_ok _ _ (T1 HF4)).
  - intros NF NS. exact (fblk_flush_ok _ _ (T0 NF NS)).
Qed.
End HSAFE.

Theorem huff_safe_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 1 ->
  ds_w_size s = 32768 -> ds_hash_size s = 32768 -> huff_safe s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm WS HS.
  assert (HF : HTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s).
  { unfold lz_meas. pose proof (df_look _ D) as A. pose proof (sv_ain _ _ V) as B. clear - A B. lia. }
  pose proof (lz_fuel_meas s Hmz) as Hfuel.
  unfold huff_safe. rewrite WS, HS.
  split; [exact (dwf_DWF s D (SV_aout c0 s (c0'_ok _ HC0) V))|].
  split; [exact (hsf_loop c0 s flush HC0 FB_CALL_ok WS HS (lz_fuel s) s HF Hfuel)|].
  destruct (huff_loop c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF Hfuel) as [_ HR].
  destruct (snd (deflate_huff_loop (lz_fuel s) s flush)); [exact I|].
  destruct HR as [HF' Hl']. exact (hsf_tail c0 s flush HC0 FB_CALL_ok WS HS _ HF' Hl').
Qed.
