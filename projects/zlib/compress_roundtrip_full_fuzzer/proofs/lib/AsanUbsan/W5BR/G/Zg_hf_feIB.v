(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_hf_feIB.v md5                                  *)
(*              (       , BOBb G4 closure;                                (BOBb->BOBB, BOa->BOA, BOBgzDAB->BOBGzDAB), then        's                        and                        (map r2)): W5B/BOBB/Zg_hf_feIB.v from live:BOBB/Zg_hf_feIB.v, source md5                                 , live =                          *)
(* B.Zg_hf_feIB (            , family A,           ): GzUW/UW_Hf_feI at the both image (origin           ), huff_fe from GzDAB.DAB_Fe, the plain GzDA.Hf_model / Hf_safe for UW_Hf_model / UW_Hf_safe *)
(** * GzUW.UW_Hf_feI — [DAB_Fe.huff_fe] from the model (U-B2 row 15, port-design-2,           )

    [huff_fe_intro] gives deflate_huff's flush-site facts [huff_fe] from the kit's block-function precondition
    [RefDeflSafeI4.BFPRE] at dmode 1, beside [Hf_safe.huff_safe_intro]: on the kit's loop invariant
    [RefDeflSafeL3.HTI], the in-loop flush state is [htrip_end]'s (its [fb_entry s7 0] conjunct, after
    [hfill_stage] and [htally_stage]), and the tail's state after insert = 0 meets [RefDeflSafeLF.DC_fb_entry], as
    [RefDeflSafeL3.huff_tail] uses it. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.SendModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.ZIface ubsan_halts.Z.DeflateState
  ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe
  ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6 ubsan_halts.Z.RefDeflSafeFB
  ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeL3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Hf_model Core.GzDA.Hf_safe.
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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section HFE.
Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
Hypothesis HC0 : C0OK' c0.

Lemma hfe_trip : forall s, HTI c0 s0 s -> htrip_fe s flush.
Proof.
  intros s HI. unfold htrip_fe.
  pose proof (hfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS.
  destruct FS as (HF1 & _ & _ & _ & Hnone & _).
  rewrite (hf_fill_hu s flush) in HF1, Hnone.
  intros EN. cbv zeta. intros _.
  pose proof (Hnone EN) as Hl1.
  pose proof (htally_stage c0 s0 (fst (hu_fill s flush)) HF1 Hl1) as TS. cbv zeta in TS. destruct TS as [TR _].
  pose proof (htrip_end c0 s0 HC0 _ _ HF1 Hl1 TR) as TE.
  rewrite (hf_tally_lit (fst (hu_fill s flush))) in TE.
  destruct TE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE & _). exact FE.
Qed.

Lemma hfe_loop : forall fuel s, HTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> hloop_fe fuel s flush.
Proof using c0 s0 flush HC0.
  induction fuel as [|f IH]; intros s HI Hmz; [exact I|].
  rewrite hloop_fe_S. split; [exact (hfe_trip s HI)|].
  destruct (huff_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. rewrite (hf_body_huff s flush) in HC.
  destruct (snd (deflate_huff_body s flush)); [|exact I|exact I].
  destruct HC as [HI' Hm']. apply IH; [exact HI'| clear - Hmz Hm'; lia].
Qed.

Lemma hfe_tail1 : forall s, HTI c0 s0 s -> ds_lookahead s = 0 -> htail_fe1 s flush.
Proof.
  intros s HI Hl0.
  pose proof HI as (HDC & HK & Hp & Hm & Hst & Ho).
  pose proof (HTI_facts c0 s0 s HI) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (DD_set_insert s 0 D X ltac:(clear - Hstr; lia) ltac:(clear - Sw; lia)) as [Dst Xst].
  assert (Vst : SV c0 (set_insert s 0)) by (apply (SV_strm c0 s (set_insert s 0) eq_refl V)).
  assert (DCst : DC c0 (set_insert s 0)) by (exact (conj (conj Dst Xst) Vst)).
  assert (Hpst : ds_pending (set_insert s 0) = 0) by (exact Hp).
  assert (Hmst : dmode (set_insert s 0) = 1) by (exact Hm).
  assert (FE : forall last, 0 <= last <= 1 -> fb_entry (set_insert s 0) last).
  { intros last Hlast. exact (DC_fb_entry c0 (set_insert s 0) last (c0'_ok _ HC0) DCst Hpst ltac:(rewrite Hmst; lia) Hlast). }
  split; [intros _; apply FE; lia | intros _ _; apply FE; lia].
Qed.

Lemma hfe_tail : forall fuel s, HTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> htail_fe flush fuel s.
Proof using c0 s0 flush HC0.
  intros fuel s HI Hmz. unfold htail_fe.
  destruct (huff_loop c0 s0 flush HC0 FB_CALL_ok fuel s HI Hmz) as [_ HR].
  destruct (snd (deflate_huff_loop fuel s flush)); [exact I|].
  destruct HR as [HF' Hl']. exact (hfe_tail1 _ HF' Hl').
Qed.
End HFE.

(** The statement premise [huff_fe] from the block-function precondition (the path side's [huff_safe_intro] twin) *)
Theorem huff_fe_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 1 -> huff_fe s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : HTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s).
  { unfold lz_meas. pose proof (df_look _ D) as A. pose proof (sv_ain _ _ V) as B. clear - A B. lia. }
  pose proof (lz_fuel_meas s Hmz) as Hfuel.
  split; [exact (hfe_loop c0 s flush HC0 (lz_fuel s) s HF Hfuel) | exact (hfe_tail c0 s flush HC0 (lz_fuel s) s HF Hfuel)].
Qed.
