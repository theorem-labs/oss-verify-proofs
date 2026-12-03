(** * Z.DeflateTaintHuffG — Z/DeflateTaintHuff over INVG / RELG / cvG / chainG (the junk layer at every
      deflateInit2 geometry;               ,           , r0; draft by                   , then hand-fixed).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)
(** * Z.DeflateTaintHuff — the taint relation through deflate_huff (gzio overlay, E0's DEFL_JUNK part J3;
    learnings-courier,           )

    The kit's DeflateTaintBlk relates deflate_fast for two states that agree on everything a junk choice cannot
    reach ([FRELG]).  This file does the same for deflate_huff (strategy Z_HUFFMAN_ONLY), on the kit's own huff
    stages ([RefDeflSafeL3]: [hf_fill], [hf_tally], [st_bflush0], and the trip invariant [HTI]):
    - [hf_fill_relG]: the fill stage (fill_window when the lookahead is empty) keeps [FRELG];
    - [huff_step_relG]: one loop body; [hf_tally] is the kit's literal step [st_lit] after match_length := 0;
    - [huff_loop_relG], [deflate_huff_relG]: the loop and the tail, as [deflate_fast_relG]. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import GeoZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBitsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintLzG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintTallyG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBlkG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma dmode1_levelG s : dmode s = 1 -> ds_level s <> 0.
Proof. unfold dmode. destruct (Z.eqb_spec (ds_level s) 0); [intros X; discriminate X|intros _; assumption]. Qed.

(** [hf_tally] is the kit's literal step after match_length := 0. *)
Lemma hf_tally_litG s : hf_tally s = st_lit (set_match_length s 0).
Proof. reflexivity. Qed.

Lemma FREL_set_match_length0G s1 s2 : FRELG s1 s2 -> FRELG (set_match_length s1 0) (set_match_length s2 0).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply relg_set_match_length; [exact R|unfold MIN_MATCH; intros; lia]|].
  unfold WHI, PBCG, SYMBG, HWIG in *. dsrG. repeat (split; [assumption|]). exact HH.
Qed.

Section HuffRel.
  Variable c0 : cstrm.
  Variable s01 : deflate_state.
  Variable s02 : deflate_state.
  Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis HFB : FB_CALL.
  Hypothesis HFBR : FLUSH_BLOCK_RELG.

  Lemma hf_fill_relG s1 s2 :
    FRELG s1 s2 -> INVG s1 -> INVG s2 -> ds_level s1 <> 0 ->
    snd (hf_fill s1 flush) = snd (hf_fill s2 flush)
    /\ FRELG (fst (hf_fill s1 flush)) (fst (hf_fill s2 flush))
    /\ INVG (fst (hf_fill s1 flush)) /\ INVG (fst (hf_fill s2 flush)).
  Proof.
    intros FR I1 I2 Hlv. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    unfold hf_fill. relg_fields R.
    destruct (Z.eqb_spec (ds_lookahead s1) 0) as [L|L].
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact FR|]. split; assumption. }
    pose proof (fill_window_relG _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (W' & C' & bnd' & HC' & HW' & Hb' & R').
    pose proof (fill_window_factsG s1 I1) as (I1' & Elv & Ebs & Hhw & Hmin & Gw).
    pose proof (fill_window_factsG s2 I2) as (I2' & _).
    pose proof (fwk_fill_windowG s1) as EK.
    pose proof (PBC_SYMB_transferG B _ _ EK HP HS) as [HP' HS'].
    cbv zeta.
    set (t1 := fill_window s1) in *. clearbody t1. set (t2 := fill_window s2) in *. clearbody t2.
    assert (FR' : FRELG t1 t2).
    { exists W', C', B, bnd', ms, pm. split; [exact R'|]. split; [exact HW'|]. split; [exact Hb'|]. split; [exact HP'|].
      split; [exact HS'|]. unfold HWIG. apply HWI4G_hw. rewrite (gw_wz _ _ Gw). exact Hmin. }
    relg_fields R'.
    destruct (ds_lookahead t1 =? 0); [destruct (flush =? Z_NO_FLUSH)|]; cbn [fst snd];
      (split; [reflexivity|]); (split; [exact FR'|]); split; assumption.
  Qed.

  Lemma huff_step_relG s1 s2 :
    HTI c0 s01 s1 -> HTI c0 s02 s2 -> FRELG s1 s2 -> INVG s1 -> INVG s2 ->
    snd (hf_body s1 flush) = snd (hf_body s2 flush)
    /\ FRELG (fst (hf_body s1 flush)) (fst (hf_body s2 flush))
    /\ INVG (fst (hf_body s1 flush)) /\ INVG (fst (hf_body s2 flush)).
  Proof.
    intros F1 F2 FR I1 I2.
    pose proof F1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & Ho1).
    pose proof (dmode1_levelG _ Hm1) as Hlv.
    pose proof (hf_fill_relG s1 s2 FR I1 I2 Hlv) as (Ee & FRa & Ia1 & Ia2).
    pose proof (hfill_stage c0 s01 flush HC0 s1 F1) as FS1. cbv zeta in FS1.
    destruct FS1 as (Fa1 & _ & _ & _ & Hnone1 & _).
    pose proof (hfill_stage c0 s02 flush HC0 s2 F2) as FS2. cbv zeta in FS2.
    destruct FS2 as (Fa2 & _ & _ & _ & Hnone2 & _).
    unfold hf_body.
    destruct (hf_fill s1 flush) as [a1 e1]. destruct (hf_fill s2 flush) as [a2 e2]. cbn [fst snd] in *. subst e2.
    destruct e1 as [o|].
    { cbn [fst snd]. split; [reflexivity|]. split; [exact FRa|]. split; assumption. }
    pose proof (Hnone1 eq_refl) as Hlk1. pose proof (Hnone2 eq_refl) as Hlk2.
    pose proof (htally_stage c0 s01 a1 Fa1 Hlk1) as TS1. cbv zeta in TS1. destruct TS1 as [TR1 Eb1].
    pose proof (htally_stage c0 s02 a2 Fa2 Hlk2) as TS2. cbv zeta in TS2. destruct TS2 as [TR2 Eb2].
    pose proof (htrip_end c0 s01 HC0 a1 (fst (hf_tally a1)) Fa1 Hlk1 TR1) as TE1.
    pose proof (htrip_end c0 s02 HC0 a2 (fst (hf_tally a2)) Fa2 Hlk2 TR2) as TE2.
    destruct TE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE1 & _).
    destruct TE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE2 & _).
    pose proof (FREL_set_match_length0G a1 a2 FRa) as FRb.
    pose proof (INVG_set_match_length a1 0 ltac:(lia) Ia1) as Ib1.
    pose proof (INVG_set_match_length a2 0 ltac:(lia) Ia2) as Ib2.
    pose proof FRb as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    pose proof (HTI_facts c0 s01 a1 Fa1) as (_ & _ & _ & _ & _ & _ & _ & Hn1 & Hsn1 & _).
    pose proof (st_lit_relG _ _ _ _ _ _ _ _ R Ib1 Ib2 HW Hb HP HS HH ltac:(dsrG; exact Hlk1) ltac:(dsrG; lia))
      as (Et & FRe & Ie1 & Ie2 & _).
    clear TR1 TR2 Eb1 Eb2. rewrite (hf_tally_litG a1), (hf_tally_litG a2). rewrite (hf_tally_litG a1) in FE1. rewrite (hf_tally_litG a2) in FE2.
    destruct (st_lit (set_match_length a1 0)) as [e1 bf]. destruct (st_lit (set_match_length a2 0)) as [e2 bf2].
    cbn [fst snd] in *. subst bf2.
    unfold st_bflush0. destruct bf.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact FRe|]. split; assumption. }
    pose proof (fe_diff _ _ FE1) as Hdiff.
    pose proof (flush_block_relG HFB HFBR e1 e2 0 FRe Ie1 Ie2 FE1 FE2 ltac:(lia)) as (Er & Ef1 & Ef2 & _).
    pose proof (flush_block_only_relG HFB HFBR e1 e2 0 FRe Ie1 Ie2 FE1 FE2 ltac:(lia)) as (FRf & If1 & If2 & _).
    destruct (flush_block e1 0) as [f1 r1]. destruct (flush_block e2 0) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
    destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
  Qed.

  Lemma huff_loop_relG fuel : forall s1 s2,
    HTI c0 s01 s1 -> HTI c0 s02 s2 -> FRELG s1 s2 -> INVG s1 -> INVG s2 -> lz_meas s1 < Z.of_nat fuel ->
    let r1 := deflate_huff_loop fuel s1 flush in let r2 := deflate_huff_loop fuel s2 flush in
    snd r1 = snd r2 /\ FRELG (fst r1) (fst r2) /\ INVG (fst r1) /\ INVG (fst r2)
    /\ (snd r1 = None -> HTI c0 s01 (fst r1) /\ HTI c0 s02 (fst r2) /\ ds_lookahead (fst r1) = 0).
  Proof.
    induction fuel as [|f IH]; intros s1 s2 F1 F2 FR I1 I2 Hmz; cbn [deflate_huff_loop].
    { exfalso. pose proof (HTI_facts c0 s01 s1 F1) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite (hf_body_eq s1 flush), (hf_body_eq s2 flush).
    pose proof (huff_step_relG s1 s2 F1 F2 FR I1 I2) as (Eo & FR' & I1' & I2').
    pose proof (huff_step c0 s01 flush HC0 HFB s1 F1) as [_ M1]. pose proof (huff_step c0 s02 flush HC0 HFB s2 F2) as [_ M2].
    destruct (hf_body s1 flush) as [t1 o1]. destruct (hf_body s2 flush) as [t2 o2]. cbn [fst snd] in *. subst o2.
    destruct o1 as [| |bs].
    - destruct M1 as [F1' Hm']. destruct M2 as [F2' _]. exact (IH t1 t2 F1' F2' FR' I1' I2' ltac:(lia)).
    - cbn [fst snd]. split; [reflexivity|]. split; [exact FR'|]. split; [exact I1'|]. split; [exact I2'|].
      intros _. split; [exact (proj1 M1)|]. split; [exact (proj1 M2)|exact (proj2 M1)].
    - cbn [fst snd]. split; [reflexivity|]. split; [exact FR'|]. split; [exact I1'|]. split; [exact I2'|].
      intros X; discriminate X.
  Qed.

  Lemma deflate_huff_relG :
    let s1 := s01 in let s2 := s02 in
    HTI c0 s1 s1 -> HTI c0 s2 s2 -> FRELG s1 s2 -> INVG s1 -> INVG s2 -> 0 <= flush <= 5 ->
    let r1 := deflate_huff s1 flush in let r2 := deflate_huff s2 flush in
    snd r1 = snd r2 /\ FRELG (fst r1) (fst r2) /\ INVG (fst r1) /\ INVG (fst r2).
  Proof using c0 s01 s02 flush HC0 HFB HFBR.
    cbv zeta. set (s1 := s01). set (s2 := s02). intros F1 F2 FR I1 I2 Hfl. unfold deflate_huff.
    pose proof (FREL_cleanG _ _ FR) as ECG.
    assert (Efuel : lz_fuel s2 = lz_fuel s1).
    { unfold lz_fuel. rewrite <- (clean_eq_fieldT ds_strm _ _ ECG ltac:(reflexivity)),
        <- (clean_eq_fieldT ds_lookahead _ _ ECG ltac:(reflexivity)). reflexivity. }
    rewrite Efuel.
    pose proof (HTI_facts c0 s01 s1 F1) as (D1 & X1 & V1 & _).
    assert (Hmz : lz_meas s1 < Z.of_nat (lz_fuel s1)).
    { apply lz_fuel_meas. unfold lz_meas. pose proof (df_look _ D1). pose proof (sv_ain _ _ V1). lia. }
    pose proof (huff_loop_relG (lz_fuel s1) s1 s2 F1 F2 FR I1 I2 Hmz) as (Er & FRr & J1 & J2 & Hn).
    destruct (deflate_huff_loop _ s1 flush) as [t1 r1]. destruct (deflate_huff_loop _ s2 flush) as [t2 r2].
    cbn [fst snd] in *. subst r2.
    destruct r1 as [bs|].
    { cbn [fst snd]. split; [reflexivity|]. split; [exact FRr|]. split; assumption. }
    destruct (Hn eq_refl) as (G1 & G2 & Hl0).
    pose proof (HTI_facts c0 s01 t1 G1) as (Dt1 & Xt1 & Vt1 & _).
    pose proof (HTI_facts c0 s02 t2 G2) as (Dt2 & Xt2 & Vt2 & _).
    pose proof G1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & _). pose proof G2 as (HDC2 & HK2 & Hp2 & Hm2 & Hst2 & _).
    pose proof (FREL_cleanG _ _ FRr) as ECt.
    pose proof (FREL_set_insertG t1 t2 0 FRr) as FRu.
    pose proof (INVG_set_insert t1 0 ltac:(pose proof (ig_ss t1 J1); lia) J1) as K1.
    pose proof (INVG_set_insert t2 0 ltac:(pose proof (ig_ss t2 J2); lia) J2) as K2.
    destruct (DD_set_insert t1 0 Dt1 Xt1 ltac:(pose proof (ig_ss t1 J1); lia) ltac:(pose proof (INVG_geo t1 J1); lia)) as [Du1 Xu1].
    destruct (DD_set_insert t2 0 Dt2 Xt2 ltac:(pose proof (ig_ss t2 J2); lia) ltac:(pose proof (INVG_geo t2 J2); lia)) as [Du2 Xu2].
    assert (DCu1 : DC c0 (set_insert t1 0)) by (split; [split; assumption|apply (SV_strm c0 t1); [reflexivity|exact Vt1]]).
    assert (DCu2 : DC c0 (set_insert t2 0)) by (split; [split; assumption|apply (SV_strm c0 t2); [reflexivity|exact Vt2]]).
    assert (FE : forall last, 0 <= last <= 1 -> fb_entry (set_insert t1 0) last /\ fb_entry (set_insert t2 0) last).
    { intros last Hl. split; (eapply DC_fb_entry; [exact (c0'_ok _ HC0)|eassumption|dsrG; assumption
                                                  |dsrG; unfold dmode in *; dsrG; congruence|exact Hl]). }
    set (u1 := set_insert t1 0) in *. set (u2 := set_insert t2 0) in *. clearbody u1 u2.
    unfold deflate_tail. pose proof (FREL_cleanG _ _ FRu) as ECu.
    destruct (Z.eqb_spec flush Z_FINISH).
    - destruct (FE 1 ltac:(lia)) as [FE1 FE2]. pose proof (fe_diff _ _ FE1).
      pose proof (flush_block_relG HFB HFBR u1 u2 1 FRu K1 K2 FE1 FE2 ltac:(lia)) as (Eb & Ef1 & Ef2 & _).
      pose proof (flush_block_only_relG HFB HFBR u1 u2 1 FRu K1 K2 FE1 FE2 ltac:(lia)) as (FRf & L1 & L2 & _).
      destruct (flush_block u1 1) as [f1 r1]. destruct (flush_block u2 1) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
      destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
    - rewrite <- (clean_eq_fieldT ds_sym_next _ _ ECu ltac:(reflexivity)).
      destruct (Z.eqb_spec (ds_sym_next u1) 0); cbn [negb].
      + cbn [fst snd]. split; [reflexivity|]. split; [exact FRu|]. split; assumption.
      + destruct (FE 0 ltac:(lia)) as [FE1 FE2]. pose proof (fe_diff _ _ FE1).
        pose proof (flush_block_relG HFB HFBR u1 u2 0 FRu K1 K2 FE1 FE2 ltac:(lia)) as (Eb & Ef1 & Ef2 & _).
        pose proof (flush_block_only_relG HFB HFBR u1 u2 0 FRu K1 K2 FE1 FE2 ltac:(lia)) as (FRf & L1 & L2 & _).
        destruct (flush_block u1 0) as [f1 r1]. destruct (flush_block u2 0) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
        destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
  Qed.
End HuffRel.
