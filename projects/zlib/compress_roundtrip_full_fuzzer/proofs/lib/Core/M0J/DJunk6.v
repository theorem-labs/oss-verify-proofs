(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DJunk6 — M0 deflate (              ,           , NEW): the fresh-junk relation [DJR6] at EVERY wrapper.

    M0J.DJunkW's [DJRw] (zlib only) with [M0J.Dinv6.dinvq6] (            's D6 pattern [PATG6]: raw, zlib, gzip)
    in place of [dinvqw], for the two steps M0 needs:
    - [DJR6_init]: deflateInit2_ at wrap 0, 1 or 2, 15 / 8, any two junks (M0J.DTaintInit0: the live init facts with
      the wrap hypothesis 0..2);
    - [DJR6_deflate]: deflate() at any call record ([dcall_wf]) and any flush 0..5: the same code, the same stream,
      and the relation kept.
    The call piece is             's [ZL2D6.Dp6_pathi.deflate_core_P2g5w] (PATG6 kept by a call); the rest is
    DJunkW's text at [dinv6]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeL1
  ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model Core.GzDA.DA_Stmt
  Core.GzDA.Br_path Core.GzDA.Br_qzd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDA.QZ_Core Core.GzDA.Br_qz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateTaintRel
  ubsan_halts.Z.DeflateTaintLz ubsan_halts.Z.DeflateTaintBlk ubsan_halts.Z.DeflateTaintCall
  ubsan_halts.Z.DeflateTaintCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzEq.DJFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTaintInit0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. deflate() keeps [dinvq6] *)
Section Call6.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinv6 ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let d0 := set_strm ds (cstrm_of_call zc).
  Let c0 := cstrm_of_call zc.

  Lemma br6_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc HZC). Qed.
  Lemma br6_DC0 : DC c0 d0.
  Proof. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0 c0; apply SV_entry; exact HZC]. Qed.
  Lemma br6_D0 : dwf d0. Proof. exact (proj1 (proj1 br6_DC0)). Qed.
  Lemma br6_HWS : ds_w_size d0 = 32768. Proof. exact (proj1 (proj2 (proj2 HINV))). Qed.
  Lemma br6_HHS : ds_hash_size d0 = 32768. Proof. exact (proj1 (proj2 (proj2 (proj2 HINV)))). Qed.
  Lemma br6_HLBS : ds_lit_bufsize d0 = 16384. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HINV))))). Qed.

  Theorem deflate_core_dinv6 :
    dinv6 (fst (deflate_core d0 flush)) /\ ST (cstrm_of_call zc) d0 (fst (deflate_core d0 flush))
    /\ dpost_ok dwf d0 (fst (deflate_core d0 flush)) (snd (deflate_core d0 flush)).
  Proof.
    unfold d0, c0.
    pose proof HINV as (HDD & P & HW & HH & HL & _).
    destruct (deflate_core_P2g5w ds zc flush HDD HZC P HW HH HL HFL HIL HAO) as [P' HS].
    pose proof HS as [HDC HK]. destruct (KV_fields _ _ HK) as (Kw & Kh & Kl & _).
    pose proof (ST_DOK c0 d0 br6_HC0 _ HS) as DK.
    pose proof (rc_core (set_strm ds (cstrm_of_call zc)) flush) as RC.
    split; [|split; [exact HS|]].
    - split; [exact (proj1 HDC)|]. split; [exact P'|].
      split; [rewrite Kw; exact br6_HWS|]. split; [rewrite Kh; exact br6_HHS|]. split; [rewrite Kl; exact br6_HLBS|].
      exact (DOK_zstrm _ DK).
    - apply (ST_dpost c0 d0 br6_HC0 eq_refl br6_D0); [exact HS | unfold Z_BLOCK in *; lia].
  Qed.

  Hypothesis HQZ : QZ ds.

  Theorem core_QZ_call6 : QZ (fst (deflate_core d0 flush)).
  Proof using HINV HQZ HZC HFL HIL HAO.
    pose proof (C0OK'_of_call zc HZC) as HC0.
    assert (HS : RefDeflSafeI4.ST (cstrm_of_call zc) d0 d0).
    { split; [| reflexivity]. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0; apply SV_entry; exact HZC]. }
    assert (D0 : dwf d0) by exact (proj1 (proj1 (proj1 HS))).
    assert (Hs0 : ds_strm d0 = cstrm_of_call zc) by reflexivity.

    assert (Q0 : QZ d0) by (apply QZ_Core.QZ_strm; exact HQZ).
    unfold Z_BLOCK in HFL.
    exact (QZ_Core.core_QZ (cstrm_of_call zc) d0 HC0 Hs0 D0 flush HS HFL Q0).
  Qed.
End Call6.

(** ** 2. Br_dpq.dinvq_core at [dinvq6] *)
Lemma dinvq6_core : forall ds zc flush, dinvq6 ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  dinvq6 x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Proof.
  intros ds zc flush [HI HQ] HZ HF HL HA. cbv zeta.
  pose proof (core_QZ_call6 ds zc flush HI HZ HF HL HA HQ) as DQ.
  destruct (deflate_core_dinv6 ds zc flush HI HZ HF HL HA) as (DI & _ & DP).
  unfold dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & N1 & N2 & O1 & A1 & _ & RC & _).
  change (ds_strm (DeflateState.set_strm ds (cstrm_of_call zc))) with (cstrm_of_call zc) in N1, N2, O1.
  change (cs_input (cstrm_of_call zc)) with (arr_of_list (zc_input zc)) in N1, N2.
  change (cs_out_rev (cstrm_of_call zc)) with (@nil Z) in O1.
  change (cs_avail_out (cstrm_of_call zc)) with (zc_avail_out zc) in O1.
  rewrite arr_len_of_list in N1, N2. cbn [length Z.of_nat] in O1.
  split; [exact (conj DI DQ)|]. split; [exact N1|]. split; [exact N2|]. split; [lia|]. split; [exact A1 | exact RC].
Qed.

(** ** 3. The relation and its two steps *)
Definition DJR6 (x1 x2 : deflate_state) : Prop :=
  DQ x1 x2 /\ INV x1 /\ INV x2 /\ dinvq6 x1 /\ dinvq6 x2.

Lemma DJR6_strm x1 x2 : DJR6 x1 x2 -> ds_strm x1 = ds_strm x2 /\ ds_status x1 = ds_status x2.
Proof.
  intros (D & _). pose proof (DQ_clean _ _ D) as EC.
  split; [apply (clean_eq_fieldT ds_strm _ _ EC) | apply (clean_eq_fieldT ds_status _ _ EC)]; reflexivity.
Qed.

(** deflate() at any call record, every flush 0..5: the same code, the same stream, and the relation kept *)
Lemma DJR6_deflate x1 x2 zc flush : DJR6 x1 x2 -> dcall_wf zc -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> 0 <= flush <= Z_BLOCK ->
  snd (deflate_core (set_strm x1 (cstrm_of_call zc)) flush) = snd (deflate_core (set_strm x2 (cstrm_of_call zc)) flush)
  /\ ds_strm (fst (deflate_core (set_strm x1 (cstrm_of_call zc)) flush))
     = ds_strm (fst (deflate_core (set_strm x2 (cstrm_of_call zc)) flush))
  /\ DJR6 (fst (deflate_core (set_strm x1 (cstrm_of_call zc)) flush))
          (fst (deflate_core (set_strm x2 (cstrm_of_call zc)) flush)).
Proof.
  intros R Hzc HL HA Hfl. pose proof R as (D & I1 & I2 & Q1 & Q2).
  pose proof (dinvq6_core x1 zc flush Q1 Hzc Hfl HL HA) as (Q1' & _). cbv zeta in Q1'.
  pose proof (dinvq6_core x2 zc flush Q2 Hzc Hfl HL HA) as (Q2' & _). cbv zeta in Q2'.
  pose proof (C0OK'_of_call zc Hzc) as HC0.
  set (c0 := cstrm_of_call zc) in *.
  pose proof (proj1 (proj1 Q1)) as DD1. pose proof (proj1 (proj1 Q2)) as DD2.
  assert (G1 : DC c0 (set_strm x1 c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (G2 : DC c0 (set_strm x2 c0)) by (split; [apply DD_set_strm; exact DD2 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS1 : ST c0 (set_strm x1 c0) (set_strm x1 c0)) by (split; [exact G1|reflexivity]).
  assert (HS2 : ST c0 (set_strm x2 c0) (set_strm x2 c0)) by (split; [exact G2|reflexivity]).
  pose proof (DQ_set_strm x1 x2 c0 D) as Du.
  assert (Ain : 0 <= cs_avail_in c0) by (subst c0; rewrite cstrm_of_call_avail_in; unfold zlength; lia).
  assert (Aout : 0 <= cs_avail_out c0)
    by (subst c0; rewrite cstrm_of_call_avail_out; destruct Hzc as (_ & HAO & _); lia).
  pose proof (INV_set_strm x1 c0 Ain Aout I1) as Iu1. pose proof (INV_set_strm x2 c0 Ain Aout I2) as Iu2.
  pose proof (core_rel5 c0 (set_strm x1 c0) (set_strm x2 c0) HC0 eq_refl eq_refl (proj1 (proj1 G1)) (proj1 (proj1 G2))
                flush HS1 HS2 Du Iu1 Iu2 ltac:(unfold Z_BLOCK in Hfl; lia)) as (E & Dq & J1 & J2).
  split; [exact E|].
  split; [apply (clean_eq_fieldT ds_strm _ _ (DQ_clean _ _ Dq)); reflexivity|].
  split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact Q1'|exact Q2'].
Qed.

(** deflateInit2_ at any wrapper (0 raw, 1 zlib, 2 gzip), 15 / 8: QZ, as Br_qz.dinit_QZ at wrap 2 *)
Lemma dinit_QZ6 : forall b0 bw bp bh bb g0 gw gp gh gb cs wr lv strategy,
  QZ (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr 15 8 lv strategy 8).
Proof.
  intros. constructor.
  - intros _. split; [unfold dFg; cbn [ds_prev_length]; unfold MIN_MATCH; lia|].
    split; [unfold dFg; cbn [ds_match_length]; unfold MIN_MATCH; lia|]. split.
    + intros _. apply CHAIN_heads0. intros h Hh. apply dFg_head0. exact Hh.
    + intros C. discriminate C.
  - intros _. unfold dFg; cbn [ds_prev_length ds_match_length]; unfold MIN_MATCH; lia.
  - intros _ _. unfold dFg; cbn [ds_prev_length ds_match_length]; unfold MIN_MATCH; lia.
  - left. split; reflexivity.
  - intros _. unfold PRI. repeat split; reflexivity.
Qed.

Lemma dinv6_init : forall b0 bw bp bh bb g0 gw gp gh gb cs wr lv strategy,
  0 <= wr <= 2 -> 0 <= lv <= 9 -> 0 <= strategy <= 4 ->
  dinv6 (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr 15 8 lv strategy 8).
Proof.
  intros b0 bw bp bh bb g0 gw gp gh gb cs wr lv strategy Hw Hl Hs.
  split; [apply dFg_DD; lia|].
  split.
  { constructor; cbn [dFg ds_strategy ds_wrap ds_status].
    - exact Hs.
    - left. exact Hw.
    - destruct (Z.eqb_spec wr 2); [right; left | left]; reflexivity.
    - destruct (Z.eqb_spec wr 2) as [E|E]; intros S; [unfold GZIP_STATE, INIT_STATE in S; discriminate S | lia].
    - destruct (Z.eqb_spec wr 2) as [E|E]; intros S; [exact E | unfold GZIP_STATE, INIT_STATE in S; discriminate S]. }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  unfold zstrm_okP.
  repeat split; cbn; try unfold crc32_init; try unfold adler32_init; try unfold Z_UNKNOWN; try lia;
    destruct (wr =? 2); first [lia | (unfold crc32_init, adler32_init; lia)].
Qed.

(** two junks of the same deflateInit2_ state, at any wrapper, are DJR6-related *)
Lemma DJR6_init : forall b0 bw bp bh bb g0 gw gp gh gb g0' gw' gp' gh' gb' cs wr lv strategy,
  0 <= wr <= 2 -> 0 <= lv <= 9 -> 0 <= strategy <= 4 -> 0 <= cs_avail_in cs -> 0 <= cs_avail_out cs ->
  DJR6 (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr 15 8 lv strategy 8)
       (dFg b0 bw bp bh bb g0' gw' gp' gh' gb' cs wr 15 8 lv strategy 8).
Proof.
  intros b0 bw bp bh bb g0 gw gp gh gb g0' gw' gp' gh' gb' cs wr lv strategy Hw Hl Hs Ai Ao.
  split; [apply dFg_DQg0; first [assumption | lia]|].
  split; [apply dFg_INVg0; first [assumption | lia]|].
  split; [apply dFg_INVg0; first [assumption | lia]|].
  split; split; first [apply dinv6_init; assumption | apply dinit_QZ6].
Qed.
