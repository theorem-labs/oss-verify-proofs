(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DJunk6G — M0 deflate at every deflateInit2 geometry (              ,           , r1, NEW): the fresh-junk
    relation [DJR6G], M0J.DJunk6's [DJR6] over the junk layer at every geometry (Z/DeflateTaint*G and GzEq/DJFlushG:
    DQG, INVG) and [Dinv6G.dinvq6G], for the two steps M0 needs:
    - [DJR6G_init]: deflateInit2_ at wrap 0, 1 or 2, windowBits 9..15, memLevel 1..9, level 0..9, strategy 0..4, any two
      junks (Z/DeflateTaintInitG r1), given [DFG_DD_ALL] (the kit's dFg_DD at every memLevel: Z/RefDeflSafeI5b's
      H2 is memLevel 5..9 today; the in-place dwf widening the    ruled at        s3 widens it to 1..9, and then
      DFG_DD_ALL is dFg_DD);
    - [DJR6G_deflate]: deflate() at any call record and any flush 0..5: the same code, the same stream, and the
      relation kept.
    The call piece is              [ZL2D6.Dp6_pathiG.deflate_core_P2G] (PATG6 kept by a call, no size premise) and
    K3 at every geometry (GzDA.QZ_Core.core_QZ after the K3 REPLACE, window IY: no size premise); the rest is DJunk6 text at [dinv6G].
    Every kit name is the MAIN one (RefDeflSafe*, dwf at hash_bits >= 12 today); memLevel 1..4 comes with the
    widening, with no change to this text.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeL1
  ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model Core.GzDA.DA_Stmt
  Core.GzDA.Br_path Core.GzDA.Br_qzd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDA.QZ_Core Core.GzDA.Br_qz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateTaintRel
  Core.Z.DeflateTaintRelG Core.Z.GeoZ Core.Z.DeflateTaintBlkG Core.Z.DeflateTaintCallG Core.Z.DeflateTaintCoreG
  Core.Z.DeflateTaintInitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzEq.DJFlushG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2D6.Dp6_pathiG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Dinv6G.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. deflate() keeps [dinvq6G] *)
Section Call6G.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinv6G ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.

  Let d0 := set_strm ds (cstrm_of_call zc).
  Let c0 := cstrm_of_call zc.

  Lemma br6G_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc HZC). Qed.
  Lemma br6G_DC0 : DC c0 d0.
  Proof. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0 c0; apply SV_entry; exact HZC]. Qed.
  Lemma br6G_D0 : dwf d0. Proof. exact (proj1 (proj1 br6G_DC0)). Qed.

  Theorem deflate_core_dinv6G :
    dinv6G (fst (deflate_core d0 flush)) /\ ST (cstrm_of_call zc) d0 (fst (deflate_core d0 flush))
    /\ dpost_ok dwf d0 (fst (deflate_core d0 flush)) (snd (deflate_core d0 flush)).
  Proof.
    unfold d0, c0.
    pose proof HINV as (HDD & P & _).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.Dp6_pathiG.deflate_core_P2G ds zc
      flush HDD HZC P HFL) as [P' HS].
    pose proof HS as [HDC HK].
    pose proof (ST_DOK c0 d0 br6G_HC0 _ HS) as DK.
    pose proof (rc_core (set_strm ds (cstrm_of_call zc)) flush) as RC.
    split; [|split; [exact HS|]].
    - split; [exact (proj1 HDC)|]. split; [exact P'|]. exact (DOK_zstrm _ DK).
    - apply (ST_dpost c0 d0 br6G_HC0 eq_refl br6G_D0); [exact HS | unfold Z_BLOCK in *; lia].
  Qed.

  Hypothesis HQZ : QZ ds.

  Theorem core_QZ_call6G : QZ (fst (deflate_core d0 flush)).
  Proof using HINV HQZ HZC HFL.
    pose proof (C0OK'_of_call zc HZC) as HC0.
    assert (HS : RefDeflSafeI4.ST (cstrm_of_call zc) d0 d0).
    { split; [| reflexivity]. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0; apply SV_entry; exact HZC]. }
    assert (D0 : dwf d0) by exact (proj1 (proj1 (proj1 HS))).
    assert (Hs0 : ds_strm d0 = cstrm_of_call zc) by reflexivity.
    assert (Q0 : QZ d0) by (apply QZ_Core.QZ_strm; exact HQZ).
    unfold Z_BLOCK in HFL.
    exact (QZ_Core.core_QZ (cstrm_of_call zc) d0 HC0 Hs0 D0 flush HS HFL Q0).
  Qed.
End Call6G.

(** ** 2. Br_dpq.dinvq_core at [dinvq6G] *)
Lemma dinvq6G_core : forall ds zc flush, dinvq6G ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  dinvq6G x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Proof.
  intros ds zc flush [HI HQ] HZ HF. cbv zeta.
  pose proof (core_QZ_call6G ds zc flush HI HZ HF HQ) as DQ.
  destruct (deflate_core_dinv6G ds zc flush HI HZ HF) as (DI & _ & DP).
  unfold dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & N1 & N2 & O1 & A1 & _ & RC & _).
  change (ds_strm (DeflateState.set_strm ds (cstrm_of_call zc))) with (cstrm_of_call zc) in N1, N2, O1.
  change (cs_input (cstrm_of_call zc)) with (arr_of_list (zc_input zc)) in N1, N2.
  change (cs_out_rev (cstrm_of_call zc)) with (@nil Z) in O1.
  change (cs_avail_out (cstrm_of_call zc)) with (zc_avail_out zc) in O1.
  rewrite arr_len_of_list in N1, N2. cbn [length Z.of_nat] in O1.
  split; [exact (conj DI DQ)|]. split; [exact N1|]. split; [exact N2|]. split; [lia|]. split; [exact A1 | exact RC].
Qed.

(** ** 3. The relation and its two steps *)
Definition DJR6G (x1 x2 : deflate_state) : Prop :=
  DQG x1 x2 /\ INVG x1 /\ INVG x2 /\ dinvq6G x1 /\ dinvq6G x2.

Lemma DJR6G_strm x1 x2 : DJR6G x1 x2 -> ds_strm x1 = ds_strm x2 /\ ds_status x1 = ds_status x2.
Proof.
  intros (D & _). pose proof (DQ_cleanG _ _ D) as EC.
  split; [apply (clean_eq_fieldT ds_strm _ _ EC) | apply (clean_eq_fieldT ds_status _ _ EC)]; reflexivity.
Qed.

(** deflate() at any call record, every flush 0..5: the same code, the same stream, and the relation kept *)
Lemma DJR6G_deflate x1 x2 zc flush : DJR6G x1 x2 -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  snd (deflate_core (set_strm x1 (cstrm_of_call zc)) flush) = snd (deflate_core (set_strm x2 (cstrm_of_call zc)) flush)
  /\ ds_strm (fst (deflate_core (set_strm x1 (cstrm_of_call zc)) flush))
     = ds_strm (fst (deflate_core (set_strm x2 (cstrm_of_call zc)) flush))
  /\ DJR6G (fst (deflate_core (set_strm x1 (cstrm_of_call zc)) flush))
           (fst (deflate_core (set_strm x2 (cstrm_of_call zc)) flush)).
Proof.
  intros R Hzc Hfl. pose proof R as (D & I1 & I2 & Q1 & Q2).
  pose proof (dinvq6G_core x1 zc flush Q1 Hzc Hfl) as (Q1' & _). cbv zeta in Q1'.
  pose proof (dinvq6G_core x2 zc flush Q2 Hzc Hfl) as (Q2' & _). cbv zeta in Q2'.
  pose proof (C0OK'_of_call zc Hzc) as HC0.
  set (c0 := cstrm_of_call zc) in *.
  pose proof (proj1 (proj1 Q1)) as DD1. pose proof (proj1 (proj1 Q2)) as DD2.
  assert (G1 : DC c0 (set_strm x1 c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (G2 : DC c0 (set_strm x2 c0)) by (split; [apply DD_set_strm; exact DD2 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS1 : ST c0 (set_strm x1 c0) (set_strm x1 c0)) by (split; [exact G1|reflexivity]).
  assert (HS2 : ST c0 (set_strm x2 c0) (set_strm x2 c0)) by (split; [exact G2|reflexivity]).
  pose proof (DQ_set_strmG x1 x2 c0 D) as Du.
  assert (Ain : 0 <= cs_avail_in c0) by (subst c0; rewrite cstrm_of_call_avail_inG; unfold zlength; lia).
  assert (Aout : 0 <= cs_avail_out c0)
    by (subst c0; rewrite cstrm_of_call_avail_outG; destruct Hzc as (_ & HAO & _); lia).
  pose proof (INVG_set_strm x1 c0 Ain Aout I1) as Iu1. pose proof (INVG_set_strm x2 c0 Ain Aout I2) as Iu2.
  pose proof (core_rel5G c0 (set_strm x1 c0) (set_strm x2 c0) HC0 eq_refl eq_refl (proj1 (proj1 G1)) (proj1 (proj1 G2))
                flush HS1 HS2 Du Iu1 Iu2 ltac:(unfold Z_BLOCK in Hfl; lia)) as (E & Dq & J1 & J2).
  split; [exact E|].
  split; [apply (clean_eq_fieldT ds_strm _ _ (DQ_cleanG _ _ Dq)); reflexivity|].
  split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact Q1'|exact Q2'].
Qed.

(** deflateInit2_ at any wrapper, any accepted geometry: QZ, as DJunk6.dinit_QZ6 at (wb9, ml) *)
Lemma dinit_QZ6G : forall b0 bw bp bh bb g0 gw gp gh gb cs wr wb9 ml lv strategy,
  QZ (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr wb9 ml lv strategy 8).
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

(** the kit's init DD at every accepted memLevel: Z/RefDeflSafeI5b.dFg_DD once its H2 is widened to 1..9 *)
Definition DFG_DD_ALL : Prop := forall b0 bw bp bh bb g0 gw gp gh gb cs wr wb9 ml lv strategy,
  9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 -> 0 <= strategy <= 4 -> 0 <= wr <= 2 ->
  DD (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr wb9 ml lv strategy 8).

Lemma dinv6G_init : DFG_DD_ALL -> forall b0 bw bp bh bb g0 gw gp gh gb cs wr wb9 ml lv strategy,
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 -> 0 <= strategy <= 4 ->
  dinv6G (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr wb9 ml lv strategy 8).
Proof.
  intros HDD b0 bw bp bh bb g0 gw gp gh gb cs wr wb9 ml lv strategy Hw Hb Hm Hl Hs.
  split; [apply HDD; assumption|].
  split.
  { constructor; cbn [dFg ds_strategy ds_wrap ds_status].
    - exact Hs.
    - left. exact Hw.
    - destruct (Z.eqb_spec wr 2); [right; left | left]; reflexivity.
    - destruct (Z.eqb_spec wr 2) as [E|E]; intros S; [unfold GZIP_STATE, INIT_STATE in S; discriminate S | lia].
    - destruct (Z.eqb_spec wr 2) as [E|E]; intros S; [exact E | unfold GZIP_STATE, INIT_STATE in S; discriminate S]. }
  unfold zstrm_okP.
  repeat split; cbn; try unfold crc32_init; try unfold adler32_init; try unfold Z_UNKNOWN; try lia;
    destruct (wr =? 2); first [lia | (unfold crc32_init, adler32_init; lia)].
Qed.

(** two junks of the same deflateInit2_ state, at any wrapper and any accepted geometry, are DJR6G-related *)
Lemma DJR6G_init : DFG_DD_ALL -> forall b0 bw bp bh bb g0 gw gp gh gb g0' gw' gp' gh' gb' cs wr wb9 ml lv strategy,
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 -> 0 <= strategy <= 4 ->
  0 <= cs_avail_in cs -> 0 <= cs_avail_out cs ->
  DJR6G (dFg b0 bw bp bh bb g0 gw gp gh gb cs wr wb9 ml lv strategy 8)
        (dFg b0 bw bp bh bb g0' gw' gp' gh' gb' cs wr wb9 ml lv strategy 8).
Proof.
  intros HDD b0 bw bp bh bb g0 gw gp gh gb g0' gw' gp' gh' gb' cs wr wb9 ml lv strategy Hw Hb Hm Hl Hs Ai Ao.
  split; [apply dFg_DQgG|].
  split; [apply dFg_INVgG; first [assumption | lia]|].
  split; [apply dFg_INVgG; first [assumption | lia]|].
  split; split; first [apply (dinv6G_init HDD); assumption | apply dinit_QZ6G].
Qed.
