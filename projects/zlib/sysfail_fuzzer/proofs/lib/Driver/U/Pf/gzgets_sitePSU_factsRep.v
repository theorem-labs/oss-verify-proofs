(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_facts.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.

 
 
 
Lemma gfr_rwc_view : forall (m m' : mem) A cs, rw_cells psegsUS m A cs -> Frame.wmono psegsUS m m' ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)) ->
  rw_cells psegsUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & Hb)] Hwr] Hw AG. split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (Hb i Hi).
    rewrite cells_bytes_length in Hi by exact Hwf. apply AG. lia.
  - exact (Frame.wr_at_transport psegsUS m m' A _ Hwr Hw).
Qed.

 
Lemma gfr_zsrep_view : forall za zf (m m' : mem) pv S z, zsrep_hz za zf m pv S z -> Frame.wmono psegsUS m m' ->
  (forall x, pv <= x < pv + 112 -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)) -> zsrep_hz za zf m' pv S z.
Proof.
  intros za zf m m' pv S z ZS Hw AG. unfold zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9)
                  & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegsUS m (pv + off) cs -> 0 <= off /\ off + Z.of_nat (cells_size cs) <= 112 ->
                rw_cells psegsUS m' (pv + off) cs).
  { intros off cs H O. apply (gfr_rwc_view m m' _ cs H Hw). intros x Hx. apply AG. clear - O Hx. lia. }
  split; [apply T; [exact C1| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C2| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C3| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C4| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C5| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C6| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C7| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact C8| cbn [cells_size csize]; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| cbn [cells_size csize]; lia]]|].
  split; [|exact R].
  exists ni, ai, no, ao, rs.
  split; [apply T; [exact D1| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D2| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D3| cbn [cells_size csize]; lia]|].
  split; [apply T; [exact D4| cbn [cells_size csize]; lia]|].
  apply T; [exact D5| cbn [cells_size csize]; lia].
Qed.

 
Lemma gfr_inf_at_view : forall za zf hdr (m m' : mem) L HA pv z s S W h, 0 <= hdr ->
  ZiRepU.srep_inf_at_hz za zf hdr m L HA pv z s S W h -> Frame.wmono psegsUS m m' ->
  (forall x, pv <= x < pv + 112 -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)) ->
  (forall x, 0 <= x < 2^64 -> GzStateP.gz_blks_fp L (gz_inf_blks s) x -> m' (wa x) = m (wa x)) ->
  ZiRepU.srep_inf_at_hz za zf hdr m' L HA pv z s S W h.
Proof.
  intros za zf hdr m m' L HA pv z s S W h H0 SAt Hw AZ AB.
  assert (AG : forall x, 0 <= x < 2^64 -> False \/ GzStateP.gz_blks_fp L (gz_inf_blks s) x -> m' (wa x) = m (wa x)).
  { intros x Hx [[]|Hk]. exact (AB x Hx Hk). }
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  pose proof BLK as (GS & GW).
  pose proof IV as (_ & (SP & _) & SHI & _ & WP & _).
  assert (BS : 0 <= S /\ S + 7176 <= 2^64)
    by (clear - SP SHI; unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI; lia).
  assert (AGT : forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x))
    by exact (GzReadFrameHU.grfh_ag_grant m m' _ L (gz_inf_blks s) hdr (is_self_blk s) S ZiRepU.IS_SIZE AG H0 GS
                (GzReadFrameHU.grfh_in_inf_self s) (proj1 BS) (proj2 BS)).
  assert (AGW : W <> 0 -> 0 <= W /\ W + arr_len (is_window s) <= 2^64 /\
                  forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)).
  { intros WNZ. destruct (WP WNZ) as (_ & _ & (W0 & _) & WHI).
    assert (BW : 0 <= W /\ W + arr_len (is_window s) <= 2^64) by (clear - W0 WHI; lia).
    split; [exact (proj1 BW)|]. split; [exact (proj2 BW)|].
    unfold ogrant_at_hz in GW. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ GW)].
    exact (GzReadFrameHU.grfh_ag_grant m m' _ L (gz_inf_blks s) hdr b W _ AG H0 GW
             (GzReadFrameHU.grfh_in_inf_win s b EB) (proj1 BW) (proj2 BW)). }
  unfold ZiRepU.srep_inf_at_hz.
  split; [exact (gfr_zsrep_view za zf m m' pv S z ZS Hw AZ)|].
  split; [exact GZ|].
  split; [exact (GzReadFrameHU.grfh_is6_scalars_agree m m' S _ _ SC AGT (proj1 BS) (proj2 BS))|].
  split; [exact (GzReadFrameHU.grfh_is6_arrays_agree m m' S s AR AGT (proj1 BS) (proj2 BS))|].
  split.
  { intros WNZ. destruct (AGW WNZ) as (W0 & W1 & AGW').
    exact (GzReadFrameHU.grfh_cells_s1_agree DUSImg.psegsUS m m' W _ _ (WN WNZ) AGW' W0 W1). }
  split; [exact RG|]. split; [exact BLK|].
  split.
  { destruct WRb as (WS & WW & WZ). split.
    - apply (GzReadFrameHU.grfh_wr_at_agree psegsUS m m' S _ WS). intros x Hx. apply AGT. exact Hx.
    - split.
      + intros WNZ. destruct (AGW WNZ) as (_ & _ & AGW').
        exact (GzReadFrameHU.grfh_wr_at_agree psegsUS m m' W _ (WW WNZ) AGW').
      + exact (Frame.wr_at_transport psegsUS m m' pv 112 WZ Hw). }
  split; [exact APt| exact IV].
Qed.

 
Lemma gfr_def_at_view : forall za zf hdr (m m' : mem) L HA pv z ds S p gh, 0 <= hdr ->
  ZdRepU.srep_at_hz za zf hdr m L HA pv z ds S p gh -> Frame.wmono psegsUS m m' ->
  (forall x, pv <= x < pv + 112 -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)) ->
  (forall x, 0 <= x < 2^64 -> GzStateP.gz_blks_fp L (gz_def_blks ds) x -> m' (wa x) = m (wa x)) ->
  ZdRepU.srep_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh H0 SAt Hw AZ AB.
  assert (AG : forall x, 0 <= x < 2^64 -> False \/ GzStateP.gz_blks_fp L (gz_def_blks ds) x -> m' (wa x) = m (wa x)).
  { intros x Hx [[]|Hk]. exact (AB x Hx Hk). }
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV).
  pose proof BLK as (GS & GW & GP & GH & GB & _).
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SLO & SHI & WLO & WHI & PLO & PHI & HLO & HHI
                    & BLO & BHI & _).
  assert (BS : 0 <= S /\ S + 5968 <= 2^64) by (clear - S0 SHI; unfold DS6u.ds6u_SIZE in SHI; lia).
  assert (BW : 0 <= DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^64)
    by (clear - WLO WHI; lia).
  assert (BP : 0 <= DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^64)
    by (clear - PLO PHI; lia).
  assert (BH : 0 <= DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^64)
    by (clear - HLO HHI; lia).
  assert (BB : 0 <= DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^64)
    by (clear - BLO BHI; lia).
  assert (AGT : forall x, S <= x < S + 5968 -> m' (wa x) = m (wa x))
    by exact (GzReadFrameHU.grfh_ag_grant m m' _ L (gz_def_blks ds) hdr _ S _ AG H0 GS
                (GzReadFrameHU.grfh_in_def_self ds) (proj1 BS) (proj2 BS)).
  pose proof (GzReadFrameHU.grfh_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GW
                (fun b E => GzReadFrameHU.grfh_in_def_opt ds b (or_introl E)) (proj1 BW) (proj2 BW)) as AGW.
  pose proof (GzReadFrameHU.grfh_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GP
                (fun b E => GzReadFrameHU.grfh_in_def_opt ds b (or_intror (or_introl E))) (proj1 BP) (proj2 BP)) as AGP.
  pose proof (GzReadFrameHU.grfh_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GH
                (fun b E => GzReadFrameHU.grfh_in_def_opt ds b (or_intror (or_intror (or_introl E))))
                (proj1 BH) (proj2 BH)) as AGH.
  pose proof (GzReadFrameHU.grfh_ag_sgrant m m' _ L (gz_def_blks ds) hdr _ _ _ AG H0 GB
                (fun b E => GzReadFrameHU.grfh_in_def_opt ds b (or_intror (or_intror (or_intror E))))
                (proj1 BB) (proj2 BB)) as AGB.
  unfold DS6u.ds6u_windowA, DS6u.ds6u_prevA, DS6u.ds6u_headA, DS6u.ds6u_pendA in WA, PA, HD, PB.
  unfold ZdRepU.srep_at_hz, DS6u.ds6u_windowA, DS6u.ds6u_prevA, DS6u.ds6u_headA, DS6u.ds6u_pendA.
  split; [exact (gfr_zsrep_view za zf m m' pv S z ZS Hw AZ)|].
  split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [exact (GzReadFrameHU.grfh_ds_scalars_agree m m' S p _ SC AGT (proj1 BS) (proj2 BS))|].
  split; [exact (GzReadFrameHU.grfh_ds_arrays_agree m m' S ds AR AGT (proj1 BS) (proj2 BS))|].
  split; [exact TL|]. split; [exact DR|]. split; [exact DZ|]. split; [exact DB|].
  split; [exact (GzReadFrameHU.grfh_cells_s1_agree DUSImg.psegsUS m m' _ _ _ WA AGW (proj1 BW) (proj2 BW))|].
  split; [exact (GzReadFrameHU.grfh_cells_s2_agree DUSImg.psegsUS m m' _ _ _ PA AGP (proj1 BP) (proj2 BP))|].
  split; [exact (GzReadFrameHU.grfh_cells_s2_agree DUSImg.psegsUS m m' _ _ _ HD AGH (proj1 BH) (proj2 BH))|].
  split; [exact (GzReadFrameHU.grfh_cells_s1_agree DUSImg.psegsUS m m' _ _ _ PB AGB (proj1 BB) (proj2 BB))|].
  split; [exact BLK|].
  split.
  { destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [apply (GzReadFrameHU.grfh_wr_at_agree psegsUS m m' S _ W1); intros x Hx; apply AGT; exact Hx|].
    split; [exact (GzReadFrameHU.grfh_wr_at_agree psegsUS m m' _ _ W2 AGW)|].
    split; [exact (GzReadFrameHU.grfh_wr_at_agree psegsUS m m' _ _ W3 AGP)|].
    split; [exact (GzReadFrameHU.grfh_wr_at_agree psegsUS m m' _ _ W4 AGH)|].
    split; [exact (GzReadFrameHU.grfh_wr_at_agree psegsUS m m' _ _ W5 AGB)|].
    exact (Frame.wr_at_transport psegsUS m m' _ _ W6 Hw). }
  split; [exact AP| exact IV].
Qed.

Lemma gfr_infrepC_view : forall (m m' : mem) L pv z st,
  irC m L pv z st -> Frame.wmono psegsUS m m' ->
  (forall x, pv <= x < pv + 112 -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)) ->
  (forall x, 0 <= x < 2^64 -> GzStateP.gz_blks_fp L (gz_inf_blks st) x -> m' (wa x) = m (wa x)) ->
  irC m' L pv z st.
Proof.
  intros m m' L pv z st (HA & H) Hw AZ AB. exists HA.
  unfold ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz in *. destruct H as (s' & SQ & S & W & h & SAt).
  exists s'. split; [exact SQ|]. exists S, W, h.
  pose proof (GzReadFrameHU.grfh_seq_inf_blks st s' SQ) as IB.
  apply (gfr_inf_at_view _ _ _ m m' L HA pv z s' S W h GzReadFrameHU.grfh_hdr_zc SAt Hw AZ).
  intros x Hx Hk. apply AB; [exact Hx|]. rewrite <- IB. exact Hk.
Qed.

Lemma gfr_defrepC_view : forall (m m' : mem) L pv z ds,
  drC m L pv z ds -> Frame.wmono psegsUS m m' ->
  (forall x, pv <= x < pv + 112 -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)) ->
  (forall x, 0 <= x < 2^64 -> GzStateP.gz_blks_fp L (gz_def_blks ds) x -> m' (wa x) = m (wa x)) ->
  drC m' L pv z ds.
Proof.
  intros m m' L pv z ds (HA & H) Hw AZ AB. exists HA.
  unfold ZdRepU.srep_def_h, ZdRepU.srep_def_hz in *.
  destruct H as (ds' & DQ & (S & p & gh & SAt) & RST).
  exists ds'. split; [exact DQ|]. split; [|exact RST].
  exists S, p, gh.
  pose proof (GzReadFrameHU.grfh_deq_def_blks ds ds' DQ) as IB.
  apply (gfr_def_at_view _ _ _ m m' L HA pv z ds' S p gh GzReadFrameHU.grfh_hdr_zc SAt Hw AZ).
  intros x Hx Hk. apply AB; [exact Hx|]. rewrite <- IB. exact Hk.
Qed.

 
 
 
Lemma gfr_rwc_blk : forall (m m' : mem) A cs k,
  rw_cells psegsUS m A cs -> Frame.wmono psegsUS m m' -> blk_addr k = A -> Z.of_nat (cells_size cs) <= blk_size k ->
  (forall x, blk_addr k <= x < blk_addr k + blk_size k -> 0 <= x < 2^64 -> m' (wa x) = m (wa x)) ->
  rw_cells psegsUS m' A cs.
Proof.
  intros m m' A cs k H Hw HA Hs AG. pose proof (rw_cells_bound psegsUS m A cs H) as B.
  eapply GzStateP.rw_cells_agree; [exact H| exact Hw|]. intros a Ha. apply AG; lia.
Qed.

Lemma gfr_buf_ok_blk : forall (m m' : mem) L o ba lo hi,
  GzStateP.buf_ok psegsUS m L o ba lo hi -> Frame.wmono psegsUS m m' ->
  (forall b s k x, o = Some (b, s) -> L b = Some k -> blk_addr k <= x < blk_addr k + blk_size k -> 0 <= x < 2^64 ->
     m' (wa x) = m (wa x)) ->
  GzStateP.buf_ok psegsUS m' L o ba lo hi.
Proof.
  intros m m' L o ba lo hi H Hw AG. destruct o as [[b s]|]; [|exact I].
  destruct H as ((k & Hk & HA & Hn) & Hlh & Hh & j1 & j2 & Hc).
  split; [exists k; auto|]. split; [exact Hlh|]. split; [exact Hh|]. exists j1, j2.
  apply (gfr_rwc_blk m m' ba _ k Hc Hw HA); [cbn [cells_size csize]; lia|].
  intros x Hx Hx2. exact (AG b s k x eq_refl Hk Hx Hx2).
Qed.

Lemma gfr_gzrest_state : forall (m m' : mem) L p g pa ma ia oa,
  GzStateP.gzrest psegsUS drC irC m L p g pa ma ia oa -> GzStateP.gz_apart L g p ->
  Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' ->
  (forall x, p + 136 <= x < p + 248 -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)) ->
  GzStateP.gzrest psegsUS drC irC m' L p g pa ma ia oa.
Proof.
  intros m m' L p g pa ma ia oa (Hpb & Hpc & Hmsg & Hbuf & Hs) Hap Hmu Hw AZ.
  assert (AW : forall b k x, In b (GzStateP.gz_owned g) -> L b = Some k -> blk_addr k <= x < blk_addr k + blk_size k ->
                 0 <= x < 2^64 -> m' (wa x) = m (wa x)).
  { intros b k x Hb Hk Hr Hx. apply Hmu. cbn [Frame.outside]. rewrite wa_unsigned by lia.
    pose proof (Hap b k Hb Hk). split; [lia| exact I]. }
  split; [exact Hpb|]. split.
  { destruct Hpb as (k & Hk & HA & Hn). apply (gfr_rwc_blk m m' pa _ k Hpc Hw HA); [cbn [cells_size csize]; lia|].
    intros x Hx Hx2. exact (AW _ k x (GzStateP.in_owned_path g) Hk Hx Hx2). }
  split.
  { unfold GzStateP.msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
    destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc). split; [exact He|]. split; [exists k; auto|].
    apply (gfr_rwc_blk m m' ma _ k Hc Hw HA); [cbn [cells_size csize]; lia|].
    intros x Hx Hx2. exact (AW b k x (GzStateP.in_owned_msg g b s Em) Hk Hx Hx2). }
  split.
  { intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
    - apply (gfr_buf_ok_blk m m' L _ _ _ _ Hi Hw). intros b s k x E Hk Hr Hx.
      exact (AW b k x (GzStateP.in_owned_in g b s E) Hk Hr Hx).
    - apply (gfr_buf_ok_blk m m' L _ _ _ _ Ho Hw). intros b s k x E Hk Hr Hx.
      exact (AW b k x (GzStateP.in_owned_out g b s E) Hk Hr Hx). }
  { unfold GzStateP.gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
    - destruct Hs as [Hd Hk]. split; [|exact Hk].
      apply (gfr_defrepC_view m m' L (p + 136) z ds Hd Hw); [intros x Hx; apply AZ; lia|].
      intros x Hx (b & k & Hb & Hk2 & Hr).
      assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
      exact (AW b k x (GzStateP.in_owned_strm g b Ho) Hk2 Hr Hx).
    - apply (gfr_infrepC_view m m' L (p + 136) z st Hs Hw); [intros x Hx; apply AZ; lia|].
      intros x Hx (b & k & Hb & Hk2 & Hr).
      assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
      exact (AW b k x (GzStateP.in_owned_strm g b Ho) Hk2 Hr Hx). }
Qed.

 
 
 
Definition gfr_tail (g : gzst) (ia oa ni no ao : Z) (zr1 zr2 : list byte) : list cell :=
  [GzStateP.c8 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)); GzStateP.c4 (gz_avail_in g);
   CB 12 zr1; GzStateP.c8 (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no);
   GzStateP.c4 (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao); CB 76 zr2].

Lemma gfr_tail_bytes : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  bytes_at psegsUS m (p + 136) (cells_bytes (gfr_tail g ia oa ni no ao zr1 zr2)).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 [[Hwf Hb] _].
  assert (E : GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              = firstn 26 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                ++ gfr_tail g ia oa ni no ao zr1 zr2) by reflexivity.
  rewrite E in Hwf, Hb. rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb].
  apply cells_wf_app in Hwf. destruct Hwf as [Hw1 _].
  rewrite cells_bytes_length in Hb by exact Hw1. exact Hb.
Qed.

 
 
 
Lemma gfr_s64_id : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (Z.leb_spec 0 x).
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2^63)); lia.
  - replace (x mod 2^64) with (x + 2^64) by (apply (Z.mod_unique x (2^64) (-1)); lia).
    destruct (Z.ltb_spec (x + 2^64) (2^63)); lia.
Qed.

Lemma gfr_consume_ranges : forall g n, gz_ranges g -> 0 < n <= gz_have g -> gz_ranges (GzGetsM.gz_x_consume n g).
Proof.
  intros g n R Hn.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                 & H19 & H20 & H21 & H22 & H23).
  assert (E : SysState.s64 (gz_pos g + n) = gz_pos g + n).
  { apply gfr_s64_id. unfold gz_s64, gz_posbound, GZ_OFF_MAX in *. lia. }
  assert (U : gz_u32 (gz_have (GzGetsM.gz_x_consume n g))).
  { change (gz_have (GzGetsM.gz_x_consume n g)) with (gz_have g - n). unfold gz_u32 in *. lia. }
  assert (P : gz_s64 (gz_pos (GzGetsM.gz_x_consume n g))).
  { change (gz_pos (GzGetsM.gz_x_consume n g)) with (SysState.s64 (gz_pos g + n)). rewrite E.
    unfold gz_s64, gz_posbound, GZ_OFF_MAX in *. lia. }
  assert (B : gz_posbound (GzGetsM.gz_x_consume n g)).
  { unfold gz_posbound, GZ_OFF_MAX in *.
    change (gz_have (GzGetsM.gz_x_consume n g)) with (gz_have g - n).
    change (gz_pos (GzGetsM.gz_x_consume n g)) with (SysState.s64 (gz_pos g + n)). rewrite E.
    change (gz_skip (GzGetsM.gz_x_consume n g)) with (gz_skip g). lia. }
  exact (conj U (conj P (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21 (conj H22
           B)))))))))))))))))))))).
Qed.

Lemma gfr_consume_win : forall g n, gz_mode g = GZ_READ -> 0 < n <= gz_have g ->
  GzStateP.gz_win_in (gz_out_live g) (gz_out_live (GzGetsM.gz_x_consume n g)).
Proof.
  intros g n Hm Hn. unfold gz_out_live, GzStateP.gz_win_in.
  change (gz_mode (GzGetsM.gz_x_consume n g)) with (gz_mode g).
  change (gz_have (GzGetsM.gz_x_consume n g)) with (gz_have g - n).
  change (gz_next (GzGetsM.gz_x_consume n g)) with (gz_next g + n).
  rewrite Hm, Z.eqb_refl.
  destruct (Z.ltb_spec 0 (gz_have g)); [|lia].
  destruct (Z.ltb_spec 0 (gz_have g - n)); [right; cbn [fst snd]; lia| left; reflexivity].
Qed.

 
 
 
Lemma consume_rep : gzgets_sitePSU_facts.consume_rep_stmt.
Proof.
  unfold gzgets_sitePSU_facts.consume_rep_stmt.
  intros m m' L p g n pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2
         Hblk Hc Hl1 Hl2 Hl3 Hl4 Hr Hrest Hbn Hmode Hap Hn Hmu Hw Hc'.
  assert (R1 : GzStateP.gzrest psegsUS drC irC m L p (GzGetsM.gz_x_consume n g) pa ma ia oa).
  { eapply GzStateP.gzrest_rewin_out; [exact Hrest| reflexivity .. | exact (gfr_consume_win g n Hmode Hn)]. }
  assert (AZ : forall x, p + 136 <= x < p + 248 -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)).
  { pose proof (gfr_tail_bytes m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (_ & _ & T1).
    pose proof (gfr_tail_bytes m' p _ pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc') as (_ & _ & T2).
    change (gfr_tail (GzGetsM.gz_x_consume n g) ia oa ni no ao zr1 zr2) with (gfr_tail g ia oa ni no ao zr1 zr2) in T2.
    assert (Lt : length (cells_bytes (gfr_tail g ia oa ni no ao zr1 zr2)) = 112%nat).
    { rewrite cells_bytes_length by (cbn [gfr_tail cells_wf cell_wf GzStateP.c8 GzStateP.c4]; tauto). reflexivity. }
    intros x Hx. replace x with (p + 136 + Z.of_nat (Z.to_nat (x - (p + 136)))) by lia.
    rewrite (T1 (Z.to_nat (x - (p + 136)))) by lia. rewrite (T2 (Z.to_nat (x - (p + 136)))) by lia. reflexivity. }
  unfold GzStateP.gzrep.
  exists pa, ma, ia, oa, nx', st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [exact Hblk|]. split; [exact Hc'|].
  split; [exact Hl1|]. split; [exact Hl2|]. split; [exact Hl3|]. split; [exact Hl4|].
  split; [exact (gfr_consume_ranges g n Hr Hn)|].
  split; [exact (gfr_gzrest_state m m' L p _ pa ma ia oa R1 Hap Hmu Hw AZ)|].
  split; [exact Hbn|].
  split; [left; exact Hmode|].
  exact Hap.
Qed.

 
 
 
Lemma out_bytes : gzgets_sitePSU_facts.out_bytes_stmt.
Proof.
  unfold gzgets_sitePSU_facts.out_bytes_stmt.
  intros m L p g pa ma ia oa (_ & _ & _ & Hbuf & _) Hm Hh Hb Hrh Hr.
  destruct (Hbuf Hb) as [_ Ho].
  destruct Hrh as (_ & _ & B & _ & Hnx & _).
  destruct B as [(Hs0 & _ & _)|(Hsz & bi & ii & bo & oo & _ & _ & Eo & Lo)].
  { unfold GzStateP.gz_bufs in Hb. rewrite Hs0 in Hb. discriminate. }
  destruct (Hnx Hh) as [Hn0 Hn1].
  assert (Ew : gz_out_live g = (gz_next g, gz_next g + gz_have g)).
  { unfold gz_out_live. rewrite Hm, Z.eqb_refl. destruct (Z.ltb_spec 0 (gz_have g)); [reflexivity| lia]. }
  assert (Ex : GzGetsM.gz_x_avail g = gz_slice oo (gz_next g) (gz_next g + gz_have g)).
  { unfold GzGetsM.gz_x_avail, gz_slice. rewrite Eo.
    replace (gz_next g + gz_have g - gz_next g) with (gz_have g) by lia. reflexivity. }
  rewrite Ew, Eo in Ho. cbn [fst snd] in Ho.
  destruct Ho as (_ & _ & _ & j1 & j2 & [[Hwf Hby] _]).
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & _ & _).
  cbn [cells_bytes cbytes] in Hby. rewrite app_nil_r in Hby.
  apply bytes_at_app in Hby. destruct Hby as [_ Hby]. apply bytes_at_app in Hby. destruct Hby as [Hby _].
  rewrite Hj1, Z2Nat.id in Hby by lia.
  split; [rewrite Ex; exact Hby|].
  split.
  { rewrite Ex. unfold gz_slice. rewrite length_firstn, length_skipn. lia. }
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & (_ & _ & _ & Hfo) & _).
  rewrite Eo in Hfo. rewrite Ex. unfold gz_slice.
  rewrite <- (firstn_skipn (Z.to_nat (gz_next g)) oo) in Hfo. apply Forall_app in Hfo. destruct Hfo as [_ Hfo].
  rewrite <- (firstn_skipn (Z.to_nat (gz_next g + gz_have g - gz_next g)) (skipn (Z.to_nat (gz_next g)) oo)) in Hfo.
  apply Forall_app in Hfo. exact (proj1 Hfo).
Qed.

 
 
 
Lemma gfr_bv8_id : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b H. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 8) with 256. lia. Qed.

Lemma gfr_eol_gen : forall l i, Forall (fun b => 0 <= b < 256) l -> 0 <= i ->
  option_map Z.to_nat (GzGetsM.eol_index l i)
  = option_map (fun k => (k + Z.to_nat i)%nat) (find_byte 10 (to_bytes l)).
Proof.
  induction l as [|b t IH]; intros i Hf Hi; [reflexivity|].
  apply Forall_cons_iff in Hf. destruct Hf as [Hb Ht].
  unfold to_bytes in *. cbn [map find_byte GzGetsM.eol_index].
  rewrite (gfr_bv8_id b Hb). destruct (b =? 10).
  - reflexivity.
  - rewrite (IH (i + 1) Ht ltac:(lia)).
    destruct (find_byte 10 (map (Z_to_bv 8) t)); cbn [option_map]; [f_equal; lia| reflexivity].
Qed.

Lemma eol_find : gzgets_sitePSU_facts.eol_find_stmt.
Proof.
  unfold gzgets_sitePSU_facts.eol_find_stmt. intros l Hf.
  rewrite (gfr_eol_gen l 0 Hf ltac:(lia)).
  destruct (find_byte 10 (to_bytes l)); cbn [option_map]; [f_equal; lia| reflexivity].
Qed.
