(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU DAUSImg ShadowA LayoutA ZRepA GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA A_drkStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA A_iendStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SrepEntryA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation shz0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0.
#[local] Abbreviation amem_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng.
#[local] Abbreviation gz_infrep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.

Lemma hka_zc_hdrCE : 0 <= ZRepA.hka_hdr GzRepsCAU.HKA_ZC.
Proof. change (ZRepA.hka_hdr GzRepsCAU.HKA_ZC) with 0. lia. Qed.

 
Lemma gz_defrepCA_cells : forall (m : mem) (L : N -> option ablk3) (pv : Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
    (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA m L pv z ds ->
  exists (iP iH iR iW : N) (kS kP kH kR kW : ablk3),
    ds_pending_buf_blk ds = Some iP /\ ds_head_blk ds = Some iH /\ ds_prev_blk ds = Some iR /\ ds_window_blk ds = Some iW
    /\ L (ds_self_blk ds) = Some kS /\ L iP = Some kP /\ L iH = Some kH /\ L iR = Some kR /\ L iW = Some kW
    /\ List.NoDup [iP; iH; iR; iW; ds_self_blk ds]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 56)
         [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS)); C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_zcalloc);
          C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_zcfree); C8 (Z_to_bv 64 0)]
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS) [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status ds))]
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 16) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kP))]
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 96) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kW))]
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 112) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kR))]
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 120) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kH))]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkStmtS.drk_status_ok (ds_status ds)
    /\ pv mod 8 = 0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112.
Proof.
  intros m L pv z ds (HA & H).
  destruct (SrepEntryA.srep_defA_hz_cellsA _ _ _ m L HA pv z ds hka_zc_hdrCE H)
    as (iP & iH & iR & iW & kS & kP & kH & kR & kW & A1 & A2 & A3 & A4 & A5 & B1 & B2 & B3 & B4 & ND & SZ
        & CSt & CS0 & CP & CW & CR & CH & _ & DO & P8 & SH0).
  change (ZRepA.hka_hdr GzRepsCAU.HKA_ZC) with 0 in SZ, CSt, CS0, CP, CW, CR, CH.
  rewrite !Z.add_0_r in SZ. rewrite !Z.add_0_r in CSt. rewrite !Z.add_0_r in CS0. rewrite !Z.add_0_r in CP.
  rewrite !Z.add_0_r in CW. rewrite !Z.add_0_r in CR. rewrite !Z.add_0_r in CH.
  exists iP, iH, iR, iW, kS, kP, kH, kR, kW.
  exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj B1 (conj B2 (conj B3 (conj B4 (conj ND (conj SZ
         (conj CSt (conj CS0 (conj CP (conj CW (conj CR (conj CH (conj DO (conj P8 SH0))))))))))))))))))).
Qed.

 
Lemma gz_infrepCA_cells : forall (m : mem) (L : N -> option ablk3) (pv : Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
    (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA m L pv z st ->
  exists (kS : ablk3) (W : Z),
    pv mod 8 = 0
    /\ L (is_self_blk st) = Some kS
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS
    /\ (forall iW, is_window_blk st = Some iW ->
          exists kW, L iW = Some kW /\ W = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kW /\ iW <> is_self_blk st)
    /\ (is_window_blk st = None -> W = 0)
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 56)
         [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS)); C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_zcalloc);
          C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_zcfree); C8 (Z_to_bv 64 0)]
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS) [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (is_mode st))]
    /\ rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 88) [C8 (Z_to_bv 64 W)]
    /\ HEAD <= is_mode st <= SYNC
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112.
Proof.
  intros m L pv z st (HA & H).
  destruct (SrepEntryA.srep_infA_hz_cellsA _ _ _ m L HA pv z st hka_zc_hdrCE H)
    as (kS & W & P8 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & _ & SH0).
  change (ZRepA.hka_hdr GzRepsCAU.HKA_ZC) with 0 in B2, B3, B5, B6, B7.
  rewrite !Z.add_0_r in B2. rewrite !Z.add_0_r in B5. rewrite !Z.add_0_r in B6. rewrite !Z.add_0_r in B7.
  exists kS, W.
  split; [exact P8|]. split; [exact B1|]. split; [exact B2|].
  split.
  { intros iW EW. destruct (B3 iW EW) as (kW & LW & EWa & NE). exists kW. split; [exact LW|]. split; [lia| exact NE]. }
  split; [exact B4|]. split; [exact B5|]. split; [exact B6|]. split; [exact B7|]. split; [exact B8| exact SH0].
Qed.

 
Lemma gz_infrepCA_zcells :
    forall (m : mem) (L : N -> option ablk3) (pv : Z) (z : ZIface.zstrm) (s : InflateState.inflate_state),
      gz_infrep m L pv z s ->
      0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ AddrAUS.img_hi <= pv
      /\ shz0 psegsAUS m (pv + 56) 32
      /\ exists (kS : ablk3) (opq mode W : Z),
           L (InflateState.is_self_blk s) = Some kS
           /\ LibBlkMapA.ab3_addr kS + 96 <= LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS
           /\ LibBlkMapA.ab3_addr kS mod 8 = 0 /\ amem_rng (LibBlkMapA.ab3_addr kS) 96
           /\ AddrAUS.img_hi <= LibBlkMapA.ab3_addr kS
           /\ (pv + 112 <= LibBlkMapA.ab3_addr kS \/ LibBlkMapA.ab3_addr kS + 96 <= pv)
           /\ shz0 psegsAUS m (LibBlkMapA.ab3_addr kS) 96
           /\ match InflateState.is_window_blk s with
              | Some iW => exists kW, L iW = Some kW /\ W = LibBlkMapA.ab3_addr kW /\ iW <> InflateState.is_self_blk s
              | None => W = 0
              end
           /\ 0 <= opq < 2 ^ 64
           /\ rw_cells psegsAUS m (pv + 56)
                (A_iendStmtS.aie_strm (LibBlkMapA.ab3_addr kS) AddrAUS.f_zcalloc AddrAUS.f_zcfree opq)
           /\ rw_cells psegsAUS m (LibBlkMapA.ab3_addr kS) [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
           /\ rw_cells psegsAUS m (LibBlkMapA.ab3_addr kS + 88) [C8 (Z_to_bv 64 W)]
           /\ A_iendStmtS.IE_HEAD <= mode <= A_iendStmtS.IE_SYNC.
Proof.
  intros m L pv z s (HA & s' & SQ & S & W & h & SAt).
  unfold ZiRepA.srep_infA_at_hz in SAt.
  destruct SAt as (ZS & GZ & SC & LN & WK & CD & WN & RG & BLK & WRb & APt & IV & SHD).
  destruct (SrepEntryA.seq_coreCE _ _ SQ) as (Emd & Esf & Ewn).
  destruct BLK as (GS & GW).
  change (ZRepA.hka_hdr GzRepsCAU.HKA_ZC) with 0 in GS, GW.
  pose proof GS as (kS & LS & ES & ZS2).
  destruct IV as (S16 & SLO & SHI & SAM & PLO & PAM & WP & WNZ & _).
  destruct WRb as (WS & _ & _).
  destruct APt as (AP1 & AP2).
  destruct SHD as (SH1 & SH2 & _).
  destruct RG as (MR & _).
  destruct (SrepEntryA.zsrep_cellsCE _ _ _ _ _ _ _ ZS) as (CSt0 & P0 & P8).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in *.
  assert (AS : LibBlkMapA.ab3_addr kS = S) by (unfold LibBlkMapA.ab3_addr; lia).
  split; [exact P0|]. split; [exact P8|]. split; [exact PAM|]. split; [exact PLO|].
  split; [apply (StreamShadowAU.shz0_sub m pv 112 (pv + 56) 32 SH1); clear - P0; lia|].
  exists kS, 0, (is_mode s), W.
  split; [rewrite <- Esf; exact LS|].
  split; [unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size; clear - ES ZS2; lia|].
  rewrite AS.
  split; [clear - S16; rewrite (Z.div_mod S 16) by lia; rewrite S16, Z.add_0_r;
          replace (16 * (S / 16)) with (2 * (S / 16) * 8) by ring; apply Z.mod_mul; lia|].
  split; [clear - SAM; unfold LayoutA.amem_rng in *; lia|].
  split; [exact SLO|].
  split; [clear - AP1; lia|].
  split; [apply (StreamShadowAU.shz0_sub m S 7176 S 96 SH2); clear - SAM; unfold LayoutA.amem_rng, LayoutA.HIGHMEM_LO in *; lia|].
  split.
  {  
    destruct (InflateState.is_window_blk s) as [iW|] eqn:EW.
    - assert (WN0 : W <> 0) by (intros E0; apply WP in E0; congruence).
      unfold ZRepA.ogrant_atA in GW. rewrite Ewn in GW. cbv beta iota in GW.
      pose proof GW as (kW & LW & EWp & _).
      destruct (WNZ WN0) as (WB & LWin & _).
      assert (Pw : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; lia).
      pose proof (AP2 WN0) as (_ & AP3).
      exists kW. split; [exact LW|]. split; [unfold LibBlkMapA.ab3_addr; lia|].
      rewrite <- Esf. apply (SrepEntryA.grant_neqCE 0 L iW (is_self_blk s') W (arr_len (is_window s')) S 7176 GW GS);
        [clear - LWin Pw; lia| lia| clear - AP3; lia].
    - apply WP. exact Ewn. }
  split; [split; [lia| reflexivity]|].
  split; [exact CSt0|].
  split.
  { apply SrepEntryA.rw84_joinCE.
    - apply SrepEntryA.rw_C8CE.
      + pose proof SC as c. apply ISLayout.isl_strm in c. rewrite Z.add_0_r in c. exact c.
      + apply (SrepEntryA.wr_subCE _ _ S 7176); [exact WS| lia| lia| lia].
    - apply SrepEntryA.rw_C4CE.
      + pose proof SC as c. apply ISLayout.isl_mode in c. rewrite <- Emd. exact c.
      + apply (SrepEntryA.wr_subCE _ _ S 7176); [exact WS| lia| lia| lia]. }
  split.
  { apply SrepEntryA.rw_C8CE.
    - pose proof SC as c. apply ISLayout.isl_window in c. exact c.
    - apply (SrepEntryA.wr_subCE _ _ S 7176); [exact WS| lia| lia| lia]. }
  rewrite <- Emd. exact MR.
Qed.
