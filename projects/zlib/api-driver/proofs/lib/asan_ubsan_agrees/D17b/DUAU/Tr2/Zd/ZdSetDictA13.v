From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsModelU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Section Twin.
Context {rc : runConstT}.

Theorem sd_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv dp : Z) (d : list Z) (z : zstrm) (X : deflate_state) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc ZdStmtA.SD_STACK_A -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp ZdStmtA.SD_STACK_A -> Ck6aStmt.ck_tabs_shz0 m ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2 ^ 31 -> 0 < dp ->
  (dp + zlength d <= lo \/ bv_unsigned sp <= dp) ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  ZdStmtA.slice_okA RNG m dp (Z.max 1 (zlength d)) ->
  deflateStateCheck X = false ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  ds_block_start X <= ds_strstart X -> ds_strstart X - ds_block_start X <= 2 ^ 61 ->
  (ds_wrap X = 1 -> AdlerModel.adler_canon (zs_adler z)) ->
  evtF psegs RNG
    (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m X (mkZCall [] 0 z) d in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv X)
         ZdStmtA.SD_STACK_A m (zr_rc zr) (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zr_strm zr) ds' S p gh)
         ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmtA.A_DEFLATESETDICTIONARY) fc None m (seg_rom psegs)).
Proof using .
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv dp d z X
    za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP
    (RI & RS & RF & RV & RB) CKT BI DB DL DP0 DIL IAP RD CHK PB HB BSS BSR ADC.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdStmtA.SD_STACK_A in SPL, SSH, RF. change (288 + 4464) with 4752 in SPL, SSH, RF.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PBf & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & _ & _ & _ & _ & _ & _ & _ & STA & _ & _).
  rewrite PS in STA.
  pose proof (zlength_nonneg d) as DL0.
  destruct (ZdSetDictBrA.slice_atA RNG m dp _ RD ltac:(clear; lia)) as (_ & (DAM & _) & _).
  assert (DPB : dp + Z.max 1 (zlength d) + 8 <= 2 ^ 47) by (clear - DAM; unfold amem_rng, SHB, HIGHMEM_LO in DAM; lia).
  assert (POST : forall (m' : mem) (ds' : deflate_state) (zr : ZRet)
                        (u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 : word),
    munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
    stk psegs m' lo spz -> -2 ^ 31 <= zr_rc zr < 2 ^ 31 ->
    ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zr_strm zr) ds' S p gh ->
    ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv X)
      ZdStmtA.SD_STACK_A m (zr_rc zr) (fun m'' => ZdRepA.srep_defA_at_hz za zf hdr m'' L HA pv (zr_strm zr) ds' S p gh)
      (MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (Z_to_bv 64 (zr_rc zr)) c1 c2 c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               u3 u4 u5 u6) F (ret_pc ra) fc None m' (seg_rom psegs))).
  { intros m' ds' zr u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST' RCR SR'.
    unfold ZdStmtA.zd_retA. exists u0, u1, u2, c1, c2, c3, c4, c5, c6, c7, u3, u4, u5, u6, fc, m'.
    change (bv_unsigned sp) with spz.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RCR|]. split; [exact MU|]. split; [exact WM|].
    split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|]. split; [| exact SR'].
    unfold stk_shz0, ZdStmtA.SD_STACK_A. change (288 + 4464) with 4752. unfold stk_shz0 in SSH.
    apply (A_u32.shz0_munch psegs (ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m');
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia
      | intros x Hx; exact (ZdSetDictA2.outside_bandA RNG m L pv X lo spz x STA LHM RB Hx) | exact SSH | exact MU]. }
  unfold Api14.deflateSetDictionary14_m.
  destruct ((ds_wrap X =? 0) && negb (ds_strstart X =? ds_block_start X)) eqn:G14.
  { apply Bool.andb_true_iff in G14 as [GW GS]. apply Z.eqb_eq in GW. apply Bool.negb_true_iff, Z.eqb_neq in GS.
    cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    assert (KB : forall (m' : mem) (u0 u1 c1 c2 c4 c5 c6 c7 : word),
               munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
               rt_cellsA m' -> stk psegs m' lo spz -> ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z X S p gh ->
               QQ (MS (mkR ra (Z_to_bv 64 spz) gp tp u0 u1 t2 s0 s1 (Z_to_bv 64 (-2)) c1 c2 (Z_to_bv 64 (-2)) c4 c5 c6 c7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs))).
    { intros m' u0 u1 c1 c2 c4 c5 c6 c7 MU WM MI' RT' ST' SR'.
      unfold QQ. rewrite <- ESP. cbv beta.
      apply (POST m' (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR)
               u0 u1 t2 c1 c2 (Z_to_bv 64 (-2)) c4 c5 c6 c7 t3 t4 t5 t6 MU WM MI' RT' ST').
      + cbn [zr_rc zret_of_cs]. unfold Z_STREAM_ERROR. clear; lia.
      + cbn [zr_strm zret_of_cs]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.zs_call_oc.
        exact (ZdSetDictA3.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SR'). }
    destruct (Z.eq_dec (ds_lookahead X) 0) as [L0|L0].
    - exact (ZdSetDictA10.sd_pathb0A RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
               ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               SA H0 ZA ZF MI RTC ST ltac:(clear - SPL; lia) LIH LHM SP47 SP16 SAP RI
               ltac:(apply (rng_sub RNG (spz - 4752) 4752); [exact RF | clear; lia | clear; lia]) RV RB DL DP0 DPB SOK
               GW L0 ltac:(intros E; apply GS; symmetry; exact E) BSS BSR KB).
    - exact (ZdSetDictA10.sd_pathbA RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
               ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               SA H0 ZA ZF MI RTC ST ltac:(clear - SPL; lia) LIH LHM SP47 SP16 SAP RI
               ltac:(apply (rng_sub RNG (spz - 4752) 4752); [exact RF | clear; lia | clear; lia]) RV RB DL DP0 DPB SOK
               (or_intror (or_intror L0)) KB). }
  cbv beta iota.
  assert (BSE0 : ds_wrap X = 0 -> ds_block_start X = ds_strstart X).
  { intros W0. rewrite W0 in G14.
    change ((0 =? 0) && negb (ds_strstart X =? ds_block_start X)) with (negb (ds_strstart X =? ds_block_start X)) in G14.
    apply Bool.negb_false_iff, Z.eqb_eq in G14. symmetry. exact G14. }
  match goal with |- ?G =>
    assert (PBAD : (ds_wrap X = 2 \/ (ds_wrap X = 1 /\ ds_status X <> 42) \/ ds_lookahead X <> 0) -> G);
    [| assert (P0N : ds_wrap X <> 1 -> ds_wrap X <> 2 -> ds_lookahead X = 0 ->
                     (zlength d < ds_w_size X \/ ds_wrap X <> 0) -> G);
       [| assert (P0C : ds_wrap X = 0 -> ds_lookahead X = 0 -> ds_w_size X <= zlength d -> G);
          [| assert (P1 : ds_wrap X = 1 -> ds_status X = 42 -> ds_lookahead X = 0 -> G)]]]
  end.
  -
    intros BADC. rewrite (ZdSetDictA12.sdm_badA X z d CHK BADC). cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdSetDictA10.sd_pathbA RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
             ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             SA H0 ZA ZF MI RTC ST ltac:(clear - SPL; lia) LIH LHM SP47 SP16 SAP RI
             ltac:(apply (rng_sub RNG (spz - 4752) 4752); [exact RF | clear; lia | clear; lia]) RV RB DL DP0 DPB SOK BADC).
    intros m' u0 u1 c1 c2 c4 c5 c6 c7 MU WM MI' RT' ST' SR'.
    unfold QQ. rewrite <- ESP. cbv beta.
    apply (POST m' (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR)
             u0 u1 t2 c1 c2 (Z_to_bv 64 (-2)) c4 c5 c6 c7 t3 t4 t5 t6 MU WM MI' RT' ST').
    + cbn [zr_rc zret_of_cs]. unfold Z_STREAM_ERROR. clear; lia.
    + cbn [zr_strm zret_of_cs]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.zs_call_oc.
      exact (ZdSetDictA3.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SR').
  -
    intros W1 W2 L0 NCL. rewrite (ZdSetDictA12.sdm_ok0A X z d CHK W1 W2 L0). cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdSetDictA5.sd_path0nA RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
             ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD SOK W1 W2 L0
             NCL PB HB BSS BSR BSE0).
    intros m' u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST' SR'.
    unfold QQ. rewrite <- ESP. cbv beta.
    apply (POST m' (ZdSetDictA4.sd_FxA X z (ds_wrap X) d) (zret_of_cs (ds_strm (ZdSetDictA4.sd_FxA X z (ds_wrap X) d)) Z_OK) u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST');
      [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia | exact SR'].
  -
    intros W0 L0 WSD.
    rewrite (ZdSetDictA12.sdm_ok0A X z d CHK ltac:(clear - W0; lia) ltac:(clear - W0; lia) L0). rewrite W0.
    cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdSetDictA9.sd_path0cA RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
             ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD SOK W0 L0
             WSD PB BSS BSR (BSE0 W0)).
    intros m' u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST' SR'.
    unfold QQ. rewrite <- ESP. cbv beta.
    apply (POST m' (ZdSetDictA4.sd_FxA X z 0 d) (zret_of_cs (ds_strm (ZdSetDictA4.sd_FxA X z 0 d)) Z_OK) u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST');
      [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia | exact SR'].
  -
    intros W1 ST42 L0. rewrite (ZdSetDictA12.sdm_ok1A X z d CHK W1 ST42 L0). cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdSetDictA7.sd_path1A RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
             ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD ST42 W1 L0
             (ADC W1) PB HB BSS BSR).
    intros m' u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST' SR'.
    unfold QQ. rewrite <- ESP. cbv beta.
    apply (POST m' (ZdSetDictA4.sd_FxA X (zs_set_adler (adler32_upd (zs_adler z) d) z) 1 d) (zret_of_cs (ds_strm (ZdSetDictA4.sd_FxA X (zs_set_adler (adler32_upd (zs_adler z) d) z) 1 d)) Z_OK) u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST');
      [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia | exact SR'].
  - destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2]; [apply PBAD; left; exact W2|].
    destruct (Z.eq_dec (ds_lookahead X) 0) as [L0|L0]; [|apply PBAD; right; right; exact L0].
    destruct (Z.eq_dec (ds_wrap X) 1) as [W1|W1].
    + destruct (Z.eq_dec (ds_status X) 42) as [ST42|ST42];
        [exact (P1 W1 ST42 L0) | apply PBAD; right; left; exact (conj W1 ST42)].
    + destruct (Z.eq_dec (ds_wrap X) 0) as [W0|W0].
      * destruct (Z_lt_le_dec (zlength d) (ds_w_size X)) as [LT|GE];
          [exact (P0N W1 W2 L0 (or_introl LT)) | exact (P0C W0 L0 GE)].
      * exact (P0N W1 W2 L0 (or_intror W0)).
Qed.

End Twin.
