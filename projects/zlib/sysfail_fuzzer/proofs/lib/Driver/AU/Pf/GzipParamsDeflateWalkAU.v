(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ParamsDeflateHookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflateHdrpDef DeflateParams.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FakeOkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeqParamsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA1W. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA9. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsA13. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflW4A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHdrpU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStrmU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdZbTopU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdParamsA14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflNiA ZdParamsAv0I.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsDeflateSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
Local Ltac shz_trP BF MU :=
  match goal with
  | H : shz0 _ ?m ?P ?n |- shz0 _ ?m' ?P ?n =>
      exact (A_u32.shz0_munch _ _ m m' P n ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity)
               ltac:(apply Z.ltb_lt; reflexivity) BF H MU)
  | H : shz _ ?m ?P ?n |- shz _ ?m' ?P ?n =>
      exact (A_u32.shz_munch _ _ m m' P n ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity)
               ltac:(apply Z.ltb_lt; reflexivity) BF H MU)
  end.
Section Top.
Variable ni:Z.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
Hypothesis HKG : ZdDeflNiA.deflate_hkNiA AI (fun _ _ _ _ => True) GzRepsCAU.HKA_ZC.
Hypothesis BS_ROOM_PA : forall (m : word -> option byte) L HA pv z ds, (ZdRepA.srep_defA_hz (ZRepA.hka_za GzRepsCAU.HKA_ZC) (ZRepA.hka_zf GzRepsCAU.HKA_ZC) (ZRepA.hka_hdr GzRepsCAU.HKA_ZC)) m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Hypothesis AV0_PA : forall za zf hdr (m : word -> option byte) (L : N -> option ablk3) HA pv z ds gzh oc,
  ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> DeflateHdrpDef.HDRP gzh ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= ZIface.zlength l)) ->
  (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
  0 <= oc < 2^31 -> ZArmsD.dslp_deflate_bad gzh ds 0 oc Z_BLOCK = false ->
  cs_avail_in (ds_strm (fst (DeflateGz.deflate_gm gzh ds (mkZCall [] oc z) Z_BLOCK))) = 0.
Hypothesis RDI_PSW_PA : ZdParamsA9.RDI_PSW17A.
Lemma GSN_PA : forall (m : word -> option byte) (L : N -> option ablk3) HA pv z ds level strategy,
  (ZdRepA.srep_defA_hz (ZRepA.hka_za GzRepsCAU.HKA_ZC) (ZRepA.hka_zf GzRepsCAU.HKA_ZC) (ZRepA.hka_hdr GzRepsCAU.HKA_ZC)) m L HA pv z ds -> ZArmsD.dslp_params_d2 ds level strategy = false ->
  ZArmsD.dslp_params_c1 ds level strategy = false -> 0 <= strategy <= Z_FIXED ->
  (negb (strategy =? ds_strategy ds)
   || negb (DeflateParams.cfg_func (ZdParamsA1.lvlA level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
  ZdParamsA1.lvlA level = 0 -> ds_strstart ds = ds_block_start ds -> ds_lookahead ds = 0 -> ds_sym_next ds = 0.
Proof.
  intros m L HA pv z ds level strategy SR _ PC STR _ L0 SB LA.
  destruct (ZArmsD.c1_false_sym ds level strategy PC STR L0 SB LA) as [LV|SN]; [| exact SN].
  destruct SR as (ds' & _ & _ & _ & _ & _ & RD). destruct RD as (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
  - destruct (D0 G) as [_ I]. exact (DeflateInv.di_sn0 _ _ _ _ I LV).
  - destruct (DG G) as ((DI1 & _) & _). destruct DI1 as [_ I]. pose proof (DeflateInv.di_sn0 _ _ _ _ I) as S0.
    assert (E : ds_level (ZdRdiDefU.r_hn ds) = ds_level ds /\ ds_sym_next (ZdRdiDefU.r_hn ds) = ds_sym_next ds)
      by (unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg;
          destruct (ZdRdiDefU.r_hz ds); destruct ds; split; reflexivity).
    destruct E as (E1 & E2). change (ds_level (ZdRdiDefU.r_hn ds) = 0 -> ds_sym_next (ZdRdiDefU.r_hn ds) = 0) in S0.
    rewrite E1, E2 in S0. exact (S0 LV).
Qed.
Theorem deflateParams_stmtA_ok : GzipParamsDeflateSpecAU.native AI ni.
Proof.
  unfold GzipParamsDeflateSpecAU.native.
  intros RNG L HA LA t m AL st LBk F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 lo pv level strategy outp oc z ds junk
    SR (nohead & ni_range) (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP (RI & RS & RF & RV & RB) DCF
    CUR OBUF OCR OB0 OBI OBS OBM OBA OSL LVL STG GUARD D2G PCP TRF HDP NXL LAS HP LBA FAK FAM FA8 SPT ATL TPE RST RSHS
    RIM RIS SSW TTS CKT PVB BLB PVF BLF OLB OFK LAB LAF GZI.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdParamsStmtA.PARAMS_STACK_A in SPL, SSH, RF, SSW.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  set (gzh := DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) in *.
  pose proof SR as SR0.
  destruct SR0 as (X & DQ & (S & p & gh & SA) & R4x & R4y & R4z & RD).
  pose proof (conj R4x (conj R4y R4z)) as R4. clear R4x R4y R4z.
  pose proof R4 as (R4a & (CHK & MTR0 & _) & _).
  assert (EST : ds_status X = ds_status ds) by ZdTwinU.deq_eq DQ.
  destruct (deq_keysP _ _ DQ) as (ESB & EWB & EPB & EHB & EPBB & EWSZ & EHSZ & _).
  assert (ESG : ds_strategy X = ds_strategy ds) by ZdTwinU.deq_eq DQ.
  assert (ELV : ds_level X = ds_level ds) by ZdTwinU.deq_eq DQ.
  assert (ELF : ds_last_flush X = ds_last_flush ds) by ZdTwinU.deq_eq DQ.
  assert (EMT : ds_matches X = ds_matches ds) by ZdTwinU.deq_eq DQ.
  assert (EWZ : ds_w_size X = ds_w_size ds) by ZdTwinU.deq_eq DQ.
  assert (EBV : ds_bi_valid X = ds_bi_valid ds) by ZdTwinU.deq_eq DQ.
  assert (EPN : ds_pending X = ds_pending ds) by ZdTwinU.deq_eq DQ.
  assert (EPBS : ds_pending_buf_size X = ds_pending_buf_size ds) by ZdTwinU.deq_eq DQ.
  assert (EDB : LibRepA.def_blksA X = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (EIV : ZdStmtA.strm_ivlsA L pv X = ZdStmtA.strm_ivlsA L pv ds)
    by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
  assert (CHKX : deflateStateCheck X = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdModelU.deflateStateCheck_false X) CHKX) as SOK.
  assert (H0 : 0 <= ZRepA.hka_hdr GzRepsCAU.HKA_ZC) by (repeat split; first [apply Z.ltb_lt|apply Z.leb_le];reflexivity).
  assert (ZA : 0 < ZRepA.hka_za GzRepsCAU.HKA_ZC < 2 ^ 64) by (repeat split; first [apply Z.ltb_lt|apply Z.leb_le];reflexivity).
  assert (ZF : 0 < ZRepA.hka_zf GzRepsCAU.HKA_ZC < 2 ^ 64) by (repeat split; first [apply Z.ltb_lt|apply Z.leb_le];reflexivity).
  set (za := ZRepA.hka_za GzRepsCAU.HKA_ZC) in *. set (zf := ZRepA.hka_zf GzRepsCAU.HKA_ZC) in *.
  set (hdr := ZRepA.hka_hdr GzRepsCAU.HKA_ZC) in *.
  rewrite <- EIV in SAP.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0.
  destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & PV0 & PV8 & PVH).
  pose proof DI as DI0.
  destruct DI0 as (_ & LVR & BVR & _ & POR & POP & _ & _ & _ & _ & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
  change ZdRepA.DS_SIZE_A with 5968 in GS, AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & _).
  apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IS GS) as KS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IB GB) as KB.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  rewrite <- EDB in RB.
  pose proof (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct WR as (WRS & _ & _ & _ & _ & _).
  change ZdRepA.DS_SIZE_A with 5968 in WRS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  assert (GEO : ZdParamsA1.apaA_geo spz lo pv S).
  { unfold ZdParamsA1.apaA_geo. pose proof STA as STAu.
    unfold amem_rng, SHB in SAM, STAu |- *.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI | exact LIH]. }
  assert (FP : ZdParamsA1.apaA_fp RNG spz pv S).
  { unfold ZdParamsA1.apaA_fp.
    split; [exact RI|]. split; [apply (rng_sub RNG (spz - (112 + 45056)) (112 + 45056)); [exact RF | clear; lia | clear; lia]|].
    split; [exact RgV|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
  assert (ZSc : rw_cells psegsAUS m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
  { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
    apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
    eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
  rewrite PS in C0.
  assert (SCc : rw_cells psegsAUS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
  { apply A_ckitF.rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                | clear - S0; lia | clear - SB0; lia].
    - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact C8s | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia. }
  pose proof SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (ZdParamsA1W.apa_headA RNG F fc spz lo pv S QQ m za zf (ds_status X) level strategy
           ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           GEO FP ST MI RTC ZSc SCc SHZ SHS ZA ZF SOK LVL STG).
  -
    intros m1 y5 y11 y15 y16 y17 MU1 WM1 MI1 RT1 ST1 BAD.
    unfold QQ. rewrite <- ESP.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.dpm_bad gzh ds _ level strategy _ CHK eq_refl
               ltac:(unfold ZdParamsA1.lvlA in BAD; clear - BAD; lia)).
    cbv beta iota. cbn [zr_strm zr_output zr_rc zret_of_cs]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.zs_call_oc.
    replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
    assert (BF1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 112, spz)] x).
    { intros x Hx. cbn [outside]. clear - Hx LHM SPL. unfold SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
    assert (DF1 : forall A n, (A >= spz \/ A + n <= lo) -> disjoint_from [(spz - 112, spz)] A n).
    { intros A n H. cbn [disjoint_from]. clear - H SPL. split; [lia | exact I]. }
    unfold ZdStmtA.zd_retA.
    exists y5, t1, t2, y11, (Z_to_bv 64 strategy), (Z_to_bv 64 (-2)), (Z_to_bv 64 (pv + 56)), y15, y16, y17, t3, t4, t5, t6, fc, m1.
    change (bv_unsigned sp) with spz.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_STREAM_ERROR; clear; lia|].
    split.
    { eapply munch_weaken; [| exact MU1]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx2].
      cbn [outside] in Hx2 |- *. destruct Hx2 as (Hl & _). clear - Hl SPL. split; [lia | exact I]. }
    split; [exact WM1|]. split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|].
    split.
    { unfold stk_shz0, ZdParamsStmtA.PARAMS_STACK_A in SSH |- *.
      exact (A_u32.shz0_munch psegsAUS [(spz - 112, spz)] m m1 (spz - (112 + 45056)) (112 + 45056)
               ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
               BF1 SSH MU1). }
    assert (SH1 : ZdRepA.dsk_shA m1 X S p)
      by exact (ZdLiftKitA.dsk_shA_munchA m m1 _ X X S p SH MU1 BF1 DI DZ eq_refl eq_refl eq_refl eq_refl).
    pose proof (ZdLiftKitA.srep_keepA za zf hdr m m1 L HA pv z X S p gh [(spz - 112, spz)] SA MU1 WM1
                  (DF1 _ _ KV) (DF1 _ _ KS) (DF1 _ _ KW) (DF1 _ _ KP) (DF1 _ _ KH) (DF1 _ _ KB) SH1) as SA1.
    split.
    { exact (ZdParamsA9.srep_defA_tw za zf hdr m1 L HA pv z _ _ S p gh
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.deqs_set_strm ds X (cstrm_of_call (mkZCall [] oc z)) DQ) R4
               (ZdRdiStrmU.rdi_set_strm ds z _ RD)
               (ZdLiftKitA.srep_set_strmA za zf hdr m1 L HA pv z X S p gh _ SA1)). }
    split.
    { cbn [length Z.of_nat]. rewrite Z.add_0_r, Z.sub_0_r.
      exact (cursors_munchP [(spz - 112, spz)] m m1 pv ni 0 outp oc CUR MU1 WM1 (DF1 _ _ KV)). }
    split.
    { exists junk. cbn [length Z.of_nat]. rewrite Z.sub_0_r. change (Stdio.to_bytes []) with (@nil byte).
      apply CB0_consP.
      eapply rw_cells_transport; [exact OBUF | exact MU1 | exact WM1 |].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. apply DF1. clear - OBS. lia. }
    split; [cbn [length Z.of_nat]; lia|]. split; [constructor|].
    split; [exact (ZdHdrpU.HDRP_hpk gzh _ ds eq_refl HDP)|].
    split.
    { apply (AM.AI_frame AI AL RNG st LBk m m1 [(spz - 112, spz)] HP MU1 WM1).
      constructor; [| constructor]. unfold AM.aclient_range, AM.aclient_app_range. left. left. cbn [fst snd].
      clear - ATL SPL SP47. lia. }
    apply (ZdParamsA14.fkk_munchP AI _ [(spz - 112, spz)] AL RNG st LBk m m1 HP MU1).
    intros x Hx O. right. cbn [outside] in O.
    destruct (Z_le_gt_dec (spz - 112) x) as [H1|H1]; [clear - H1 ATL SPL; lia|].
    exfalso. apply O. split; [lia | exact I].
  -
    intros m0 j y5 y17 MU0 WM0 MI0 RT0 ST0 FR0 STR NLR.
    set (nl := ZdParamsA1.lvlA level) in *.
    assert (BF0 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 112, spz)] x).
    { intros x Hx. cbn [outside]. clear - Hx LHM SPL. unfold SHB, HIGHMEM_LO in *. split; [lia | exact I]. }
    assert (DF0 : forall A n, (A >= spz \/ A + n <= lo) -> disjoint_from [(spz - 112, spz)] A n).
    { intros A n H. cbn [disjoint_from]. clear - H SPL. split; [lia | exact I]. }
    assert (LOW0 : forall x, 0 <= x < AddrAUS.img_hi -> outside [(spz - 112, spz)] x).
    { intros x Hx. cbn [outside]. clear - Hx LIH SPL. split; [lia | exact I]. }
    assert (SH0 : ZdRepA.dsk_shA m0 X S p)
      by exact (ZdLiftKitA.dsk_shA_munchA m m0 _ X X S p SH MU0 BF0 DI DZ eq_refl eq_refl eq_refl eq_refl).
    pose proof (ZdLiftKitA.srep_keepA za zf hdr m m0 L HA pv z X S p gh [(spz - 112, spz)] SA MU0 WM0
                  (DF0 _ _ KV) (DF0 _ _ KS) (DF0 _ _ KW) (DF0 _ _ KP) (DF0 _ _ KH) (DF0 _ _ KB) SH0) as SAm0.
    pose proof (ZdParamsA10.dcfg_munchA m m0 _ DCF MU0 LOW0 BF0) as DCF0.
    pose proof DCF0 as (RO0 & SZC0).
    pose proof SAm0 as (_ & _ & _ & _ & _ & _ & SC0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WR0 & _ & _ & _).
    destruct WR0 as (WRS0 & _). change ZdRepA.DS_SIZE_A with 5968 in WRS0.
    assert (MS0 : MemRel.mapped m0 S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS0 | right; exact SIH]).
    pose proof SH0 as (_ & SHS0 & _). change ZdRepA.DS_SIZE_A with 5968 in SHS0.
    pose proof (ZdReset2A1.drA_ms_rwA m0 S p X gh SC0 MS0 ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS0.
    assert (ZSc0 : rw_cells psegsAUS m0 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
    { eapply rw_cells_transport; [exact ZSc | exact MU0 | exact WM0 |]. cbn [cells_size csize].
      apply (ZdLiftKitA.disj_subA _ pv 112 _ _ (DF0 _ _ KV)); clear; lia. }
    assert (SSH0 : stk_shz0 psegsAUS m0 spz (112 + 45056)).
    { unfold stk_shz0 in SSH |- *.
      exact (A_u32.shz0_munch psegsAUS [(spz - 112, spz)] m m0 (spz - (112 + 45056)) (112 + 45056)
               ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
               BF0 SSH MU0). }
    pose proof FP as (_ & _ & _ & _ & _ & RSS).
    destruct R4a as (SGR & LFR & _).
    pose proof DZ as (WBR & HBR & EWS & _ & EHS & _ & _ & _ & _ & _ & EPL & EHL & _ & _).
    assert (WSP : 512 <= ds_w_size X)
      by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; [clear; lia | exact (proj1 WBR)]).
    assert (HSP : 256 <= ds_hash_size X)
      by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; [clear; lia | exact (proj1 HBR)]).
    assert (WP : 0 < ds_w_size ds) by (rewrite <- EWZ; clear - WSP; lia).
    pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HIP & _ & AMP & _ & HIHd & _
                      & AMH & _).
    pose proof AP as AP1. unfold ZdRepA.dsk_apartA in AP1. change ZdRepA.DS_SIZE_A with 5968 in AP1.
    cbn [ZdRepA.all_apartA] in AP1. destruct AP1 as (AV1 & _). rewrite !Forall_cons_iff in AV1. cbn [fst snd] in AV1.
    destruct AV1 as (AVS1 & AVW1 & AVP1 & AVH1 & AVB1 & _).
    assert (ISd : In (ds_self_blk X) (LibRepA.def_blksA ds)) by (rewrite <- EDB; exact IS).
    assert (IHd : In bh (LibRepA.def_blksA ds)) by (rewrite <- EDB; exact IH).
    assert (IPd : In bp (LibRepA.def_blksA ds)) by (rewrite <- EDB; exact IP).
    destruct (grant_factsP hdr L pv ds _ _ _ LBk H0 GS ISd BLB) as (GFS1 & GFS2 & GFS3 & GFS4).
    destruct (grant_factsP hdr L pv ds _ _ _ LBk H0 GH IHd BLB) as (GFH1 & GFH2 & GFH3 & GFH4).
    destruct (grant_factsP hdr L pv ds _ _ _ LBk H0 GP IPd BLB) as (GFP1 & GFP2 & GFP3 & GFP4).
    pose proof (AM.AI_frame AI AL RNG st LBk m m0 [(spz - 112, spz)] HP MU0 WM0
                  ltac:(constructor; [| constructor]; unfold AM.aclient_range, AM.aclient_app_range; left; left;
                        cbn [fst snd]; clear - ATL SPL SP47; lia)) as HP0.
    assert (FK0 : FrameA.fk_keep_out (ZdParamsStmtA.strm_rngsA L pv ds ++ [(outp, oc)]) LBk m m0).
    { apply (ZdParamsA14.fkk_munchP AI _ [(spz - 112, spz)] AL RNG st LBk m m0 HP MU0).
      intros x Hx O. right. cbn [outside] in O.
      destruct (Z_le_gt_dec (spz - 112) x) as [H1|H1]; [clear - H1 ATL SPL; lia|].
      exfalso. apply O. split; [clear - H1; lia | exact I]. }
    pose proof (cursors_munchP [(spz - 112, spz)] m m0 pv ni 0 outp oc CUR MU0 WM0 (DF0 _ _ KV)) as CUR0.
    assert (OBUF0 : rw_cells psegsAUS m0 outp [CB (Z.to_nat oc) junk]).
    { eapply rw_cells_transport; [exact OBUF | exact MU0 | exact WM0 |].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - OCR; lia). apply DF0. clear - OBS. lia. }
    assert (RSTK : rng RNG lo (spz - lo))
      by (apply (rng_sub RNG lo (ABase.al_top AL - lo)); [exact RST | clear; lia | clear - SPT; lia]).
    pose proof (ZdLiftKitA.slice_munchA RNG m m0 _ _ _ (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ _ _ H0 GH IH RB)
                  MU0 WM0 BF0) as SLH0.
    pose proof (ZdLiftKitA.slice_munchA RNG m m0 _ _ _ (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ _ _ H0 GP IP RB)
                  MU0 WM0 BF0) as SLP0.
    assert (SSK0 : stk_shz0 psegsAUS m0 (spz - 112) Callee6a.AM_STK).
    { unfold stk_shz0, Callee6a.AM_STK in SSH0 |- *.
      apply (ShadowKitA.shz0_sub psegsAUS m0 (spz - (112 + 45056)) (112 + 45056));
        [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
        | exact SSH0]. }
    set (Wsw := [(p_head p, p_head p + 2 * ds_hash_size X); (p_prev p, p_prev p + 2 * ds_w_size X);
                 (S + 5960, S + 5964); (S + 5928, S + 5932); (S + 152, S + 212); (lo, spz)]).
    assert (INSW : forall x, ~ outside Wsw x ->
              (p_head p <= x < p_head p + 2 * arr_len (ds_head X)) \/ (p_prev p <= x < p_prev p + 2 * arr_len (ds_prev X))
              \/ (S <= x < S + 5968) \/ (lo <= x < spz)).
    { intros x O. destruct (not_outside_inP Wsw x O) as (u & v & I & R). unfold Wsw in I. cbn [In] in I.
      destruct I as [E|[E|[E|[E|[E|[E|[]]]]]]]; injection E as E1 E2; subst u v.
      - left. clear - R EHL. lia.
      - right. left. clear - R EPL. lia.
      - right. right. left. clear - R. lia.
      - right. right. left. clear - R. lia.
      - right. right. left. clear - R. lia.
      - right. right. right. clear - R. lia. }
    assert (OUTW : forall x,
              outside ((ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + oc)] ++ ZdParamsStmtA.fake_ivlsA AL) ++ [(lo, spz)]) x ->
              outside ([(spz - 112, spz)] ++ Wsw) x).
    { intros x O. apply ZdLiftKitA.outside_appA in O as [O1 O2]. apply ZdLiftKitA.outside_appA in O1 as [O1 _].
      cbn [outside] in O2. destruct O2 as (O2 & _).
      apply (outside_coverP _ (ZdStmtA.strm_ivlsA L pv ds)); [| exact O1].
      intros u v I R. unfold Wsw in I. cbn [In app] in I.
      destruct I as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; injection E as E1 E2; subst u v.
      - exfalso. apply O2. clear - R SPL. lia.
      - apply GFH3. clear - R EHL. lia.
      - apply GFP3. clear - R EPL. lia.
      - apply GFS3. clear - R. lia.
      - apply GFS3. clear - R. lia.
      - apply GFS3. clear - R. lia.
      - exfalso. apply O2. clear - R. lia. }
    assert (SWP : forall (mS m' : mem) cursor ai no ao (cs : list cell),
              AM.AHEAP AI AL RNG st LBk mS -> munch Wsw mS m' -> wmono psegsAUS mS m' ->
              ZdDeflRepA.zs_cursorsA mS pv cursor ai no ao -> rw_cells psegsAUS mS outp cs -> Z.of_nat (cells_size cs) = oc ->
              rt_cellsA mS -> stk_shz0 psegsAUS mS spz (112 + 45056) ->
              AM.AHEAP AI AL RNG st LBk m'
              /\ FrameA.fk_keep_out (ZdParamsStmtA.strm_rngsA L pv ds ++ [(outp, oc)]) LBk mS m'
              /\ ZdDeflRepA.zs_cursorsA m' pv cursor ai no ao /\ rw_cells psegsAUS m' outp cs
              /\ rt_cellsA m' /\ stk_shz0 psegsAUS m' spz (112 + 45056)).
    { intros mS m' cursor ai no ao cs HPS MUS WMS CURS OBS' SZ RTS SSHS.
      split; [|split; [|split; [|split; [|split]]]].
      - apply (AM.AI_frame AI AL RNG st LBk mS m' Wsw HPS MUS WMS).
        unfold Wsw.
        constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]];
          unfold AM.aclient_range, AM.aclient_app_range; cbn [fst snd].
        + right. left. destruct GFH1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2 EHL; lia].
        + right. left. destruct GFP1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2 EPL; lia].
        + right. left. destruct GFS1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2; lia].
        + right. left. destruct GFS1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2; lia].
        + right. left. destruct GFS1 as (bk & Ib & B1 & B2). exists bk. split; [exact Ib | clear - B1 B2; lia].
        + left. left. clear - ATL SPL SP47. lia.
      - apply (ZdParamsA14.fkk_munchP AI _ Wsw AL RNG st LBk mS m' HPS MUS).
        intros x Hx O. destruct (INSW x O) as [R|[R|[R|R]]].
        + left. apply in_franges_appP. exact (GFH2 x R).
        + left. apply in_franges_appP. exact (GFP2 x R).
        + left. apply in_franges_appP. exact (GFS2 x R).
        + right. clear - R ATL. lia.
      - apply (cursors_munchP Wsw mS m' pv cursor ai no ao CURS MUS WMS).
        unfold Wsw. cbn [disjoint_from].
        repeat split; try exact I; clear - AVS1 AVP1 AVH1 KV EHL EPL SPL; lia.
      - eapply rw_cells_transport; [exact OBS' | exact MUS | exact WMS |]. rewrite SZ.
        assert (DH : outp + oc <= p_head p \/ p_head p + 2 * arr_len (ds_head X) <= outp).
        { apply disj_ptsP; [clear - OCR; lia | clear - EHL HSP; lia | intros a Ha R; exact (proj2 (OBA a Ha) (GFH4 a R))]. }
        assert (DPv : outp + oc <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev X) <= outp).
        { apply disj_ptsP; [clear - OCR; lia | clear - EPL WSP; lia | intros a Ha R; exact (proj2 (OBA a Ha) (GFP4 a R))]. }
        assert (DSs : outp + oc <= S \/ S + 5968 <= outp).
        { apply disj_ptsP; [clear - OCR; lia | clear; lia | intros a Ha R; exact (proj2 (OBA a Ha) (GFS4 a R))]. }
        unfold Wsw. cbn [disjoint_from].
        repeat split; try exact I; clear - DH DPv DSs OBS EHL EPL; lia.
      - apply (A_dkitF.rt_cellsA_hiW Wsw mS m' RTS MUS WMS).
        unfold Wsw.
        constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]];
          cbn [fst]; clear - HIP HIHd SIH LIH; lia.
      - unfold stk_shz0 in SSHS |- *.
        apply (A_u32.shz0_munch psegsAUS Wsw mS m' (spz - (112 + 45056)) (112 + 45056)
                 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia));
          [| exact SSHS | exact MUS].
        intros x Hx. unfold Wsw. cbn [outside].
        unfold amem_rng in AMP, AMH, SAM. unfold SHB, HIGHMEM_LO in *.
        repeat split; try exact I; clear - Hx AMP AMH SAM LHM SPL EHL EPL; lia. }
    assert (NOFL : forall (x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 : word),
              ((strategy = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func nl)
               \/ ds_last_flush ds = -2) ->
              evtF psegsAUS RNG QQ
                (MState.MS (mkR ra (Z_to_bv 64 (spz - 112)) gp tp x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) x10
                         (Z_to_bv 64 nl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
                         (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200)))
                         (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAUS.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAUS.d_configuration_table)) x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (AddrAUS.f_deflateParams + 0x228)) fc None m0 (seg_rom psegsAUS))).
    { intros x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 NF.
      unfold QQ.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.dpm_noflush gzh ds _ level strategy nl CHK eq_refl NLR STR NF).
      cbv beta iota. cbn [zr_strm zr_output zr_rc zret_of_cs]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.zs_call_oc.
      replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.deqs_twin16 ds X DQ WP) as DQY.
      pose proof (ZdParamsKitA.kitp_srep_twin16A za zf hdr m0 L HA pv z X S p gh SAm0) as SAY0.
      pose proof (ZdLiftKitA.srep_set_strmA za zf hdr m0 L HA pv z _ S p gh (cstrm_of_call (mkZCall [] oc z)) SAY0)
        as SAY.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.deqs_set_strm ds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 X) (cstrm_of_call (mkZCall [] oc z)) DQY) as DQC.
      pose proof SAY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY & _ & _ & _ & _ & _ & _ & _ & _ & DIY & _).
      pose proof (ZdParamsA9.shape0A _ _ S p DQC DZY DIY) as SHC.
      set (Y := set_strm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 X) (cstrm_of_call (mkZCall [] oc z))) in *.
      assert (EHY : arr_len (ds_head Y) = arr_len (ds_head X)) by reflexivity.
      assert (EPY : arr_len (ds_prev Y) = arr_len (ds_prev X)) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16_len X).
      assert (EWY : arr_len (ds_window Y) = arr_len (ds_window X)) by reflexivity.
      assert (EBY : arr_len (ds_pending_buf Y) = arr_len (ds_pending_buf X)) by reflexivity.
      eapply (ZdParamsA13.dp_swA RNG F fc za zf hdr m0 L HA pv z Y S p gh lo spz nl strategy j _
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                ra gp tp x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31
                SAY ltac:(clear - SPL; lia) SP16 SP47 LHM RI RS RSTK RgS RSS
                ltac:(rewrite EHY; exact SLH0) ltac:(rewrite EPY; exact SLP0)
                ltac:(clear - KS; lia) ltac:(rewrite EHY; clear - KH; lia) ltac:(rewrite EPY; clear - KP; lia)
                ltac:(clear - KV; lia) ltac:(rewrite EWY; clear - KW; lia) ltac:(rewrite EBY; clear - KB; lia)
                ST0 SSK0 MI0 RT0 FR0 DCF0 NLR ltac:(clear - STR; lia)
                ltac:(intros i Hi; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.head16 _ _ DQY); rewrite EHY, EHL in Hi; exact Hi)
                ltac:(intros i _; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16_range X i))
                ltac:(change (ds_matches Y) with (ds_matches X); rewrite EMT; exact MTR0)).
      intros m' y5' y6' y7' y11' y14' y15' y16' y17' y28' y29' y30' y31' MU' WM' MI' ST' SA'.
      cbv beta. rewrite <- ESP.
      destruct (SWP m0 m' ni 0 outp oc [CB (Z.to_nat oc) junk] HP0 MU' WM' CUR0 OBUF0
                  ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear - OCR; lia); reflexivity)
                  RT0 SSH0)
        as (HPm & FKm & CURm & OBm & RTm & SSHm).
      unfold ZdStmtA.zd_retA.
      exists y5', y6', y7', y11', (Z_to_bv 64 strategy), (Z_to_bv 64 0), y14', y15', y16', y17', y28', y29', y30', y31', fc, m'.
      change (bv_unsigned sp) with spz.
      split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; clear; lia|].
      split.
      { eapply munch_weaken; [exact OUTW|].
        apply (munch_trans _ m m0 m').
        - eapply munch_weaken; [| exact MU0]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx _]. exact Hx.
        - eapply munch_weaken; [| exact MU']. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx]. exact Hx. }
      split; [exact (wmono_trans psegsAUS m m0 m' WM0 WM')|]. split; [exact MI'|]. split; [exact RTm|].
      split; [exact ST'|].
      split; [unfold ZdParamsStmtA.PARAMS_STACK_A; exact SSHm|].
      assert (CCn : (negb (strategy =? ds_strategy (set_strm ds (cstrm_of_call (mkZCall [] oc z))))
                     || negb (DeflateParams.cfg_func nl
                              =? DeflateParams.cfg_func (ds_level (set_strm ds (cstrm_of_call (mkZCall [] oc z)))))) = true ->
                    ds_strstart (set_strm ds (cstrm_of_call (mkZCall [] oc z)))
                    = ds_block_start (set_strm ds (cstrm_of_call (mkZCall [] oc z)))
                    /\ ds_lookahead (set_strm ds (cstrm_of_call (mkZCall [] oc z))) = 0
                    /\ (nl = 0 -> ds_sym_next (set_strm ds (cstrm_of_call (mkZCall [] oc z))) = 0)).
      { change (ds_strategy (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_strategy ds).
        change (ds_level (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_level ds).
        change (ds_strstart (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_strstart ds).
        change (ds_block_start (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_block_start ds).
        change (ds_lookahead (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_lookahead ds).
        change (ds_sym_next (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_sym_next ds).
        intros CH. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.d2_window ds level strategy D2G NLR STR NF CH) as (W1 & W2).
        split; [exact W1|]. split; [exact W2|].
        intros L0. exact (GSN_PA m L HA pv z ds level strategy SR D2G PCP STR CH L0 W1 W2). }
      split; [exact (ZdParamsA9.srep_defA_sw RDI_PSW_PA za zf hdr m' L HA pv z _ _ S p gh nl strategy DQC SHC R4 NLR STR
                       (ZdRdiStrmU.rdi_set_strm ds z _ RD) CCn SA')|].
      split.
      { cbn [length Z.of_nat]. rewrite Z.add_0_r, Z.sub_0_r. exact CURm. }
      split.
      { exists junk. cbn [length Z.of_nat]. rewrite Z.sub_0_r. change (Stdio.to_bytes []) with (@nil byte).
        apply CB0_consP. exact OBm. }
      split; [cbn [length Z.of_nat]; clear - OCR; lia|]. split; [constructor|].
      split; [apply (ZdHdrpU.HDRP_hpk _ _ ds); [rewrite ZdHdrpU.hp_params_switch; reflexivity | exact HDP]|].
      split; [exact HPm|].
      exact (fkk_transP _ LBk m m0 m' FK0 FKm). }
    apply (ZdParamsA2.apa_cmpA RNG F fc pv S nl strategy (ds_strategy X) (ds_level X) za zf QQ m0
             _ _ _ _ _ _ _ _ _ _ _ _
             ra (Z_to_bv 64 (spz - 112)) gp tp y5 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 9)
             (Z_to_bv 64 (shadow_of (pv + 56))) y17 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             RI RgS RSS RS RgV PV0 PV8 ltac:(clear - STA; unfold amem_rng, SHB, HIGHMEM_LO in STA; lia)
             S0 S8 ltac:(clear - S47; lia) ZSc0 CMS0 SHS0 SZC0 RO0 LVR NLR STR ltac:(rewrite ESG; exact SGR)).
    +
      intros y13 y14 y15 E1 E2. apply NOFL. left. split; [rewrite <- ESG; exact E1|].
      apply cfg_func_eqP. rewrite <- ELV. exact E2.
    +
      intros y13 y14 y15 NE.
      assert (CLF0 : rw_cells psegsAUS m0 (S + 76) [C4 (Z_to_bv 64 (ds_last_flush X))]).
      { apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_last_flush _ _ _ _ SC0)
                                  | eapply A_ckitF.mapped_sub'; [exact MS0 | clear; lia | clear; lia]
                                  | clear - S0; lia | clear - S47; lia]. }
      apply (ZdParamsA2.apa_lfA RNG F fc spz S (ds_last_flush X) QQ m0
               ra (Z_to_bv 64 (spz - 112)) gp tp y5 t1 t2 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 pv) (Z_to_bv 64 nl)
               (Z_to_bv 64 strategy) y13 y14 y15 (Z_to_bv 64 (shadow_of (pv + 56))) y17 (Z_to_bv 64 (S + 196))
               s3 (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAUS.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAUS.d_configuration_table)) s9 s10 s11
               t3 t4 t5 t6
               RI RgS RSS S0 S8 ltac:(clear - S47; lia) CLF0 SHS0 ltac:(rewrite ELF; exact LFR)).
      * intros y14' EL. apply NOFL. right. rewrite <- ELF. exact EL.
      *
        intros NLF.
        assert (FLc : strategy <> ds_strategy ds \/ DeflateParams.cfg_func (ds_level ds) <> DeflateParams.cfg_func nl).
        { destruct NE as [N|N]; [left; rewrite <- ESG; exact N|].
          right. intros E. apply N. apply cfg_func_eqP. rewrite ELV. exact E. }
        assert (LFN : ds_last_flush ds <> -2) by (rewrite <- ELF; exact NLF).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.pflush_true ds level strategy nl eq_refl NLR STR FLc LFN) as PF.
        assert (GD : ZArmsD.dslp_deflate_bad gzh ds 0 oc Z_BLOCK = false)
          by (destruct GUARD as [G|G]; [rewrite PF in G; discriminate | exact G]).
        assert (HINs : ZdHdrpU.HIN (set_strm ds (cstrm_of_call (mkZCall [] oc z)))).
        { pose proof DZ as (_ & HBR' & _ & _ & _ & _ & _ & ELB & _ & _ & _ & _ & _ & EPBz).
          pose proof RG as (_ & PNR & _).
          assert (L7 : 128 <= ds_lit_bufsize X <= 32768).
          { rewrite ELB. split; [change 128 with (2 ^ 7) | change 32768 with (2 ^ 15)];
              apply Z.pow_le_mono_r; clear - HBR'; lia. }
          unfold ZdHdrpU.HIN.
          change (ds_bi_valid (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_bi_valid ds).
          change (ds_pending (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_pending ds).
          change (ds_pending_buf_size (set_strm ds (cstrm_of_call (mkZCall [] oc z)))) with (ds_pending_buf_size ds).
          change (cs_avail_out (ds_strm (set_strm ds (cstrm_of_call (mkZCall [] oc z))))) with oc.
          rewrite <- EBV, <- EPN, <- EPBS. clear - BVR PNR POR POP EPBz L7 OCR. lia. }
        pose proof (ZdHdrpU.HDRP_params_pm gzh ds (mkZCall [] oc z) level strategy HDP HINs) as HDPF.
        unfold QQ.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.dpm_flush gzh ds _ level strategy nl CHK eq_refl NLR STR FLc LFN) in HDPF |- *.
        assert (SPM : bv_unsigned (Z_to_bv 64 (spz - 112)) = spz - 112)
          by (apply unsigned_lit; clear - SP47 SPL LHM; unfold HIGHMEM_LO in LHM; lia).
        assert (PVLB : pv + 112 <= lo).
        { destruct PVB as (b & Ib & B1 & B2). pose proof (AM.AI_block_bounds AI _ _ _ _ _ b HP Ib) as (_ & _ & E).
          clear - B2 E ATL. lia. }
        assert (KR0 : Forall (fun r => fst r + snd r <= lo) (ZcDeflStmtA.strm_rngsA L pv ds)).
        { unfold ZcDeflStmtA.strm_rngsA. constructor; [cbn [fst snd]; exact PVLB|].
          apply flat_map_forallP. intros b blk Ib Eb. cbn [fst snd].
          pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP (BLB b blk Ib Eb)) as (_ & _ & E).
          unfold ArmStmtSAU.to_ablock in E. cbn [ABase.ab_addr ABase.ab_size] in E. clear - E ATL. lia. }
        assert (KR1 : Forall (fun r => fst r + snd r <= lo \/ spz - 112 <= fst r) (ZcDeflStmtA.strm_rngsA L pv ds))
          by (eapply Forall_impl; [| exact KR0]; intros r Hr; left; exact Hr).
        assert (TTS0 : TreesApiF6a.trees_tab_shz m0).
        { pose proof TTS as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
          unfold TreesApiF6a.trees_tab_shz.
          refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))));
            shz_trP BF0 MU0. }
        assert (CKT0 : Ck6aStmt.ck_tabs_shz0 m0).
        { pose proof CKT as (T1 & T2 & T3). unfold Ck6aStmt.ck_tabs_shz0. refine (conj _ (conj _ _)); shz_trP BF0 MU0. }
        assert (SSZ1 : stk_shz0 psegsAUS m0 (spz - 112) ZcDeflStmtA.DEFL_STACK_A).
        { unfold stk_shz0, ZcDeflStmtA.DEFL_STACK_A in SSH0 |- *.
          apply (ShadowKitA.shz0_sub psegsAUS m0 (spz - (112 + 45056)) (112 + 45056));
            [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
            | exact SSH0]. }
        assert (SSW1 : ShadowWrA.stk_shw psegsAUS m0 (spz - 112) ZcDeflStmtA.DEFL_STACK_A).
        { unfold ShadowWrA.stk_shw, ZcDeflStmtA.DEFL_STACK_A in SSW |- *.
          pose proof (ZdLiftKit4A.shw_subA m (spz - (112 + 45056)) (112 + 45056) (spz - 112 - 45056) 45056
                        ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia) SSW) as W0.
          unfold ShadowWrA.shw in W0 |- *. exact (wr_at_transport psegsAUS m m0 _ _ W0 WM0). }
        pose proof (ZdLiftKitA.slice_munchA RNG m m0 _ _ _ OSL MU0 WM0 BF0) as OSL0.
        assert (OBA2 : forall a, outp - 1 <= a < outp + oc ->
                  ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA L pv ds) a /\ ((@nil Z)<>[] -> ~ (ni - 1 <= a < ni + zlength (@nil Z)))).
        { intros a Ha. split.
          - intros Hin. destruct (rngs_fpP L pv ds a Hin) as [F1|F1];
              [exact (proj1 (OBA a Ha) F1) | exact (proj2 (OBA a Ha) F1)].
          - congruence. }
        assert (BLF2 : Forall (fun r => fst r + snd r <= ABase.al_fake AL \/ ABase.al_fake AL + AFake_iface.FAKESZ <= fst r)
                         (ZdDeflW4A.blk_rngsA L ds)).
        { unfold ZdDeflW4A.blk_rngsA. apply flat_map_forallP. intros b blk Ib Eb. exact (BLF b blk Ib Eb). }
        assert (LAF2 : Forall (fun blk => snd (fst blk) + snd blk <= ABase.al_fake AL
                                         \/ ABase.al_fake AL + AFake_iface.FAKESZ <= snd (fst blk)) LA).
        { apply Forall_forall. intros blk I. exact (LAF blk I). }
        assert (BY0 : bytes_at psegsAUS m0 ni (Stdio.to_bytes [])).
        { change (Stdio.to_bytes []) with (@nil byte). unfold bytes_at.
          split; [clear -ni_range;lia|]. split; [cbn;clear -ni_range;lia|].
          intros i Hi; cbn in Hi; clear -Hi;lia. }
        eapply (ZdParamsA6.apa_callA RNG F fc pv nl strategy _ m0
                  ra (Z_to_bv 64 (spz - 112)) gp tp y5 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (S + 200))
                  (Z_to_bv 64 (ds_last_flush X)) (Z_to_bv 64 (-2)) y15 (Z_to_bv 64 (shadow_of (pv + 56))) y17
                  (Z_to_bv 64 (S + 196)) s3 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200)))
                  (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAUS.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAUS.d_configuration_table)) s9 s10 s11 t3 t4 t5 t6 RI).
        eapply (evtF_cut psegsAUS).
        { exact (HKG AL RNG st LBk m0 L HA t LA gzh F fc
                   (Z_to_bv 64 (AddrAUS.f_deflateParams + 0x2a4)) (Z_to_bv 64 (spz - 112)) gp tp y5 t1 t2
                   (Z_to_bv 64 S) (Z_to_bv 64 (S + 200)) (Z_to_bv 64 strategy) (Z_to_bv 64 (ds_last_flush X)) (Z_to_bv 64 (-2)) y15
                   (Z_to_bv 64 (shadow_of (pv + 56))) y17 (Z_to_bv 64 (S + 196)) (Z_to_bv 64 pv)
                   (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (shadow_of (S + 196))) (Z_to_bv 64 AddrAUS.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAUS.d_configuration_table))
                   (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s11 t3 t4 t5 t6
                   lo pv Z_BLOCK ni outp oc [] z ds junk (or_introl eq_refl)
                   (ZdParamsA9.srep_defA_tw za zf hdr m0 L HA pv z ds X S p gh DQ R4 RD SAm0) nohead eq_refl I (fun _ _ _ => I) HDP
                   (fun G => conj (GZI G) (NXL G))
                   (fun blk I => ZdLiftKitA.slice_munchA RNG m m0 _ _ _ (LAS blk I) MU0 WM0 BF0) LAB LAF2 BLB PVB HP0 LBA
                   FAK FAM FA8 MI0 RT0 ltac:(rewrite SPM; exact ST0) ATL
                   ltac:(rewrite SPM; unfold ZcDeflStmtA.DEFL_STACK_A; clear - SPL; lia)
                   ltac:(rewrite SPM; clear - SPT; lia) ltac:(rewrite SPM; clear - SP16; Z.div_mod_to_equations; lia)
                   ltac:(rewrite SPM; exact SSZ1) ltac:(rewrite SPM; exact SSW1) TPE
                   ltac:(vm_compute; reflexivity) FRM TTS0 DCF0 CKT0 STI PVLB ltac:(rewrite SPM; exact KR1)
                   CUR0 BY0 (Forall_nil _) ltac:(change (zlength (@nil Z)) with 0; clear; lia) OBUF0 OCR
                   ltac:(congruence) OB0 OBI
                   ltac:(congruence)
                   ltac:(clear - OBM; unfold amem_rng, SHB, HIGHMEM_LO in OBM; lia)
                   ltac:(congruence)
                   ltac:(rewrite SPM; clear - OBS SPL; lia) OBA2 OFK
                   ltac:(intros H; change (zlength (@nil Z)) with 0 in H; clear - H; lia)
                   (fun _ => OSL0)
                   ltac:(intros positive; destruct (ZdLiftKit2A.slice_atA RNG m0 outp oc OSL0 positive) as (_ & w & r & sh);
                         exact (conj (ZdLiftKit4A.rwin_of_winA m0 outp oc oc w positive ltac:(clear -OCR;lia)) (conj sh r)))
                   ltac:(congruence)
                   (ZdLiftKitA.slice_munchA RNG m m0 _ _ _ RV MU0 WM0 BF0) OLB BLF2
                   ltac:(unfold FakeOkA.fake_okA; cbn [fst snd];
                         unfold ZdParamsStmtA.fake_apartA in PVF; destruct PVF as [V|V]; [left | right; left]; exact V)
                   RST RSHS RIM RIS ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; clear; lia) GD). }
        intros ms1 POST1.
        pose proof (AV0_PA za zf hdr m0 L HA pv z ds gzh oc
                      (ZdParamsA9.srep_defA_tw za zf hdr m0 L HA pv z ds X S p gh DQ R4 RD SAm0) HDP NXL
                      (ltac:(intro;congruence)) OCR GD) as AVL1.
        destruct (DeflateGz.deflate_gm gzh ds (mkZCall [] oc z) Z_BLOCK) as [y1 zr1] eqn:EDG.
        try (rewrite EDG in AVL1). try (rewrite EDG in HDPF). cbn [fst] in AVL1.
        pose proof (ZDefKeepG.deflate_gm_facts _ _ _ _ _ _ EDG CHK) as (BKE & _).
        pose proof BKE as BKE'. unfold DeflInvBk.bk in BKE'. injection BKE' as B1 B2 B3 B4 B5 B6 B7 B8.
        assert (EZR : zr1 = zret_of_cs (ds_strm y1) (zr_rc zr1)).
        { pose proof EDG as EDG'. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.deflate_gm_eq in EDG'. injection EDG' as E1 E2.
          rewrite <- E2, E1. reflexivity. }
        set (e1 := zr_rc zr1) in *. clearbody e1. subst zr1.
        cbv beta iota in POST1, HDPF |- *.
        destruct POST1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fc' & m2 & jk2
                           & E2 & FRM2 & RCR & AG2 & FK2 & GR2 & MI2 & RT2 & ST2 & SSZ2 & HP2 & TTS2 & DCF2 & CKT2
                           & SR2 & GZ2 & HDY1 & CUR2 & OBUF2 & CNS & OLE2 & OBY2).
        subst ms1. rewrite (ret_pc_even (AddrAUS.f_deflateParams + 0x2a4)) by (first [clear; lia | reflexivity]).
        cbn [zr_rc zr_strm zr_output zr_consumed zret_of_cs] in RCR, CUR2, OBUF2, CNS, OLE2, OBY2 |- *.
        rewrite SPM in AG2, ST2, SSZ2.
        change (zlength (@nil Z)) with 0 in CUR2, CNS.
        destruct SR2 as (y2 & DQ2 & (S2 & p2 & gh2 & SAt2) & R42x & R42y & R42z & RD2).
        pose proof (conj R42x (conj R42y R42z)) as R42. clear R42x R42y R42z.
        destruct (deq_keysP _ _ DQ2) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12).
        pose proof SAt2 as (_ & PS2 & S20 & S28 & _ & _ & SC2 & _ & _ & RG2 & DZ2 & _ & _ & _ & _ & _ & BL2 & WR2 & AP2
                            & DI2 & SH2).
        pose proof BL2 as (GS2 & (bw2 & EBW2 & GW2) & (bp2 & EBP2 & GP2) & (bh2 & EBH2 & GH2) & (bb2 & EBB2 & GB2) & _).
        change ZdRepA.DS_SIZE_A with 5968 in GS2.
        assert (ES2 : S2 = S).
        { rewrite K1, B1, <- ESB in GS2. exact (grant_sameP _ _ _ _ _ _ _ GS2 GS). }
        subst S2.
        assert (EDB2 : LibRepA.def_blksA y2 = LibRepA.def_blksA ds).
        { rewrite (ZdLiftKitA.def_blksA_deq _ _ DQ2). unfold LibRepA.def_blksA. rewrite B1, B2, B3, B4, B5. reflexivity. }
        pose proof (ZdRepLawsA.in_def_blks y2) as (IS2 & IW2 & IP2 & IH2 & IB2).
        specialize (IW2 bw2 EBW2). specialize (IP2 bp2 EBP2). specialize (IH2 bh2 EBH2). specialize (IB2 bb2 EBB2).
        pose proof SAP as SAP2.
        assert (EIV2 : ZdStmtA.strm_ivlsA L pv y2 = ZdStmtA.strm_ivlsA L pv X)
          by (unfold ZdStmtA.strm_ivlsA; rewrite EDB2, EDB; reflexivity).
        rewrite <- EIV2 in SAP2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IS2 GS2) as KS2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IW2 GW2) as KW2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IP2 GP2) as KP2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IH2 GH2) as KH2.
        pose proof (ZdLiftKit2A.grant_stkA hdr L pv y2 lo spz _ _ _ H0 SAP2 IB2 GB2) as KB2.
        destruct WR2 as (WRS2 & _). change ZdRepA.DS_SIZE_A with 5968 in WRS2.
        pose proof DI2 as (_ & _ & _ & _ & _ & _ & SSn2 & LAR2 & _ & _ & SIH2 & S472 & _).
        unfold ZdRepA.DS_SIZE_A in S472.
        assert (MS2 : MemRel.mapped m2 S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS2 | right; exact SIH2]).
        pose proof (ZdReset2A1.drA_ms_rwA m2 S p2 y2 gh2 SC2 MS2 ltac:(clear - S0; lia) ltac:(clear - S47; lia)) as CMS2.
        pose proof SH2 as (SHZ2 & SHS2 & _). rewrite PS2 in SHZ2. change ZdRepA.DS_SIZE_A with 5968 in SHS2.
        pose proof RG2 as (_ & _ & _ & _ & SSR2 & _).
        pose proof DQ2 as (_ & _ & _ & BSS1 & _).
        pose proof (BS_ROOM_PA m2 L HA pv _ y1 (ZdParamsA9.srep_defA_tw za zf hdr m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2))
          as ROOM.
        assert (EC0 : cs_next_in (ds_strm y1) = 0) by (clear - CNS; lia).
        rewrite EC0 in CUR2. rewrite Z.add_0_r, Z.sub_0_r in CUR2.
        change (zlength (cs_output (ds_strm y1))) with (Z.of_nat (length (cs_output (ds_strm y1)))) in CUR2, OBUF2, OLE2.
        pose proof CUR2 as (_ & CAI2 & _).
        pose proof FP as (_ & RFR & _ & RVS & _).
        pose proof (munch_of_agreeP _ _ _ AG2) as MU2.
        pose proof (ShadowKitA.wmono_grow psegsAUS m0 m2 GR2) as WM2.
        pose proof (AM.AI_layout AI _ _ _ _ _ HP) as (_ & _ & _ & _ & _ & _ & FLA1 & FLA2).
        pose proof (@ATOP_hi rc) as AHI.
        assert (FAL0 : 0 <= ABase.al_fake AL) by (clear - FAM; unfold amem_rng, SHB, HIGHMEM_LO in FAM; lia).
        assert (CLW2 : Forall (fun r => fst r + snd r <= SHB \/ HIGHMEM_LO <= fst r
                                        \/ r = (shadow_of (ABase.al_fake AL), AFake_iface.FAKESZ / 8))
                         (ZcDeflStmtA.strm_rngsA L pv ds
                          ++ [(outp, oc); (spz - 112 - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                          ++ FrameA.fake_out AL)).
        { apply Forall_app. split; [|apply Forall_app; split].
          - unfold ZcDeflStmtA.strm_rngsA. constructor.
            + cbn [fst snd]. clear - STA. unfold amem_rng, SHB, HIGHMEM_LO in *.
              destruct STA as [V|V]; [left | right; left]; lia.
            + apply flat_map_forallP. intros b blk Ib Eb. cbn [fst snd].
              pose proof (LBA _ (BLB b blk Ib Eb)) as AB. unfold ArmStmtSAU.to_ablock in AB.
              cbn [ABase.ab_addr ABase.ab_size] in AB. unfold ABase.ablk, ABase.KLS in AB. clear - AB.
              unfold SHB, HIGHMEM_LO. destruct AB as [V|V]; [left | right; left]; lia.
          - constructor; [|constructor; [|constructor]]; cbn [fst snd].
            + clear - OBM. unfold amem_rng, SHB, HIGHMEM_LO in *. destruct OBM as [V|V]; [left | right; left]; lia.
            + right. left. unfold ZcDeflStmtA.DEFL_STACK_A. clear - LHM SPL. lia.
          - unfold FrameA.fake_out. constructor; [|constructor; [|constructor]]; cbn [fst snd].
            + clear - FAM. unfold amem_rng, SHB, HIGHMEM_LO in *. destruct FAM as [V|V]; [left | right; left]; lia.
            + right. right. reflexivity. }
        assert (FR2 : ZdParamsA1.apaA_frame spz m2 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
        { unfold ZdParamsA1.apaA_frame in FR0 |- *.
          eapply rw_cells_transport; [exact FR0 | exact MU2 | exact WM2 |].
          match goal with |- disjoint_from _ _ ?n => replace n with 112 by reflexivity end.
          apply disj_ivlsP. apply Forall_app. split; [|apply Forall_app; split].
          - eapply Forall_impl; [| exact KR0]. intros r Hr. cbv beta in Hr. left. clear - Hr SPL. lia.
          - constructor; [|constructor; [|constructor]]; cbn [fst snd].
            + clear - OBS SPL. destruct OBS as [V|V]; [left | right]; lia.
            + left. unfold ZcDeflStmtA.DEFL_STACK_A. clear; lia.
          - unfold FrameA.fake_out. constructor; [|constructor; [|constructor]]; cbn [fst snd]; left.
            + clear - FLA2 ATL SPL. unfold AFake_iface.FAKESZ. lia.
            + clear - FLA2 ATL SPL LHM AHI FAL0. unfold shadow_of, AFake_iface.FAKESZ, SHB, HIGHMEM_LO in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        assert (SSH2 : stk_shz0 psegsAUS m2 spz (112 + 45056)).
        { assert (SF0 : shz0 psegsAUS m0 (spz - 112) 112).
          { unfold stk_shz0 in SSH0.
            apply (ShadowKitA.shz0_sub psegsAUS m0 (spz - (112 + 45056)) (112 + 45056));
              [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
              | exact SSH0]. }
          pose proof (shz0_munchP _ m0 m2 (spz - 112) 112 SF0 MU2
                        (shad_clientP _ (ABase.al_fake AL) (spz - 112) 112 CLW2 FA8 FAL0
                           ltac:(clear - SPL LHM; unfold HIGHMEM_LO in *; lia) ltac:(clear; lia) ltac:(clear - SP47; lia)
                           ltac:(right; clear - FLA2 ATL SPL; unfold AFake_iface.FAKESZ; lia))) as SF2.
          unfold stk_shz0, ZcDeflStmtA.DEFL_STACK_A in SSZ2 |- *.
          replace (spz - (112 + 45056)) with (spz - 112 - 45056) by (clear; lia).
          replace (112 + 45056) with (45056 + 112) by (clear; lia).
          apply ShadowKitA.shz0_app; [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia
            | clear - SP16; Z.div_mod_to_equations; lia | clear - SP16; Z.div_mod_to_equations; lia | clear - SP47; lia
            | exact SSZ2 |].
          replace (spz - 112 - 45056 + 45056) with (spz - 112) by (clear; lia). exact SF2. }
        assert (MUA2 : munch ((ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + oc)] ++ ZdParamsStmtA.fake_ivlsA AL)
                              ++ [(lo, spz)]) m m2).
        { apply (munch_trans _ m m0 m2).
          - eapply munch_weaken; [| exact MU0]. intros x Hx. pose proof (OUTW x Hx) as Hx'.
            apply ZdLiftKitA.outside_appA in Hx' as [Hx' _]. exact Hx'.
          - eapply munch_weaken; [| exact MU2]. intros x Hx.
            exact (w2_weakP L pv ds outp oc spz lo AL x ltac:(clear - SPL; lia) Hx). }
        pose proof (wmono_trans psegsAUS m m0 m2 WM0 WM2) as WMA2.
        pose proof (fkk_transP _ LBk m m0 m2 FK0 FK2) as FKA2.
        assert (EPI : forall m3 : mem, munch [(spz - 112, spz)] m2 m3 -> wmono psegsAUS m2 m3 ->
                  munch ((ZdStmtA.strm_ivlsA L pv ds ++ [(outp, outp + oc)] ++ ZdParamsStmtA.fake_ivlsA AL)
                         ++ [(lo, spz)]) m m3
                  /\ wmono psegsAUS m m3 /\ rt_cellsA m3 /\ stk_shz0 psegsAUS m3 spz (112 + 45056)
                  /\ (ZdRepA.srep_defA_hz (ZRepA.hka_za GzRepsCAU.HKA_ZC) (ZRepA.hka_zf GzRepsCAU.HKA_ZC) (ZRepA.hka_hdr GzRepsCAU.HKA_ZC)) m3 L HA pv (zstrm_of_cs (ds_strm y1)) y1
                  /\ ZdDeflRepA.zs_cursorsA m3 pv ni 0 (outp + Z.of_nat (length (cs_output (ds_strm y1))))
                       (oc - Z.of_nat (length (cs_output (ds_strm y1))))
                  /\ rw_cells psegsAUS m3 outp
                       [CB (length (cs_output (ds_strm y1))) (Stdio.to_bytes (cs_output (ds_strm y1)));
                        CB (Z.to_nat (oc - Z.of_nat (length (cs_output (ds_strm y1))))) jk2]
                  /\ AM.AHEAP AI AL RNG st LBk m3
                  /\ FrameA.fk_keep_out (ZdParamsStmtA.strm_rngsA L pv ds ++ [(outp, oc)]) LBk m m3).
        { intros m3 MU3 WM3.
          split.
          { apply (munch_trans _ m m2 m3); [exact MUA2|].
            eapply munch_weaken; [| exact MU3]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx].
            cbn [outside] in Hx |- *. destruct Hx as (Hx & _). split; [clear - Hx SPL; lia | exact I]. }
          split; [exact (wmono_trans psegsAUS m m2 m3 WMA2 WM3)|].
          split.
          { apply (A_dkitF.rt_cellsA_hiW [(spz - 112, spz)] m2 m3 RT2 MU3 WM3).
            constructor; [| constructor]. cbn [fst]. clear - LIH SPL. lia. }
          split.
          { unfold stk_shz0 in SSH2 |- *.
            exact (A_u32.shz0_munch psegsAUS [(spz - 112, spz)] m2 m3 (spz - (112 + 45056)) (112 + 45056)
                     ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)
                     BF0 SSH2 MU3). }
          pose proof (ZdLiftKitA.dsk_shA_munchA m2 m3 _ y2 y2 S p2 SH2 MU3 BF0 DI2 DZ2 eq_refl eq_refl eq_refl eq_refl)
            as SH3.
          pose proof (ZdLiftKitA.srep_keepA za zf hdr m2 m3 L HA pv _ y2 S p2 gh2 [(spz - 112, spz)] SAt2 MU3 WM3
                        (DF0 _ _ KV) (DF0 _ _ KS2) (DF0 _ _ KW2) (DF0 _ _ KP2) (DF0 _ _ KH2) (DF0 _ _ KB2) SH3) as SA3.
          split; [exact (ZdParamsA9.srep_defA_tw za zf hdr m3 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SA3)|].
          split; [exact (cursors_munchP [(spz - 112, spz)] m2 m3 pv ni 0 _ _ CUR2 MU3 WM3 (DF0 _ _ KV))|].
          split.
          { eapply rw_cells_transport; [exact OBUF2 | exact MU3 | exact WM3 |]. apply DF0.
            cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by (clear - OLE2; lia).
            clear - OBS OLE2 SPL. lia. }
          split.
          { apply (AM.AI_frame AI AL RNG st LBk m2 m3 [(spz - 112, spz)] HP2 MU3 WM3).
            constructor; [| constructor]. unfold AM.aclient_range, AM.aclient_app_range. left. left. cbn [fst snd].
            clear - ATL SPL SP47. lia. }
          apply (fkk_transP _ LBk m m2 m3 FKA2).
          apply (ZdParamsA14.fkk_munchP AI _ [(spz - 112, spz)] AL RNG st LBk m2 m3 HP2 MU3).
          intros x Hx O. right. cbn [outside] in O.
          destruct (Z_le_gt_dec (spz - 112) x) as [H1|H1]; [clear - H1 ATL SPL; lia|].
          exfalso. apply O. split; [clear - H1; lia | exact I]. }
        eapply (ZdParamsA6.apa_retA RNG F fc' pv S nl strategy e1 0 _ m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (Z_to_bv 64 (AddrAUS.f_deflateParams + 0x2a4)) (Z_to_bv 64 (spz - 112)) gp tp u0 u1 u2
                  (Z_to_bv 64 (S + 200)) b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 AddrAUS.d_configuration_table) (Z_to_bv 64 (18446744073709551615 - AddrAUS.d_configuration_table)) s11 u3 u4 u5 u6
                  RI RgV RVS RgS RSS PV0 PV8 STA S0 S8 SAM CAI2 CMS2 SHZ2 SHS2 RCR ltac:(clear; lia)
                  ltac:(rewrite K9; clear - SSR2 K9; lia) ltac:(rewrite K8, K9 in *; clear - ROOM BSS1 SSR2; lia)
                  ltac:(clear - LAR2; lia)).
        --
           intros y11 y12 E. subst e1.
           replace (-2 =? Z_STREAM_ERROR) with true in HDPF |- * by reflexivity.
           cbv beta iota in HDPF |- *. cbn [fst] in HDPF.
           eapply (ZdParamsA1W.apa_epiA RNG F fc' spz lo _ m2 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
             [clear - SPL; lia | exact SP16 | exact SP47 | clear - SPL LHM; unfold HIGHMEM_LO in *; lia | exact RI
             | exact RFR | exact ST2 | exact MI2 | exact FR2 |].
           intros m3 MU3 WM3 MI3 ST3. cbv beta. rewrite <- ESP.
           destruct (EPI m3 MU3 WM3) as (MUm & WMm & RTm & SSHm & SAm & CURm & OBm & HPm & FKm).
           unfold ZdStmtA.zd_retA.
           exists u0, u1, u2, y11, y12, (Z_to_bv 64 (-2)), b4, b5, b6, b7, u3, u4, u5, u6, fc', m3.
           change (bv_unsigned sp) with spz. cbn [zr_rc zr_strm zr_output zret_of_cs].
           split; [reflexivity|]. split; [exact FRM2|]. split; [clear; lia|].
           split; [exact MUm|]. split; [exact WMm|]. split; [exact MI3|]. split; [exact RTm|]. split; [exact ST3|].
           split; [unfold ZdParamsStmtA.PARAMS_STACK_A; exact SSHm|]. split; [exact SAm|]. split; [exact CURm|].
           split; [exists jk2; exact OBm|]. split; [exact OLE2|]. split; [exact OBY2|]. split; [exact HDPF|].
           split; [exact HPm | exact FKm].
        --
           intros v10 v14 v15 NE1 NZ.
           assert (EB1 : (e1 =? Z_STREAM_ERROR) = false) by (apply Z.eqb_neq; unfold Z_STREAM_ERROR; exact NE1).
           assert (EB2 : negb (cs_avail_in (ds_strm y1) =? 0)
                         || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0) = true).
           { destruct NZ as [NZ|NZ]; [exfalso; exact (NZ eq_refl)|]. rewrite K8, K9, K10 in NZ.
             apply orb_true_intro. right. apply negb_true_iff, Z.eqb_neq. exact NZ. }
           rewrite EB1, EB2 in HDPF |- *. cbv beta iota in HDPF |- *. cbn [fst] in HDPF.
           eapply (ZdParamsA1W.apa_epiA RNG F fc' spz lo _ m2 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
             [clear - SPL; lia | exact SP16 | exact SP47 | clear - SPL LHM; unfold HIGHMEM_LO in *; lia | exact RI
             | exact RFR | exact ST2 | exact MI2 | exact FR2 |].
           intros m3 MU3 WM3 MI3 ST3. cbv beta. rewrite <- ESP.
           destruct (EPI m3 MU3 WM3) as (MUm & WMm & RTm & SSHm & SAm & CURm & OBm & HPm & FKm).
           unfold ZdStmtA.zd_retA.
           exists u0, u1, u2, (Z_to_bv 64 nl), (Z_to_bv 64 strategy), (Z_to_bv 64 (-5)), v14, v15, b6, b7, u3, u4, u5, u6, fc', m3.
           change (bv_unsigned sp) with spz. cbn [zr_rc zr_strm zr_output zret_of_cs].
           split; [reflexivity|]. split; [exact FRM2|]. split; [clear; unfold Z_BUF_ERROR; lia|].
           split; [exact MUm|]. split; [exact WMm|]. split; [exact MI3|]. split; [exact RTm|]. split; [exact ST3|].
           split; [unfold ZdParamsStmtA.PARAMS_STACK_A; exact SSHm|]. split; [exact SAm|]. split; [exact CURm|].
           split; [exists jk2; exact OBm|]. split; [exact OLE2|]. split; [exact OBY2|]. split; [exact HDPF|].
           split; [exact HPm | exact FKm].
        --
           intros w10 w14 w15 NE1 _ EZ.
           rewrite K8, K9, K10 in EZ.
           assert (EB1 : (e1 =? Z_STREAM_ERROR) = false) by (apply Z.eqb_neq; unfold Z_STREAM_ERROR; exact NE1).
           assert (EB2 : negb (cs_avail_in (ds_strm y1) =? 0)
                         || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0) = false)
             by (rewrite AVL1, EZ; reflexivity).
           rewrite EB1, EB2 in HDPF |- *. cbv beta iota in HDPF |- *. cbn [fst] in HDPF.
           rewrite K4, B4, <- EHB, EBH in EBH2. injection EBH2 as EBH2. subst bh2.
           rewrite K3, B3, <- EPB, EBP in EBP2. injection EBP2 as EBP2. subst bp2.
           pose proof (grant_sameP _ _ _ _ _ _ _ GH2 GH) as EHP2.
           pose proof (grant_sameP _ _ _ _ _ _ _ GP2 GP) as EPP2.
           pose proof DZ2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPL2 & EHL2 & _ & _).
           assert (EHZ2 : ds_hash_size (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2) = ds_hash_size X).
           { change (ds_hash_size (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2)) with (ds_hash_size y2). clear - K7 B7 EHSZ; lia. }
           assert (EWZ2 : ds_w_size (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2) = ds_w_size X).
           { change (ds_w_size (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2)) with (ds_w_size y2). clear - K6 B6 EWSZ; lia. }
           assert (ELH2 : arr_len (ds_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2)) = arr_len (ds_head X)).
           { change (arr_len (ds_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2))) with (arr_len (ds_head y2)).
             clear - EHL2 EHL K7 B7 EHSZ; lia. }
           assert (ELP2 : arr_len (ds_prev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2)) = arr_len (ds_prev X)).
           { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16_len. clear - EPL2 EPL K6 B6 EWSZ; lia. }
           assert (SLH2 : ZdStmtA.slice_okA RNG m2 (p_head p) (2 * arr_len (ds_head X))).
           { pose proof (grant_fakeP hdr L _ _ _ _ AL H0 GH IHd BLF) as FKH.
             apply (slice_munchP RNG m0 m2 _ _ _ SLH0 MU2 WM2). intros P n H1 H2 H3.
             apply (shad_clientP _ (ABase.al_fake AL) P n CLW2 FA8 FAL0);
               [clear - H1 AMH EHL; unfold amem_rng, SHB, HIGHMEM_LO in AMH; lia | exact H3
               | clear - H2 AMH EHL; unfold amem_rng, SHB, HIGHMEM_LO in AMH; lia | clear - H1 H2 H3 FKH; lia]. }
           assert (SLP2 : ZdStmtA.slice_okA RNG m2 (p_prev p) (2 * arr_len (ds_prev X))).
           { pose proof (grant_fakeP hdr L _ _ _ _ AL H0 GP IPd BLF) as FKP.
             apply (slice_munchP RNG m0 m2 _ _ _ SLP0 MU2 WM2). intros P n H1 H2 H3.
             apply (shad_clientP _ (ABase.al_fake AL) P n CLW2 FA8 FAL0);
               [clear - H1 AMP EPL; unfold amem_rng, SHB, HIGHMEM_LO in AMP; lia | exact H3
               | clear - H2 AMP EPL; unfold amem_rng, SHB, HIGHMEM_LO in AMP; lia | clear - H1 H2 H3 FKP; lia]. }
           pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.deqs_twin16 y1 y2 DQ2 ltac:(rewrite B6; exact WP)) as DQY2.
           pose proof (ZdParamsKitA.kitp_srep_twin16A za zf hdr m2 L HA pv _ y2 S p2 gh2 SAt2) as SAY2.
           pose proof SAY2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY2 & _ & _ & _ & _ & _ & _ & _ & _ & DIY2 & _).
           pose proof (ZdParamsA9.shape0A _ _ S p2 DQY2 DZY2 DIY2) as SHC2.
           pose proof R42 as (_ & (_ & MTR2 & _) & _).
           assert (CC1 : (negb (strategy =? ds_strategy y1)
                          || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level y1))) = true ->
                         ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0 /\ (nl = 0 -> ds_sym_next y1 = 0)).
           { intros _. pose proof DQ2 as (_ & _ & _ & BS1 & LA1 & _).
             assert (W1 : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - EZ BS1 LA1; lia).
             split; [exact (proj1 W1)|]. split; [exact (proj2 W1)|]. intros L0.
             pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdZbTopU.zblk0_ok gzh ds z [] oc R4 RD ZTI ZTO ZDT (Forall_nil _)
                           ltac:(change (zlength (@nil Z)) with 0; clear; lia) OCR GD HDP NXL
                           (ltac:(intro;congruence))) as ZB.
             rewrite EDG in ZB. cbn [fst] in ZB.
             destruct ZB as [(Z1 & Z2 & Z3 & Z4) | [ZB | ZB]].
             - rewrite Z4. rewrite Z1, Z2, Z3 in W1.
               apply (GSN_PA m L HA pv z ds level strategy SR D2G PCP STR); [| exact L0 | exact (proj1 W1) | exact (proj2 W1)].
               apply orb_true_intro. destruct FLc as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq;
                 [exact N | intros E; apply N; symmetry; exact E].
             - exact ZB.
             - exfalso. clear - W1 ZB. lia. }
           assert (SSK2 : stk_shz0 psegsAUS m2 (spz - 112) Callee6a.AM_STK).
           { unfold stk_shz0, Callee6a.AM_STK, ZcDeflStmtA.DEFL_STACK_A in SSZ2 |- *.
             apply (ShadowKitA.shz0_sub psegsAUS m2 (spz - 112 - 45056) 45056);
               [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
               | exact SSZ2]. }
           assert (OSZ : Z.of_nat (cells_size
                           [CB (length (cs_output (ds_strm y1))) (Stdio.to_bytes (cs_output (ds_strm y1)));
                            CB (Z.to_nat (oc - Z.of_nat (length (cs_output (ds_strm y1))))) jk2]) = oc).
           { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by (clear - OLE2; lia). clear; lia. }
           eapply (ZdParamsA13.dp_swA RNG F fc' za zf hdr m2 L HA pv _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2) S p2 gh2 lo spz nl strategy
                     j _ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     (Z_to_bv 64 (AddrAUS.f_deflateParams + 0x2a4)) gp tp u0 u1 u2 w10 (Z_to_bv 64 (-5)) w14 w15 b6 b7 (Z_to_bv 64 pv)
                     (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s11 u3 u4 u5 u6
                     SAY2 ltac:(clear - SPL; lia) SP16 SP47 LHM RI RS RSTK RgS RSS
                     ltac:(rewrite EHP2, ELH2; exact SLH2) ltac:(rewrite EPP2, ELP2; exact SLP2)
                     ltac:(clear - KS; lia) ltac:(rewrite EHP2, ELH2; clear - KH; lia)
                     ltac:(rewrite EPP2, ELP2; clear - KP; lia) ltac:(clear - KV; lia)
                     ltac:(change (arr_len (ds_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2))) with (arr_len (ds_window y2));
                           clear - KW2; lia)
                     ltac:(change (arr_len (ds_pending_buf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2))) with (arr_len (ds_pending_buf y2));
                           clear - KB2; lia)
                     ST2 SSK2 MI2 RT2 FR2 DCF2 NLR ltac:(clear - STR; lia)
                     ltac:(intros i Hi; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.head16 _ _ DQY2);
                           change (ds_hash_size (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2)) with (ds_hash_size y2);
                           change (arr_len (ds_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2))) with (arr_len (ds_head y2)) in Hi;
                           rewrite EHL2 in Hi; exact Hi)
                     ltac:(intros i _; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16_range y2 i))
                     ltac:(change (ds_matches (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 y2)) with (ds_matches y2); rewrite K11; exact MTR2)).
           intros m3 y5' y6' y7' y11' y14' y15' y16' y17' y28' y29' y30' y31' MU3 WM3 MI3 ST3 SA3.
           cbv beta. rewrite <- ESP.
           rewrite EHP2, EPP2, EHZ2, EWZ2 in MU3.
           destruct (SWP m2 m3 ni 0 _ _ _ HP2 MU3 WM3 CUR2 OBUF2 OSZ RT2 SSH2) as (HPm & FKm & CURm & OBm & RTm & SSHm).
           unfold ZdStmtA.zd_retA.
           exists y5', y6', y7', y11', (Z_to_bv 64 strategy), (Z_to_bv 64 0), y14', y15', y16', y17', y28', y29', y30', y31', fc', m3.
           change (bv_unsigned sp) with spz. cbn [zr_rc zr_strm zr_output zret_of_cs].
           split; [reflexivity|]. split; [exact FRM2|]. split; [clear; unfold Z_OK; lia|].
           split.
           { apply (munch_trans _ m m2 m3); [exact MUA2|].
             eapply munch_weaken; [| exact MU3]. intros x Hx. pose proof (OUTW x Hx) as Hx'.
             apply ZdLiftKitA.outside_appA in Hx' as [_ Hx']. exact Hx'. }
           split; [exact (wmono_trans psegsAUS m m2 m3 WMA2 WM3)|]. split; [exact MI3|]. split; [exact RTm|].
           split; [exact ST3|]. split; [unfold ZdParamsStmtA.PARAMS_STACK_A; exact SSHm|].
           split; [exact (ZdParamsA9.srep_defA_sw RDI_PSW_PA za zf hdr m3 L HA pv _ y1 _ S p2 gh2 nl strategy DQY2 SHC2
                            R42 NLR STR RD2 CC1 SA3)|].
           split; [exact CURm|]. split; [exists jk2; exact OBm|]. split; [exact OLE2|]. split; [exact OBY2|].
           split; [exact HDPF|]. split; [exact HPm | exact (fkk_transP _ LBk m m2 m3 FKA2 FKm)].
Qed.
End Top.

Theorem from_empty {rc:runConstT} (empty:ZdDeflNiA.deflate_hkNiA AInstanceFSAU.AI_SA (fun _ _ _ _ => True) GzRepsCAU.HKA_ZC) ni : GzipParamsDeflateSpecAU.native AInstanceFSAU.AI_SA ni.
Proof.
  apply deflateParams_stmtA_ok.
  - exact empty.
  - intros m L HA pv z ds (_ & _ & _ & _ & _ & _ & rdi). exact (ZdRdiBsU.bsroom_rdi ds z rdi).
  - exact ZdParamsAv0I.av0_paI.
  - exact ZdHzPswU.rdi_params_switch14.
Qed.
