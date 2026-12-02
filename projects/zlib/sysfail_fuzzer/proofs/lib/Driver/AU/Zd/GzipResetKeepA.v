(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrInitApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_ck0F. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_drkFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_drk2FS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdResetA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdResetA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdResetA3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdResetA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdResetA5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitRsA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit2A.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetRawU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdUpdU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation IBF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TrInitApi6a.IB_FRAME6a.

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Theorem drk_walkI : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z X S p gh
    (lo spz : Z) (Q : machine_state -> Prop)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI0 za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo spz -> lo + 4160 <= spz -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo ->
  spz <= 2 ^ 47 -> spz mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m spz 4160 ->
  Forall (fun iv => fst iv >= spz \/ snd iv <= lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv X) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLEN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (spz - 4160) 4160 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA X) -> L b = Some blk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck X = false -> -2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_matches X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m' -> munch ((pv+16,pv+24) :: (pv+40,pv+112) :: (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X) ++ [(lo,spz)])) m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> rt_cellsA m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo spz -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' spz 4160 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI za zf hdr m' L HA pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z)))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z) S p 0 ->
     Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 spz) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 spz) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkStmtS.A_DRK) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z X S p gh lo spz Q
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    SA H0 ZA ZF MI RTC ST SPL LIH LHM SP47 SP16 SSH SAP RI RF RV RB CHK MTR SSR K.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRsA1.drk_entryI RNG za zf hdr m L HA pv z X S p gh lo spz SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB)
    as (GEO & FP & (tin & tom & dt & adl & STRM) & STATE & SZP & SZS & AWIN & PBR & WRR & ST14 & LVR).
   
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & (dd & SC) & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP
                   & DI & SH).
  pose proof DI as (_ & _ & PL & _).
  pose proof PL as PL0.
  destruct PL0 as (_ & SIH & S47 & SAM & _ & WIH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BIH & B47 & BAM & STI & STA).
  rewrite PS in STI, STA.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof SAM as SAMu. pose proof STA as STAu. pose proof BAM as BAMu.
  unfold amem_rng in SAMu, STAu, BAMu.
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAMu; unfold SHB, HIGHMEM_LO in SAMu; lia).
  pose proof ZS as ZS0.
  destruct ZS0 as (_ & _ & _ & COP & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                   & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  pose proof AP as AP0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_apartA in AP0.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in GS, AP0.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & AW & AP' & AH & _).
  apply Forall_cons_iff in AV as [AVS AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  apply Forall_cons_iff in AW as [AWP AW]. apply Forall_cons_iff in AW as [AWH AW].
  apply Forall_cons_iff in AW as [AWB _].
  apply Forall_cons_iff in AP' as [APH AP']. apply Forall_cons_iff in AP' as [APB _].
  apply Forall_cons_iff in AH as [AHB _].
  cbn [fst snd] in AVS, AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB, AWP, AWH, AWB, APH, APB, AHB.
   
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IS GS) as KS.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IW GW) as KW.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IP GP) as KP.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IH GH) as KH.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IB GB) as KB.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.grant_in_blkA hdr L _ _ S 5968 H0 IS GS) as (lS & hS & IBS & LS1 & LS2 & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.grant_in_blkA hdr L _ _ _ _ H0 IB GB) as (lB & hB & IBB & LB1 & LB2 & _).
   
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in SLS.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  pose proof WR as (WRS & _ & _ & _ & WRB & WRV).
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in WRS. rewrite PS in WRV.
  pose proof SH as (_ & SHS & _).
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in SHS.
  unfold stk_shz0 in SSH.
   
  assert (BANDA : forall x, SHB <= x < HIGHMEM_LO ->
            outside [(spz - 32 - 4096, spz); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104);
                     (S + 8, S + 12); (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)] x).
  { intros x Hx. cbn [outside]. clear - Hx STAu SAMu LHM SPL. repeat split; try exact I; lia. }
  assert (BANDP : forall x, SHB <= x < HIGHMEM_LO ->
            outside [(lo, spz); (pv, pv + 112); (S, S + 5968);
                     (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X))] x).
  { intros x Hx. cbn [outside]. clear - Hx STAu SAMu BAMu LHM. repeat split; try exact I; lia. }
   
  assert (SSK : stk_shz0 psegsAUS m (spz - 32) Callee6a.AM_STK).
  { unfold stk_shz0, Callee6a.AM_STK.
    apply (ShadowKitA.shz0_sub psegsAUS m (spz - 4160) 4160);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
      | exact SSH]. }
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drk2FS.adrkA_enter_ok AsanCalleeR6a.asan_memset_run6aR_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ck0F.adler0_runA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ck0F.crc0_runA_ok
           RNG F fc spz lo pv S Q m tin tom za zf dt adl (ds_status X) (p_pending_buf p) _ _ (ds_wrap X) _ _
           (ds_level X) (ds_matches X)
           x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           GEO FP ST MI RTC SSK STRM STATE ST14 SZP SZS AWIN ZA ZF SOK PBR WRR LVR MTR).
  intros m1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU1 WM1 MI1 RT1 ST1 SSH1 FR1 STRM1 STATE1 ST14_1
    SZP1 SZS1.
  unfold stk_shz0 in SSH1.
  assert (MUA : munch [(spz - 32 - 4096, spz); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104);
                       (S + 8, S + 12); (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)] m m1).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA5.drk_dropA m m1 spz pv S MU1);
      [exact SSK | exact SSH1 | exact SP16 | clear - LHM SPL; lia | exact SP47]. }
  clear MU1.
   
  destruct STATE1 as (CS1 & _ & CPO1 & CLF1).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_split1 in CS1 as [_ CST1]. cbn [csize] in CST1.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_split1 in CPO1 as [CPO1 CPN1]. cbn [csize] in CPN1.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_split1 in CPN1 as [CPN1 CWR1]. cbn [csize] in CWR1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA m1 _ _ CST1) as C8c.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw8_cellA m1 _ _ CPO1) as C32c.
  assert (C40c : MemRel.cell Segs6a.s6a_segs m1 (S + 40) 8 0)
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw8_cellA; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| exact CPN1]; clear; lia).
  assert (C48c : MemRel.cell Segs6a.s6a_segs m1 (S + 48) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap X)))
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| exact CWR1]; clear; lia).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA m1 _ _ CLF1) as C76c.
   
  destruct ST14_1 as (CGZ1 & _ & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw8_cellA m1 _ _ CGZ1) as C56c.
   
  assert (SCY : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.ds6a_scalarsI m1 S p (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)).
  { exists dd. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.rk_mid_gz0 X z gh).
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRsA1.dsl_rkI m m1 S p (set_gzhead X gh) z _ dd SC MUA _ _ _ _ _ _ C8c C32c C40c C48c C56c C76c);
      [ cbn [disjoint_from]; clear - KS AVS SPL; repeat split; lia
      | cbn [disjoint_from]; clear - KS AVS SPL; repeat split; lia
      | cbn [disjoint_from]; clear - KS AVS SPL; repeat split; lia
      | cbn [disjoint_from]; clear - KS AVS SPL; repeat split; lia
      | clear - S0; lia | clear - SB0; lia ]. }
  assert (AR1 : DS6a.ds6a_arrays m1 S X).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.arrays_agreeA _ m m1 S X AR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.munch_agreeA _ m m1 MUA));
      [| clear - S0; lia | clear - SB0; lia].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_frA. cbn [disjoint_from]. clear - KS AVS SPL; repeat split; lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.arrays_rkA m1 S X z 0 AR1) as ARY.
  assert (PB1 : DS6a.ds6a_pendA m1 p X).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.pend_agreeP _ m m1 p X S PB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.munch_agreeA _ m m1 MUA)); [| exact PL].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_frA. cbn [disjoint_from]. clear - KB AVB ASB SPL; repeat split; lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.pendA_rkA m1 p X z 0 PB1) as PBY.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.tree_lens_rkA X z 0 TL) as TLY.
  pose proof (wr_at_transport psegsAUS m m1 _ _ WRS WM1) as WRS1.
  pose proof (wr_at_transport psegsAUS m m1 _ _ WRB WM1) as WRB1.
  pose proof (wr_at_transport psegsAUS m m1 _ _ WRV WM1) as WRV1.
  assert (MS1 : MemRel.mapped m1 S 5968) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_wr_atA; [exact WRS1 | right; exact SIH]).
  assert (MB1 : MemRel.mapped m1 (p_pending_buf p) (arr_len (ds_pending_buf (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)))).
  { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.pblen_rkA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_wr_atA; [exact WRB1 | right; exact BIH]. }
  assert (MV1 : MemRel.mapped m1 pv 112) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_wr_atA; [exact WRV1 | right; exact STI]).
  assert (SZ1 : shz0 psegsAUS m1 S 5968)
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m1 S 5968 ltac:(clear - S0; lia) ltac:(clear - SB0; lia) ltac:(clear; lia)
                BANDA SHS MUA).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.slice_munchA RNG m m1 _ S 5968 SLS MUA WM1 BANDA) as SLS1.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.slice_atA RNG m1 S 5968 SLS1 ltac:(clear; lia)) as (_ & AW1 & _ & _).
  assert (MF1 : MemRel.mapped m1 (spz - 32 - IBF) IBF).
  { unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_mappedA m1 lo (spz - 32)); [exact ST1 | exact LIH | clear - SPL; lia | clear; lia]. }
  assert (STK1 : stk_shz0 psegsAUS m1 (spz - 32 - 16) Callee6a.AM_STK).
  { 

    unfold stk_shz0, Callee6a.AM_STK. replace (spz - 32 - 16 - 4096) with (spz - 4144) by lia.
    assert (A0 : shz0 psegsAUS m1 (spz - 4144) 16).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m1 (spz - 4144) 16);
        [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia | exact BANDA | | exact MUA].
      apply (ShadowKitA.shz0_sub psegsAUS m (spz - 4160) 4160);
        [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
        | exact SSH]. }
    assert (A1 : shz0 psegsAUS m1 (spz - 4144 + 16) 4080).
    { apply (ShadowKitA.shz0_sub psegsAUS m1 (spz - 32 - 4096) 4096);
        [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
        | exact SSH1]. }
    exact (ShadowKitA.shz0_app psegsAUS m1 (spz - 4144) 16 4080 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia)
             ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia)
             ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear - SP47; lia) A0 A1). }
  assert (RA2 : bv_unsigned (Z_to_bv 64 A_DRK_RA) mod 2 = 0) by (vm_compute; reflexivity).
  assert (RSS : rng RNG (shadow_of S) (Z.of_nat (nshz S 5968))).
  { rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.nshz_al S 5968) by first [exact S8 | reflexivity | (clear - S0; lia)].
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
  assert (RTI : rng RNG (spz - 32 - IBF) IBF).
  { unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK.
    apply (rng_sub RNG (spz - 4160) 4160); [exact RF | clear; lia | clear; lia]. }
   
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRsA1.tr_init_siteI RNG Q m1 F fc (Z_to_bv 64 A_DRK_RA) (spz - 32) S p (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)
           x3 x4 y5 y6 y7 (Z_to_bv 64 S) (Z_to_bv 64 SHB)
           y11 y12 y13 y14 y15 y16 y17
           (Z_to_bv 64 (if ds_level X =? 0 then ds_matches X else 0)) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31
           SCY ARY TLY PBY MS1 MB1 S0 S8 ltac:(clear - SB0; lia) ltac:(clear - BIH; lia)
           ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.pblen_rkA; exact B47) ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.pblen_rkA; clear - ASB; lia)
           ltac:(clear - WIH; lia) ltac:(rewrite PS; exact PV0) ltac:(rewrite PS; exact PV8)
           SZ1 SAM AW1 SIH MF1
           ltac:(unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK; clear - KS SPL; lia)
           ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.pblen_rkA; unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK; clear - KB SPL; lia)
           ltac:(unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK; clear - LHM SPL; lia) ltac:(clear - SP47; lia)
           RT1 MI1 STK1 RA2 RI RTI RgS RSS WsS).
  intros m2 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 MU2 GR2 MI2 SC2 AR2 TL2 PB2 _ _.
  pose proof (ShadowKitA.wmono_grow psegsAUS m1 m2 GR2) as WM2.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.pblen_rkA in MU2.
  unfold drkA_frame in FR1.
  pose proof (rw_cells_transport psegsAUS _ m1 m2 _ _ FR1 MU2 WM2
                ltac:(unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK; cbn [disjoint_from cells_size csize];
                      clear - KS KB SPL; repeat split; lia)) as FR2.
  assert (ST2 : stk psegsAUS m2 lo (spz - 32)) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA m1 m2 lo (spz - 32) ST1 LIH WM2).
   
  pose proof (wr_at_transport psegsAUS m1 m2 _ _ WRS1 WM2) as WRS2.
  assert (MS2 : MemRel.mapped m2 S 5968) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_wr_atA; [exact WRS2 | right; exact SIH]).
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m2 S _ _ 54 5928 4%nat _ SC2 eq_refl eq_refl) as D5928.
  pose proof (DS6a.ds6a_block_start _ _ _ _ SC2) as D152. pose proof (DS6a.ds6a_match_length _ _ _ _ SC2) as D160.
  pose proof (DS6a.ds6a_match_available _ _ _ _ SC2) as D168. pose proof (DS6a.ds6a_strstart _ _ _ _ SC2) as D172.
  pose proof (DS6a.ds6a_lookahead _ _ _ _ SC2) as D180. pose proof (DS6a.ds6a_prev_length _ _ _ _ SC2) as D184.
  change (ds_strstart (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0))) with (ds_strstart X) in D172.
  assert (R5928 : rw_cells psegsAUS m2 (S + 5928) [C4 (Z_to_bv 64 (ds_matches (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0))))])
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact D5928 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (R152 : rw_cells psegsAUS m2 (S + 152) [C8 (Z_to_bv 64 (ds_block_start (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0))))])
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8; [exact D152 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (R160 : rw_cells psegsAUS m2 (S + 160) [C4 (Z_to_bv 64 (ds_match_length (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0))))])
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact D160 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (R168 : rw_cells psegsAUS m2 (S + 168) [C4 (Z_to_bv 64 (ds_match_available (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0))))])
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact D168 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (R172 : rw_cells psegsAUS m2 (S + 172) [C4 (Z_to_bv 64 (ds_strstart X))])
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact D172 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (R180 : rw_cells psegsAUS m2 (S + 180) [C4 (Z_to_bv 64 (ds_lookahead (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0))))])
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact D180 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (R184 : rw_cells psegsAUS m2 (S + 184) [C4 (Z_to_bv 64 (ds_prev_length (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0))))])
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact D184 | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO ->
            outside [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X));
                     (spz - 32 - IBF, spz - 32)] x).
  { intros x Hx. cbn [outside]. unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK.
    clear - Hx SAMu BAMu LHM SPL. repeat split; try exact I; lia. }
  assert (SZ2 : shz0 psegsAUS m2 S 5968)
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m1 m2 S 5968 ltac:(clear - S0; lia) ltac:(clear - SB0; lia) ltac:(clear; lia)
                BAND2 SZ1 MU2).
  assert (RT2 : rt_cellsA m2).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.rt_cellsA_hiW _ m1 m2 RT1 MU2 WM2).
    repeat (apply Forall_cons; [cbn [fst]; unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK; clear - LIH SIH BIH SPL; lia|]).
    apply Forall_nil. }
   
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkFS.adrkA_ret_ok RNG F fc spz lo pv S Q m2 (if ds_level X =? 0 then ds_matches X else 0) (ds_strstart X)
           _ _ _ _ _ _ x1 x8 x9 x18
           (Z_to_bv 64 A_DRK_RA) x3 x4 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17
           x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31
           GEO FP ST2 MI2 RT2 FR2 R5928 (conj R152 (conj R160 (conj R168 (conj R172 (conj R180 R184))))) SZ2
           ltac:(destruct (ds_level X =? 0); [exact MTR | clear; lia])
           ltac:(clear - SSR; lia)).
  intros m3 a1' a2' MU3 WM3 MI3 RT3' ST3 M5928 MATCH3 SZ3.
   
  assert (MUP : munch [(lo, spz); (pv, pv + 112); (S, S + 5968);
                       (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X))] m m3).
  { apply (munch_trans _ m m2 m3); [apply (munch_trans _ m m1 m2)|].
    - eapply munch_weaken; [| exact MUA]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx SPL.
      destruct Hx as (Hl & Hp & Hs & _). repeat split; lia.
    - eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx |- *.
      unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK. clear - Hx SPL.
      destruct Hx as (Hl & Hp & Hs & Hb & _). repeat split; lia.
    - eapply munch_weaken; [| exact MU3]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx SPL.
      destruct Hx as (Hl & _ & Hs & _). repeat split; lia. }
  pose proof (wmono_trans psegsAUS m m2 m3 (wmono_trans psegsAUS m m1 m2 WM1 WM2) WM3) as WMP.
  assert (MU13 : munch [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X));
                        (spz - 4160, spz)] m1 m3).
  { apply (munch_trans _ m1 m2 m3).
    - eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx |- *.
      unfold TrInitApi6a.IB_FRAME6a, Callee6a.AM_STK. clear - Hx.
      destruct Hx as (Hs & Hb & Hl & _). repeat split; lia.
    - eapply munch_weaken; [| exact MU3]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx.
      destruct Hx as (Hs & _ & Hl & _). repeat split; lia. }
  pose proof (wmono_trans psegsAUS m1 m2 m3 WM2 WM3) as WM13.
   
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_fin X z) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16
                                     & F17 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30
                                     & F31 & F32).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRsA1.rkI_fin_invA X z S p RG DZ BY DI) as (RGd & DZd & DBd & DId).
  pose proof DId as (_ & _ & PLd & _).
  

  destruct MATCH3 as (M152 & M160 & M168 & _ & M180 & M184).
  assert (SCQ : DS6a.ds6a_scalars m3 S p
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_post (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mt X))).
  { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.dsl_postA m2 m3 S p (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)) _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mt X)
              (ds_strstart X) SC2 MU3 eq_refl _ _ _ _ _ _ _
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA m3 _ _ M5928) _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA m3 _ _ M160)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA m3 _ _ M168) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA m3 _ _ M180) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA m3 _ _ M184));
      [ cbn [disjoint_from]; clear - KS SPL; repeat split; lia
      | cbn [disjoint_from]; clear - KS SPL; repeat split; lia
      | cbn [disjoint_from]; clear - KS SPL; repeat split; lia
      | cbn [disjoint_from]; clear - KS SPL; repeat split; lia
      | cbn [disjoint_from]; clear - KS SPL; repeat split; lia
      | clear - S0; lia | clear - SB0; lia
      | rewrite Z.mod_small by (clear - SSR; lia);
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw8_cellA m3 _ _ M152) ]. }
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdUpdU.tr_init_gzhead, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_post_gz in SCQ.
  assert (SC3 : DS6a.ds6a_scalars m3 S p (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z) 0))
    by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end_gz; exact SCQ).
  assert (AR3 : DS6a.ds6a_arrays m3 S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z)).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.arrays_postA m3 S (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mt X)).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.arrays_agreeA _ m2 m3 S _ AR2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.munch_agreeA _ m2 m3 MU3));
      [| clear - S0; lia | clear - SB0; lia].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_frA. cbn [disjoint_from]. clear - KS SPL; repeat split; lia. }
  assert (PB3 : DS6a.ds6a_pendA m3 p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z)).
  { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.pendA_postA m2 p (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mt X) PB2)
      as PB2'.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_post (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mt X))
      with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z) in PB2'.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.pend_agreeP _ m2 m3 p _ S PB2' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.munch_agreeA _ m2 m3 MU3)); [| exact PLd].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_frA. rewrite F25. cbn [disjoint_from]. clear - KB ASB SPL; repeat split; lia. }
  assert (TL3 : tree_lens (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z))
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.tree_lens_postA (tr_init (set_gzhead (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mid X z) 0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_mt X) TL2).
  assert (SH3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z) S p)
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_shA_munchP m m3 _ X _ S p SH MUP BANDP PL DZ (f_equal arr_len F22) (f_equal arr_len F23)
                (f_equal arr_len F24) (f_equal arr_len F25)).
   
  assert (TR : forall a cs, rw_cells psegsAUS m a cs ->
            disjoint_from [(spz - 32 - 4096, spz); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104);
                           (S + 8, S + 12); (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)] a
              (Z.of_nat (cells_size cs)) ->
            disjoint_from [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X));
                           (spz - 4160, spz)] a (Z.of_nat (cells_size cs)) ->
            rw_cells psegsAUS m3 a cs).
  { intros a cs H D1 D2.
    exact (rw_cells_transport psegsAUS _ m1 m3 _ _ (rw_cells_transport psegsAUS _ m m1 _ _ H MUA WM1 D1) MU13 WM13 D2). }
  assert (TR1 : forall a cs, rw_cells psegsAUS m1 a cs ->
            disjoint_from [(S, S + 5968); (p_pending_buf p, p_pending_buf p + arr_len (ds_pending_buf X));
                           (spz - 4160, spz)] a (Z.of_nat (cells_size cs)) ->
            rw_cells psegsAUS m3 a cs).
  { intros a cs H D2. exact (rw_cells_transport psegsAUS _ m1 m3 _ _ H MU13 WM13 D2). }
  destruct STRM1 as (TI1 & TO1 & SZZ1 & DT1 & AD1).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_split1 in SZZ1 as [CS1 SZZ1]. cbn [csize] in SZZ1.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_split1 in SZZ1 as [CZA1 CZF1]. cbn [csize] in CZF1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.cb_zero_cell8A m1 (pv + 40) 0 ltac:(clear; lia) TO1) as TOc.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA4.cb_zero_cell8A m1 (pv + 40) 8 ltac:(clear; lia) TO1) as MSc.
  assert (TO3 : rw_cells psegsAUS m1 (pv + 40) [C8 (Z_to_bv 64 0)]).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8;
      [exact TOc | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MV1 | clear; lia | clear; lia] | clear - PV0; lia | clear - STAu; unfold SHB, HIGHMEM_LO in STAu; lia]];
      clear; lia. }
  assert (MS3 : rw_cells psegsAUS m1 (pv + 48) [C8 (Z_to_bv 64 0)]).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8;
      [exact MSc | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MV1 | clear; lia | clear; lia] | clear - PV0; lia | clear - STAu; unfold SHB, HIGHMEM_LO in STAu; lia]];
      clear; lia. }
  assert (ZS3 : ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA za zf m3 pv S (zstrm_of_cs (ds_strm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z)))).
  { rewrite F32.
    assert (EZ : zstrm_of_cs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_cs z (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap X) =? 2 then 0 else 1))
                 = mkZS 0 0 (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap X) =? 2 then 0 else 1) Z_UNKNOWN MSG_NULL) by reflexivity.
    rewrite EZ. unfold ZRepA.zsrepA. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg].
    split; [apply TR1; [exact CS1 | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
    split; [apply TR1; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| exact CZA1]; clear; lia
                       | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
    split; [apply TR1; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| exact CZF1]; clear; lia
                       | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
    split; [apply TR; [exact COP | cbn [disjoint_from cells_size csize]; clear - KV AVS SPL; repeat split; lia
                      | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
    split; [apply TR1; [exact TI1 | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
    split; [apply TR1; [exact TO3 | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
    split; [apply TR1; [exact DT1 | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
    split; [apply TR1; [exact AD1 | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
    split.
    { exists 0. split; [left; split; reflexivity|].
      apply TR1; [exact MS3 | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]. }
    split.
    { exists ni, ai, no, ao, rs.
      split; [apply TR; [exact CNI | cbn [disjoint_from cells_size csize]; clear - KV AVS SPL; repeat split; lia
                        | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
      split; [apply TR; [exact CAI | cbn [disjoint_from cells_size csize]; clear - KV AVS SPL; repeat split; lia
                        | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
      split; [apply TR; [exact CNO | cbn [disjoint_from cells_size csize]; clear - KV AVS SPL; repeat split; lia
                        | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
      split; [apply TR; [exact CAO | cbn [disjoint_from cells_size csize]; clear - KV AVS SPL; repeat split; lia
                        | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]|].
      apply TR; [exact CRS | cbn [disjoint_from cells_size csize]; clear - KV AVS SPL; repeat split; lia
                | cbn [disjoint_from cells_size csize]; clear - KV AVS AVB SPL; repeat split; lia]. }
    clear - PV0 PV8 PVH. unfold Z_UNKNOWN. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap X) =? 2); repeat split; lia. }
   
  assert (SR3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI za zf hdr m3 L HA pv (zstrm_of_cs (ds_strm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z)))
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z) S p 0).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRsA1.srepAI_upd_gz0A za zf hdr m m3 L HA pv z _ X _ S p gh _ SA MUP WMP
             ltac:(cbn [disjoint_from]; clear - KW AVW ASW AWB; repeat split; lia)
             ltac:(cbn [disjoint_from]; clear - KP AVP ASP APB; repeat split; lia)
             ltac:(cbn [disjoint_from]; clear - KH AVH ASH AHB; repeat split; lia)
             SH3 ZS3 SC3 AR3 PB3 F26 F22 F23 F24 F25 F27 F28 F29 F30 F31 TL3 RGd DZd DBd DId). }
   
  assert (MUT : munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m3).
  { eapply munch_weaken; [| exact MUP]. intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA in Hx1. cbn [outside] in Hx1, Hx2. destruct Hx1 as [Hpv Hbl]. destruct Hx2 as [Hst _].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_inA _ _ _ _ Hbl IBS) as NS.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_inA _ _ _ _ Hbl IBB) as NB.
    cbn [outside]. clear - Hpv Hst NS NB LS1 LS2 LB1 LB2. repeat split; lia. }
  assert (RT3 : rt_cellsA m3).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.rt_cellsA_hiW _ m m3 RTC MUP WMP).
    repeat (apply Forall_cons; [cbn [fst]; clear - LIH STI SIH BIH; lia|]). apply Forall_nil. }
  assert (SS3 : stk_shz0 psegsAUS m3 spz 4160).
  { unfold stk_shz0.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m3 (spz - 4160) 4160);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia | exact BANDP | exact SSH
      | exact MUP]. }
  assert (narrow : munch ((pv+16,pv+24) :: (pv+40,pv+112) :: (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X) ++ [(lo,spz)])) m m3).
  { apply (munch_trans _ m m1 m3).
    - eapply munch_weaken; [|exact MUA]. intros x (in0 & in1 & rest).
      apply ZdLiftKitA.outside_appA in rest as [blocks stack].
      pose proof (ZdLiftKitA.outside_inA _ _ _ _ blocks IBS) as state.
      cbn [outside] in stack |- *. clear - in0 in1 state stack SPL LS1 LS2.
      destruct stack as [stack _]. repeat split; lia.
    - eapply munch_weaken; [|exact MU13]. intros x (_ & _ & rest).
      apply ZdLiftKitA.outside_appA in rest as [blocks stack].
      pose proof (ZdLiftKitA.outside_inA _ _ _ _ blocks IBS) as state.
      pose proof (ZdLiftKitA.outside_inA _ _ _ _ blocks IBB) as pending.
      cbn [outside] in stack |- *. clear - state pending stack SPL LS1 LS2 LB1 LB2.
      destruct stack as [stack _]. repeat split; lia. }
  exact (K m3 z5 z6 z7 a1' a2' z13 z14 z15 z16 z17 z28 z29 z30 z31 MUT narrow WMP MI3 RT3 ST3 SS3 SR3).
Qed.

End Walk.
