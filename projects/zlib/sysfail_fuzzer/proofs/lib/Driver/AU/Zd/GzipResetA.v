(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_drFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dr2FS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdResetA6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdReset2A1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdReset2A2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require GzipResetKeepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitRsA3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit2A.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.

 
Lemma outside_lowA : forall L pv ds lo sp x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_boutA L ds -> x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv ds ++ [(lo, sp)]) x.
Proof.
  intros L pv ds lo sp x PV LO BO Hx.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA. cbn [app outside]. split; [lia|].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_app_introA; [| cbn [outside]; split; [lia | exact I]].
  assert (HB : forall ids, (forall b, In b ids -> In b (LibRepA.def_blksA ds)) -> outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA L ids) x).
  { induction ids as [|b ids IH]; intros Hin; [exact I|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA in *. cbn [flat_map].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_app_introA; [| apply IH; intros b' Hb'; apply Hin; right; exact Hb'].
    destruct (L b) as [blk|] eqn:E; cbn [outside]; [|exact I]. split; [|exact I].
    pose proof (BO b blk (Hin b (or_introl eq_refl)) E) as BB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.blk_outA in BB. lia. }
  exact (HB _ (fun b H => H)).
Qed.

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Theorem dr_walkI : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z X S p gh
    (lo spz : Z) (Q : machine_state -> Prop)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI0 za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo spz -> lo + 4208 <= spz -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo ->
  spz <= 2 ^ 47 -> spz mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m spz 4208 ->
  Forall (fun iv => fst iv >= spz \/ snd iv <= lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv X) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMG6A_RLEN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.IMGSH6A_RLEN ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (spz - 4208) 4208 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA X) -> L b = Some blk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.dcfg_okA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck X = false -> -2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_matches X < 2 ^ 31 ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m' -> munch ((pv+16,pv+24) :: (pv+40,pv+112) :: (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X) ++ [(lo,spz)])) m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> rt_cellsA m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo spz -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' spz 4208 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.lm_init14 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z))))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.lm_init14 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z)) S p 0 ->
     Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 spz) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 spz) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drStmtS.A_DR) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z X S p gh lo spz Q
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    SA H0 ZA ZF MI RTC ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB DCF CHK MTR SSR K.
   
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & LVR & PL & _).
  pose proof PL as PL0.
  destruct PL0 as (_ & SIH & S47 & SAM & _ & WIH & _ & _ & _ & _ & _ & _ & H16 & HIH & H47 & HAM & _ & BIH & B47 & BAM
                   & STI & STA).
  rewrite PS in STI, STA.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof SAM as SAMu. pose proof STA as STAu. pose proof BAM as BAMu. pose proof HAM as HAMu.
  unfold amem_rng in SAMu, STAu, BAMu, HAMu.
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAMu; unfold SHB, HIGHMEM_LO in SAMu; lia).
  pose proof ZS as ZS0. destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DZ as (WB & HBr & EWS & _ & EHSz & _ & _ & ELB & LW & LP & LHX & DLB & _).
  assert (HS8 : 256 <= ds_hash_size X <= 65536)
    by (rewrite EHSz; split; [change 256 with (2 ^ 8) | change 65536 with (2 ^ 16)]; apply Z.pow_le_mono_r; lia).
  assert (WS15 : 512 <= ds_w_size X <= 2 ^ 15)
    by (rewrite EWS; split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia).
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & BO).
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
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.grant_in_blkA hdr L _ _ _ _ H0 IH GH) as (lH & hH & IBH & LH1 & LH2 & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in SLS.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ _ _ H0 GH IH RB) as SLH.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct (SLH (p_head p) (2 * arr_len (ds_head X)) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - LHX HS8; lia))
    as (_ & _ & RgH & WsH).
  destruct (SLH (p_head p) (2 * (arr_len (ds_head X) - 1)) ltac:(clear; lia) ltac:(clear; lia)
              ltac:(clear - LHX HS8; lia)) as (_ & _ & _ & WsH1).
  destruct DCF as (RR & SZC).
  unfold stk_shz0 in SSH.
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 48, spz)] x).
  { intros x Hx. cbn [outside]. clear - Hx LHM SPL. repeat split; try exact I; lia. }
   
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drFS.adrA_enter_ok RNG F fc spz lo pv Q m
           x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           ltac:(clear - SPL; lia) SP16 SP47 ltac:(clear - LHM SPL; lia) RI
           ltac:(apply (rng_sub RNG (spz - 4208) 4208); [exact RF | clear; lia | clear; lia]) ST MI RTC).
  intros m1 a1 MU1 WM1 MI1 RT1 ST1 FR1.
   
  assert (SH1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m1 X S p)
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_shA_munchP m m1 _ X X S p SH MU1 BAND1 PL DZ eq_refl eq_refl eq_refl eq_refl).
  assert (SA1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srep_defA_atI0 za zf hdr m1 L HA pv z X S p gh).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.srepAI0_keep za zf hdr m m1 L HA pv z X S p gh _ SA MU1 WM1); [..| exact SH1];
      cbn [disjoint_from];
      first [ (clear - KV SPL; repeat split; lia) | (clear - KS SPL; repeat split; lia)
            | (clear - KW SPL; repeat split; lia) | (clear - KP SPL; repeat split; lia)
            | (clear - KH SPL; repeat split; lia) | (clear - KB SPL; repeat split; lia) ]. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.slice_munchA RNG m m1 _ pv 112 RV MU1 WM1 BAND1) as RV1.
  assert (RB1 : forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m1 (snd (fst blk)) (snd blk))
    by (intros b blk Hb HL; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.slice_munchA RNG m m1 _ _ _ (RB b blk Hb HL) MU1 WM1 BAND1)).
  assert (SSH1 : stk_shz0 psegsAUS m1 (spz - 48) 4160).
  { unfold stk_shz0.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m1 (spz - 48 - 4160) 4160);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia | exact BAND1 | | exact MU1].
    apply (ShadowKitA.shz0_sub psegsAUS m (spz - 4208) 4208);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
      | exact SSH]. }
  assert (SAP1 : Forall (fun iv => fst iv >= spz - 48 \/ snd iv <= lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv X)).
  { eapply Forall_impl; [| exact SAP]. intros iv Hiv. cbv beta in Hiv |- *. clear - Hiv. lia. }
   
  apply (evtF_cut psegsAUS RNG (evtF psegsAUS RNG Q) Q); [| intros ms' Hms; exact Hms].
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.GzipResetKeepA.drk_walkI RNG F fc za zf hdr m1 L HA pv z X S p gh lo (spz - 48) (evtF psegsAUS RNG Q)
           (Z_to_bv 64 A_DR_RA) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 SHB) a1 x12 x13 x14 x15 x16 x17
           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           SA1 H0 ZA ZF MI1 RT1 ST1 ltac:(clear - SPL; lia) LIH LHM ltac:(clear - SP47; lia)
           ltac:(clear - SP16; Z.div_mod_to_equations; lia) SSH1 SAP1 RI
           ltac:(apply (rng_sub RNG (spz - 4208) 4208); [exact RF | clear; lia | clear; lia]) RV1 RB1 CHK MTR SSR).
  intros m2 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU2 narrow2 WM2 MI2 RT2 ST2 SS2 SR2.
  rewrite (ret_pc_even A_DR_RA) by (clear; unfold A_DR_RA; lia).
   
  assert (MU02 : munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m2).
  { apply (munch_trans _ m m1 m2).
    - eapply munch_weaken; [| exact MU1]. intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_appA in Hx as [_ Hx2].
      cbn [outside] in Hx2 |- *. clear - Hx2 SPL. destruct Hx2 as (Hl & _). split; [lia | exact I].
    - eapply munch_weaken; [| exact MU2]. intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_app_introA; [exact Hx1|].
      cbn [outside] in Hx2 |- *. clear - Hx2 SPL. destruct Hx2 as (Hl & _). split; [lia | exact I]. }
  pose proof (wmono_trans psegsAUS m m1 m2 WM1 WM2) as WM02.
  assert (BANDT : forall x, SHB <= x < HIGHMEM_LO -> outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) x)
    by (intros x Hx; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_bandA RNG m L pv X lo spz x STA LHM RB Hx)).
   
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_fin X z) as (_ & F2 & F3 & _ & _ & F6 & F7 & _ & _ & _ & _ & _ & F13 & F14 & _ & F16 & _ & _ & _ & _
                                     & _ & F22 & F23 & F24 & F25 & _ & _ & _ & _ & _ & _ & _).
  

  revert F2 F3 F6 F7 F13 F14 F16 F22 F23 F24 F25 SR2 K.
  generalize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z) as Y1.
  intros Y1 F2 F3 F6 F7 F13 F14 F16 F22 F23 F24 F25 SR2 K.
  pose proof SR2 as SR20.
  destruct SR20 as (ZS2 & _ & _ & _ & _ & _ & SC2 & _ & _ & _ & DZ2 & _ & _ & _ & HD2 & _ & _ & WR2 & _ & DI2 & SH2).
  pose proof DZ2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LHY & _ & _).
  pose proof DI2 as (_ & LV2 & PL2 & _).
  destruct WR2 as (WRS2 & _ & _ & WRH2 & _ & _).
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in WRS2.
  assert (MS2 : MemRel.mapped m2 S 5968) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_wr_atA; [exact WRS2 | right; exact SIH]).
  assert (EL : arr_len (ds_head Y1) = arr_len (ds_head X)) by (rewrite F24; reflexivity).
  assert (MH2 : MemRel.mapped m2 (p_head p) (2 * ds_hash_size Y1)).
  { rewrite <- LHY. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_wr_atA; [exact WRH2 | right; exact HIH]. }
   
  assert (GEO : drA_geo spz lo pv S (p_head p) (ds_hash_size Y1)).
  { rewrite F16, <- LHX. unfold drA_geo, Callee6a.AM_STK.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - LHM SPL; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STA|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [clear - KS; lia|].
    split; [clear - HIH; lia|]. split; [clear - H16; Z.div_mod_to_equations; lia|]. split; [exact HAM|].
    split; [clear - KH; lia|].
    split; [clear - AVS; lia|]. split; [clear - ASH; lia|]. split; [clear - AVH; lia|].
    split; [exact SIH|]. split; [exact STI|]. split; [clear - HIH; lia | exact LIH]. }
  assert (FPL : drA_fp RNG spz pv S (p_head p) (ds_hash_size Y1)).
  { rewrite F16, <- LHX. unfold drA_fp, Callee6a.AM_STK.
    split; [exact RI|].
    split; [apply (rng_sub RNG (spz - 4208) 4208); [exact RF | clear; lia | clear; lia]|].
    split; [exact RgV|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgH|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.wsr_nshzA RNG _ _ WsH ltac:(clear - HIH; lia) ltac:(clear - LHX HS8; lia))|].
    split.
    { apply (rng_sub RNG Ck6aStmtF.IMGSH6A_RLO Ck6aStmtF.IMGSH6A_RLEN); [exact RS | |];
        clear; unfold Ck6aStmtF.IMGSH6A_RLO, Ck6aStmtF.IMGSH6A_RLEN, shadow_of, SHB;
         
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia. }
    exact WsH1. }
  assert (SSK2 : stk_shz0 psegsAUS m2 (spz - 48) Callee6a.AM_STK).
  { unfold stk_shz0, Callee6a.AM_STK. unfold stk_shz0 in SS2.
    apply (ShadowKitA.shz0_sub psegsAUS m2 (spz - 48 - 4160) 4160);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
      | exact SS2]. }
  assert (FR2 : drA_frame spz m2 x1 x8 x9 x18 x19).
  { unfold drA_frame in FR1 |- *. destruct FR1 as (jf & FR1). exists jf.
    apply (rw_cells_transport psegsAUS _ m1 m2 _ _ FR1 MU2 WM2).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.disj_appA.
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.strm_apart_disjA L pv X lo spz); [exact SAP | clear - SPL; lia | cbn [cells_size csize]; lia].
    - cbn [disjoint_from cells_size csize]. split; [clear; lia | exact I]. }
  pose proof (DS6a.ds6a_w_size _ _ _ _ SC2) as CW. pose proof (DS6a.ds6a_head _ _ _ _ SC2) as CHp.
  pose proof (DS6a.ds6a_ins_h _ _ _ _ SC2) as CIH. pose proof (DS6a.ds6a_hash_size _ _ _ _ SC2) as CHS.
  pose proof (DS6a.ds6a_insert _ _ _ _ SC2) as CIN.
  pose proof (dsl_window_size Segs6a.s6a_segs AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc
                _ _ _ _ SC2) as CWS.
  assert (CW2 : rw_cells psegsAUS m2 (S + 80) [C4 (Z_to_bv 64 (ds_w_size Y1))]).
  { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact CW | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  assert (CWS2 : rw_cells psegsAUS m2 (S + 104) [C8 (Z_to_bv 64 (ds_window_size Y1))]).
  { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8; [exact CWS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  assert (CHD2 : rw_cells psegsAUS m2 (S + 120) [C8 (Z_to_bv 64 (p_head p)); C4 (Z_to_bv 64 (ds_ins_h Y1));
                                              C4 (Z_to_bv 64 (ds_hash_size Y1))]).
  { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_cons;
      [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell8; [exact CHp | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                 | clear - S0; lia | clear - SB0; lia]|].
    cbn [csize]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_cons.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4;
        [exact CIH | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia.
    - cbn [csize]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4;
        [exact CHS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.drA_ms_rwA m2 S p Y1 0 SC2 MS2 ltac:(clear - S0; lia) ltac:(clear - SB0; lia)) as CMS2.
   
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m2 S _ _ 54 5928 4%nat _ SC2 eq_refl eq_refl) as CMT.
  cbn [ds_matches set_gzhead] in CMT.
  assert (CIN2 : rw_cells psegsAUS m2 (S + 5928) [C4 (Z_to_bv 64 (ds_matches Y1)); C4 (Z_to_bv 64 (ds_insert Y1))]).
  { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_cons.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4; [exact CMT | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia]
                                | clear - S0; lia | clear - SB0; lia].
    - cbn [csize]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_of_cell4;
        [exact CIN | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia. }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.c4_of_mappedA m2 (S + 5960)
              ltac:(eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MS2 | clear; lia | clear; lia])
              ltac:(clear - S0; lia) ltac:(clear - SB0; lia)) as (jsl & CSL2).
  assert (HB0 : 0 <= p_head p /\ p_head p + 2 * ds_hash_size X <= 2 ^ 47)
    by (clear - HAMu LHX; rewrite LHX in HAMu; unfold SHB, HIGHMEM_LO in HAMu; lia).
  destruct (AsanMemset6a.am_rwc_of_mapped m2 (p_head p) (2 * (ds_hash_size Y1 - 1))
              ltac:(eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MH2 | clear; lia | clear; lia])
              ltac:(clear - HB0; lia) ltac:(clear - F16 HS8; lia) ltac:(clear - HB0 F16 HS8; lia)) as (jh & CHB2).
  assert (CHL2 : rw_cells psegsAUS m2 (p_head p + 2 * (ds_hash_size Y1 - 1))
                   [C2 (Z_to_bv 64 (arr_get (ds_head Y1) (ds_hash_size Y1 - 1)))]).
  { unfold DS6a.ds6a_headA, MemRel.cells in HD2. rewrite LHY in HD2.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.rw_of_cell2A;
      [exact (HD2 (ds_hash_size Y1 - 1) ltac:(clear - F16 HS8; lia))
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.mapped_sub'; [exact MH2 | clear - F16 HS8; lia | clear - F16 HS8; lia]
      | clear - HB0 F16 HS8; lia | clear - HB0 F16 HS8; lia]. }
  assert (RR2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA m2).
  { intros i Hi. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi.
     
    rewrite (MU02 (Mem.wa i)); [exact (RR i ltac:(unfold ABase.ARELRO_LO, ABase.ARELRO_HI; clear - Hi; lia))|].
    rewrite Mem.wa_unsigned by (clear - Hi; lia).
    exact (outside_lowA L pv X lo spz i STI LIH BO ltac:(clear - Hi; lia)). }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.cfg_rowA m2 (ds_level Y1) RR2 ltac:(clear - LV2; lia)) as CT2.
  pose proof SH2 as (SZP2 & SZS2 & _ & _ & SZH2 & _).
  rewrite PS in SZP2. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A with 5968 in SZS2. rewrite LHY in SZH2.
  assert (SZC2 : shz0 psegsAUS m2 AddrAUS.d_configuration_table 160)
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m2 AddrAUS.d_configuration_table 160 ltac:(clear; lia) ltac:(clear; lia)
                ltac:(clear; lia) BANDT SZC MU02).
  assert (AWH2 : Callee6a.asan_win m2 (p_head p) (2 * (ds_hash_size Y1 - 1))).
  { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.slice_munchA RNG m m2 _ _ _ SLH MU02 WM02 BANDT) as SLH2.
    rewrite F16, <- LHX.
    destruct (SLH2 (p_head p) (2 * (arr_len (ds_head X) - 1)) ltac:(clear; lia) ltac:(clear; lia)
                ltac:(clear - LHX HS8; lia)) as (_ & AW & _ & _).
    exact AW. }
  pose proof ZS2 as (CST2 & _).
   
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dr2FS.adrA_lm_ok AsanCalleeR6a.asan_memset_run6aR_ok RNG F fc spz lo pv S (p_head p) (ds_hash_size Y1)
           (ds_w_size Y1) (ds_level Y1) Q m2 _ _ jh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jsl x1 x8 x9 x18 x19
           (Z_to_bv 64 A_DR_RA) x3 x4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 SHB) y11 y12 y13 y14 y15 y16 y17
           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31
           GEO FPL ST2 MI2 RT2 SSK2 FR2 CST2 CW2 CWS2 CHD2 CMS2 CIN2 CSL2 CHB2 CHL2 CT2 SZP2 SZS2 SZH2 SZC2 AWH2
           ltac:(rewrite F14; clear - WS15; lia) ltac:(rewrite F16; clear - HS8; lia) ltac:(clear - LV2; lia)).
  intros m3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 MU3 WM3 MI3 RT3 ST3 SS3 CWS3 CHD3 CMS3 CIN3 CSL3 CHB3
    CHL3.
  apply evtF_done.
   
  unfold stk_shz0 in SS3, SSK2.
  assert (MUL : munch [(spz - 48 - 4096, spz); (S + 104, S + 112); (S + 128, S + 132); (S + 152, S + 212);
                       (S + 5928, S + 5936); (S + 5960, S + 5964); (p_head p, p_head p + 2 * ds_hash_size Y1)] m2 m3).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A2.dr_dropA m2 m3 spz S (p_head p) (ds_hash_size Y1) MU3);
      [exact SSK2 | exact SS3 | exact SP16 | clear - LHM SPL; lia | exact SP47]. }
  clear MU3.
  assert (MU03 : munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m3).
  { apply (munch_trans _ m m2 m3); [exact MU02|].
    eapply munch_weaken; [| exact MUL]. intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.strm_ivlsA in Hx1. cbn [outside] in Hx1, Hx2. destruct Hx1 as [Hpv Hbl]. destruct Hx2 as [Hst _].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_inA _ _ _ _ Hbl IBS) as NS.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.outside_inA _ _ _ _ Hbl IBH) as NH.
    cbn [outside]. clear - Hst NS NH LS1 LS2 LH1 LH2 SPL F16 LHX. repeat split; try exact I; lia. }
  pose proof (wmono_trans psegsAUS m m2 m3 WM02 WM3) as WM03.
   
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw8_cellA in CWS3.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_split1 in CHD3 as [_ CIH3]. cbn [csize] in CIH3.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_split1 in CIH3 as [CIH3 _].
  assert (C128 : MemRel.cell Segs6a.s6a_segs m3 (S + 128) 4 0)
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| exact CIH3]; clear; lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.drA_ms_cellsA m3 S _ _ _ _ _ _ _ _ _ _ _ _ _ _ CMS3)
    as (C152 & C160 & C164 & C168 & C172 & C176 & C180 & C184 & C188 & C192 & C196 & C200 & C204 & C208).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_split1 in CIN3 as [CMT3 CIN3]. cbn [csize] in CIN3.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA in CMT3.
  assert (C5932 : MemRel.cell Segs6a.s6a_segs m3 (S + 5932) 4 0)
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_ckitF.rw_at_eq; [| exact CIN3]; clear; lia).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cell_of_rw2A in CHL3.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_zeroA m3 (p_head p) (ds_hash_size Y1 - 1) ltac:(clear - F16 HS8; lia)
                ltac:(clear - HB0; lia) ltac:(clear - HB0 F16 HS8; lia) CHB3) as CR3.
   
  assert (BANDL : forall x, SHB <= x < HIGHMEM_LO ->
            outside [(spz - 48 - 4096, spz); (S + 104, S + 112); (S + 128, S + 132); (S + 152, S + 212);
                     (S + 5928, S + 5936); (S + 5960, S + 5964); (p_head p, p_head p + 2 * ds_hash_size Y1)] x).
  { intros x Hx. cbn [outside]. clear - Hx SAMu HAMu LHM SPL F16 LHX. rewrite LHX in HAMu.
    repeat split; try exact I; lia. }
  assert (ELH1 : arr_len (ds_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y1)) = arr_len (ds_head Y1)).
  { change (ds_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y1))
      with (arr_fill (arr_set (ds_head Y1) (ds_hash_size Y1 - 1) NIL) 0 (ds_hash_size Y1 - 1) 0).
    rewrite arr_len_fill, arr_len_set. reflexivity. }
  assert (SH3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y1) S p)
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRstA.dsk_shA_munchP m2 m3 _ Y1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y1) S p SH2 MUL BANDL PL2 DZ2 eq_refl eq_refl ELH1
                eq_refl).
  assert (ZS3 : ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA za zf m3 pv S (zstrm_of_cs (ds_strm Y1)))
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.zsrep_munchA _ za zf _ m2 m3 pv S _ ZS2 MUL WM3
                ltac:(cbn [disjoint_from]; clear - KV AVS AVH SPL F16 LHX; repeat split; lia)).
  assert (SR3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m3 L HA pv (zstrm_of_cs (ds_strm Y1)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_set14 Y1) S p 0).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitRsA3.srep_lmI za zf hdr m2 m3 L HA pv _ Y1 S p 0 _ SR2 MUL WM3 F2 F3 F6 F7).
    - cbn [disjoint_from]. clear - KS ASH SPL F16 LHX. repeat split; lia.
    - cbn [disjoint_from]. clear - KS ASH SPL F16 LHX. repeat split; lia.
    - cbn [disjoint_from]. clear - KS ASH SPL F16 LHX. repeat split; lia.
    - cbn [disjoint_from]. clear - KS ASH SPL F16 LHX. repeat split; lia.
    - cbn [disjoint_from]. clear - KS ASH SPL F16 LHX. repeat split; lia.
    - rewrite F22. cbn [disjoint_from]. clear - KW ASW AWH SPL F16 LHX. repeat split; lia.
    - rewrite F23. cbn [disjoint_from]. clear - KP ASP APH SPL F16 LHX. repeat split; lia.
    - rewrite F25. cbn [disjoint_from]. clear - KB ASB AHB SPL F16 LHX. repeat split; lia.
    - exact SH3.
    - exact ZS3.
    - exact CWS3.
    - exact C128.
    - exact C152.
    - exact C160.
    - exact C164.
    - exact C168.
    - exact C172.
    - exact C176.
    - exact C180.
    - exact C184.
    - exact C188.
    - exact C192.
    - exact C196.
    - exact C200.
    - exact C204.
    - exact C208.
    - exact CMT3.
    - exact C5932.
    -  
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.rw4_cellA. exact CSL3.
    - exact CHL3.
    - exact CR3. }
  assert (SS4 : stk_shz0 psegsAUS m3 spz 4208)
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m3 (spz - 4208) 4208 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia)
                ltac:(clear - SP47; lia) ltac:(clear; lia) BANDT SSH MU03).
  assert (narrow : munch ((pv+16,pv+24) :: (pv+40,pv+112) :: (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X) ++ [(lo,spz)])) m m3).
  { apply (munch_trans _ m m2 m3); [apply (munch_trans _ m m1 m2)|].
    - eapply munch_weaken; [|exact MU1]. intros x (_ & _ & rest).
      apply ZdLiftKitA.outside_appA in rest as [_ stack].
      cbn [outside] in stack |- *. clear - stack SPL. destruct stack as [stack _]. split; [lia|exact I].
    - eapply munch_weaken; [|exact narrow2]. intros x (in0 & in1 & rest).
      split; [exact in0|]. split; [exact in1|].
      apply ZdLiftKitA.outside_appA in rest as [blocks stack].
      apply ZdLiftKitA.outside_app_introA; [exact blocks|].
      cbn [outside] in stack |- *. clear - stack SPL. destruct stack as [stack _]. split; [lia|exact I].
    - eapply munch_weaken; [|exact MUL]. intros x (_ & _ & rest).
      apply ZdLiftKitA.outside_appA in rest as [blocks stack].
      pose proof (ZdLiftKitA.outside_inA _ _ _ _ blocks IBS) as state.
      pose proof (ZdLiftKitA.outside_inA _ _ _ _ blocks IBH) as head.
      cbn [outside] in stack |- *. clear - state head stack LS1 LS2 LH1 LH2 SPL F16 LHX.
      destruct stack as [stack _]. repeat split; lia. }
  refine (K m3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 MU03 narrow WM03 MI3 RT3 ST3 SS4 _).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm14_strm, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdReset2A1.lm_init14_set. exact SR3.
Qed.

End Walk.
