(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require GzipUserImageFrame GzipUserLiveHeap GzipUserOutputReturn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserTableFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserHookEntry GzipUserBodyContext.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtSyncA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwUwc. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwK. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwJSp. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWh. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ientX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWDm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zi Require A_infwHd0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_aefXF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_Lv7a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCallBAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCallDAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts Prog InflateIeq InflateInvCall InflateCarrier
  InflateHmBridge InflateIeq16 InflatePadOk InflatePadObliv InflateResFacts Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflCtx6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiInflHmU ZiInflHmWU ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputEntryMemoryAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLvR5aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CallE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCallGAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipUserBody. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipUserWindow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwWGm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvC InflateInvW InflateCarInflate InflateInvRun
  FillWinModel InflatePadObliv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLvR6aAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCallGAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLvR4aAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflLoopTH6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflHdLoopATH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHPA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHPtop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require UncompressShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbPostKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserStatement. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressHookStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserWindowStatement. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfWStmtHA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfWEA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfWXA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHpA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcChainA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcIwentPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcInfWStmtAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserZcIwentPFA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcFkKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHpEntA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zsiteSAU.
Import ListNotations.
Open Scope Z_scope.
Local Lemma next_tick_diff (tick : Z) : Z.eqb (tick + 1) tick = false.
Proof. apply Z.eqb_neq; lia. Qed.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0)).

Section WJZ.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
   
  Hypothesis LOOPTH : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState,
    @GzipOutputTableInputAU.native_loop fx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI).    
  Hypothesis ADLER : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputLvR5aAU.adler32_run6aF_any fx.
  Hypothesis CRC : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmtF.crc32_run6aF fx.
  Hypothesis DISPATCH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.entryc_stmt.
  Hypothesis PADC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_stmt.
  Hypothesis UWC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserWindowStatement.uwc_stmtZA AI RESV.
   
  Hypothesis ERRCI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressHookStmtA.zc_ci_errnoA AI.
   
  Hypothesis FFA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
  Hypothesis FBLK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwK.frame_blk_aX AI.
  Hypothesis FHB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameShA.frame_geo_a AI.
  Hypothesis FSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwX5.frame_sh_aX AI.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
   
  Hypothesis MSGV : forall (ans : option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z))) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (zc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.ZCall) (fl : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.UIc s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvW.WCL s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvCall.zcall_ok zc ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm zc) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_NULL \/ 10 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm zc) <= 27) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_strm (snd (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 ans s zc fl)))) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_NULL
    \/ 10 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_strm (snd (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 ans s zc fl)))) <= 27.

   
  Lemma in_blocks_atopW : forall L RNG st (LBk : list ablk3) FK m P n,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LBk ++ FK) m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LBk P n -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP.
  Proof using.
    intros L RNG st LBk FK m P n HH (b & Hin & H1 & H2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ m (to_ablock b) HH
                  (in_or_app _ _ _ (or_introl (in_map _ _ _ Hin)))) as (_ & _ & B).
    unfold to_ablock in B. cbn in B. unfold ab3_addr, ab3_size in *. lia.
  Qed.

   
  Lemma inblk_atopW : forall L RNG st (LBk : list ablock) m P n,
    AHEAPa L RNG st LBk m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwX5.inblkA LBk P n -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP.
  Proof using.
    intros L RNG st LBk m P n HH (b & Hin & H1 & H2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ m b HH Hin)
      as (_ & _ & B).
    lia.
  Qed.

  Lemma buf_kept_reflW : forall o, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtSyncA.buf_keptA o o.
  Proof using. intros [l|]; cbn; [exists l; split; reflexivity | exact I]. Qed.

   
  Lemma bmapA_id_inW : forall bl (LBL : list ablk3) b blk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some blk -> In b (map fst bl).
  Proof using.
    induction bl as [|[b' x] bl IH]; intros LBL b blk H; [discriminate H|]. destruct LBL as [|blk' LBL]; [discriminate H|].
    cbn in H. destruct (N.eqb_spec b' b) as [->|NE]; [left; reflexivity | right; exact (IH LBL b blk H)].
  Qed.
  Lemma bmapA_consW : forall bl (LBL : list ablk3) b0 x y b, b <> b0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA ((b0, x) :: bl) (y :: LBL) b = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b.
  Proof using. intros bl LBL b0 x y b NE. cbn. destruct (N.eqb_spec b0 b) as [E|E]; [exfalso; exact (NE (eq_sym E)) | reflexivity]. Qed.
  Lemma grant_consW : forall hdr bl (LBL : list ablk3) b0 x y b P n, b <> b0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.grant_atA hdr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL) b P n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.grant_atA hdr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA ((b0, x) :: bl) (y :: LBL)) b P n.
  Proof using.
    intros hdr bl LBL b0 x y b P n NE (blk & E & H). exists blk. rewrite bmapA_consW by exact NE.
    split; [exact E | exact H].
  Qed.

  Lemma m32_smallW : forall x, 0 <= x < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 x = x.
  Proof using.
    intros x Hx. unfold DslBytes.m32, DslBytes.ones32. change 4294967295 with (Z.ones 32).
    rewrite Z.land_ones by lia. apply Z.mod_small. lia.
  Qed.

   
  Lemma mul32_1W : forall x, 0 <= x < 2 ^ 32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mul32 x 1 = x.
  Proof using. intros x Hx. unfold ZIface.mul32. rewrite Z.mul_1_r. exact (ZIface.wrap32_id x Hx). Qed.

   
  Local Ltac svW Dsv q o g r :=
    pose proof (Dsv q o ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ia_saved; cbn [In]; repeat (first [left; reflexivity | right]))) as SV;
    match type of g with ?gg _ ?k = _ =>
      let KK := fresh "KK" in assert (KK : Z_to_bv 5 q = k) by (apply bv_eq; reflexivity);
      rewrite KK in SV; clear KK; rewrite <- g, <- r; exact SV end.

   
  Lemma iafpA_le : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG'.
  Proof using.
    intros v RNG RNG' [H1 H2 H3 H4 H5 H6 H7 H8 H9 end_input] Hle. constructor.
    - intros P L0 HI. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H1 P L0 HI)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H2 H)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H3 H)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H4 H)).
    - exact (ITreeAU2.rng_fp_le _ _ _ _ Hle H5).
    - intros P L0 HI. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H6 P L0 HI)).
    - exact (ITreeAU2.rng_fp_le _ _ _ _ Hle H7).
    -  
      intros P n A B D. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H8 P n A B D)).
    - intros P n A B D. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H9 P n A B D)).
    - exact end_input.
  Qed.

  Lemma fkpA_le : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.icvA) (RNG RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (flagp : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallBAU.fkpA v RNG flagp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCallBAU.fkpA v RNG' flagp.
  Proof using.
    intros v RNG RNG' flagp (A & B & C' & D & E) Hle.
    split; [exact A|]. split; [exact B|]. split; [exact C'|]. split; [exact D|].
    exact (ITreeAU2.rng_fp_le _ _ _ _ Hle E).
  Qed.

   
  Lemma hb_of_grantW : forall bl (LB LBL : list ablk3) (FK : list ablock) F hdr b P n,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.grant_atA hdr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL) b P n -> 0 <= hdr ->
    exists p A0 k, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A0 k)
                       (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) /\ A0 <= P /\ P + n <= A0 + k.
  Proof using.
    intros bl LB LBL FK F hdr b P n (blk & Eb & EP & EN) H0.
    exists (fst (fst blk)), (snd (fst blk)), (snd blk). split.
    - right. apply in_or_app. left. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap (fst (fst blk))) (snd (fst blk)) (snd blk))
        with (to_ablock blk). apply in_map. apply in_or_app. right. exact (A_infwX6.bmapA_InX _ _ _ _ Eb).
    - unfold ab3_addr, ab3_size in *. lia.
  Qed.

  Lemma hb_of_blocksW : forall (LB LBL : list ablk3) (FK : list ablock) F P n,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA (LB ++ LBL) P n ->
    exists p A0 k, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A0 k)
                       (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) /\ A0 <= P /\ P + n <= A0 + k.
  Proof using.
    intros LB LBL FK F P n (b & Hb & B1 & B2).
    exists (fst (fst b)), (snd (fst b)), (snd b). split.
    - right. apply in_or_app. left. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap (fst (fst b))) (snd (fst b)) (snd b))
        with (to_ablock b). apply in_map. exact Hb.
    - unfold ab3_addr, ab3_size in *. lia.
  Qed.

  Theorem inflate_W_ZA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserZcInfWStmtAE.inflate_W_stmtZA AI RESV.
  Proof using ADLER CRC DISPATCH ENTRYC ERRCI FBLK FFA FGEO FHB FREL FSH HSM0 LOOPTH MSGV PADC UWC.
    unfold GzipUserZcInfWStmtAE.inflate_W_stmtZA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap inb z ist junk
      PRE SPL input_errno ERR TR2 TR3 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi H0i CUR INB INBB INL IMGI
      AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR TLF TDF TOR TCK TLB TLE TDB TDE ASKW.
     
    set (hd := GzHeader.gz_header_zero) in *.
    pose (pd := [0; 0; 0; 0]%Z).
    assert (PB : InflatePadOk.pad_bytes pd) by exact InflatePadOk.pad_bytes_zero.
     
    pose proof SREP as (sT & SQP & S & W & h & SAt).
     
    pose proof (ZiSeqR.seqr_seq _ _ SQP) as SQ.
    pose proof SAt as (ZS & GA & _).
    assert (EhT : is_head sT = is_head ist).
    { destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
    assert (H0T : is_head sT = 0) by (rewrite EhT; exact H0i).
    assert (Eh : h = 0).
    { unfold ZRepA.gzh_addrA in GA. rewrite H0T in GA. cbn in GA. exact GA. }
    subst h.
     
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & _).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
      repeat split; try exact INBB; lia. }
    assert (N4' : ZIface.zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) as [sz|] eqn:EASKi;
      [| exfalso; exact (ASKW eq_refl)].
    clear ASKW.
    assert (NSY : is_mode ist <> SYNC).
    { intros HS. rewrite (A_infwJSp.inflate_p_syncA ivar_16 None ist (mkZCall inb out_cap z) flush HS ltac:(cbn; lia))
        in EASKi. discriminate EASKi. }
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ)
      as (EASK & (ZEQ & SQR) & EDT).
    assert (EASKT : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite EASK; exact EASKi).
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & RGT & _).
    pose proof (A_ientX.car_twinX ist sT CARi SQ RGT) as CART.
     
    pose proof PRE as (HEAP & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & RT & STK & ATL & HML & LOSP & SPT & SP16 & STZ
                       & TP & RAE & FRM0 & RLO & _ & RIMG & _).
    subst tp.
    assert (PVA : pv + 112 <= ATOP) by exact (ZcFkKitA.place_atopZ AI L RNG (psa_m s) (LB ++ LBL) FK m pv 112 HEAP PVB).
    pose proof (@ATOP_hi rc) as AHI.
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _).
    assert (UPV : bv_unsigned (wz pv) < 2 ^ 63)
      by (change (wz pv) with (SymEx2Expr.zw pv); rewrite SymEx2Expr.u_zw_small by lia; lia).
    assert (UFL : bv_unsigned (wz flush) <= 6)
      by (unfold Z_NO_FLUSH, Z_TREES in FLR; change (wz flush) with (SymEx2Expr.zw flush);
          rewrite SymEx2Expr.u_zw_small by lia; lia).
    assert (ILO : AddrAUS.img_hi <= lo) by (unfold HIGHMEM_LO in HML; lia).
    unfold GzipUserStatement.INFZ_STACK_A, INFW_STACK_A in LOSP, STZ.
    apply A_zallocA.implMDA_prefix.
    eapply evtF_eq; [| eapply (InflA_CallE.inf_entryA AI HSM0 _ m L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK)
                                (bv_unsigned sp) lo ra gp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc ILO ATL ltac:(lia) SP16 SPL SPT UPV UFL
                                STK MI RT HEAP STZ SMF RLO RIMG AFK)].
    { rewrite Z_to_bv_bv_unsigned. reflexivity. }
    intros m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF
      KP.
    rewrite Z_to_bv_bv_unsigned in Csv.
    assert (FOK : A_infwEntry.infw_fkokA L F) by (split; [exact F0|]; split; [exact F64|]; split; [exact FBK|]; split; lia).
     
    pose proof (GzipUserZcIwentPFA.infw_entryWZA_ok AI RESV FFA
                  L RNG d s LB LBL FK HA m ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap inb z ist junk sT S W None pd
                  PRE SPL (ex_intro _ input_errno ERR) TR2 TR3 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi H0i CUR
                  INB INBB INL PB IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR
                  TLF TDF TOR TCK SQ NSY SAt) as EN.
    cbv zeta in EN.
    destruct (EN m' F AG KP GR MI' RT' STK' STZ' FOK HEAP' SHZ SHW RWF)
      as (C & FP & HM & HX & Hmode & FKP & KEEP & W15 & WSW & WSO & HPC & UIs & WCLs & WSH).
    set (v := GzipUserZcInfWEA.infw_cvZA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush
                (zs_total_out z) F L) in *.
    set (L0 := map to_ablock (LB ++ LBL) ++ FK) in *.
    set (vB := A_infwK.icv_lbA v (FKBo0 F :: L0)).
    set (flagp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) in *.
    assert (CM : GzipUserBody.callmA vB sT (mkZCall inb out_cap z) pd).
    { unfold GzipUserBody.callmA. cbn [vB A_infwK.icv_lbA v GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_NI InflCtx6a.ca_NO
                                      InflCtx6a.ca_TOT0 InflCtx6a.ca_WN zc_input zc_avail_out zc_strm].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact UIs|]. split; [exact WCLs|]. split; [exact ZC|]. split; [lia|]. split; [lia|].
      exact PB. }
     
    assert (rhF8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L mod 8 = 0).
    { destruct (FGEO _ _ _ _ _ HEAP') as (G1 & _). clear - G1. Z.to_euclidean_division_equations; lia. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & (rhBKS & rhBKW) & _ & _ & rhIV & _).
    assert (rhH0 : 0 <= ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) by (cbv; discriminate).
    pose proof (GzipOutputEntryMemoryAU.cm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & rhSZ).
    pose proof (GzipUserHookEntry.HPZ_entryA AI FHB FFA vB RNG
                  (psa_m s) LB LBL FK m m' lo eq_refl eq_refl eq_refl (GzipUserBodyContext.ictxA_lb v _ C) HEAP' FOK FKA rhF8 AFK
                  eq_refl ATL HML LOSP SPT (A_infwHPtop.inblocks_of_grantA _ LB LBL _ _ S _ rhBKS rhH0) PVB
                  ltac:(split; [exact (proj2 (proj2 (proj2 INBK)))|change (A_infwHPtop.apartF L (inp-4) (zlength inb+4)); unfold A_infwHPtop.apartF; pose proof (proj1 (proj2 (proj2 INBK))) as gap; clear -gap; lia]) (fun H => proj1 (proj2 (OPOS H)))
                  (A_infwHPtop.win_okA _ LB LBL _ sT S W pv rhBKW rhH0 rhIV W15)
                  TLB TLE TDB TDE AG rhSZ) as rhHPm.
    assert (rhPUT : 0 <= ir_put (w_r (GzipOutputEntryMemoryAU.W1A sT (GzipUserBody.cpA pd (mkZCall inb out_cap z)))))
      by (change (ir_put (w_r (GzipOutputEntryMemoryAU.W1A sT (GzipUserBody.cpA pd (mkZCall inb out_cap z))))) with 0;
          apply Z.le_refl).
     
    pose proof (GzipUserTableFrame.hook_frame AI FSH FBLK vB RNG LB LBL
                  FK m' _ eq_refl FOK rhF8 (GzipUserBodyContext.ictxA_lb v _ C) rhHPm rhPUT) as rhHPKZ.
     
    pose proof (@GzipUserWindow.inflate_call_uwA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkFP FR fc) vB
                  (GzipUserBodyContext.ictxA_lb v _ C) (ZcHpA.HPZ AI) (LOOPTH _) eq_refl (ADLER _) (CRC _) DISPATCH
                  ENTRYC PADC
                  RNG sT (mkZCall inb out_cap z) pd None sz R m' flagp CM Hmode CART EASKT
                  HRF (GzipUserBodyContext.iafpA_lb v _ RNG FP) (GzipUserBodyContext.cmemA_lb v _ sT _ m' HM) Csv WSH R2 R8 R9 R18 R21 R25 R10
                  R3 R4 F0 eq_refl eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) HX KEEP rhHPKZ)
      as CU.
    destruct CU as (sJ0 & cJ0 & rJ0 & CU). cbv zeta in CU.
    set (wJ := mkW sJ0 (InflatePadObliv.cpad pd (InflCallC.cpad cJ0)) (InflCallC.rpad rJ0)) in *.
    destruct CU as (ELU & ELJ & Esz & EDEN & EGRT & LRJ & SIJ & HLXJ & HLSJ & EWBJ & HWB & HWN & EWS & EWH & EWX & EWL & W815
                    & WDWJ & CP1 & CP2 & CP3 &  rt & y5 & y6 & y7 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y23 & y25
                    & y28 & y29 & y30 & y31 & M4 & MSU & HM4 & BK4 & GR4 & FKF4 & CKT4 & BK04).
    set (sl := GzipOutputCallGAU.slA wJ) in *. set (cl := GzipOutputCallGAU.clA vB wJ) in *.
    set (r1 := InflCallC.rpad rJ0) in *. set (rU := irset_ret  r1  rt) in *.
    

    exists (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkFP FR fc)
              (mkR (SymEx2Expr.zw InflA_Lv5a.lv5_RU) (SymEx2Expr.zw (InflCtx6a.ca_CSP vB))
                   (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) y5 y6 y7
                   (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) (SymEx2Expr.zw (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB)))
                   (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (InflCtx6a.ca_P0 vB + ir_put r1))
                   (SymEx2Expr.zw (ir_out r1 - ir_left r1)) y13 y14 y15 y16 y17 (SymEx2Expr.zw (InflCtx6a.ca_ZP vB))
                   (SymEx2Expr.zw flush) y20 (SymEx2Expr.zw (ir_have r1)) y22 y23
                   (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) y25 (SymEx2Expr.zw (ir_ret r1))
                   (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y28 y29 y30 y31)
              (SymEx2Expr.zw AddrAUS.f_updatewindow) M4 Segs6a.s6a_rom).
    split; [exact MSU|].
     
    pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
    pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as GRG.
    assert (Esz' : sz = mul32 (shl32 1 (is_wbits sl)) 1).
    { rewrite Esz. unfold sl, GzipOutputCallGAU.slA.
      pose proof (GzipUserWindow.sL_winW (w_s wJ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR (w_c wJ) (w_r wJ)) (w_r wJ)) as (_ & _ & _ & _ & _ & Fb & _).
      cbv zeta in Fb. rewrite Fb. reflexivity. }
    destruct (A_infwWm.infw_W_modelA req_zc G0 ivar_16 ist (mkZCall inb out_cap z) flush hd d None sz sl (ic_outbuf cl)
                (ir_put rU) (ir_out rU - ir_left rU) GRG EASKi EWBJ Esz')
      as (wh & wp & hd1 & ELi & SRL & NNi & WNi & EALL & EP).
    apply (A_infwWm.infw_W_splitA (amallocD RESV) afreeD req_zc G0 _ sl (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)
             (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0) d RNG s _ _ EWBJ EP).
     
    pose proof PRE as (_ & RSV & HCI & _ & AEF & SCH & AN0 & AN1 & CFG & _).
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & BK & _ & _ & IV & _).
    pose proof IV as (S16 & SIMG & S47 & SAM & PIMG & PAM & WIFF & WFACT & _).
    destruct BK as (BKS & BKW).
    pose proof (FFA L RNG (psa_m s) (FKBo0 F :: L0) m' 0 F
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) HEAP' (or_introl eq_refl))
      as (_ & _ & FLB & FLT & _ & _ & FLR1 & FFL & FFH).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) with flagp in FLB, FLT, FLR1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG (psa_m s) _ m' HEAP')
      as (_ & _ & _ & _ & _ & _ & ALF & AFT).
    pose proof (@ATOP_lo rc) as ALo.
    assert (EKS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ = 11571200) by reflexivity.
    assert (FG : A_infwX1.fgeoA L) by (split; [exact FKA | clear - AFT EKS; lia]).
    assert (XL : A_infwX1.xlayA L (bv_unsigned sp) F flagp).
    { unfold A_infwX1.xlayA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ALF.
      clear - SP16 LOSP ATL ALo SPL FLO FHI F64 FLR1 ALF. lia. }
    assert (FAT : F + 64 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize in FFH. change (2 ^ (6 + 0)) with 64 in FFH.
      clear - FFH AFT EKS. lia. }
    pose proof (GzipOutputCtxAU.ia_WB _ C) as CWB. unfold v in CWB.
    cbn [GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_WB InflCtx6a.ca_WN] in CWB.
    change (InflCtx6a.ca_WN vB) with (arr_len (is_window sT)) in HWN.
    change (InflCtx6a.ca_WB vB) with W in HWB.
    change (InflCtx6a.ca_NO vB) with out_cap in CP3.
    set (put1 := ir_put r1) in *.
    assert (PU : 0 <= put1 <= out_cap) by (clear - CP3; lia).
    assert (WN0 : 0 <= arr_len (is_window sT)) by (clear - HWN; lia).
    assert (H0hdr : 0 <= ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) by (cbv; discriminate).
    assert (BS := A_infwX6.inblk_of_grant _ LB LBL FK F _ _ S _ BKS H0hdr).
    assert (BP := ZcFkKitA.inblk_of_placeZ LB LBL FK F pv 112 PVB).
    assert (BO : 0 < out_cap -> A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) outp out_cap \/ GzipUserPlacement.fixed (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) outp out_cap).
    { intros H;destruct (proj1 (proj2 (OPOS H))) as [heap|[fake|fixed]].
      - left;exact (ZcFkKitA.inblk_of_placeZ LB LBL FK F outp out_cap (or_introl heap)).
      - left;exact (ZcFkKitA.inblk_of_placeZ LB LBL FK F outp out_cap (or_intror fake)).
      - now right. }
    assert (BW : 0 < arr_len (is_window sT) ->
                 A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) W (arr_len (is_window sT)))
      by (intros H; exfalso; clear - H HWN; lia).
     
    assert (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z)
                   F L L0 put1 m' M4) by (intros x H1 H2 _; exact (BK04 x H1 H2)).
    assert (LOSP' : lo + 17152 <= bv_unsigned sp) by (clear - LOSP; lia).
    assert (SPH : bv_unsigned sp <= 2 ^ 47) by (clear - SPL; lia).
    assert (APART : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 88 <= a
                              < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 36864 ->
              ~ (S <= a < S + 7176) /\ ~ (pv <= a < pv + 112) /\ ~ (outp <= a < outp + out_cap)
              /\ ~ (W <= a < W + arr_len (is_window sT))).
    { intros a Ha.
      split; [exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' S 7176 FBLK HEAP' BS a Ha)|].
      split; [exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' pv 112 FBLK HEAP' BP a Ha)|].
      split.
      - destruct (Z_lt_le_dec 0 out_cap) as [Hp|Hp]; [| clear - Hp; lia].
        destruct (BO Hp) as [block|[_ fixed]];[exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' outp out_cap FBLK HEAP' block a Ha)|clear - fixed Ha ALF;unfold GzipDecompStaticOutputAU.inside,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;lia].
      - clear - HWN. lia. }
    destruct (A_infwK.flags_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' M4 KC (proj2 PU) ATL LOSP' SPH FFL FAT FG APART)
      as (HDS & FLS).
     
    assert (GRM : forall x, m x <> None -> M4 x <> None) by (intros x H; apply GR4, GR, H).
    pose proof (A_aefXF.stk_grow m M4 lo (bv_unsigned sp) STK ltac:(unfold HIGHMEM_LO in HML; lia) GRM) as STK4.
     
    pose proof (A_infwX1.x_chain L m m' M4 M4 (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6
                                                 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap
                  (arr_len (is_window sT)) flush (zs_total_out z) F flagp 0 put1 AG (fun x H _ => BK4 x H)
                  (MemRel.agree_out_refl _ M4) XL (Z.le_refl 0)) as KA.
    pose proof (GzipOutputMemAU.fa_ofA_bounds (bv_unsigned sp)) as FAB. unfold InflCtx6a.IA_SAVE in FAB.
    assert (WMA4 : wmono psegsAUS m M4) by exact (ShadowKitA.wmono_grow psegsAUS m M4 GRM).
    assert (WIMG : 0 < arr_len (is_window sT) -> AddrAUS.img_hi <= W) by (intros H; exfalso; clear - H HWN; lia).
    eapply (UWC _ L RNG d s (FKBo0 F :: L0) vB sl cl rU M4 FR fc lo input_errno _ _ _ _ y5 y6 y7 y13 y14 y15 y16 y17
              _ _ _ _ _ _ _ _ _ _ y28 y29 y30 y31).
    - exact (GzipUserBodyContext.ictxA_lb v _ C).
    - exact (GzipUserBodyContext.iafpA_lb v _ RNG FP).
    - exact HM4.
    - exact CP1.
    - exact CP2.
    - exact (conj (proj1 PU) (proj2 PU)).
    - exact HPC.
    - change (ir_put rU) with put1. change (ir_out rU) with (ir_out r1). change (ir_left rU) with (ir_left r1).
      change (InflCtx6a.ca_P0 vB) with outp.
      eapply rng_sub; [exact ORNG | clear - CP1 CP2 PU; lia | clear - CP1 CP2 PU; lia].
    - change (ir_put rU) with put1. change (ir_out rU) with (ir_out r1). change (ir_left rU) with (ir_left r1).
      change (InflCtx6a.ca_P0 vB) with outp.
      intros Hc. apply WSO; clear - CP1 CP2 PU Hc; lia.
    - exact EWBJ.
    - exact HWB.
    - exact HWN.
    - exact EWS.
    - exact EWH.
    - exact EWX.
    - exact EWL.
    - exact W815.
    - exact WDWJ.
    - exact (GzipUserLiveHeap.x_heap0 AI FSH L RNG (psa_m s) L0 m' M4
               (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                    s11 t3 t4 t5 t6)
               (bv_unsigned sp) lo pv S inp outp W (zlength inb) out_cap
               (arr_len (is_window sT)) flush (zs_total_out z) F flagp put1 HEAP' (fun x H _ => BK4 x H) GR4 HDS FLS XL
               ATL LOSP' PU WN0 BS BP BO BW).
    - exact RSV.
    - exact HCI.
    - exact ERRCI.
    -  
      pose proof ERR as ERRm.
      assert (EIM : AddrAUS.img_lo <= RERRNO_A /\ RERRNO_A + 4 <= AddrAUS.img_hi) by (vm_compute; split; discriminate).
      apply (A_uwhookA.rw_cells_eqonU m M4 RERRNO_A [C4 input_errno] ERRm). intros a Ha.
      change (Z.of_nat (cells_size [C4 input_errno])) with 4 in Ha.
      unfold A_uwhookA.eqonU. split; [| exact (WMA4 (Mem.wa a))].
      apply KA. rewrite Mem.wa_unsigned by (clear - Ha EIM; lia).
      exact (GzipUserImageFrame.image_frame L (bv_unsigned sp) S pv outp put1 W (arr_len (is_window sT)) lo a out_cap
               ltac:(clear - Ha EIM; lia) HML LOSP' ALF SIMG PIMG OIMG (proj2 PU) ltac:(clear - Ha;unfold RERRNO_A in Ha;lia) WIMG).
    - 

      change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)).
      

      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG (psa_m s) _ m' HEAP')
        as (_ & _ & T47 & _).
      pose proof HML as HMLz. unfold HIGHMEM_LO in HMLz.
      apply (ZcChainA.uw_chainZA M4 L RNG lo _ TR3);
        [clear - FAB LOSP' HMLz; lia | clear - FAB SPT; lia | exact T47 | exact RLO].
    - exact ATL.
    - change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK.
      clear - FAB LOSP'. lia.
    - change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)). clear - FAB SPT. lia.
    - change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)).
      exact (proj1 (stk_split psegsAUS M4 lo (InflCtx6a.fa_ofA (bv_unsigned sp)) (bv_unsigned sp) STK4
                      ltac:(clear - FAB LOSP'; lia))).
    - exact RLO.
    - apply (GzipUserImageFrame.aef_cells_protected m M4 d AEF). intros a Ha protected. unfold A_uwhookA.eqonU.
      split; [| exact (WMA4 (Mem.wa a))].
      apply KA. rewrite Mem.wa_unsigned by (clear - Ha; lia).
      exact (GzipUserImageFrame.image_frame L (bv_unsigned sp) S pv outp put1 W (arr_len (is_window sT)) lo a out_cap Ha HML LOSP' ALF SIMG
               PIMG OIMG (proj2 PU) protected WIMG).
    - exact SCH.
    - clear - AN0 AN1. lia.
    - exact CFG.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - vm_compute. reflexivity.
    - left. reflexivity.
    - change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)). unfold InflCtx6a.IA_CSTK.
      clear - FAB LOSP'. lia.
    - exact (hb_of_grantW _ LB LBL FK F _ _ S _ BKS H0hdr).
    -  
      destruct BP as (b' & Hin' & B1' & B2'). exists b'. exact (conj Hin' (conj B1' B2')).
    - exact ltac:(destruct (hb_of_blocksW LB LBL FK F inp (zlength inb) (proj1 INBK)) as (id & b & n & member & first & last); exists id,b,n; split; [exact member|]; change (b <= inp-4+4 /\ inp-4+(zlength inb+4) <= b+n); lia).
    -  
      exact BO.
    -  
      intros so d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' nb NL FPL ED HEAP3 SO3 AEF3 MI3
        RT3 STK3 ERR3 FR3 CASE.
      cbv beta. apply A_zsiteSAU.implMDA_retD.
      pose proof (iafpA_le vB RNG RNG' (GzipUserBodyContext.iafpA_lb v _ RNG FP) FPL) as FP'.
      pose proof (fkpA_le vB RNG RNG' flagp FKP FPL) as FKP'.
       
      pose proof (A_infwX6.x_hbl AI FFA L RNG (psa_m s) L0 m' F HEAP' FKA) as HBL.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) with flagp in HBL.
      unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in S47, SAM.
      assert (APS : S + 7176 <= F \/ F + 64 <= S).
      { pose proof BKS as (blk & Eb & ESb & ENb).
        assert (Hb : In (to_ablock blk) L0)
          by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)).
        pose proof (HBL _ Hb) as (_ & _ & _ & B5 & _). unfold to_ablock in B5. cbn in B5.
        unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ESb. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb.
        unfold ab3_addr, ab3_size in *. clear - B5 ESb ENb. lia. }
      assert (FLagb : AddrAUS.img_hi <= flagp < 2 ^ 63)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ALF; clear - FLR1 ALF AFT AHI EKS; lia).
       
      assert (FKF3 : GzipOutputCallBAU.fkfA vB m3 flagp).
      { pose proof FKF4 as FK4. unfold GzipOutputCallBAU.fkfA in FK4 |- *.
        change (InflCtx6a.ca_NF vB) with F in FK4 |- *.
        destruct FK4 as (FK1 & FK2 & _).
        destruct (ZcInfWXA.wx_fkf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) L0 M4 m3 F flagp S
                    (InflCtx6a.fa_ofA (bv_unsigned sp)) FK1 FK2 FR3 F64 FBK ltac:(clear - FAT ATL LOSP' FAB; lia)
                    ltac:(clear - FAB SPH; lia) APS SAM) as (N3 & C3).
        split; [exact N3|]. split; [exact C3|].
        pose proof (FFA L RNG' (psa_m st') (NL ++ FKBo0 F :: L0) m3 0 F
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) HEAP3
                      (in_or_app NL (FKBo0 F :: L0) (FKBo0 F) (or_intror (or_introl eq_refl))))
          as (RW3 & _).
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) with flagp in RW3.
        destruct RW3 as ((_ & _) & (_ & _ & WR3)).
        intros x Hx. pose proof (WR3 0 ltac:(clear; cbn; lia)) as W0. rewrite Z.add_0_r in W0.
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in W0.
        assert (Ux : x = Mem.wa flagp) by (rewrite <- Hx; unfold Mem.wa; symmetry; apply Z_to_bv_bv_unsigned).
        rewrite ref_wview_overlay in W0 by (rewrite Mem.wa_unsigned by (clear - FLagb; lia); clear - FLagb; lia).
        rewrite Ux. exact W0. }
      destruct so as [sU1|].
      +  
        destruct CASE as (b0 & p0 & A0 & s'' & Eb0 & (gU & Es2) & -> & -> & SQU & CG & FPG & HMG).
        cbn [app] in HEAP3.
        set (WSZ := 2 ^ is_wbits sl) in *.
        set (vG := A_infwUwc.icv_setwA vB A0 WSZ) in *.
        change (ret_pc (wz InflA_Lv5a.lv5_RU)) with (ret_pc (Z_to_bv 64 InflA_Lv5a.lv5_RU)).
        rewrite (ret_pc_even InflA_Lv5a.lv5_RU) by (unfold InflA_Lv5a.lv5_RU; first [lia | reflexivity]).
        match goal with |- evtF _ _ _ (MS ?Rg _ _ _ _ _ _) => set (RL := Rg) end.
         
        pose proof (GzipUserBody.lv_bnd_ofA vB (GzipUserBodyContext.ictxA_lb v _ C) wJ LRJ HLXJ) as LB0.
        destruct LB0 as (Bput & Bnx & Bhv & Blo & Bn & Bout & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bhv4 & Bret & _).
        destruct (@GzipOutputCallDAU.uw_ret_okA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkFP FR fc) vG CG RNG' s'' cl  r1  rt RL
                    m3 flagp FPG HMG eq_refl ltac:(change (InflCtx6a.ca_sp vG) with (bv_unsigned sp); exact SPL) FKF3 FKP'
                    Blo Bout (conj (proj1 Bhv) Bhv4) Bret
                     
                     eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
          as (RD & MSD & D2 & D10 & Dsv & D3 & D4).
        set (m2 := InflA_Lv7a.lv_memEF m3 (InflCtx6a.ca_NF vG) (shadow_of (InflCtx6a.ca_NF vG)) flagp) in *.
         
        rewrite ELi in GRG. cbn [snd] in GRG.
        assert (HI : ir_in rJ0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.cv_NI (InflFr6a.iaU vB) - 4).
        { pose proof LRJ as LRJ2. apply InflateInv.LRNGq_iff in LRJ2. destruct LRJ2 as (_ & _ & RI2 & _ & _).
          destruct RI2 as (_ & _ & _ & _ & _ & _ & Rin & _).
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.cv_NI (InflFr6a.iaU vB)) with (InflCtx6a.ca_NI vB).
          assert (E : ir_in r1 = ir_in rJ0 + 4) by reflexivity. clear - Rin E. lia. }
        assert (HO : 0 <= ir_out rJ0 - ir_left rJ0 < 2 ^ 32)
          by (change (ir_out rJ0) with (ir_out r1); change (ir_left rJ0) with (ir_left r1); clear - CP1; lia).
        assert (HcI : Inflate.inflateStateCheck ist = false).
        { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso.
          unfold HarnessFacts.inflate_p in EASKi. rewrite Hc in EASKi. cbn in EASKi. discriminate EASKi. }
        destruct (A_infwWGm.w_grant_modelA (InflFr6a.iaU vB) ist sT (mkZCall inb out_cap z) flush sJ0 cJ0 rJ0 wh wp hd1
                    (d_alloc_n d) G0 gU sU1 CARi ZC N4' SQ HcI H0i GRG ELi SRL NNi WNi HI HO EGRT) as (SQG & EZG & EHG).
        destruct (A_infwWGm.w_grant_factsA req_zc G0 ist (mkZCall inb out_cap z) flush hd wh wp hd1 _ (d_alloc_n d) sU1
                    CARi H0i ZC N4' HcI GRG ELi SRL EALL) as (CARG & RFG).
        unfold InflateResFacts.res_facts in RFG. cbn [zc_input zc_avail_out] in RFG.
        destruct RFG as (Rti & Rto & Rad & Rdt & Rrc & Rcons & Rolen & Rbytes).
        assert (EHD : hd1 = hd).
        { pose proof (EALL (A_infwWm.g0A d)) as E0. exact (A_infwHd0.inflate_hm_hd0 _ _ _ _ _ _ _ _ _ _ E0 H0i). }
        destruct (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0 (Some sU1)) as [[istX zrX] hdX] eqn:EX.
        cbn [fst snd] in SQG, EZG, EHG, CARG, Rti, Rto, Rad, Rdt, Rrc, Rcons, Rolen, Rbytes.
        subst hdX. subst hd1.
         
        assert (ESL : sl = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0).
        { unfold sl, GzipOutputCallGAU.slA, wJ, r1. cbn [w_s w_c w_r]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cR_padq.
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 (InflCallC.rpad rJ0)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL_padq. }
        assert (ECL : cl = InflatePadObliv.cpad pd
                             (InflCallC.cpad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL (InflFr6a.iaU vB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0))).
        { unfold cl, GzipOutputCallGAU.clA, wJ, r1. cbn [w_s w_c w_r]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cR_padq.
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 (InflCallC.rpad rJ0)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0).
          change (GzipOutputLvR6aAU.cLA vB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0)
                    (InflatePadObliv.cpad pd (InflCallC.cpad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0))) (InflCallC.rpad rJ0))
            with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL (InflFr6a.iaU vB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0)
                    (InflatePadObliv.cpad pd (InflCallC.cpad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0))) (InflCallC.rpad rJ0)).
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL_padq. }
        assert (EOB : ic_outbuf cl = ic_outbuf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0)).
        { rewrite ECL. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL_fields (InflFr6a.iaU vB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0)
            as (_ & _ & _ & _ & _ & _ & K7). exact K7. }
        assert (EU1 : s'' = HarnessFacts.uw_core
                              (HarnessFacts.uw_fresh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0)
                                 (Z.to_N (d_alloc_n d)) gU)
                              (ic_outbuf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0)) (ir_put rJ0) (ir_out rJ0 - ir_left rJ0))
          by (rewrite Es2, Eb0, <- ESL, <- EOB; reflexivity).
        rewrite <- EU1 in SQG. rename SQG into SQ1.
         
        pose proof (InflateCarInflate.car_p ivar_16 eq_refl (Some (Z.to_N (d_alloc_n d), gU)) sT (mkZCall inb out_cap z)
                      flush CART ZC N4') as Cg.
        rewrite EGRT in Cg.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR_fields cJ0 rJ0) as (Q01 & Q02 & Q03 & Q04 & _).
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.leave_tail_eq (InflFr6a.iaU vB) flush _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0 Q01 Q04 Q03 HI HO) in Cg.
        cbn [fst] in Cg.
        destruct (A_infwWGm.uw_sL_commW (Z.to_N (d_alloc_n d)) gU (ic_outbuf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0))
                    (ic_next_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0)) (wrap32 (ir_out rJ0 - ic_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0)))
                    (InflFr6a.iaU vB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0) as (C1 & _).
        rewrite C1, Q03, Q04, (ZIface.wrap32_id (ir_out rJ0 - ir_left rJ0) HO), <- EU1 in Cg.
        rename Cg into CAR2.
        pose proof (A_infwX6.isk_rangesA_of_car _ CAR2) as RG2.
         
        assert (EZc : zrX = zret_of_icall (InflCallC.cunpad cl) (GzipOutputLvR4aAU.retvA vG  r1 )).
        { rewrite EZG, ECL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.zret_cunpadq. reflexivity. }
         
        assert (IBJ0 : ZiInflHmU.ibw (iset_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0) MEM)
                       = ZiInflHmU.ibw sT).
        { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflDU.ibw_sL_mem.
          assert (ELt' : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                         = (InflateArms.SLeave, mkW sJ0 cJ0 rJ0)) by (rewrite InflateHmBridge.went_W1M; exact ELU).
          pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))) as K.
          rewrite ELt', ZiInflHmU.ibw_went in K. cbn [snd w_s] in K. exact K. }
        unfold ZiInflHmU.ibw in IBJ0. injection IBJ0 as SBJ0 _ _.
        destruct (A_infwWGm.uw_blksW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0) (Z.to_N (d_alloc_n d)) gU
                    (ic_outbuf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0)) (ir_put rJ0) (ir_out rJ0 - ir_left rJ0)) as (UB1 & UB2 & UB3 & UB4).
        rewrite <- EU1 in UB1, UB2, UB3, UB4.
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        assert (ESELF : is_self_blk s'' = is_self_blk ist) by (rewrite UB1, <- ESB0; exact SBJ0).
        pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IDS & _).
        assert (NSELF : is_self_blk ist <> b0).
        { intros E. pose proof BKS as (blk & Eb & _ & _). rewrite ESB0 in Eb.
          pose proof (bmapA_id_inW _ _ _ _ Eb) as Hin. destruct IDS as (IDF & _).
          rewrite Forall_forall in IDF. apply in_map_iff in Hin. destruct Hin as ((bx & xx) & Ebx & Hx).
          pose proof (IDF _ Hx) as Lt. cbn [fst] in Ebx, Lt. rewrite Ebx, E, Eb0 in Lt.
          rewrite Z2N.id in Lt by (clear - AN0; lia). clear - Lt. lia. }
         
        pose proof (UncompressShadowA.sh_rng F) as RF.
        assert (FB : 0 <= F /\ F + 8 <= 2 ^ 64 /\ 0 <= shadow_of F /\ shadow_of F + 8 <= 2 ^ 64 /\ 0 <= flagp
                     /\ flagp + 1 <= 2 ^ 64) by (clear - F0 FHI AFT AHI EKS RF FLagb; lia).
        pose proof (A_infwX1.lv_memEF_agree m3 F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                      ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3.
        pose proof (A_infwX1.lv_memEF_grows m3 F (shadow_of F) flagp) as GR3.
        pose proof (A_infwX1.lv_memEF_flag m3 F (shadow_of F) flagp FLagb) as FL0.
        change (InflA_Lv7a.lv_memEF m3 F (shadow_of F) flagp) with m2 in AG3, GR3, FL0.
        assert (WM2 : wmono psegsAUS m3 m2) by exact (ShadowKitA.wmono_grow psegsAUS m3 m2 GR3).
        assert (WXS0 : forall a, MemRel.in_franges [] a -> S <= a < S + 7176) by (intros a0 []).
         
        pose proof HMG as HMG'.
        destruct HMG' as [Lrod3 Lsc3 Llens3 Lwork3 Lcodes3 Lwin3 Lin3 Lout3 Lzs3 Lfr3 Lputc3 Lnextc3 Loutc3 Lretc3 Lleftc3 Lsh3 Lrt3
                          Linv3 Lawin3 LmapF3 LmapN3 LmapZ3 LmapS3 LmapP3 LmapW3 Lmapcs3].
        pose proof Lsh3 as (Ss3 & Sz3 & Si3 & Sp3 & Sw3 & Slf3 & Sdf3 & Sor3 & Shb3 & Sstk3).
        change (InflCtx6a.ca_CSP vG) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in Sstk3.
        unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk3.
        pose proof HM4 as HM4'.
        destruct HM4' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lsh4 _ _ _ _ _ _ _ _ _ _].
        pose proof Lsh4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Sstk4).
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in Sstk4.
        unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk4.
        change (InflCtx6a.ca_sp vG) with (bv_unsigned sp) in LmapF3.
        change (InflCtx6a.ca_NF vG) with F in LmapN3. unfold InflCtx6a.IA_NFR in LmapN3.
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in STK3.
        destruct FAB as (FAB1 & FAB2).
        destruct (UncompressShadowA.mod_ex (InflCtx6a.fa_ofA (bv_unsigned sp)) 32 ltac:(clear; lia) FAB2) as (qa & Eqa).
        pose proof (UncompressShadowA.sh_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384)) as RA.
        assert (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384) = 2048).
        { replace (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) with (8 * (4 * qa - 2048)) by (clear - Eqa; lia).
          change 16384 with (8 * 2048). apply UncompressShadowA.nshz_al8; clear - Eqa FAB1 LOSP' ATL ALo; lia. }
        assert (ZC3 : shz0 psegsAUS m2 (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
        { apply (ShadowE1.shz0_agree psegsAUS _ m3 m2 _ _ AG3); [| exact Sstk3].
          intros y Hy D. rewrite E2048 in Hy. cbn [MemRel.in_franges] in D.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FBK, FLB.
          clear - Hy D RA RF FBK FLB FAT ATL LOSP' FAB1 SPH ALo. lia. }
        assert (OAMp : 0 < put1 -> amem_rng outp put1) by (intros _; clear - OAM PU; unfold amem_rng in *; lia).
        assert (WAM : 0 < arr_len (is_window sT) -> amem_rng W (arr_len (is_window sT)))
          by (intros H; exfalso; clear - H HWN; lia).
        change (768 + 16384) with 17152 in STZ.
        pose proof (A_infwX1.x_stz L m M4 M4 (bv_unsigned sp) lo F flagp S pv outp put1 W (arr_len (is_window sT)) KA
                      (MemRel.agree_out_refl _ M4) STZ Sstk4 XL FG ATL HML LOSP' SAM PAM OAMp WAM) as Z4.
        pose proof FKF3 as FK3'. unfold GzipOutputCallBAU.fkfA in FK3'. change (InflCtx6a.ca_NF vB) with F in FK3'.
        destruct FK3' as (FN3 & _ & FL3).
        pose proof (A_infwWX.wx_stk m3 m3 m3 lo (InflCtx6a.fa_ofA (bv_unsigned sp)) (bv_unsigned sp) STK3 ILO (fun x H => H)
                      LmapF3 (fun x H => H) ltac:(clear - FAB1 LOSP'; lia) ltac:(clear - SPH; lia)) as STK3'.
        destruct (A_infwX1.x_misc m3 m3 m2 lo (bv_unsigned sp) F flagp AG3
                    ltac:(intros x Hx; apply LmapN3; clear - Hx; lia) FN3 FL3
                    ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
                            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FBK; clear - FBK; lia)
                    ltac:(clear - FLagb; lia) Linv3 Lrt3 STK3' ILO GR3)
          as (MI2 & RT2 & STK2).
         
        pose proof (A_infwK.keep_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' M4 KC (proj2 PU) HBL ATL LOSP' SPH) as KEEPX.
        assert (HCIr : forall iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) ->
                                  0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
          by (intros iv Hiv; split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv)
                                    | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv)]).
        assert (OBJ : forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + out_cap)
                                \/ (W <= a < W + arr_len (is_window sT)) \/ GzipUserStatement.zcXA a ->
                      GzipUserStatement.infzX (LibRepA.bmapA (d_blocks d) LBL) pv ist outp out_cap a).
        { intros a [Ha | [Ha | [Ha | [Ha | Ha]]]]; unfold GzipUserStatement.infzX.
          - right; left. pose proof BKS as (blk & Eb & ESb & ENb). exists (is_self_blk ist), blk.
            split; [unfold LibRepA.inf_blksA; left; reflexivity|]. rewrite <- ESB0. split; [exact Eb|].
            unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ESb.
            unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. clear - Ha ESb ENb. lia.
          - left. unfold LibRepA.fp_strmA. exact Ha.
          - right; right; left. exact Ha.
          - exfalso. clear - Ha HWN. lia.
          - right; right; right. exact Ha. }
        assert (AF0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 36864 <= 2 ^ 64)
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ALF; clear - ALF AFT AHI EKS; lia).
         
        assert (HP3 : AHEAPa L RNG' (psa_m st')
                        (FKBo0 F :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p0) A0 (req_zc WSZ 1) :: L0) m3)
          by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ (perm_swap _ _ _) HEAP3).
        assert (HP2 : AHEAPa L RNG' (psa_m st')
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p0) A0 (req_zc WSZ 1) :: L0) m2).
        { apply (FREL L RNG' (psa_m st') _ m3 m2 0 F HP3).
          - intros x Hx. apply AG3. intros Hin. apply Hx. cbn [MemRel.in_franges] in Hin |- *.
            change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) with flagp.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64.
            change (64 / 8) with 8. clear - Hin. lia.
          - exact GR3.
          - exact FL0. }
        pose proof (A_infwX6.x_hbl AI FFA L RNG' (psa_m st') _ m3 F HP3 FKA) as HBLG.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) with flagp in HBLG.
        pose proof (HBLG _ (or_introl eq_refl)) as (BkN & _ & BtN & BFN & BLN).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
          in BkN, BtN, BFN, BLN.
         
        pose proof (GzipOutputCtxAU.ia_WB _ CG) as CWBG.
        pose proof (GzipOutputCtxAU.ia_am _ CG) as (_ & _ & _ & _ & _ & _ & _ & AMWG & _).
        pose proof (GzipOutputCtxAU.ia_o_W _ CG) as OWG.
        pose proof (GzipOutputCtxAU.ia_d_ZW _ CG) as DZW. pose proof (GzipOutputCtxAU.ia_d_SW _ CG) as DSW.
        change (InflCtx6a.ca_WB vG) with A0 in CWBG, AMWG, OWG, DZW, DSW.
        change (InflCtx6a.ca_WN vG) with WSZ in CWBG, AMWG, OWG, DZW, DSW.
        change (InflCtx6a.ca_ZP vG) with pv in DZW. change (InflCtx6a.ca_S vG) with S in DSW.
        assert (WSZp : 256 <= WSZ <= 32768).
        { unfold WSZ. clear - W815. split; [replace 256 with (2 ^ 8) by reflexivity | replace 32768 with (2 ^ 15) by reflexivity];
            apply Z.pow_le_mono_r; lia. }
         
        assert (EWL2 : arr_len (is_window s'') = WSZ).
        { pose proof CAR2 as (((_ & _ & WNC) & _) & _). cbn in WNC. rewrite UB2 in WNC. destruct WNC as (WLC & _).
          rewrite WLC, UB4. unfold WSZ. rewrite ESL. reflexivity. }
         
        pose proof SQ1 as SQ1'. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ1'.
        destruct SQ1' as (EC1 & _). injection EC1 as _ _ _ _ _ _ _ EH1 _ _ _ _ EWB1 _ _ _ _ _ _ _ ESB1.
        assert (EWi : is_window_blk ist = None) by (rewrite <- EWB0; exact (proj1 WIFF HWB)).
        assert (H0J : is_head s'' = 0).
        { rewrite UB3.
          change (is_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0))
            with (is_head (iset_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0) MEM)).
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflDU.head_sL_mem.
          assert (ELt2 : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                         = (InflateArms.SLeave, mkW sJ0 cJ0 rJ0)) by (rewrite InflateHmBridge.went_W1M; exact ELU).
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflDU.loop_head0 ivar_16 flush _ (mkW sJ0 cJ0 rJ0) ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflDU.went_head; exact H0T)
                   ltac:(rewrite ELt2; reflexivity)). }
         
        assert (MV : zs_msg (zr_strm zrX) = MSG_NULL \/ 10 <= zs_msg (zr_strm zrX) <= 27).
        { pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & MOK & _) & _).
          assert (MZ : zs_msg (zc_strm (mkZCall inb out_cap z)) = MSG_NULL
                       \/ 10 <= zs_msg (zc_strm (mkZCall inb out_cap z)) <= 27).
          { cbn [zc_strm]. unfold ZiRepA.zmsg_infA in MOK. destruct MOK as [(E & _) | (E & _)]; [left | right]; exact E. }
          pose proof (MSGV None sT (mkZCall inb out_cap z) flush UIs WCLs ZC MZ) as M0.
          rewrite EDEN in M0. rewrite EZG.
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL_fields (InflFr6a.iaU vB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0) as (_ & _ & K3 & _).
          cbn [snd zret_of_icall zstrm_of_icall zr_strm zs_msg] in M0 |- *. rewrite K3. exact M0. }
         
        destruct (GzipOutputCallGAU.finA vB InflateArms.SLeave wJ) as [wf rcf] eqn:EF.
        destruct (A_infwX2.fin_callA vB InflateArms.SLeave wJ wf rcf EF LRJ (fun rc0 H => ltac:(discriminate H)))
          as (Nif & Aif & NAif & Nof & Aof & NAof & NPutf & ERWf & EOBf & EINf & EMSf).
        assert (EWC : w_c wf = cl)
          by (unfold GzipOutputCallGAU.finA in EF; cbv zeta in EF; injection EF as <- _; reflexivity).
        rewrite EWC in Nif, Aif, NAif, Nof, Aof, NAof, NPutf, EOBf, EINf, EMSf.
        change (InflCtx6a.ca_NI vB) with (zlength inb + 4) in NAif.
        change (InflCtx6a.ca_NO vB) with out_cap in NAof.
         
        unfold vG, vB, v in Lzs3, Lsc3, Llens3, Lwork3, Lcodes3, Lwin3, Lout3, LmapZ3, LmapS3, LmapP3, LmapW3, Ss3, Sz3, Sw3.
        cbn [A_infwUwc.icv_setwA A_infwK.icv_lbA GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_ZP InflCtx6a.ca_S InflCtx6a.ca_I0
             InflCtx6a.ca_P0 InflCtx6a.ca_WB InflCtx6a.ca_WN InflCtx6a.ca_NO InflCtx6a.ca_fa InflCtx6a.ca_ff
             InflCtx6a.ca_opq InflCtx6a.ca_hd w_s w_c w_r]
          in Lzs3, Lsc3, Llens3, Lwork3, Lcodes3, Lwin3, Lout3, LmapZ3, LmapS3, LmapP3, LmapW3, Ss3, Sz3, Sw3.
        unfold InflCtx6a.izsA in Lzs3.
        destruct Lzs3 as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
         
        assert (APB : forall P n, (exists b, In b L0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= P
                                             /\ P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                                                         + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b) ->
                      (P + n <= F \/ F + 64 <= P) /\ (P + n <= flagp \/ flagp + 1 <= P)).
        { intros P n (b & Hb & B1 & B2). destruct (HBL b Hb) as (_ & _ & _ & H1 & H2). clear - B1 B2 H1 H2. lia. }
        assert (TB : forall b : ablk3, In b (LB ++ LBL) -> In (to_ablock b) L0)
          by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
        assert (APP : (pv + 112 <= F \/ F + 64 <= pv) /\ (pv + 112 <= flagp \/ flagp + 1 <= pv)).
        { apply APB. exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK pv 112 PVB). }
        assert (APS2 : (S + 7176 <= F \/ F + 64 <= S) /\ (S + 7176 <= flagp \/ flagp + 1 <= S)).
        { apply APB. pose proof BKS as (blk & Eb & ESb & ENb). exists (to_ablock blk).
          split; [apply TB; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)|].
          unfold to_ablock. cbn. unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ESb.
          unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. unfold ab3_addr, ab3_size in *. clear - ESb ENb. lia. }
        assert (APO : 0 < out_cap -> (outp + out_cap <= F \/ F + 64 <= outp) /\ (outp + out_cap <= flagp \/ flagp + 1 <= outp)).
        { intros HOc;destruct (proj1 (proj2 (OPOS HOc))) as [heap|[fake|[_ fixed]]].
          - apply APB;exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK outp out_cap (or_introl heap)).
          - apply APB;exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK outp out_cap (or_intror fake)).
          - clear - fixed ALF FLO FLagb;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,GzipDecompStaticOutputAU.inside in *;lia. }
        assert (F47 : 0 <= F /\ F + 64 <= 2 ^ 47) by (clear - F0 FHI AFT AHI EKS; lia).
        unfold req_zc in BFN, BLN, BkN, BtN.
        rewrite (mul32_1W WSZ ltac:(clear - WSZp; lia)) in BFN, BLN, BkN, BtN.
        assert (APW : (A0 + WSZ <= F \/ F + 64 <= A0) /\ (A0 + WSZ <= flagp \/ flagp + 1 <= A0))
          by (clear - BFN BLN WSZp; lia).
        assert (AMW' : amem_rng (A0) WSZ) by (apply AMWG; clear - WSZp; lia).
        assert (W16 : (A0) mod 16 = 0).
        { destruct CWBG as (_ & _ & [(E & _) | (_ & _ & W16)]); [exfalso; clear - E WSZp; lia | exact W16]. }
        assert (A0p : 0 < A0).
        { clear - BkN. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BkN. lia. }
        assert (AWhi : A0 + WSZ <= 2 ^ 47) by (clear - AMW'; unfold amem_rng, SHB, HIGHMEM_LO in AMW'; lia).
        assert (W8a : (A0) mod 8 = 0).
        { destruct (UncompressShadowA.mod_ex (A0) 16 ltac:(clear; lia) W16) as (q & Eq). rewrite Eq.
          replace (16 * q) with ((2 * q) * 8) by ring. apply Z.mod_mul. clear; lia. }
        assert (W8b : WSZ mod 8 = 0).
        { unfold WSZ. replace (is_wbits sl) with (3 + (is_wbits sl - 3)) by ring.
          rewrite Z.pow_add_r by (clear - W815; lia). change (2 ^ 3) with 8. rewrite Z.mul_comm. apply Z.mod_mul.
          clear; lia. }
        assert (DZ := A_infwX3.obj_disj pv 112 F flagp PAM (proj1 APP) (proj2 APP) (proj1 F47) (proj2 F47)).
        assert (DS := A_infwX3.obj_disj S 7176 F flagp SAM (proj1 APS2) (proj2 APS2) (proj1 F47) (proj2 F47)).
        assert (DW := A_infwX3.obj_disj (A0) WSZ F flagp AMW' (proj1 APW) (proj2 APW) (proj1 F47) (proj2 F47)).
         
        pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0' & _ & PV64).
        assert (WRZ : wr_at psegsAUS m2 pv 112)
          by exact (wr_at_transport psegsAUS m3 m2 pv 112
                      (A_infwWX.wr_at_of_mapped m3 pv 112 LmapZ3 ltac:(clear - PIMG; lia) ltac:(clear - PV64; lia)) WM2).
        pose proof Rti as Rti'. pose proof Rto as Rto'. pose proof Rad as Rad'. pose proof Rdt as Rdt'.
        rewrite EZc in Rti', Rto', Rad', Rdt'.
        pose proof MV as MV'. rewrite EZc in MV'.
        cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg zs_total_in zs_total_out zs_adler zs_data_type zs_msg]
          in Rti', Rto', Rad', Rdt', MV'.
        destruct (A_infwX2.x_zs m3 m2 F flagp pv S (inp - 4) outp (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) cl
                    {| zs_total_in := ic_total_in cl; zs_total_out := ic_total_out cl; zs_adler := ic_adler cl;
                       zs_data_type := ic_data_type cl; zs_msg := ic_msg cl |}
                    AG3 DZ WRZ PV0' PV8 PV64 PIMG Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88
                    eq_refl eq_refl eq_refl eq_refl eq_refl MV' Rti' Rto' Rad' Rdt') as (ZS2 & CUR2).
         
        pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APs & _ & _).
        assert (SHPz := A_infwX3.sh_disj pv 112 F flagp PV8 eq_refl ltac:(clear; lia) ltac:(clear - PV0; lia)
                         ltac:(clear - PAM; unfold amem_rng, SHB, HIGHMEM_LO in PAM; lia) F64 (proj1 APP) FBK FLB).
        assert (S8 : S mod 8 = 0).
        { destruct (UncompressShadowA.mod_ex S 16 ltac:(clear; lia) S16) as (q & Eq). rewrite Eq.
          replace (16 * q) with ((2 * q) * 8) by ring. apply Z.mod_mul. clear; lia. }
        assert (SHSz := A_infwX3.sh_disj S 7176 F flagp S8 eq_refl ltac:(clear; lia) ltac:(clear - SIMG; lia) S47 F64
                         (proj1 APS2) FBK FLB).
        assert (SHWz := fun _ : 0 < WSZ =>
                  A_infwX3.sh_disj (A0) WSZ F flagp W8a W8b ltac:(clear - WSZp; lia) ltac:(clear - A0p; lia) AWhi
                    F64 (proj1 APW) FBK FLB).
        destruct (A_infwX3.x_shz m3 m2 F flagp pv S (A0) WSZ AG3 SHPz SHSz SHWz ltac:(clear - A0p; lia)
                    ltac:(clear - WSZp; lia) Sz3 Ss3 Sw3) as (ZS3 & SS3 & SW3).
        destruct (A_infwX3.x_state m3 m2 F flagp pv S (A0) WSZ (iset_head s'' 0) AG3 DS (fun _ => DW)
                    ltac:(clear - SIMG; lia) ltac:(clear - S47; lia) ltac:(clear - A0p; lia) ltac:(clear - AWhi; lia)
                    Lsc3 Llens3 Lwork3 Lcodes3 Lwin3) as (SC2 & CL2 & CW2 & CC2 & WC2).
         
        exists (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkFP FR fc) RD
                  (SymEx2Expr.zw (Z.land (bv_unsigned (getr (InflCtx6a.ca_R0 vG) 1)) (-2))) m2 Segs6a.s6a_rom).
        split; [exact MSD|].
         
        unfold GzipUserStatement.infz_postA. cbn beta iota.
        split; [exact FPL|].
        pose proof (RegsFull.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG' _ _ MSD)
                      ltac:(unfold RL; apply RegsFull.rfull_mkR)) as HRD.
        cbn [ms_regs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst] in HRD.
        destruct HRD as (z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18
                         & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & ERD).
        subst RD.
         
        destruct (BridgeKit.getr_mkR z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23
                    z24 z25 z26 z27 z28 z29 z30 z31)
          as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
              & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
        destruct (BridgeKit.getr_mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19
              & h20 & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
        change (InflCtx6a.ca_R0 vG) with (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) in Dsv.
        assert (E1 : z1 = ra) by (svW Dsv 1 664 g1 h1).
        assert (E8 : z8 = s0) by (svW Dsv 8 656 g8 h8).
        assert (E9 : z9 = s1) by (svW Dsv 9 648 g9 h9).
        assert (E18 : z18 = s2) by (svW Dsv 18 640 g18 h18).
        assert (E19 : z19 = s3) by (svW Dsv 19 632 g19 h19).
        assert (E20 : z20 = s4) by (svW Dsv 20 624 g20 h20).
        assert (E21 : z21 = s5) by (svW Dsv 21 616 g21 h21).
        assert (E22 : z22 = s6) by (svW Dsv 22 608 g22 h22).
        assert (E23 : z23 = s7) by (svW Dsv 23 600 g23 h23).
        assert (E24 : z24 = s8) by (svW Dsv 24 592 g24 h24).
        assert (E25 : z25 = s9) by (svW Dsv 25 584 g25 h25).
        assert (E26 : z26 = s10) by (svW Dsv 26 576 g26 h26).
        assert (E27 : z27 = s11) by (svW Dsv 27 568 g27 h27).
        assert (E2 : z2 = sp)
          by (rewrite <- g2, D2; change (SymEx2Expr.zw (InflCtx6a.ca_sp vG)) with (Z_to_bv 64 (bv_unsigned sp));
              apply Z_to_bv_bv_unsigned).
        unfold RL in D3, D4.
         
        lazymatch eval unfold RL in RL with
        | mkR ?q1 ?q2 ?q3 ?q4 ?q5 ?q6 ?q7 ?q8 ?q9 ?q10 ?q11 ?q12 ?q13 ?q14 ?q15 ?q16 ?q17 ?q18 ?q19 ?q20 ?q21
              ?q22 ?q23 ?q24 ?q25 ?q26 ?q27 ?q28 ?q29 ?q30 ?q31 =>
            destruct (BridgeKit.getr_mkR q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22
                        q23 q24 q25 q26 q27 q28 q29 q30 q31) as (_ & _ & l3 & l4 & _)
        end.
        assert (E3 : z3 = gp) by (rewrite <- g3, D3, l3; exact h3).
        assert (E4 : z4 = wz RATP_A) by (rewrite <- g4, D4, l4; exact h4).
        assert (EZR : zr_rc zrX = GzipOutputLvR4aAU.retvA vG  r1 ) by (rewrite EZc; reflexivity).
        assert (E10 : z10 = wz (zr_rc zrX)) by (rewrite <- g10, D10, EZR; reflexivity).
        pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
        pose proof (ret_pc_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
        subst z1 z2 z3 z4 z8 z9 z10 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27.
        exists z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR, fc, m2,
          [(b0, (p0, req_zc WSZ 1))], [(p0, A0, req_zc WSZ 1)].
        split.
        { replace (getr (InflCtx6a.ca_R0 vG) 1) with ra by (symmetry; exact h1).
          rewrite (InflA_Lv7a.land_m2_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE), ERP.
          change (SymEx2Expr.zw (bv_unsigned ra)) with (Z_to_bv 64 (bv_unsigned ra)). rewrite Z_to_bv_bv_unsigned. reflexivity. }
        split; [exact FRM0|].
         
        split; [rewrite ED; destruct d; reflexivity|].
        split; [rewrite ED; cbn [d_alloc_n sd_alloc_n sd_blocks]; rewrite m32_smallW by (clear - AN0 AN1; lia);
                clear - AN0 AN1; lia|].
        split.
        { cbn [map fst]. intros b [<- | []]. rewrite ED. cbn [d_alloc_n sd_alloc_n sd_blocks].
          rewrite m32_smallW by (clear - AN0 AN1; lia). rewrite Eb0, Z2N.id by (clear - AN0; lia). clear - AN0. lia. }
        split; [cbn [map fst]; constructor; [intros [] | constructor]|].
        split; [cbn [LibRepA.lbl_relA]; exact (conj eq_refl (conj eq_refl I))|].
         
        split.
        { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP2).
          unfold L0. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
        split; [exact SO3|].
        split.
        { apply (A_uwhookA.aef_cells_eqonU m3 m2 d' AEF3). intros a Ha. unfold A_uwhookA.eqonU.
          split; [| exact (WM2 (Mem.wa a))].
          apply AG3. rewrite Mem.wa_unsigned by (clear - Ha; lia). cbn [MemRel.in_franges].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FBK.
          clear - Ha FBK RF FLagb. lia. }
        split; [exact MI2|]. split; [exact RT2|].
         
        split.
        { rewrite ED. cbn [d_alloc_n sd_alloc_n sd_blocks].
          rewrite m32_smallW by (clear - AN0 AN1; lia).
          rewrite next_tick_diff.
          set (errv' := if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then Z_to_bv 64 12 else input_errno).
          pose proof ERR3 as ER3.
          assert (EIM : AddrAUS.img_lo <= RERRNO_A /\ RERRNO_A + 4 <= AddrAUS.img_hi) by (vm_compute; split; discriminate).
          apply (A_uwhookA.rw_cells_eqonU m3 m2 RERRNO_A [C4 errv'] ER3). intros a Ha.
          change (Z.of_nat (cells_size [C4 errv'])) with 4 in Ha.
          unfold A_uwhookA.eqonU. split; [| exact (WM2 (Mem.wa a))].
          apply AG3. rewrite Mem.wa_unsigned by (clear - Ha EIM; lia). cbn [MemRel.in_franges].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FBK.
          clear - Ha EIM FBK RF FLagb. lia. }
        split; [exact STK2|].
        split.
        { unfold GzipUserStatement.INFZ_STACK_A, INFW_STACK_A. change (768 + 16384) with 17152.
          exact (ZcInfWXA.wx_stz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) L0 L M4 m3 m2 (bv_unsigned sp)
                   lo F flagp S [] Z4 XL FG ATL HML LOSP' FBK FLB SAM FR3 AG3 WXS0 ZC3). }
        split.
        { intros a Ha Hcl Hx.
          exact (ZcInfWXA.wx_frame (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) L0 L m m' M4 m3 m2 _
                   (bv_unsigned sp) lo F flagp S pv outp out_cap put1 W (arr_len (is_window sT)) [] KA KP KEEPX
                   WMA4 STZ Z4 XL FG ATL HML LOSP' FBK FLB HBL HCIr SAM PAM (fun H => proj1 (OPOS H)) WAM PU OBJ FR3 AG3
                   WXS0 WM2 ZC3 a Ha Hcl Hx). }
        split; [exact Rrc|].
         
        split.
        { unfold LibRepA.inf_blksA. cbn [map fst app].
          rewrite <- ESB1, <- EWB1, ESELF, UB2, EWi, <- Eb0. cbn [LibRepA.oblkA app]. apply perm_swap. }
         
        split.
        { cbn [app]. unfold ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
          

          assert (RQ1 : ZiSeqR.rqp s'' = ZiSeqR.rqp istX).
          { rewrite EU1, (A_infwWGm.w_grant_rqpA (InflFr6a.iaU vB) sT (mkZCall inb out_cap z) flush sJ0 cJ0 rJ0
                            (d_alloc_n d) gU HI HO EGRT), (ZiSeqR.seqr_rqp _ _ SQP).
            symmetry.
            pose proof (A_infwWGm.w_grant_rqpmA req_zc G0 ist (mkZCall inb out_cap z) flush hd wh hd _ (d_alloc_n d) sU1
                          EALL) as K.
            cbv zeta in K. rewrite EX in K. exact K. }
          exists s''. split; [exact (conj SQ1 RQ1)|]. exists S, (A0), 0.
          unfold ZiRepA.srep_infA_at_hz. rewrite EZc.
          split; [exact ZS2|].
          split; [unfold ZRepA.gzh_addrA; rewrite H0J; reflexivity|].
          split; [exact SC2|].
          split; [exact CL2|]. split; [exact CW2|]. split; [exact CC2|].
          split; [intros _; rewrite EWL2; exact (WC2 ltac:(clear - WSZp; lia))|].
          split; [exact RG2|].
          split.
          { unfold ZiRepA.isk_blocksA. rewrite ESELF, UB2, EWL2, <- Eb0. cbn [ZRepA.ogrant_atA].
            split.
            - apply grant_consW; [exact NSELF|]. rewrite <- ESB0. exact BKS.
            - exists (p0, A0, req_zc WSZ 1). cbn [LibRepA.bmapA]. rewrite N.eqb_refl.
              split; [reflexivity|]. cbn [fst snd].
              split; [change (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) with 0; clear; lia|].
              unfold req_zc. rewrite (mul32_1W WSZ ltac:(clear - WSZp; lia)). clear; lia. }
          split.
          { unfold ZiRepA.isk_wrA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. rewrite EWL2.
            split; [exact (wr_at_transport psegsAUS m3 m2 S 7176
                             (A_infwWX.wr_at_of_mapped m3 S 7176 LmapS3 ltac:(clear - SIMG; lia) ltac:(clear - S47; lia))
                             WM2)|].
            split; [| exact WRZ].
            intros _. exact (wr_at_transport psegsAUS m3 m2 (A0) WSZ
                               (A_infwWX.wr_at_of_mapped m3 (A0) WSZ (LmapW3 ltac:(clear - WSZp; lia))
                                  (OWG ltac:(clear - WSZp; lia)) ltac:(clear - AWhi; lia)) WM2). }
          split.
          { unfold ZiRepA.isk_apartA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. rewrite EWL2. red in DZW, DSW.
            split; [exact (proj1 APs)|]. intros _. split; [clear - DZW; lia | clear - DSW; lia]. }
          split.
          { assert (IV0 : ZiRepA.isk_invA sT S 0 pv) by (rewrite <- HWB; exact IV).
            apply (A_infwWGm.isk_invA_winW s'' sT S (A0) pv (Z.to_N (d_alloc_n d)) CAR2 IV0 UB2).
            - clear - A0p. lia.
            - exact W16.
            - exact (OWG ltac:(clear - WSZp; lia)).
            - rewrite EWL2. exact AWhi.
            - rewrite EWL2. exact AMW'. }
          unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
          split; [exact ZS3|]. split; [exact SS3|].
          intros _. rewrite EWL2. exact (SW3 ltac:(clear - WSZp; lia)). }
         
        split.
        { rewrite EZc. cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
          replace (inp + (ic_next_in cl - 4)) with (inp - 4 + ic_next_in cl) by ring.
          replace (zlength inb - (ic_next_in cl - 4)) with (ic_avail_in cl) by (clear - NAif; lia).
          rewrite IbPostKitA.zlength_slice0A by exact Nof.
          replace (out_cap - ic_next_out cl) with (ic_avail_out cl) by (clear - NAof; lia).
          exact CUR2. }
         
        split.
        { rewrite EZc. cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
          assert (NP1 : ic_next_out cl = put1) by (rewrite NPutf, ERWf; reflexivity).
          rewrite NP1.
          assert (WRO : wr_at psegsAUS m2 outp out_cap)
            by exact (wr_at_transport psegsAUS m3 m2 outp out_cap
                        (GzipUserOutputReturn.write_range m3 outp out_cap LmapP3 OIMG ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia))
                        WM2).
          assert (DO : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] outp put1).
          { destruct (Z_lt_le_dec 0 put1) as [HP|HP].
            - assert (HOc : 0 < out_cap) by (clear - HP PU; lia). destruct (APO HOc) as (A1 & A2).
              apply (A_infwX3.obj_disj outp put1 F flagp (OAMp HP)); [clear - A1 PU; lia | clear - A2 PU; lia | apply F47 | apply F47].
            - intros x Hx. clear - Hx HP. lia. }
          change (ir_put rU) with put1 in Lout3.
          exact (GzipUserOutputReturn.output_bytes m3 m2 F flagp outp out_cap put1 (ic_outbuf cl) WRO OIMG
                   ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia) PU Lout3 AG3 DO). }
        split; [exact Rcons|]. split; [exact (proj2 Rolen)|]. split; [exact Rbytes|].
        split; [exact CARG|]. rewrite <- EH1, H0J. reflexivity.
      +  
        destruct CASE as (-> & -> & HM3).
        cbn [app] in HEAP3.
        change (ret_pc (wz InflA_Lv5a.lv5_RU)) with (ret_pc (Z_to_bv 64 InflA_Lv5a.lv5_RU)).
        rewrite (ret_pc_even InflA_Lv5a.lv5_RU) by (unfold InflA_Lv5a.lv5_RU; first [lia | reflexivity]).
        match goal with |- evtF _ _ _ (MS ?Rg _ _ _ _ _ _) => set (RL := Rg) end.
        pose proof LRJ as LRJ'. apply InflateInv.LRNGq_iff in LRJ'. destruct LRJ' as (_ & _ & RIJ & _ & _).
        destruct RIJ as (_ & _ & _ & _ & RLf0 & _ & _ & (RLo & RoN) & _).
        assert (Hlft : 0 <= ir_have rU < 2 ^ 31).
        { change (ir_have rU) with (ir_have r1). pose proof (GzipUserBody.lv_bnd_ofA vB(GzipUserBodyContext.ictxA_lb v _ C ) wJ LRJ HLXJ) as LBh. destruct LBh as (_ & _ & Bhvh & _). assert (Hx : 0 <= ir_have r1 < 2 ^ 31) by exact Bhvh. clear - Hx.
          lia. }
        destruct (@GzipOutputCallDAU.uw_ret_failA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkFP FR fc) vB
                    (GzipUserBodyContext.ictxA_lb v _ C) RNG' sl cl rU RL m3 flagp 1 FP' HM3 eq_refl
                    ltac:(change (InflCtx6a.ca_sp vB) with (bv_unsigned sp); exact SPL) FKF3 FKP'
                    ltac:(change (ir_put rU) with put1; change (InflCtx6a.ca_NO vB) with out_cap; exact PU)
                     
                    Hlft ltac:(lia) ltac:(lia)  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
          as (RD & MSD & HM5 & D2 & D10 & Dsv & D3 & D4).
        set (M5 := CatExec.wbytes m3 (SymEx2Expr.zw (InflCtx6a.ca_S vB + 8)) (Z_to_le_bytes 4 MEM)) in *.
        set (m2 := InflA_Lv7a.lv_memEF M5 (InflCtx6a.ca_NF vB) (shadow_of (InflCtx6a.ca_NF vB)) flagp) in *.
         
        rewrite ELi in GRG. cbn [snd] in GRG.
        assert (HI : ir_in rJ0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.cv_NI (InflFr6a.iaU vB) - 4).
        { pose proof LRJ as LRJ2. apply InflateInv.LRNGq_iff in LRJ2. destruct LRJ2 as (_ & _ & RI2 & _ & _).
          destruct RI2 as (_ & _ & _ & _ & _ & _ & Rin & _).
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.cv_NI (InflFr6a.iaU vB)) with (InflCtx6a.ca_NI vB).
          assert (E : ir_in r1 = ir_in rJ0 + 4) by reflexivity. clear - Rin E. lia. }
        assert (HO : 0 <= ir_out rJ0 - ir_left rJ0 < 2 ^ 32)
          by (change (ir_out rJ0) with (ir_out r1); change (ir_left rJ0) with (ir_left r1); clear - CP1; lia).
        destruct (A_infwWDm.w_deny_modelA (InflFr6a.iaU vB) ist sT (mkZCall inb out_cap z) flush sJ0 cJ0 rJ0 wh wp hd1
                    (d_alloc_n d) G0 CARi ZC N4' SQ GRG ELi SRL NNi WNi ELU HI HO) as (EXs & EXz & EXh & SQX & EZX).
        assert (HcI : Inflate.inflateStateCheck ist = false).
        { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso.
          unfold HarnessFacts.inflate_p in EASKi. rewrite Hc in EASKi. cbn in EASKi. discriminate EASKi. }
        destruct (A_infwWDm.w_deny_factsA req_zc G0 ist (mkZCall inb out_cap z) flush hd wh wp hd1 _ CARi H0i ZC N4'
                    HcI GRG ELi SRL NNi WNi EALL) as (CARX & RFX & IBX & HDX).
        unfold InflateResFacts.res_facts in RFX. cbn [zc_input zc_avail_out] in RFX.
        destruct RFX as (Rti & Rto & Rad & Rdt & _ & Rcons & Rolen & Rbytes).
        destruct (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0 None) as [[istX zrX] hdX] eqn:EX.
        cbn [fst snd] in EXs, EXz, EXh, SQX, EZX.
         
        exists (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkFP FR fc) RD
                  (SymEx2Expr.zw (Z.land (bv_unsigned (getr (InflCtx6a.ca_R0 vB) 1)) (-2))) m2 Segs6a.s6a_rom).
        split; [exact MSD|].
         
        unfold GzipUserStatement.infz_postA. cbn beta iota.
        split; [exact FPL|].
        pose proof (RegsFull.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG' _ _ MSD)
                      ltac:(unfold RL; apply RegsFull.rfull_mkR)) as HRD.
        cbn [ms_regs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst] in HRD.
        destruct HRD as (z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18
                         & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & ERD).
        subst RD.
         
        destruct (BridgeKit.getr_mkR z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23
                    z24 z25 z26 z27 z28 z29 z30 z31)
          as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
              & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
        destruct (BridgeKit.getr_mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19
              & h20 & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
        change (InflCtx6a.ca_R0 vB) with (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) in Dsv.
        assert (E1 : z1 = ra) by (svW Dsv 1 664 g1 h1).
        assert (E8 : z8 = s0) by (svW Dsv 8 656 g8 h8).
        assert (E9 : z9 = s1) by (svW Dsv 9 648 g9 h9).
        assert (E18 : z18 = s2) by (svW Dsv 18 640 g18 h18).
        assert (E19 : z19 = s3) by (svW Dsv 19 632 g19 h19).
        assert (E20 : z20 = s4) by (svW Dsv 20 624 g20 h20).
        assert (E21 : z21 = s5) by (svW Dsv 21 616 g21 h21).
        assert (E22 : z22 = s6) by (svW Dsv 22 608 g22 h22).
        assert (E23 : z23 = s7) by (svW Dsv 23 600 g23 h23).
        assert (E24 : z24 = s8) by (svW Dsv 24 592 g24 h24).
        assert (E25 : z25 = s9) by (svW Dsv 25 584 g25 h25).
        assert (E26 : z26 = s10) by (svW Dsv 26 576 g26 h26).
        assert (E27 : z27 = s11) by (svW Dsv 27 568 g27 h27).
        assert (E2 : z2 = sp)
          by (rewrite <- g2, D2; change (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) with (Z_to_bv 64 (bv_unsigned sp));
              apply Z_to_bv_bv_unsigned).
        unfold RL in D3, D4.
         
        lazymatch eval unfold RL in RL with
        | mkR ?q1 ?q2 ?q3 ?q4 ?q5 ?q6 ?q7 ?q8 ?q9 ?q10 ?q11 ?q12 ?q13 ?q14 ?q15 ?q16 ?q17 ?q18 ?q19 ?q20 ?q21
              ?q22 ?q23 ?q24 ?q25 ?q26 ?q27 ?q28 ?q29 ?q30 ?q31 =>
            destruct (BridgeKit.getr_mkR q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22
                        q23 q24 q25 q26 q27 q28 q29 q30 q31) as (_ & _ & l3 & l4 & _)
        end.
        assert (E3 : z3 = gp) by (rewrite <- g3, D3, l3; exact h3).
        assert (E4 : z4 = wz RATP_A) by (rewrite <- g4, D4, l4; exact h4).
        assert (EZR : zr_rc zrX = Z_MEM_ERROR) by (rewrite EXz; reflexivity).
        assert (E10 : z10 = wz (zr_rc zrX)) by (rewrite <- g10, D10, EZR; apply SymEx2Expr.zw_mod).
        pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
        pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
        subst z1 z2 z3 z4 z8 z9 z10 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27.
         
        assert (EHD : hdX = hd).
        { pose proof (EALL (A_infwWm.g0A d)) as E0. rewrite EXh.
          exact (A_infwHd0.inflate_hm_hd0 _ _ _ _ _ _ _ _ _ _ E0 H0i). }
        subst hdX. try subst hd1.
         
        pose proof (UncompressShadowA.sh_rng F) as RF.
        assert (FB : 0 <= F /\ F + 8 <= 2 ^ 64 /\ 0 <= shadow_of F /\ shadow_of F + 8 <= 2 ^ 64 /\ 0 <= flagp
                     /\ flagp + 1 <= 2 ^ 64) by (clear - F0 FHI AFT AHI EKS RF FLagb; lia).
        assert (AG5 : MemRel.agree_out [(S + 8, 4)] m3 M5).
        { unfold M5. change (InflCtx6a.ca_S vB) with S.
          apply MemRel.agree_out_wbytes; [apply MemRel.agree_out_refl | clear - SIMG; lia
                                          | rewrite Mem.length_Z_to_le_bytes; clear - S47; lia |].
          rewrite Mem.length_Z_to_le_bytes. intros x Hx. cbn [MemRel.in_franges]. left. cbn in Hx. clear - Hx; lia. }
        assert (G5 : forall x, m3 x <> None -> M5 x <> None) by (intros x H; unfold M5; apply StoreOk.wbytes_grows; exact H).
        pose proof (A_infwX1.lv_memEF_agree M5 F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                      ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3.
        pose proof (A_infwX1.lv_memEF_grows M5 F (shadow_of F) flagp) as GR3.
        pose proof (A_infwX1.lv_memEF_flag M5 F (shadow_of F) flagp FLagb) as FL0.
        change (InflA_Lv7a.lv_memEF M5 F (shadow_of F) flagp) with m2 in AG3, GR3, FL0.
        assert (AG2 : MemRel.agree_out ([(S + 8, 4)] ++ [(F, 8); (shadow_of F, 8); (flagp, 1)]) m3 m2).
        { apply (MemRel.agree_out_trans _ m3 M5 m2).
          - apply (MemRel.agree_out_weaken _ _ m3 M5 AG5). intros x Hx. cbn [app MemRel.in_franges] in Hx |- *.
            clear - Hx; lia.
          - apply (MemRel.agree_out_weaken _ _ M5 m2 AG3). intros x Hx. cbn [app MemRel.in_franges] in Hx |- *.
            clear - Hx; lia. }
        assert (WM2 : wmono psegsAUS m3 m2) by exact (ShadowKitA.wmono_grow psegsAUS m3 m2 (fun x H => GR3 x (G5 x H))).
        assert (WXS : forall a, MemRel.in_franges [(S + 8, 4)] a -> S <= a < S + 7176)
          by (intros a0 H0; cbn [MemRel.in_franges] in H0; clear - H0; lia).
         
        pose proof HM5 as HM5'.
        destruct HM5' as [Lrod5 Lsc5 Llens5 Lwork5 Lcodes5 Lwin5 Lin5 Lout5 Lzs5 Lfr5 Lputc5 Lnextc5 Loutc5 Lretc5 Lleftc5 Lsh5 Lrt5
                          Linv5 Lawin5 LmapF5 LmapN5 LmapZ5 LmapS5 LmapP5 LmapW5 Lmapcs5].
        pose proof Lsh5 as (Ss5 & Sz5 & Si5 & Sp5 & Sw5 & Slf5 & Sdf5 & Sor5 & Shb5 & Sstk5).
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in Sstk5.
        unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk5.
        pose proof HM4 as HM4'.
        destruct HM4' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lsh4 _ _ _ _ _ _ _ _ _ _].
        pose proof Lsh4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Sstk4).
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in Sstk4.
        unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk4.
        change (InflCtx6a.ca_sp vB) with (bv_unsigned sp) in LmapF5.
        change (InflCtx6a.ca_NF vB) with F in LmapN5. unfold InflCtx6a.IA_NFR in LmapN5.
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in STK3.
         
        destruct FAB as (FAB1 & FAB2).
        destruct (UncompressShadowA.mod_ex (InflCtx6a.fa_ofA (bv_unsigned sp)) 32 ltac:(clear; lia) FAB2) as (qa & Eqa).
        pose proof (UncompressShadowA.sh_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384)) as RA.
        assert (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384) = 2048).
        { replace (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) with (8 * (4 * qa - 2048)) by (clear - Eqa; lia).
          change 16384 with (8 * 2048). apply UncompressShadowA.nshz_al8; clear - Eqa FAB1 LOSP' ATL ALo; lia. }
        assert (ZC5 : shz0 psegsAUS m2 (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
        { apply (ShadowE1.shz0_agree psegsAUS _ M5 m2 _ _ AG3); [| exact Sstk5].
          intros y Hy D. rewrite E2048 in Hy. cbn [MemRel.in_franges] in D.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FBK, FLB.
          clear - Hy D RA RF FBK FLB FAT ATL LOSP' FAB1 SPH ALo. lia. }
         
        assert (OAMp : 0 < put1 -> amem_rng outp put1) by (intros _; clear - OAM PU; unfold amem_rng in *; lia).
        assert (WAM : 0 < arr_len (is_window sT) -> amem_rng W (arr_len (is_window sT)))
          by (intros H; exfalso; clear - H HWN; lia).
        change (768 + 16384) with 17152 in STZ.
        pose proof (A_infwX1.x_stz L m M4 M4 (bv_unsigned sp) lo F flagp S pv outp put1 W (arr_len (is_window sT)) KA
                      (MemRel.agree_out_refl _ M4) STZ Sstk4 XL FG ATL HML LOSP' SAM PAM OAMp WAM) as Z4.
         
        pose proof FKF3 as FK3'. unfold GzipOutputCallBAU.fkfA in FK3'. change (InflCtx6a.ca_NF vB) with F in FK3'.
        destruct FK3' as (FN3 & _ & FL3).
         
        pose proof (A_infwWX.wx_stk m3 M5 M5 lo (InflCtx6a.fa_ofA (bv_unsigned sp)) (bv_unsigned sp) STK3 ILO G5 LmapF5
                      (fun x H => H) ltac:(clear - FAB1 LOSP'; lia) ltac:(clear - SPH; lia)) as STK5.
        destruct (A_infwX1.x_misc M5 M5 m2 lo (bv_unsigned sp) F flagp AG3
                    ltac:(intros x Hx; apply LmapN5; clear - Hx; lia) (fun x H => G5 x (FN3 x H)) (fun x H => G5 x (FL3 x H))
                    ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
                            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FBK; clear - FBK; lia)
                    ltac:(clear - FLagb; lia) Linv5 Lrt5 STK5 ILO GR3)
          as (MI2 & RT2 & STK2).
         
        pose proof (A_infwK.keep_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' M4 KC (proj2 PU) HBL ATL LOSP' SPH) as KEEPX.
        assert (HCIr : forall iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) ->
                                  0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
          by (intros iv Hiv; split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv)
                                    | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv)]).
        assert (OBJ : forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + out_cap)
                                \/ (W <= a < W + arr_len (is_window sT)) \/ GzipUserStatement.zcXA a ->
                      GzipUserStatement.infzX (LibRepA.bmapA (d_blocks d) LBL) pv ist outp out_cap a).
        { pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
          destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
          intros a [Ha | [Ha | [Ha | [Ha | Ha]]]]; unfold GzipUserStatement.infzX.
          - right; left. pose proof BKS as (blk & Eb & ESb & ENb). exists (is_self_blk ist), blk.
            split; [unfold LibRepA.inf_blksA; left; reflexivity|]. rewrite <- ESB0. split; [exact Eb|].
            unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ESb.
            unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. clear - Ha ESb ENb. lia.
          - left. unfold LibRepA.fp_strmA. exact Ha.
          - right; right; left. exact Ha.
          - exfalso. clear - Ha HWN. lia.
          - right; right; right. exact Ha. }
        assert (AF0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 36864 <= 2 ^ 64)
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ALF; clear - ALF AFT AHI EKS; lia).
         
        assert (ESL : sl = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0).
        { unfold sl, GzipOutputCallGAU.slA, wJ. cbn [w_s w_c w_r]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cR_padq.
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 (InflCallC.rpad rJ0)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL_padq. }
        assert (ECL : cl = InflatePadObliv.cpad pd
                             (InflCallC.cpad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL (InflFr6a.iaU vB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0))).
        { unfold cl, GzipOutputCallGAU.clA, wJ, r1. cbn [w_s w_c w_r]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cR_padq.
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 (InflCallC.rpad rJ0)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0).
          change (GzipOutputLvR6aAU.cLA vB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0)
                    (InflatePadObliv.cpad pd (InflCallC.cpad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0))) (InflCallC.rpad rJ0))
            with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL (InflFr6a.iaU vB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0)
                    (InflatePadObliv.cpad pd (InflCallC.cpad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0))) (InflCallC.rpad rJ0)).
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL_padq. }
        assert (EZc : zrX = zret_of_icall (InflCallC.cunpad cl) Z_MEM_ERROR)
          by (rewrite EZX, ECL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.zret_cunpadq; reflexivity).
         
        destruct (GzipOutputCallGAU.finA vB InflateArms.SLeave wJ) as [wf rcf] eqn:EF.
        destruct (A_infwX2.fin_callA vB InflateArms.SLeave wJ wf rcf EF LRJ (fun rc0 H => ltac:(discriminate H)))
          as (Ni & Ai & NAi & No & Ao & NAo & NPut & ERW & EOB & EIN & EMS).
        assert (EWC : w_c wf = cl)
          by (unfold GzipOutputCallGAU.finA in EF; cbv zeta in EF; injection EF as <- _; reflexivity).
        rewrite EWC in Ni, Ai, NAi, No, Ao, NAo, NPut, EOB, EIN, EMS.
        change (InflCtx6a.ca_NI vB) with (zlength inb + 4) in NAi.
        change (InflCtx6a.ca_NO vB) with out_cap in NAo.
         
        assert (MV : zs_msg (zr_strm zrX) = MSG_NULL \/ 10 <= zs_msg (zr_strm zrX) <= 27).
        { pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & MOK & _) & _).
          assert (MZ : zs_msg (zc_strm (mkZCall inb out_cap z)) = MSG_NULL
                       \/ 10 <= zs_msg (zc_strm (mkZCall inb out_cap z)) <= 27).
          { cbn [zc_strm]. unfold ZiRepA.zmsg_infA in MOK. destruct MOK as [(E & _) | (E & _)]; [left | right]; exact E. }
          pose proof (MSGV None sT (mkZCall inb out_cap z) flush UIs WCLs ZC MZ) as M0.
          rewrite EDEN in M0. rewrite EZX.
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.cL_fields (InflFr6a.iaU vB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0) as (_ & _ & K3 & _).
          cbn [snd zret_of_icall zstrm_of_icall zr_strm zs_msg] in M0 |- *. rewrite K3. exact M0. }
         
        pose proof (InflateCarInflate.car_p ivar_16 eq_refl None sT (mkZCall inb out_cap z) flush CART ZC N4') as Cd.
        rewrite EDEN in Cd. cbn [fst] in Cd.
        pose proof LRJ as LRJ3. apply InflateInv.LRNGq_iff in LRJ3. destruct LRJ3 as (_ & CIJ & _ & _ & _).
        assert (CART2 : InflateCarDef.CAR (iset_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0) MEM)).
        { pose proof CIJ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & COB & _).
          assert (CPb : ir_out r1 - ir_left r1 <= put1) by exact CP2.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR_fields cJ0 rJ0) as (_ & _ & _ & _ & _ & Q06 & _).
          set (S0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sT.
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.noupd S0 rJ0).
          - match goal with |- InflateCarDef.CAR (iset_mode (iset_total S0 ?t) MEM) =>
              replace (iset_total S0 t) with (iset_check (iset_total S0 t) (is_check S0)) by (clearbody S0; destruct S0; reflexivity)
            end.
            apply InflateCarInflate.car_mem_tc; [exact Cd | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range |].
            pose proof (A_infwX6.isk_rangesA_of_car _ Cd) as (_ & _ & _ & _ & _ & _ & CK & _). exact CK.
          - apply InflateCarInflate.car_mem_tc; [exact Cd | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range |].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.ckA. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvRun.UPDATE_CHECK_range.
            apply Forall_forall. intros b Hb.
            refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.FillWinModel.arr_slice_In _ _ _ b _ Hb).
            intros i Hi. rewrite Q06.
            change (ir_put rJ0) with put1 in Hi. change (ir_out rJ0) with (ir_out r1) in Hi.
            change (ir_left rJ0) with (ir_left r1) in Hi.
            exact (COB i ltac:(change (InflCtx6a.ca_NO vB) with out_cap; clear - Hi CPb PU; lia)). }
        rewrite <- ESL in CART2.
         
        assert (IBJ : ZiInflHmU.ibw (iset_mode sl MEM) = ZiInflHmU.ibw sT).
        { rewrite ESL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflDU.ibw_sL_mem.
          assert (ELt' : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                         = (InflateArms.SLeave, mkW sJ0 cJ0 rJ0)) by (rewrite InflateHmBridge.went_W1M; exact ELU).
          pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))) as K.
          rewrite ELt', ZiInflHmU.ibw_went in K. cbn [snd w_s] in K. exact K. }
        unfold ZiInflHmU.ibw in IBJ. injection IBJ as SBJ WBJ LNJ.
        assert (SQ2 : InflateIeq.SEQ istX (iset_mode sl MEM)) by (rewrite ESL; exact SQX).
        assert (H0J : is_head (iset_mode sl MEM) = 0).
        { rewrite ESL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflDU.head_sL_mem.
          assert (ELt2 : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                         = (InflateArms.SLeave, mkW sJ0 cJ0 rJ0)) by (rewrite InflateHmBridge.went_W1M; exact ELU).
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflDU.loop_head0 ivar_16 flush _ (mkW sJ0 cJ0 rJ0) ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInflDU.went_head; exact H0T)
                   ltac:(rewrite ELt2; reflexivity)). }
         
        unfold vB, v in Lzs5, Lsc5, Llens5, Lwork5, Lcodes5, Lwin5, Lout5, LmapZ5, LmapS5, LmapP5, Ss5, Sz5, Sw5.
        cbn [A_infwK.icv_lbA GzipUserZcInfWEA.infw_cvZA InflCtx6a.ca_ZP InflCtx6a.ca_S InflCtx6a.ca_I0 InflCtx6a.ca_P0
             InflCtx6a.ca_WB InflCtx6a.ca_WN InflCtx6a.ca_NO InflCtx6a.ca_fa InflCtx6a.ca_ff InflCtx6a.ca_opq
             InflCtx6a.ca_hd w_s w_c w_r] in Lzs5, Lsc5, Llens5, Lwork5, Lcodes5, Lwin5, Lout5, LmapZ5, LmapS5, LmapP5,
                                         Ss5, Sz5, Sw5.
        unfold InflCtx6a.izsA in Lzs5.
        destruct Lzs5 as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
         
        assert (APB : forall P n, (exists b, In b L0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= P
                                             /\ P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                                                         + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b) ->
                      (P + n <= F \/ F + 64 <= P) /\ (P + n <= flagp \/ flagp + 1 <= P)).
        { intros P n (b & Hb & B1 & B2). destruct (HBL b Hb) as (_ & _ & _ & H1 & H2). clear - B1 B2 H1 H2. lia. }
        assert (TB : forall b : ablk3, In b (LB ++ LBL) -> In (to_ablock b) L0)
          by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
        assert (APP : (pv + 112 <= F \/ F + 64 <= pv) /\ (pv + 112 <= flagp \/ flagp + 1 <= pv)).
        { apply APB. exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK pv 112 PVB). }
        assert (APS2 : (S + 7176 <= F \/ F + 64 <= S) /\ (S + 7176 <= flagp \/ flagp + 1 <= S)).
        { apply APB. pose proof BKS as (blk & Eb & ESb & ENb). exists (to_ablock blk).
          split; [apply TB; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)|].
          unfold to_ablock. cbn. unfold ZRepA.hka_hdr, ZcHkStmtA.HKA_ZC in ESb.
          unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. unfold ab3_addr, ab3_size in *. clear - ESb ENb. lia. }
        assert (APO : 0 < out_cap -> (outp + out_cap <= F \/ F + 64 <= outp) /\ (outp + out_cap <= flagp \/ flagp + 1 <= outp)).
        { intros HOc;destruct (proj1 (proj2 (OPOS HOc))) as [heap|[fake|[_ fixed]]].
          - apply APB;exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK outp out_cap (or_introl heap)).
          - apply APB;exact (ZcFkKitA.inlist_of_placeZ (LB ++ LBL) FK outp out_cap (or_intror fake)).
          - clear - fixed ALF FLO FLagb;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,GzipDecompStaticOutputAU.inside in *;lia. }
        assert (F47 : 0 <= F /\ F + 64 <= 2 ^ 47) by (clear - F0 FHI AFT AHI EKS; lia).
        assert (DZ := A_infwX3.obj_disj pv 112 F flagp PAM (proj1 APP) (proj2 APP) (proj1 F47) (proj2 F47)).
        assert (DS := A_infwX3.obj_disj S 7176 F flagp SAM (proj1 APS2) (proj2 APS2) (proj1 F47) (proj2 F47)).
        pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0' & _ & PV64).
        assert (WM5 : wmono psegsAUS M5 m2) by exact (ShadowKitA.wmono_grow psegsAUS M5 m2 GR3).
        assert (WRZ : wr_at psegsAUS m2 pv 112)
          by exact (wr_at_transport psegsAUS M5 m2 pv 112
                      (A_infwWX.wr_at_of_mapped M5 pv 112 LmapZ5 ltac:(clear - PIMG; lia) ltac:(clear - PV64; lia)) WM5).
        pose proof Rti as Rti'. pose proof Rto as Rto'. pose proof Rad as Rad'. pose proof Rdt as Rdt'.
        try rewrite <- EXz in Rti', Rto', Rad', Rdt'. rewrite EZc in Rti', Rto', Rad', Rdt'.
        pose proof MV as MV'. rewrite EZc in MV'.
        cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg zs_total_in zs_total_out zs_adler zs_data_type zs_msg]
          in Rti', Rto', Rad', Rdt', MV'.
        destruct (A_infwX2.x_zs M5 m2 F flagp pv S (inp - 4) outp (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) cl
                    {| zs_total_in := ic_total_in cl; zs_total_out := ic_total_out cl; zs_adler := ic_adler cl;
                       zs_data_type := ic_data_type cl; zs_msg := ic_msg cl |}
                    AG3 DZ WRZ PV0' PV8 PV64 PIMG Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88
                    eq_refl eq_refl eq_refl eq_refl eq_refl MV' Rti' Rto' Rad' Rdt') as (ZS2 & CUR2).
         
        pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APs & _ & _).
        assert (SHPz := A_infwX3.sh_disj pv 112 F flagp PV8 eq_refl ltac:(clear; lia) ltac:(clear - PV0; lia)
                         ltac:(clear - PAM; unfold amem_rng, SHB, HIGHMEM_LO in PAM; lia) F64 (proj1 APP) FBK FLB).
        assert (S8 : S mod 8 = 0).
        { destruct (UncompressShadowA.mod_ex S 16 ltac:(clear; lia) S16) as (q & Eq). rewrite Eq.
          replace (16 * q) with ((2 * q) * 8) by ring. apply Z.mod_mul. clear; lia. }
        assert (SHSz := A_infwX3.sh_disj S 7176 F flagp S8 eq_refl ltac:(clear; lia) ltac:(clear - SIMG; lia) S47 F64
                         (proj1 APS2) FBK FLB).
        exists z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR, fc, m2, [], [].
        split.
        { replace (getr (InflCtx6a.ca_R0 vB) 1) with ra by (symmetry; exact h1).
          rewrite (InflA_Lv7a.land_m2_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE), ERP.
          change (SymEx2Expr.zw (bv_unsigned ra)) with (Z_to_bv 64 (bv_unsigned ra)). rewrite Z_to_bv_bv_unsigned. reflexivity. }
        split; [exact FRM0|].
        split; [rewrite ED; destruct d; reflexivity|].
        split; [rewrite ED; cbn [d_alloc_n sd_alloc_n sd_blocks]; rewrite m32_smallW by (clear - AN0 AN1; lia); clear - AN0 AN1; lia|].
        split; [intros b []|].
        split; [constructor|].
        split; [cbn; exact I|].
        split.
        { cbn [app]. exact (A_infwWX.wx_heapD AI FSH FREL L RNG' (psa_m st') L0 m3 M5 m2 F flagp S HEAP3 AG5 G5 BS
                              (proj1 AF0) (proj2 AF0) (fun a Ha => proj1 (APART a Ha)) AG3 GR3 eq_refl FL0). }
        split; [exact SO3|].
        split.
        { apply (A_uwhookA.aef_cells_eqonU m3 m2 d' AEF3). intros a Ha. unfold A_uwhookA.eqonU.
          split; [| exact (WM2 (Mem.wa a))].
          apply AG2. rewrite Mem.wa_unsigned by (clear - Ha; lia). cbn [app MemRel.in_franges].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FBK.
          clear - Ha SIMG FBK RF FLagb. lia. }
        split; [exact MI2|]. split; [exact RT2|].
         
        split.
        { rewrite ED. cbn [d_alloc_n sd_alloc_n sd_blocks].
          rewrite m32_smallW by (clear - AN0 AN1; lia).
          rewrite next_tick_diff.
          set (errv' := if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then Z_to_bv 64 12 else input_errno).
          pose proof ERR3 as ER3.
          assert (EIM : AddrAUS.img_lo <= RERRNO_A /\ RERRNO_A + 4 <= AddrAUS.img_hi) by (vm_compute; split; discriminate).
          apply (A_uwhookA.rw_cells_eqonU m3 m2 RERRNO_A [C4 errv'] ER3). intros a Ha.
          change (Z.of_nat (cells_size [C4 errv'])) with 4 in Ha.
          unfold A_uwhookA.eqonU. split; [| exact (WM2 (Mem.wa a))].
          apply AG2. rewrite Mem.wa_unsigned by (clear - Ha EIM; lia). cbn [app MemRel.in_franges].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FBK.
          clear - Ha EIM SIMG FBK RF FLagb. lia. }
        split; [exact STK2|].
        split.
        { unfold GzipUserStatement.INFZ_STACK_A, INFW_STACK_A. change (768 + 16384) with 17152.
          exact (ZcInfWXA.wx_stz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) L0 L M4 m3 m2 (bv_unsigned sp)
                   lo F flagp S [(S + 8, 4)] Z4 XL FG ATL HML LOSP' FBK FLB SAM FR3 AG2 WXS ZC5). }
        split.
        { intros a Ha Hcl Hx.
          exact (ZcInfWXA.wx_frame (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) L0 L m m' M4 m3 m2 _
                   (bv_unsigned sp) lo F flagp S pv outp out_cap put1 W (arr_len (is_window sT)) [(S + 8, 4)] KA KP KEEPX
                   WMA4 STZ Z4 XL FG ATL HML LOSP' FBK FLB HBL HCIr SAM PAM (fun H => proj1 (OPOS H)) WAM PU OBJ FR3 AG2
                   WXS WM2 ZC5 a Ha Hcl Hx). }
        split; [rewrite EZR; unfold Z_MEM_ERROR; lia|].
        split; [rewrite EXs; pose proof (f_equal (fun t => fst (fst t)) IBX) as EB1; pose proof (f_equal (fun t => snd (fst t)) IBX) as EB2;
                cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi.ZiInflHmU.ibw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zi.ZiInflHmU.ibw] in EB1, EB2; cbn [fst snd] in EB1, EB2; cbn [map app]; unfold LibRepA.inf_blksA; rewrite EB1, EB2; apply Permutation_refl|].
         
        split.
        { cbn [app]. unfold ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
          

          assert (RQ2 : ZiSeqR.rqp (iset_mode sl MEM) = ZiSeqR.rqp istX).
          { rewrite ESL, (A_infwWDm.w_deny_rqpA (InflFr6a.iaU vB) sT (mkZCall inb out_cap z) flush sJ0 cJ0 rJ0 ELU HI HO),
              (ZiSeqR.seqr_rqp _ _ SQP), EXs.
            symmetry. exact (A_infwWDm.w_deny_rqpmA ist (mkZCall inb out_cap z) flush wh wp ELi SRL). }
          exists (iset_mode sl MEM). split; [exact (conj SQ2 RQ2)|]. exists S, W, 0.
          unfold ZiRepA.srep_infA_at_hz. rewrite EZc.
          rewrite ESL in Lsc5, Llens5, Lwork5, Lcodes5, Lwin5.
          destruct (A_infwX3.x_state M5 m2 F flagp pv S W (arr_len (is_window sT))
                      (iset_head (iset_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.sR sJ0 rJ0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.cR cJ0 rJ0) rJ0) MEM) 0) AG3 DS
                      (fun HW => ltac:(exfalso; clear - HW HWN; lia)) ltac:(clear - SIMG; lia) ltac:(clear - S47; lia)
                      ltac:(clear - HWB; lia) ltac:(clear - HWB HWN; lia) Lsc5 Llens5 Lwork5 Lcodes5
                      ltac:(intros HW; exfalso; clear - HW HWN; lia)) as (SC2 & CL2 & CW2 & CC2 & WC2).
          rewrite <- ESL in SC2, CL2, CW2, CC2, WC2.
          split; [exact ZS2|].
          split; [unfold ZRepA.gzh_addrA; rewrite H0J; reflexivity|].
          split; [exact SC2|].
          split; [exact CL2|]. split; [exact CW2|]. split; [exact CC2|].
          split; [intros HW; exfalso; clear - HW HWB; lia|].
          split; [exact (A_infwX6.isk_rangesA_of_car _ CART2)|].
          split; [unfold ZiRepA.isk_blocksA; change (is_self_blk (iset_mode sl MEM)) with (is_self_blk sl); change (is_window_blk (iset_mode sl MEM)) with (is_window_blk sl); change (arr_len (is_window (iset_mode sl MEM))) with (arr_len (is_window sl)); rewrite SBJ, WBJ, LNJ; exact (conj BKS BKW)|].
          split.
          { unfold ZiRepA.isk_wrA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
            split; [exact (wr_at_transport psegsAUS M5 m2 S 7176
                             (A_infwWX.wr_at_of_mapped M5 S 7176 LmapS5 ltac:(clear - SIMG; lia) ltac:(clear - S47; lia))
                             WM5)|].
            split; [intros HW; exfalso; clear - HW HWB; lia | exact WRZ]. }
          split; [unfold ZiRepA.isk_apartA; change (arr_len (is_window (iset_mode sl MEM))) with (arr_len (is_window sl)); rewrite LNJ; exact APs|].
          split; [exact (A_infwX6.isk_invA_of_car _ sT S W pv CART2 IV WBJ LNJ)|].
          unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
          split; [exact (ShadowE1.shz0_agree psegsAUS _ M5 m2 _ _ AG3 SHPz Sz5)|].
          split; [exact (ShadowE1.shz0_agree psegsAUS _ M5 m2 _ _ AG3 SHSz Ss5)|].
          intros HW; exfalso; clear - HW HWB; lia. }
         
        split.
        { rewrite EZc. cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
          replace (inp + (ic_next_in cl - 4)) with (inp - 4 + ic_next_in cl) by ring.
          replace (zlength inb - (ic_next_in cl - 4)) with (ic_avail_in cl) by (clear - NAi; lia).
          rewrite IbPostKitA.zlength_slice0A by exact No.
          replace (out_cap - ic_next_out cl) with (ic_avail_out cl) by (clear - NAo; lia).
          exact CUR2. }
         
        split.
        { rewrite EZc. cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
          assert (NP1 : ic_next_out cl = put1) by (rewrite NPut, ERW; reflexivity).
          rewrite NP1.
          assert (WRO : wr_at psegsAUS m2 outp out_cap)
            by exact (wr_at_transport psegsAUS M5 m2 outp out_cap
                        (GzipUserOutputReturn.write_range M5 outp out_cap LmapP5 OIMG ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia))
                        WM5).
          assert (DO : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] outp put1).
          { destruct (Z_lt_le_dec 0 put1) as [HP|HP].
            - assert (HOc : 0 < out_cap) by (clear - HP PU; lia). destruct (APO HOc) as (A1 & A2).
              apply (A_infwX3.obj_disj outp put1 F flagp (OAMp HP)); [clear - A1 PU; lia | clear - A2 PU; lia | apply F47 | apply F47].
            - intros x Hx. clear - Hx HP. lia. }
          change (ir_put rU) with put1 in Lout5.
          exact (GzipUserOutputReturn.output_bytes M5 m2 F flagp outp out_cap put1 (ic_outbuf cl) WRO OIMG
                   ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia) PU Lout5 AG3 DO). }
        split; [rewrite EXz; exact Rcons|]. split; [rewrite EXz; exact (proj2 Rolen)|]. split; [rewrite EXz; exact Rbytes|].
        split; [rewrite EXs; exact CARX|]. rewrite EXs, HDX. exact H0i.
  Qed.
End WJZ.
