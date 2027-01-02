(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS ArmBudKS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_def_site_stmtOS minvc_reframe_hS LibRepDef2_r2 LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflateParams_siteOS deflatePending_siteOS report_siteGPS note_siteGS note_msg_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A04.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A04_mid S_A04_head S_A04_core.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section A04TopS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
   
  Variable srep_def  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
   
  Variable PS4 : DS -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
   
  Hypothesis LR_DEF_HN_SET : LibRepDef2_r2.LR_DEF_HN_SET_stmt librep.
  Hypothesis LR_WORDS_APART : LibRepDef_r2.LR_WORDS_APART_stmt librep.
  Hypothesis LibRepCur_def_cells_r2 : LibRepCurDef_r2.LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_def_frame_r2 : LibRepCurDef_r2.LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_def_rdi_r2 : LibRepCurDef_r2.LibRepCur_def_rdi_r2_stmt librep hp.
  Hypothesis LR_DEF_MSG : LibRepDef2_r2.LR_DEF_MSG_stmt librep.
   
  Hypothesis LR_SLOT_DEFHDR_ZS : HdNewT.LR_SLOT_DEFHDR_ZS_lawS librep srep_def trep tfp.
  Hypothesis TREP_FP : HdNewT.TREP_FP_T trep tfp.
  Hypothesis TREP_FRAME : HdNewT.TREP_FRAME_T trep tfp.
  Hypothesis ZD2 : ZdStmt2DP.zd_lib2DP srep_def trep.
  Hypothesis SREP_RDI : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  Hypothesis SREP_R4 : forall m L HA pv z ds, srep_def m L HA pv z ds ->
    ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.
  Hypothesis TREP_EXTRA : forall m t LA HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256) (match GzHeader.gzh_extra (hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).
   
  Hypothesis Z4S : zstepS 4%N = ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps.
   
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis want_def_site_stmtOS : want_def_site_stmtOS.want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis RFH : minvc_reframe_hS.minvc_reframe_hS_stmt librep hp.
  Hypothesis TW : towrite_stmt.
  Hypothesis DPAR : deflateParams_siteOS.deflateParams_siteOS_stmt.
  Hypothesis DPEND : deflatePending_siteOS.deflatePending_siteOS_stmt librep hp.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis REPORT : report_siteGPS.report_siteGPS_stmt.
  Hypothesis NMSG : note_msg_siteOS.note_msg_siteOS_stmt.
   
  Hypothesis MPS4 : forall F d s m, MemInvS librep hp F d s m -> PS4 d.
  Hypothesis BK4S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS4 4%N.
  Hypothesis BKK4S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS4 4%N.

   
  Theorem dparams_coreS : ArmBudKS.arm_stmtSxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 4%N.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME LR_HP_NZ LR_FA_READY LR_ZSTRM LR_BLKS LR_ZTINV LR_DEF_HN_SET LR_WORDS_APART
              LibRepCur_def_cells_r2 LibRepCur_def_frame_r2 LibRepCur_def_rdi_r2 LR_DEF_MSG LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME ZD2
              SREP_RDI SREP_R4 TREP_EXTRA Z4S KILL_S HPUT_S want_def_site_stmtOS RFH TW DPAR DPEND NOTE REPORT NMSG.
    pose proof (S_A04_core.s4_body librep hp srep_def trep tfp LR_FRAME LR_VM LR_HP_NZ LR_HP_SOME LR_ZSTRM LR_BLKS LR_ZTINV
                  LibRepCur_def_cells_r2 LibRepCur_def_frame_r2 LibRepCur_def_rdi_r2 LR_DEF_MSG LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME ZD2
                  SREP_RDI SREP_R4 TREP_EXTRA TW DPAR DPEND NOTE REPORT NMSG) as BODY.
    apply (S_A04_head.s4_head zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp
             gz_defrep gz_infrep gz_rhinv gz_whinv); assumption.
  Qed.

   
  Theorem S_A04_proof : S_A04.S_A04_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME LR_HP_NZ LR_FA_READY LR_ZSTRM LR_BLKS LR_ZTINV LR_DEF_HN_SET LR_WORDS_APART
              LibRepCur_def_cells_r2 LibRepCur_def_frame_r2 LibRepCur_def_rdi_r2 LR_DEF_MSG LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME ZD2
              SREP_RDI SREP_R4 TREP_EXTRA Z4S KILL_S HPUT_S want_def_site_stmtOS RFH TW DPAR DPEND NOTE REPORT NMSG MPS4 BK4S BKK4S.
    unfold S_A04.S_A04_stmt.
    exact (ArmBudKS.arm_stmtSxB_ofK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp PS4 4%N MPS4
             dparams_coreS BK4S BKK4S).
  Qed.
End A04TopS.
