(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame Mem Cells Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibDS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift OIdef ErrnoNI.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_S01_T S_S02_R S_S03_L S_S04_FL S_S05_J S_S06_VOP S_S07_U0 S_S08_TD S_S09_E S_S10_SRE S_S11_X.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_S04_FL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_S01_TK S_S02_RK S_S09_EK S_S10_SREK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_ifaceX SpineGlueS D_HEAD_proofS D_EPI_proofS D_DISPATCH_proofS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DispatchS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section TopS.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis FL0 : S_S03_L.frag_L0_stmtS librep hp.
  Hypothesis FJ : S_S05_J.frag_J_stmtS librep hp.
  Hypothesis FVOP : S_S06_VOP.frag_VOP_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Hypothesis FL0x : S_S03_L.frag_L0x_stmtS librep hp.
  Hypothesis FU0 : S_S07_U0.frag_U0_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Hypotheses (FTDh : S_S08_TD.frag_TD_head_stmtS) (FTDoh : S_S08_TD.frag_TD_ohead_stmtS)
             (FTD1 : S_S08_TD.frag_TD1_body_stmtS zkill_def zkill_inf zkill_gz librep hp)
             (FTDit : S_S08_TD.frag_TD_itail_stmtS) (FTDot : S_S08_TD.frag_TD_otail_stmtS)
             (FTD2 : S_S08_TD.frag_TD2_body_stmtS zkill_def zkill_inf zkill_gz librep hp) (FTD2t : S_S08_TD.frag_TD2_tail_stmtS).
  Hypotheses (FE0a : S_S09_EK.frag_E0a_keep_stmtS librep hp) (FE0 : S_S09_EK.frag_E0_keep_stmtS hp)
             (FS0 : S_S10_SREK.frag_S0_keep_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp).
  Hypothesis LRSTAT : LR_STATICS_lawS librep.
  Hypothesis LREMPTY : LR_EMPTY_lawS librep.
  Hypothesis LRHPN : LR_HP_NONE_lawS hp.
  Hypothesis LRBEGIN : LR_BEGIN_lawS librep.
  Hypotheses (FRR : S_S02_RK.frag_R_keep_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp)
             (FRE : S_S10_SREK.frag_RE_keep_stmtS hp) (FX : S_S11_X.frag_X_stmtS).
  Hypothesis FT : S_S01_TK.frag_T_keep_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.
  Hypothesis ENI : forall (e0 e0' bitmap : Z) (config payload : list Z) (s : PState),
    ErrnoNI.teq (runD_zlibSP_e zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0 bitmap config payload s)
                (runD_zlibSP_e zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0' bitmap config payload s).

   
  Hypothesis LRF : LR_FRAME_lawS librep.
  Hypothesis LRV : LR_VM_lawS librep.
  Hypothesis DKEEP : forall k, (k < 59)%N -> DinvLift.dinv_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd k.
   
  Hypothesis SKEEP : forall k, (k < 59)%N ->
    SysOkD.keeps_sysok (fun d : DS => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t d)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k).
  Hypothesis LRB : LR_BLKS_lawS librep.
  Hypothesis LRK : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis GZOK : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
   
  Hypothesis GZWQ : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g.
   
  Hypothesis GZUI : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g.
   
  Hypothesis GZWB : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.
   
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis TW : F_printf_iface.towrite_stmt.
   
  Hypothesis ARMS : forall k, (k < 59)%N -> k <> 27%N ->
    arm_stmtSxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k.
  Hypothesis ARM27 : arm_stmtSxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N.

   
  Lemma dcall_topS : forall k, (k < 59)%N ->
    dsl_step_call_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k.
  Proof using LRF LRV NOTE TW ARMS ARM27.
    apply (D_DISPATCH_proofS.D_DISPATCH_S zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
    - intros k Hk. eapply D_HEAD_proofS.D_HEAD_S; eassumption.
    - exact D_EPI_proofS.D_EPI_S.
    - exact ARMS.
    - exact ARM27.
  Qed.

   
  Lemma ffl_topS : S_S04_FL.frag_FLx_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LRF LRV DKEEP SKEEP LRB LRK GZOK GZWQ GZUI GZWB NOTE TW ARMS ARM27.
    eapply S_S04_FL_proof.frag_FLx_proof; try eassumption. exact dcall_topS. Qed.

   
  Theorem target_run_topS : RDriver_ifaceX.ptarget_run_stmtx (runD_zlibSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  Proof using FL0 FJ FVOP FL0x FU0 FTDh FTDoh FTD1 FTDit FTDot FTD2 FTD2t FE0a FE0 FS0 LRSTAT LREMPTY LRHPN LRBEGIN FRR FRE FX
    FT ENI LRF LRV DKEEP SKEEP LRB LRK GZOK GZWQ GZUI GZWB NOTE TW ARMS ARM27.
    eapply SpineGlueS.target_run_glueS; try eassumption. exact ffl_topS. Qed.
End TopS.
