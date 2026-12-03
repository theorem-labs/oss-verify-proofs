(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame Mem Cells Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibDS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift OIdef ErrnoNI.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_S01_T SU_S02_R SU_S03_L SU_S04_FL SU_S05_J SU_S06_VOP SU_S07_U0 SU_S08_TD SU_S09_E SU_S10_SRE SU_S11_X.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_S04_FL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_S01_TK SU_S02_RK SU_S09_EK SU_S10_SREK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_ifaceX SpineGlueSU D_HEAD_proofSU D_EPI_proofSU D_DISPATCH_proofSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DispatchSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section TopSU.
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
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis FL0 : SU_S03_L.frag_L0_stmtSU librep hp.
  Hypothesis FJ : SU_S05_J.frag_J_stmtSU librep hp.
  Hypothesis FVOP : SU_S06_VOP.frag_VOP_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Hypothesis FL0x : SU_S03_L.frag_L0x_stmtSU librep hp.
  Hypothesis FU0 : SU_S07_U0.frag_U0_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Hypotheses (FTDh : SU_S08_TD.frag_TD_head_stmtSU) (FTDoh : SU_S08_TD.frag_TD_ohead_stmtSU)
             (FTD1 : SU_S08_TD.frag_TD1_body_stmtSU zkill_def zkill_inf zkill_gz librep hp)
             (FTDit : SU_S08_TD.frag_TD_itail_stmtSU) (FTDot : SU_S08_TD.frag_TD_otail_stmtSU)
             (FTD2 : SU_S08_TD.frag_TD2_body_stmtSU zkill_def zkill_inf zkill_gz librep hp) (FTD2t : SU_S08_TD.frag_TD2_tail_stmtSU).
  Hypotheses (FE0a : SU_S09_EK.frag_E0a_keep_stmtSU librep hp) (FE0 : SU_S09_EK.frag_E0_keep_stmtSU hp)
             (FS0 : SU_S10_SREK.frag_S0_keep_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp).
  Hypothesis LRSTAT : LR_STATICS_lawSU librep.
  Hypothesis LREMPTY : LR_EMPTY_lawSU librep.
  Hypothesis LRHPN : LR_HP_NONE_lawSU hp.
  Hypothesis LRBEGIN : LR_BEGIN_lawSU librep.
  Hypotheses (FRR : SU_S02_RK.frag_R_keep_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp)
             (FRE : SU_S10_SREK.frag_RE_keep_stmtSU hp) (FX : SU_S11_X.frag_X_stmtSU).
  Hypothesis FT : SU_S01_TK.frag_T_keep_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.
  Hypothesis ENI : forall e0 e0' bitmap config payload (s : PState),
    ErrnoNI.teq (runD_zlibSP_e zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0 bitmap config payload s)
                (runD_zlibSP_e zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0' bitmap config payload s).

   
  Hypothesis LRF : LR_FRAME_lawSU librep.
  Hypothesis LRV : LR_VM_lawSU librep.
  Hypothesis DKEEP : forall k, (k < 59)%N -> DinvLift.dinv_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd k.
   
  Hypothesis SKEEP : forall k, (k < 59)%N ->
    SysOkD.keeps_sysok (fun d : DS => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t d)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k).
  Hypothesis LRB : LR_BLKS_lawSU librep.
  Hypothesis LRK : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis GZOK : forall m L p g, GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
  Hypothesis GZWQ : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g.
  Hypothesis GZUI : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g.
  Hypothesis GZWB : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.
   
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis TW : F_printf_iface.towrite_stmt.
   
  Hypothesis ARMS : forall k, (k < 59)%N -> k <> 27%N ->
    arm_stmtSUxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k.
  Hypothesis ARM27 : arm_stmtSUxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N.

   
  Lemma dcall_topSU : forall k, (k < 59)%N ->
    dsl_step_call_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k.
  Proof using LRF LRV NOTE TW ARMS ARM27.
    apply (D_DISPATCH_proofSU.D_DISPATCH_SU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).
    - intros k Hk. eapply D_HEAD_proofSU.D_HEAD_SU; eassumption.
    - exact D_EPI_proofSU.D_EPI_SU.
    - exact ARMS.
    - exact ARM27.
  Qed.

   
  Lemma ffl_topSU : SU_S04_FL.frag_FLx_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LRF LRV DKEEP SKEEP LRB LRK GZOK GZWQ GZUI GZWB NOTE TW ARMS ARM27.
    eapply SU_S04_FL_proof.frag_FLx_proofSU; try eassumption. exact dcall_topSU. Qed.

   
  Theorem target_run_topSU : RDriver_ifaceX.ptarget_run_stmtx (runD_zlibSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  Proof using FL0 FJ FVOP FL0x FU0 FTDh FTDoh FTD1 FTDit FTDot FTD2 FTD2t FE0a FE0 FS0 LRSTAT LREMPTY LRHPN LRBEGIN FRR FRE FX
    FT ENI LRF LRV DKEEP SKEEP LRB LRK GZOK GZWQ GZUI GZWB NOTE TW ARMS ARM27.
    eapply SpineGlueSU.target_run_glueSU; try eassumption. exact ffl_topSU. Qed.
End TopSU.
