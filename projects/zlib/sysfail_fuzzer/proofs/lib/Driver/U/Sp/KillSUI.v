(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP StdioFiles SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS SchedRepSU GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtRepLawsU ZtTfpSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require AmKillGzXU KillSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section KillSUI.
  Context {rc : runConstT}.

   
  Theorem KILL_SU_PI :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCloseSU.gzclose_spec_sU_stmt rc DUSImg.psegsUS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzclose
      RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_fpSU rauxv_ok RATP prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC ->
    KILL_SU_stmt ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG
      (librepP ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp) hpP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.KillSU.GZCLOSE_STACK_U.
  Proof.
    intros GZ.
    exact (KillSU.KILL_SU_P ZtRepU.trep ZtRepU.tfp ZtRepLawsU.trep_frame_ok ZtRepLawsU.trep_fp_ok
             RF_free_spec.rfree_spec_proof
             (AmKillGzXU.am_kill_gzxU ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp
                ZdLawsU.srep_def_frame_ok ZiLawsU.srep_inf_frame_ok ZtRepLawsU.trep_frame_ok ZtRepLawsU.trep_fp_ok
                ZdLawsU.srep_def_map_ok ZiLawsU.srep_inf_map_ok ZtRepLawsU.trep_t_ok ZtTfpSU.tfp_t_ok GZ
                GzCompRunNoWf.gz_comp_run_L_nowf GzCompRunNoWf.gz_comp_run_bufs_nowf GzCompRunNoWf.gz_zero_run_fine_nowf)).
  Qed.
End KillSUI.
