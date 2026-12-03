(* SPDX-License-Identifier: MIT *)
(** * D17b/DU/PlainImplInst (          ,           ): the whole-program walk of the UBSAN api driver (r2 pins) at THE
    instance ([z_stepD_allP], [zkillD_defP], [zkillD_infP], [ZArmsModel.ZSD], [ZArmsModel.ZSI]), in the form of
    [ZTopDsl.ubsanD_impl_stmt] (the UIMPL of           's                 ); twin of                       
    - start-up: D17b/DU/Startup ([pstartup_spec], used by PlainImpl);
    - main: D17b/DU/RF_main ([plain_main_proof]) over the libc walks RF_malloc_spec, RF_free_spec, Pf/F_fprintf
      ([fprintf_diag_proof_r2]: the r2 diag formats, Pf/F_diag_r2), F_fwritex_stderr, F_stdio_flush, F_fwrite,
      Pf/F_vfprintf;
    - exit: D17b/DU/Exit with F_stdio_exit ([stdio_exit_proof_ps]);
    composed by D17b/DU/PlainImpl ([plain_impl_from_main]).
    The ONE open leaf is target_run: the Section hypothesis [TRUN], worded as the conclusion of           's
    D17b/DU/Tr2/Pf/U_C_inst1.target_run_instU1, at every run-constant instance. So [ubsanD_impl_instU] closes by
    instantiation once target_run is closed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RDriver_iface RDriver_ifaceX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RF_malloc_spec RF_free_spec F_fwritex_stderr F_stdio_flush F_fwrite F_stdio_exit RF_main PlainImpl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_diag_r2 F_fprintf F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverD ProgD ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZTopDsl ZArmsModel.
Open Scope Z_scope.

Section InstU.
  #[local] Notation RUN := (runDP z_stepD_allP zkillD_defP zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI).

  (** target_run at THE instance, at every run-constant instance (U_C_inst1.target_run_instU1's conclusion) *)
  Hypothesis TRUN : forall rc : runConstT, @ptarget_run_stmtx rc (runDP z_stepD_allP zkillD_defP zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI).

  Section RC.
    Context {rc : runConstT} {rl : runLaunchT}.
    Lemma main_instU : pmain_stmt RUN.
    Proof.
      exact (plain_main_proof rmalloc_spec rfree_spec_proof (fprintf_diag_proof_r2 PState) fwritex_stderr_proof
               stdio_write_flush_proof fwrite_diag_proof towrite_proof RUN (TRUN rc)).
    Qed.
  End RC.

  (** THE MACHINE-LEVEL OBLIGATION of ZTopDsl for the UBSAN image, at the instance *)
  Theorem ubsanD_impl_instU :
    ZTopDsl.ubsanD_impl_stmt z_stepD_allP zkillD_defP zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI.
  Proof.
    exact (plain_impl_from_main z_stepD_allP zkillD_defP zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI stdio_exit_proof_ps
             (fun rc rl => @main_instU rc rl)).
  Qed.
End InstU.
