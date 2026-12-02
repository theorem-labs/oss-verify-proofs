(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require HaltsAnyTop PlainImplS UbsanImplS.
Open Scope Z_scope.

Lemma ham_lim_source_floor : 2^31 <= ShippedBudgets.lim_source.
Proof. cbv. discriminate. Qed.

Section HaltsAnyMain.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  #[local] Notation RUN := (ProgD.runDP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Theorem plain_halts_any_exit_lps_of_main :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StdioFiles.stdio_exit_spec_stmt ps_so set_so_ps ->
    (forall (rc : runConstT) (rl : runLaunchT), @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.pmain_stmt rc rl RUN) ->
    ZTopDsl.model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
      DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs DPSImg.PREAD_STAGE ->
    halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
      (mkImage DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs).
  Proof.
    intros SE MAIN MOK.
    exact (HaltsAnyTop.halts_any_exit_of_halves zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
             DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs DPSImg.PREAD_STAGE ShippedBudgets.lim_source
             (PlainImplS.plain_impl_from_mainS zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd SE MAIN)
             MOK ham_lim_source_floor).
  Qed.

   
  Theorem ubsan_halts_any_exit_lps_of_main :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.stdio_exit_spec_stmt ps_so set_so_ps ->
    (forall (rc : runConstT) (rl : runLaunchT), @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.pmain_stmt rc rl RUN) ->
    ZTopDsl.model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
      DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs DUSImg.UREAD_STAGE ->
    halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
      (mkImage DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs).
  Proof.
    intros SE MAIN MOK.
    exact (HaltsAnyTop.halts_any_exit_of_halves zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
             DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs DUSImg.UREAD_STAGE ShippedBudgets.lim_source
             (UbsanImplS.ubsan_impl_from_mainU zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd SE MAIN)
             MOK ham_lim_source_floor).
  Qed.
End HaltsAnyMain.
