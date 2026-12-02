(* SPDX-License-Identifier: MIT *)
(** * Halts.HaltsR3Uj: [Statements.ubsan_halts] (api driver, UBSan build, r2 pins) at THE instance
    ([z_stepD_allP], [zkillD_defP], [zkillD_infP], [ZArmsModel.ZSD], [ZArmsModel.ZSI]); twin of Halts.HaltsR3Pj. Edition
    of Halts.HaltsR3U whose reduction is [HaltsJTop.ubsan_halts_top] (image step through       's shared
    [ImageJoin.image_join_ubsan]).

    - UIMPL: [D17b/DU/PlainImplInst.ubsanD_impl_instU] (start-up + main + exit), whose ONE premise is target_run.
    - MOKU: [D17b/DslSpec/ZArmsInst.MOKU_inst] (the model half at the instance).

    The ONE open premise is the Section hypothesis [TRUN_U]: the conclusion of
    D17b/DU/Tr2/Pf/U_C_inst1.target_run_instU1 at every run-constant instance. So the row closes as
    [ubsan_halts_of_trun (fun rc => @target_run_instU1 rc)]. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RDriver_ifaceX PlainImplInst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverD ProgD ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZTopDsl ZArmsModel ZArmsInst.
From OSSVerify.zlib.api_driver Require Statements.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_halts Require HaltsJTop.

Section RowU.
  (** target_run at THE instance, at every run-constant instance (U_C_inst1.target_run_instU1's conclusion) *)
  Hypothesis TRUN_U : forall rc : runConstT,
    @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RDriver_ifaceX.ptarget_run_stmtx rc
      (runDP z_stepD_allP zkillD_defP zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI).

  Theorem ubsan_halts_of_trun : Statements.ubsan_halts.
  Proof.
    exact (HaltsJTop.ubsan_halts_top z_stepD_allP zkillD_defP zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI
             (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.PlainImplInst.ubsanD_impl_instU TRUN_U)
             (ZArmsInst.MOKU_inst ZArmsModel.ZSD ZArmsModel.ZSI)).
  Qed.
End RowU.
