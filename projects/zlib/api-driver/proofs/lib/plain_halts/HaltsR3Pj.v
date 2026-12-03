(* SPDX-License-Identifier: MIT *)
(** * Halts.HaltsR3Pj: [Statements.plain_halts] (api driver, plain build, r2 pins) at THE instance
    ([z_stepD_allP], [zkillD_defP], [zkillD_infP], [ZArmsModel.ZSD], [ZArmsModel.ZSI]). Edition of Halts.HaltsR3P whose
    reduction is [HaltsJTop.plain_halts_top] (image step through       's shared [ImageJoin.image_join_plain]).

    - PIMPL: [D17b/DP/PlainImplInst.plainD_impl_instP] (start-up + main + exit), whose ONE premise is target_run.
    - MOKP: [D17b/DslSpec/ZArmsInst.MOKP_inst] (the model half at the instance).

    The ONE open premise is the Section hypothesis [TRUN_P]: the conclusion of
    D17b/DP/Tr2/Pf/P_C_inst1.target_run_instP1 at every run-constant instance. So the row closes as
    [plain_halts_of_trun (fun rc => @target_run_instP1 rc)]. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RDriver_ifaceX PlainImplInst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverD ProgD ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZTopDsl ZArmsModel ZArmsInst.
From OSSVerify.zlib.api_driver Require Statements.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_halts Require HaltsJTop.

Section RowP.
  (** target_run at THE instance, at every run-constant instance (P_C_inst1.target_run_instP1's conclusion) *)
  Hypothesis TRUN_P : forall rc : runConstT,
    @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RDriver_ifaceX.ptarget_run_stmtx rc
      (runDP z_stepD_allP zkillD_defP zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI).

  Theorem plain_halts_of_trun : Statements.plain_halts.
  Proof.
    exact (HaltsJTop.plain_halts_top z_stepD_allP zkillD_defP zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI
             (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.PlainImplInst.plainD_impl_instP TRUN_P)
             (ZArmsInst.MOKP_inst ZArmsModel.ZSD ZArmsModel.ZSI)).
  Qed.
End RowP.
