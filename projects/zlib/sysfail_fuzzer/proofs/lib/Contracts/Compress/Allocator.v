(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Service.
Import -(notations) DslState.
Import Exc ListNotations.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Export HookService.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Spec Model Execution Hooks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.

Theorem log_complete {St ptr} env (alloc : Z -> Monad.M St (option ptr)) free
    (d : dstate ptr zt zobj) st p mo inv q r :
  provider env alloc free inv -> inv 5%nat d st p mo ->
  valid q -> run q r -> completes env (callbacks alloc free d r st) p mo.
Proof.
  intros Ops Credit V Run.
  destruct (total q V) as (r' & R & _ & _ & _ & [es [_ [Bounds [Count E]]]] & _).
  rewrite (deterministic _ _ _ Run R).
  exact (complete_log _ _ _ _ _ _ _ _ _ _ _ _ Ops Credit Bounds Count E).
Qed.
