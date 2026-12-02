(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PendingPrefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio Malloc PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD ZArmsD ZKillPendS.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
Set Default Proof Using "Type".
Section SanitizerAllocator.
  Variable allocate : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable release : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit.


 
Theorem zkillD_def_pend_okT : forall (nb : list (N * (AsanCtrl.aptr * Z))) (z : zstrm) (ds : deflate_state),
  Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.pend_okT nb
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def allocate release z ds).
Proof. try clear allocate. try clear release.
  intros nb z ds HF d st. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.kill_tail_addnbT.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.zliftD_frees_addnbT. intros t sc cf.
  destruct (deflateEnd_log req_fa G0 ds (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. cbv beta. rewrite Hr.
  destruct (deflateStateCheck ds).
  - eexists _, _. split; [reflexivity|]. split; [reflexivity| constructor].
  - eexists _, _. split; [reflexivity|]. cbn [zg_tick zg_log]. split; [reflexivity|].
    rewrite app_nil_r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.rev_dend_frees.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.avoids. apply Forall_map. apply Forall_rev. exact HF.
Qed.

 
Theorem zkillD_inf_pend_okT : forall (nb : list (N * (AsanCtrl.aptr * Z))) (z : zstrm) (st : inflate_state),
  Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.pend_okT nb
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf allocate release z st).
Proof. try clear allocate. try clear release.
  intros nb z st0 HF d st. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.kill_tail_addnbT.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.zliftD_frees_addnbT. intros t sc cf.
  destruct (inflateEnd_log req_fa G0 st0 (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. cbv beta. rewrite Hr.
  destruct (inflateStateCheck st0).
  - eexists _, _. split; [reflexivity|]. split; [reflexivity| constructor].
  - eexists _, _. split; [reflexivity|]. cbn [zg_tick zg_log]. split; [reflexivity|].
    rewrite app_nil_r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.rev_iend_frees.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams.PendingPrefix.avoids. apply Forall_map. apply Forall_rev. exact HF.
Qed.
End SanitizerAllocator.
