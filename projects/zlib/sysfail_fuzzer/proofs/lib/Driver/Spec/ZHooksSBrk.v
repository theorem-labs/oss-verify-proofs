(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Malloc PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import BrkKeep BrkKeepD.
Import ListNotations.
Import ITree.Exc.

Section ZHooksSBrk.
  Context {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PState (option ptr).
  Variable dfree : ptr -> Monad.M PState unit.
  Hypothesis KM : forall n, brk_keeps (dmalloc n).
  Hypothesis KF : forall p, brk_keeps (dfree p).

  Lemma brk_keepsD_zliftZC {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
    brk_keepsD (zliftZC dmalloc dfree req garb m).
  Proof.
    unfold zliftZC. apply brk_keepsD_bind; [apply brk_keepsD_get|]. intros d0.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a g]|bs k|c|k];
      [| apply brk_keepsD_unr| apply brk_keepsD_unr| apply brk_keepsD_unr].
    apply brk_keepsD_bind; [apply (brk_keepsD_replay dmalloc dfree KM KF)|]. intros _.
    unfold modify. apply brk_keepsD_bind; [apply brk_keepsD_modify|]. intros _.
    apply brk_keepsD_bind; [destruct (has_deny (zg_log g)); [apply brk_keepsD_modify| unfold ret; apply brk_keepsD_ret]|].
    intros _. unfold ret. apply brk_keepsD_ret.
  Qed.

  Lemma c_brk_keep_zliftZC {A} (segs : list Segment) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A)
      (d : dstate ptr zt zobj) (st : PState) (Q : A * dstate ptr zt zobj -> PState -> machine_state -> Prop) (ms : machine_state) :
    implM segs (zliftZC dmalloc dfree req garb m d) st Q ms -> rtried st ->
    implM segs (zliftZC dmalloc dfree req garb m d) st (fun r st' ms' => Q r st' ms' /\ rtried st') ms.
  Proof. intros HI T0. exact (c_brk_keep_implM segs _ st Q ms (brk_keepsD_zliftZC req garb m d) HI T0). Qed.
End ZHooksSBrk.
