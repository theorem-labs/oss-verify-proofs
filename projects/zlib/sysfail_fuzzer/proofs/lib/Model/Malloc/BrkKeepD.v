(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Malloc PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import BrkKeep.
Import ListNotations.
Import ITree.Exc.

Section BrkKeepD.
  Context {ptr T H : Type}.
  #[local] Abbreviation MDX := (DslMonad.MD PState ptr T H).

   
  Definition brk_keepsD {A} (m : MDX A) : Prop := forall d, brk_keeps (m d).

  Lemma brk_keepsD_ret {A} (a : A) : brk_keepsD (retD a).
  Proof. intros d. unfold retD. apply brk_keeps_ret. Qed.
  Lemma brk_keepsD_get : brk_keepsD getD.
  Proof. intros d. unfold getD. apply brk_keeps_ret. Qed.
  Lemma brk_keepsD_modify (f : dstate ptr T H -> dstate ptr T H) : brk_keepsD (modifyD f).
  Proof. intros d. unfold modifyD. apply brk_keeps_ret. Qed.
  Lemma brk_keepsD_unr {A} : brk_keepsD (@unrD PState ptr T H A).
  Proof. intros d. unfold unrD. apply brk_keeps_unr. Qed.
  Lemma brk_keepsD_bind {A B} (m : MDX A) (f : A -> MDX B) :
    brk_keepsD m -> (forall a, brk_keepsD (f a)) -> brk_keepsD (bindD m f).
  Proof. intros Hm Hf d. unfold bindD. apply brk_keeps_bind; [apply Hm|]. intros p. apply Hf. Qed.
  Lemma brk_keepsD_liftP {A} (c : Monad.M PState A) : brk_keeps c -> brk_keepsD (liftP c).
  Proof. intros Hc d. unfold liftP. apply brk_keeps_bind; [exact Hc|]. intros a. apply brk_keeps_ret. Qed.

  Variable dmalloc : Z -> Monad.M PState (option ptr).
  Variable dfree : ptr -> Monad.M PState unit.
   
  Hypothesis KM : forall n, brk_keeps (dmalloc n).
  Hypothesis KF : forall p, brk_keeps (dfree p).

  Lemma brk_keepsD_replay : forall l, brk_keepsD (replayD dmalloc dfree l).
  Proof.
    induction l as [|e l IH].
    - cbn [replayD]. unfold ret. apply brk_keepsD_ret.
    - destruct e as [b req|tk|b]; cbn [replayD].
      + apply brk_keepsD_bind; [apply brk_keepsD_liftP, KM|]. intros [p|]; [| apply brk_keepsD_unr].
        unfold modify. apply brk_keepsD_bind; [apply brk_keepsD_modify|]. intros _. exact IH.
      + exact IH.
      + apply brk_keepsD_bind; [apply brk_keepsD_get|]. intros d0.
        destruct (blk_lookup b (d_blocks d0)) as [[p n]|]; [| exact IH].
        apply brk_keepsD_bind; [apply brk_keepsD_liftP, KF|]. intros _.
        unfold modify. apply brk_keepsD_bind; [apply brk_keepsD_modify|]. intros _. exact IH.
  Qed.

  Lemma brk_keepsD_zliftD {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
    brk_keepsD (zliftD dmalloc dfree req garb m).
  Proof.
    unfold zliftD. apply brk_keepsD_bind; [apply brk_keepsD_get|]. intros d0.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a g]|bs k|c|k];
      [| apply brk_keepsD_unr| apply brk_keepsD_unr| apply brk_keepsD_unr].
    apply brk_keepsD_bind; [apply brk_keepsD_replay|]. intros _.
    unfold modify. apply brk_keepsD_bind; [apply brk_keepsD_modify|]. intros _. unfold ret. apply brk_keepsD_ret.
  Qed.

   
  Lemma c_brk_keep_zliftD {A} (segs : list Segment) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A)
      (d : dstate ptr T H) (st : PState) (Q : A * dstate ptr T H -> PState -> machine_state -> Prop) (ms : machine_state) :
    implM segs (zliftD dmalloc dfree req garb m d) st Q ms -> rtried st ->
    implM segs (zliftD dmalloc dfree req garb m d) st (fun r st' ms' => Q r st' ms' /\ rtried st') ms.
  Proof. intros HI T0. exact (c_brk_keep_implM segs _ st Q ms (brk_keepsD_zliftD req garb m d) HI T0). Qed.
End BrkKeepD.
