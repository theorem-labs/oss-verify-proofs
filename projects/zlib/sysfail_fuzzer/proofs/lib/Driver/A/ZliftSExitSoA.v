(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require STree AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmBudLemSA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac unprimD := try unfold DslPrimD.ret; try unfold DslPrimD.bind; try unfold DslPrimD.modify.

 
Lemma tall_true : forall {R} (t : itree node (exc R)), Keeps.tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.

Section KeepsD.
  Context {St ptr B : Type} (f : St -> B).
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation ZMD := (MD St ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

   
  Definition keepsD {A} (m : ZMD A) : Prop := forall d : DS, Keeps.keeps f (m d).

  Lemma keepsD_ret : forall {A} (a : A), keepsD (retD a).
  Proof using Type. intros A a d. unfold retD. apply Keeps.keeps_ret. Qed.
  Lemma keepsD_unr : forall {A}, keepsD (unrD (A:=A)).
  Proof using Type. intros A d. unfold unrD. apply Keeps.keeps_unr. Qed.
  Lemma keepsD_get : keepsD getD.
  Proof using Type. intros d. unfold getD. apply Keeps.keeps_ret. Qed.
  Lemma keepsD_modify : forall g, keepsD (modifyD g).
  Proof using Type. intros g d. unfold modifyD. apply Keeps.keeps_ret. Qed.
  Lemma keepsD_liftP : forall {A} (m : Monad.M St A), Keeps.keeps f m -> keepsD (liftP m).
  Proof using Type.
    intros A m H d. unfold liftP. apply Keeps.keeps_bind; [exact H|]. intros a. apply Keeps.keeps_ret.
  Qed.
  Lemma keepsD_bind : forall {A C} (m : ZMD A) (k : A -> ZMD C),
    keepsD m -> (forall a, keepsD (k a)) -> keepsD (bindD m k).
  Proof using Type.
    intros A C m k Hm Hk d. unfold bindD. apply Keeps.keeps_bind; [apply Hm|]. intros [a d'].
    first [apply Hk | (cbv beta iota; apply Hk) | (cbn; apply Hk)].
  Qed.

  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Hypothesis HM : forall n, Keeps.keeps f (dmalloc n).
  Hypothesis HF : forall p, Keeps.keeps f (dfree p).

   
  Lemma replayD_keeps : forall l, keepsD (replayD dmalloc dfree l).
  Proof using HM HF.
    induction l as [|e l IH].
    - cbn [replayD]. unprimD. apply keepsD_ret.
    - destruct e as [b req|tk|b]; cbn [replayD]; unprimD.
      + apply keepsD_bind; [apply keepsD_liftP; apply HM|]. intros [p|]; [| apply keepsD_unr].
        unprimD. apply keepsD_bind; [apply keepsD_modify|]. intros _. exact IH.
      + exact IH.
      + apply keepsD_bind; [apply keepsD_get|]. intros d. cbv beta.
        destruct (blk_lookup b (d_blocks d)) as [[p n]|]; [| exact IH].
        unprimD. apply keepsD_bind; [apply keepsD_liftP; apply HF|]. intros _.
        unprimD. apply keepsD_bind; [apply keepsD_modify|]. intros _. exact IH.
  Qed.

   
  Lemma zliftS_keeps : forall (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZHooksS.zgS A),
    keepsD (ZHooksS.zliftS dmalloc dfree garb m).
  Proof using HM HF.
    intros A garb m. unfold ZHooksS.zliftS. unprimD.
    apply keepsD_bind; [apply keepsD_get|]. intros d. cbv beta.
    destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d)); try apply keepsD_unr.
    repeat match goal with p : (_ * _)%type |- _ => destruct p end.
    unprimD. apply keepsD_bind; [apply replayD_keeps|]. intros _.
    unprimD. apply keepsD_bind; [apply keepsD_modify|]. intros _. unprimD. apply keepsD_ret.
  Qed.
End KeepsD.

Section ZliftSExitSoA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation DSA :=
    (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GHA := (ZHooksS.gzhooks ZHooksS.zgS).

   
  Lemma amembed_keeps : forall {R B} (f : PStateA -> B) t, Keeps.keeps f (amembed (R:=R) t).
  Proof using Type.
    intros R B f t. induction t as [r|e k IH]; intros s; cbn [amembed]; cbv beta.
    - cbn [Keeps.tall snd]. reflexivity.
    - eapply Keeps.tall_ebind; [apply tall_true|]. intros z _. apply IH.
  Qed.

   
  Lemma amallocD_keeps_so : forall n, Keeps.keeps psa_so (amallocD RESV n).
  Proof using Type.
    intros n. unfold amallocD.
    apply Keeps.keeps_bind; [apply Keeps.keeps_get|]. intros s0.
    apply Keeps.keeps_bind; [apply amembed_keeps|]. intros [st' r]. cbv beta iota.
    apply Keeps.keeps_bind; [apply Keeps.keeps_upd; intros s; reflexivity|]. intros _.
    destruct r; [apply Keeps.keeps_ret | apply Keeps.keeps_unr].
  Qed.

  Lemma afreeD_keeps_so : forall p, Keeps.keeps psa_so (afreeD p).
  Proof using Type.
    intros p. unfold afreeD.
    apply Keeps.keeps_bind; [apply Keeps.keeps_get|]. intros s0.
    apply Keeps.keeps_bind; [apply amembed_keeps|]. intros st'.
    apply Keeps.keeps_upd. intros s. reflexivity.
  Qed.

   
  Lemma zliftS_keeps_soA :
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m : GHA -> ZIface.SM ZHooksS.zgS A) (d : DSA)
      (s : PStateA) (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD garb m d) s Q ms ->
    implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ psa_so s' = psa_so s) ms.
  Proof using Type.
    intros RNG A garb m d s Q ms H.
    assert (T : Keeps.tall (fun p : (A * DSA) * PStateA => psa_so (snd p) = psa_so s)
                  (ZHooksS.zliftS (amallocD RESV) afreeD garb m d s)).
    { exact (zliftS_keeps psa_so (amallocD RESV) afreeD amallocD_keeps_so afreeD_keeps_so A garb m d s). }
    exact (ArmBudLemSA.implMDA_tall_and RNG _ s Q _ ms H T).
  Qed.

   
  Lemma zliftS_exit_soA :
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m : GHA -> ZIface.SM ZHooksS.zgS A) (d : DSA) (a : A)
      (g : ZHooksS.zgS) (s : PStateA) (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (ms : machine_state),
    m (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = Prog.MRet (a, g) ->
    implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD garb m d) s Q ms ->
    implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ psa_so s' = psa_so s) ms.
  Proof using Type.
    intros RNG A garb m d a g s Q ms _ H. exact (zliftS_keeps_soA RNG A garb m d s Q ms H).
  Qed.
End ZliftSExitSoA.
