(** * GzLB.LBLogicS — submission 5's live-budget logic, with each node's safety assumed (NOENOMEM_TREE_A;
    port-small, 2026-10-21)

    Spec/LB_Logic's [twl B t mo P] asks, at each node, for no errno from an mmap that is not MAP_FIXED or from an
    mprotect ([node_noerr]), and for the model's live bytes under [B] after it.  A proof of it carries the model
    invariant through every node, and that needs the node to be safe ([nsafe]).  [twlS] takes the node's safety as
    a premise of its obligation; the program's own safety proof supplies it (GzM/MTopMF's [tsafe nstep nsafe]).
    So a gz-layer proof here tracks the allocator only, not the file system and its ghost.
    - [twlS_noerr]: [tsafe nstep nsafe t mo] and [twlS B t mo P] give [tsafe nstep node_noerr t mo];
    - [twl_twlS]: every [twl] is a [twlS], so submission 5's driver and allocator specs carry over ([mspecL_LS]);
    - [mspecLS]: [mspecL] over [twlS], with its rules, [mspecLS_pick] for the model's picks and [mspecLS_lift]
      through GzSt's [lift]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Fixpoint twlS {R} (B : Z) (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => nsafe n mo ->
      node_noerr n mo /\ forall rsp mo' evs, nstep n mo rsp mo' evs -> live mo' <= B /\ twlS B (k rsp) mo' P
  | Pick k => forall bs, twlS B (k bs) mo P
  end.

Lemma twlS_mono : forall {R} B (t : itree node R) mo (P P' : R -> Model -> Prop),
  twlS B t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twlS B t mo P'.
Proof.
  intros R B t. induction t as [r|n k IH|k IH]; intros mo P P' H HP; cbn in *.
  - apply HP. exact H.
  - intros Hs. destruct (H Hs) as [Hn H']. split; [exact Hn|].
    intros rsp mo' evs Hst. destruct (H' rsp mo' evs Hst) as [HB Hk]. split; [exact HB|]. eapply IH; eauto.
  - intros bs. eapply IH; eauto.
Qed.

Lemma twlS_bind : forall {A R} B (t : itree node A) (f : A -> itree node R) mo (P : R -> Model -> Prop),
  twlS B t mo (fun a mo1 => twlS B (f a) mo1 P) -> twlS B (ITree.bind node t f) mo P.
Proof.
  intros A R B t. induction t as [r|n k IH|k IH]; intros f mo P H; cbn in *.
  - exact H.
  - intros Hs. destruct (H Hs) as [Hn H']. split; [exact Hn|].
    intros rsp mo' evs Hst. destruct (H' rsp mo' evs Hst) as [HB Hk]. split; [exact HB|]. apply IH. exact Hk.
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma twl_twlS : forall {R} B (t : itree node R) mo P, twl B t mo P -> twlS B t mo P.
Proof.
  intros R B t. induction t as [r|n k IH|k IH]; intros mo P H; cbn in *.
  - exact H.
  - intros _. destruct H as [Hn H]. split; [exact Hn|].
    intros rsp mo' evs Hst. destruct (H rsp mo' evs Hst) as [HB Hk]. split; [exact HB|]. apply IH. exact Hk.
  - intros bs. apply IH. exact (H bs).
Qed.

(** The program's safety supplies each node's: no errno from an mmap / mprotect along the whole tree. *)
Lemma twlS_noerr : forall {R} B (t : itree node R) mo P,
  tsafe nstep nsafe t mo -> twlS B t mo P -> tsafe nstep node_noerr t mo.
Proof.
  intros R B t. induction t as [r|n k IH|k IH]; intros mo P Hs H; cbn in *; [exact I| |].
  - destruct Hs as [Hn Hs]. destruct (H Hn) as [He H']. split; [exact He|].
    intros rsp mo' evs Hst. destruct (H' rsp mo' evs Hst) as [_ Hk]. eapply IH; [exact (Hs rsp mo' evs Hst)| exact Hk].
  - intros bs. eapply IH; [exact (Hs bs)| exact (H bs)].
Qed.

Definition etwlS {A} (B : Z) (t : itree node (exc A)) (mo : Model) (Q : A -> Model -> Prop) : Prop :=
  twlS B t mo (fun r mo1 => match r with Unr => True | Ok a => Q a mo1 end).

Lemma etwlS_mono : forall {A} B (t : itree node (exc A)) mo (Q Q' : A -> Model -> Prop),
  etwlS B t mo Q -> (forall a mo1, Q a mo1 -> Q' a mo1) -> etwlS B t mo Q'.
Proof.
  intros A B t mo Q Q' H HQ. unfold etwlS in *. eapply twlS_mono; [exact H|]. intros [|a] mo1; cbn; auto.
Qed.

Lemma etwlS_ebind : forall {A C} B (t : itree node (exc A)) (f : A -> itree node (exc C)) mo Q,
  etwlS B t mo (fun a mo1 => etwlS B (f a) mo1 Q) -> etwlS B (ebind t f) mo Q.
Proof.
  intros A C B t f mo Q H. unfold etwlS, ebind in *. apply twlS_bind.
  eapply twlS_mono; [exact H|]. intros [|a] mo1 Ha; cbn; [exact I| exact Ha].
Qed.

Section MSpecLS.
Context {St : Type}.
Variable B : Z.

Definition mspecLS {A} (P : assn St) (m : M St A) (Q : A -> assn St) : Prop :=
  forall s mo, P s mo -> etwlS B (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

(** Every [mspecL] (submission 5's driver, stdio and allocator specs) is an [mspecLS]. *)
Lemma mspecL_LS {A} (P : assn St) (m : M St A) (Q : A -> assn St) : mspecL B P m Q -> mspecLS P m Q.
Proof. intros H s mo HP. exact (twl_twlS B _ mo _ (H s mo HP)). Qed.

Lemma mspecLS_ret {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecLS P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspecLS_bind {A C} (m : M St A) (f : A -> M St C) (P : assn St) (Q1 : A -> assn St) (Q : C -> assn St) :
  mspecLS P m Q1 -> (forall a, mspecLS (Q1 a) (f a) Q) -> mspecLS P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind. apply etwlS_ebind.
  eapply etwlS_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn in *. exact (Hf a s1 mo1 H1).
Qed.

Lemma mspecLS_conseq {A} (m : M St A) (P P' : assn St) (Q Q' : A -> assn St) :
  mspecLS P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecLS P' m Q'.
Proof.
  intros Hm HP HQ s mo HP'. eapply etwlS_mono; [exact (Hm s mo (HP _ _ HP'))|]. intros [a s1] mo1; cbn; auto.
Qed.

Lemma mspecLS_pre {A} (m : M St A) (P P' : assn St) (Q : A -> assn St) :
  mspecLS P m Q -> (forall s mo, P' s mo -> P s mo) -> mspecLS P' m Q.
Proof. intros Hm HP. eapply mspecLS_conseq; eauto. Qed.

Lemma mspecLS_post {A} (m : M St A) (P : assn St) (Q Q' : A -> assn St) :
  mspecLS P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecLS P m Q'.
Proof. intros Hm HQ. eapply mspecLS_conseq; eauto. Qed.

Lemma mspecLS_munr {A} (P : assn St) (Q : A -> assn St) : mspecLS P munr Q.
Proof. intros s mo _. exact I. Qed.

Lemma mspecLS_get (P : assn St) : mspecLS P mget (fun s' s mo => s' = s /\ P s mo).
Proof. intros s mo HP. cbn. auto. Qed.

Lemma mspecLS_upd' (P : assn St) (Q : unit -> assn St) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mspecLS P (mupd f) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

(** A system call: its obligations hold under its safety. *)
Lemma mspecLS_sys {A} (n : node) (dec : resp -> option A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> nsafe n mo -> node_noerr n mo) ->
  (forall s mo, P s mo -> nsafe n mo ->
     forall rsp mo' evs, nstep n mo rsp mo' evs -> live mo' <= B /\ forall a, dec rsp = Some a -> Q a s mo') ->
  mspecLS P (msys n dec) Q.
Proof.
  intros Hn H s mo HP. unfold msys, enode. cbn. intros Hs. split; [exact (Hn s mo HP Hs)|]. intros rsp mo' evs Hst.
  destruct (H s mo HP Hs rsp mo' evs Hst) as [HB HQ]. split; [exact HB|].
  destruct (dec rsp) as [a|]; cbn; [apply HQ; reflexivity| exact I].
Qed.

Lemma mspecLS_if {A} (b : bool) (m1 m2 : M St A) (P : assn St) Q :
  (b = true -> mspecLS P m1 Q) -> (b = false -> mspecLS P m2 Q) -> mspecLS P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma mspecLS_exI {A X} (P : X -> assn St) (m : M St A) (Q : A -> assn St) :
  (forall x, mspecLS (P x) m Q) -> mspecLS (fun s mo => exists x, P x s mo) m Q.
Proof. intros H s mo [x HP]. exact (H x s mo HP). Qed.

Lemma mspecLS_pure {A} (P : assn St) (phi : Prop) (m : M St A) (Q : A -> assn St) :
  (phi -> mspecLS P m Q) -> mspecLS (fun s mo => P s mo /\ phi) m Q.
Proof. intros H s mo [HP Hphi]. exact (H Hphi s mo HP). Qed.

Lemma mspecLS_pure_l {A} (P : assn St) (phi : Prop) (m : M St A) (Q : A -> assn St) :
  (phi -> mspecLS P m Q) -> mspecLS (fun s mo => phi /\ P s mo) m Q.
Proof. intros H s mo [Hphi HP]. exact (H Hphi s mo HP). Qed.

Lemma mspecLS_pointwise {A} (P : assn St) (m : M St A) (Q : A -> assn St) :
  (forall s mo, P s mo -> mspecLS (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mspecLS P m Q.
Proof. intros H s mo HP. apply (H s mo HP). auto. Qed.


Lemma mspecLS_seq {A C} (m : M St A) (f : A -> M St C) (P R : assn St) (Q : C -> assn St) :
  mspecLS P m (fun _ => R) -> (forall a, mspecLS R (f a) Q) -> mspecLS P (mbind m f) Q.
Proof. intros Hm Hf. eapply mspecLS_bind; [exact Hm|]. intros a. apply Hf. Qed.

(** The model's picks: every choice. *)
Lemma mspecLS_pick : forall (P : assn St) n,
  mspecLS P (mpick n) (fun bs s mo => P s mo /\ length bs = Z.to_nat n).
Proof. intros P n s mo HP. unfold mpick. cbn. intros bs. split; [exact HP| apply fit_length]. Qed.

(** The whole program: no errno from an mmap / mprotect, given its safety. *)
Lemma mspecLS_program_noerr {A} (P : assn St) (m : M St A) (Q : A -> assn St) s mo :
  mspecLS P m Q -> P s mo ->
  forall {C} (f : A * St -> itree node (exc C)),
  (forall a s' mo', Q a s' mo' -> etwlS B (f (a, s')) mo' (fun _ _ => True)) ->
  tsafe nstep nsafe (ebind (m s) f) mo ->
  tsafe nstep node_noerr (ebind (m s) f) mo.
Proof.
  intros Hm HP C f Hf Hs.
  apply (twlS_noerr B _ mo (fun r mo1 => match r with Unr => True | Ok _ => True end) Hs).
  change (etwlS B (ebind (m s) f) mo (fun _ _ => True)).
  apply etwlS_ebind. eapply etwlS_mono; [exact (Hm s mo HP)|]. intros [a s'] mo' HQ. cbn in HQ. apply Hf. exact HQ.
Qed.

End MSpecLS.

Arguments mspecLS {St} B {A} P m Q.

(*          h1: the Lift section ([mspecL_lift], [mspecLS_lift]) moved to MgLB/LBLiftS, so this logic does
   not import GzInst/GzSt and MgLB/LBReadB can state the driver's read in it. *)
