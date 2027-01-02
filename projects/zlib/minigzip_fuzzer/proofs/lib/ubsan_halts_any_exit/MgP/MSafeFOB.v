(** * MgP.MSafeFOB — GzM/MSafeFO over        's [nstep_fo_b] (            , 2026-11-03; HMODELB, TL 19:39Z item 1)

    [nstep_fo_b] (       's GzH/GzioNodesFOB) is [nstep_fo] less the steps of a node whose own allocation request
    the budget refuses.  This file is GzM/MSafeFO with that relation, rule for rule, plus:
    - [mspec_fob_of_fo]: every [mspec_fo] fact is an [mspec_fob] fact ([nstep_fo_b] is a sub-relation of
      [nstep_fo]); [mspec_fob_of]: so is every [mspec] fact;
    - partial facts ([twp_fob], [mpart_fob]: every [nstep_fo_b] path's [Ok] leaf, no safety) and [mspec_fob_part];
      [mpart_fob_of_fo].
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes MustExitTreeFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MSafeFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgTdF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Lemma nstep_fo_b_fo : forall n mo rsp mo' evs, nstep_fo_b n mo rsp mo' evs -> nstep_fo n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs [H _]. exact H. Qed.

Fixpoint twf_fob {R} (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => nsafe n mo /\ forall rsp mo' evs, nstep_fo_b n mo rsp mo' evs -> twf_fob (k rsp) mo' P
  | Pick k => forall bs, twf_fob (k bs) mo P
  end.

Lemma twf_fob_of_fo : forall {R} (t : itree node R) mo P, twf_fo t mo P -> twf_fob t mo P.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn in *.
  - exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH.
    exact (Hk _ _ _ (nstep_fo_b_fo _ _ _ _ _ Hst)).
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma twf_fob_mono : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twf_fob t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twf_fob t mo P'.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P P' H HP; cbn in *.
  - apply HP. exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH; eauto.
  - intros bs. eapply IH; eauto.
Qed.

Lemma twf_fob_bind : forall {A B} (t : itree node A) (f : A -> itree node B) mo (P : B -> Model -> Prop),
  twf_fob t mo (fun a mo1 => twf_fob (f a) mo1 P) -> twf_fob (ITree.bind node t f) mo P.
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f mo P H; cbn in *.
  - exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. eapply Hk; eauto.
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma twf_fob_tsafe : forall {R} (t : itree node R) mo P, twf_fob t mo P -> tsafe nstep_fo_b nsafe t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn in *; [exact I| |].
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH. eapply Hk; eauto.
  - intros bs. eapply IH. exact (H bs).
Qed.

Lemma twf_fob_tpath : forall {R} (t : itree node R) mo P tr r mo',
  twf_fob t mo P -> tpath nstep_fo_b t mo tr r mo' -> P r mo'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo P tr r mo' H Hp; cbn in *.
  - destruct Hp as (<- & -> & ->). exact H.
  - destruct H as [_ Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & _).
    eapply IH; [eapply Hk; exact Hst| exact Hp].
  - destruct Hp as [bs Hp]. eapply IH; [exact (H bs)| exact Hp].
Qed.

Definition etwf_fob {A} (t : itree node (exc A)) (mo : Model) (Q : A -> Model -> Prop) : Prop :=
  twf_fob t mo (fun r mo1 => match r with Unr => False | Ok a => Q a mo1 end).

Lemma etwf_fob_mono : forall {A} (t : itree node (exc A)) mo (Q Q' : A -> Model -> Prop),
  etwf_fob t mo Q -> (forall a mo1, Q a mo1 -> Q' a mo1) -> etwf_fob t mo Q'.
Proof.
  intros A t mo Q Q' H HQ. unfold etwf_fob in *. eapply twf_fob_mono; [exact H|].
  intros [|a] mo1; cbn; auto.
Qed.

Lemma etwf_fob_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo Q,
  etwf_fob t mo (fun a mo1 => etwf_fob (f a) mo1 Q) -> etwf_fob (ebind t f) mo Q.
Proof.
  intros A B t f mo Q H. unfold etwf_fob, ebind in *. apply twf_fob_bind.
  eapply twf_fob_mono; [exact H|]. intros [|a] mo1 Ha; cbn; [destruct Ha| exact Ha].
Qed.

Lemma etwf_fob_leaves : forall {A} (t : itree node (exc A)) mo,
  etwf_fob t mo (fun _ _ => False) -> leaves_unreachable_m nstep_fo_b t mo /\ tsafe nstep_fo_b nsafe t mo.
Proof.
  intros A t mo H. split.
  - intros tr r mo' Hp. pose proof (twf_fob_tpath t mo _ tr r mo' H Hp) as HP. destruct r; exact HP.
  - eapply twf_fob_tsafe. exact H.
Qed.

(** ** Partial facts over [nstep_fo_b] *)

Fixpoint twp_fob {R} (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => forall rsp mo' evs, nstep_fo_b n mo rsp mo' evs -> twp_fob (k rsp) mo' P
  | Pick k => forall bs, twp_fob (k bs) mo P
  end.

Lemma twp_fob_of_fo : forall {R} (t : itree node R) mo P, twp_fo t mo P -> twp_fob t mo P.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn in *.
  - exact H.
  - intros rsp mo' evs Hst. apply IH. exact (H _ _ _ (nstep_fo_b_fo _ _ _ _ _ Hst)).
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma twp_fob_mono : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twp_fob t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twp_fob t mo P'.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P P' H HP; cbn in *.
  - apply HP. exact H.
  - intros rsp mo' evs Hst. eapply IH; [exact (H rsp mo' evs Hst)| exact HP].
  - intros bs. eapply IH; [exact (H bs)| exact HP].
Qed.

Lemma twp_fob_bind : forall {A B} (t : itree node A) (f : A -> itree node B) mo (P : B -> Model -> Prop),
  twp_fob t mo (fun a mo1 => twp_fob (f a) mo1 P) -> twp_fob (ITree.bind node t f) mo P.
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f mo P H; cbn in *.
  - exact H.
  - intros rsp mo' evs Hst. apply IH. exact (H rsp mo' evs Hst).
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma twf_twp_fob : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twf_fob t mo P -> twp_fob t mo P' -> twf_fob t mo (fun r mo1 => P r mo1 /\ P' r mo1).
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P P' H H'; cbn in *.
  - exact (conj H H').
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH; [exact (Hk rsp mo' evs Hst)| exact (H' rsp mo' evs Hst)].
  - intros bs. apply IH; [exact (H bs)| exact (H' bs)].
Qed.

Lemma twp_fob_true : forall {R} (t : itree node R) mo (P : R -> Model -> Prop), (forall r mo1, P r mo1) -> twp_fob t mo P.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn.
  - apply H.
  - intros rsp mo' evs _. apply IH. exact H.
  - intros bs. apply IH. exact H.
Qed.

Section MSpecFOB.
Context {St : Type}.

Definition mspec_fob {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) : Prop :=
  forall s mo, P s mo -> etwf_fob (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

Lemma mspec_fob_of_fo {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) : mspec_fo P m Q -> mspec_fob P m Q.
Proof. intros H s mo HP. unfold etwf_fob. apply twf_fob_of_fo. exact (H s mo HP). Qed.

Lemma mspec_fob_of {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) : mspec P m Q -> mspec_fob P m Q.
Proof. intros H. apply mspec_fob_of_fo, mspec_fo_of. exact H. Qed.

Lemma mspec_fob_ret {A} (a : A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspec_fob P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspec_fob_bind {A B} (m : M St A) (f : A -> M St B) (P : @assn St) (Q1 : A -> @assn St) (Q : B -> @assn St) :
  mspec_fob P m Q1 -> (forall a, mspec_fob (Q1 a) (f a) Q) -> mspec_fob P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind. apply etwf_fob_ebind.
  eapply etwf_fob_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn in *. exact (Hf a s1 mo1 H1).
Qed.

Lemma mspec_fob_conseq {A} (m : M St A) (P P' : @assn St) (Q Q' : A -> @assn St) :
  mspec_fob P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspec_fob P' m Q'.
Proof.
  intros Hm HP HQ s mo HP'. eapply etwf_fob_mono; [exact (Hm s mo (HP _ _ HP'))|].
  intros [a s1] mo1; cbn; auto.
Qed.

Lemma mspec_fob_pre {A} (m : M St A) (P P' : @assn St) (Q : A -> @assn St) :
  mspec_fob P m Q -> (forall s mo, P' s mo -> P s mo) -> mspec_fob P' m Q.
Proof. intros Hm HP. eapply mspec_fob_conseq; eauto. Qed.

Lemma mspec_fob_post {A} (m : M St A) (P : @assn St) (Q Q' : A -> @assn St) :
  mspec_fob P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspec_fob P m Q'.
Proof. intros Hm HQ. eapply mspec_fob_conseq; eauto. Qed.

Lemma mspec_fob_seq {A B} (m : M St A) (f : A -> M St B) (P R : @assn St) (Q : B -> @assn St) :
  mspec_fob P m (fun _ => R) -> (forall a, mspec_fob R (f a) Q) -> mspec_fob P (mbind m f) Q.
Proof. intros Hm Hf. eapply mspec_fob_bind; [exact Hm|]. intros a. apply Hf. Qed.

Lemma mspec_fob_if {A} (b : bool) (m1 m2 : M St A) (P : @assn St) Q :
  (b = true -> mspec_fob P m1 Q) -> (b = false -> mspec_fob P m2 Q) -> mspec_fob P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma mspec_fob_pure {A} (P : @assn St) (phi : Prop) (m : M St A) (Q : A -> @assn St) :
  (phi -> mspec_fob P m Q) -> mspec_fob (fun s mo => P s mo /\ phi) m Q.
Proof. intros H s mo [HP Hphi]. exact (H Hphi s mo HP). Qed.

Lemma mspec_fob_exI {A X} (P : X -> @assn St) (m : M St A) (Q : A -> @assn St) :
  (forall x, mspec_fob (P x) m Q) -> mspec_fob (fun s mo => exists x, P x s mo) m Q.
Proof. intros H s mo [x HP]. exact (H x s mo HP). Qed.

Lemma mspec_fob_pointwise {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) :
  (forall s mo, P s mo -> mspec_fob (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mspec_fob P m Q.
Proof. intros H s mo HP. apply (H s mo HP). auto. Qed.

Lemma mspec_fob_get (P : @assn St) : mspec_fob P mget (fun s' s mo => s' = s /\ P s mo).
Proof. intros s mo HP. cbn. auto. Qed.

Lemma mspec_fob_upd' (P : @assn St) (Q : unit -> @assn St) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mspec_fob P (mupd f) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspec_fob_sys {A} (n : node) (dec : resp -> option A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo ->
     nsafe n mo /\
     forall rsp mo' evs, nstep_fo_b n mo rsp mo' evs -> exists a, dec rsp = Some a /\ Q a s mo') ->
  mspec_fob P (msys n dec) Q.
Proof.
  intros H s mo HP. destruct (H s mo HP) as [Hs Hk]. unfold msys. cbn. split; [exact Hs|].
  intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (a & -> & HQ). exact HQ.
Qed.

Lemma mspec_fob_program {A} (P : @assn St) (m : M St A) s mo :
  mspec_fob P m (fun _ _ _ => False) -> P s mo ->
  forall {B} (f : A * St -> itree node (exc B)),
  leaves_unreachable_m nstep_fo_b (ebind (m s) f) mo /\ tsafe nstep_fo_b nsafe (ebind (m s) f) mo.
Proof.
  intros Hm HP B f. apply etwf_fob_leaves. apply etwf_fob_ebind.
  eapply etwf_fob_mono; [exact (Hm s mo HP)|]. intros [a s'] mo' [].
Qed.

(** Partial facts. *)
Definition mpart_fob {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) : Prop :=
  forall s mo, P s mo -> twp_fob (m s) mo (fun r mo' => match r with Unr => True | Ok p => Q (fst p) (snd p) mo' end).

Lemma mpart_fob_of_fo {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) : mpart_fo P m Q -> mpart_fob P m Q.
Proof. intros H s mo HP. apply twp_fob_of_fo. exact (H s mo HP). Qed.

Lemma mpart_fob_ret {A} (a : A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mpart_fob P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mpart_fob_bind {A B} (m : M St A) (f : A -> M St B) (P : @assn St) (Q1 : A -> @assn St) (Q : B -> @assn St) :
  mpart_fob P m Q1 -> (forall a, mpart_fob (Q1 a) (f a) Q) -> mpart_fob P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind, ebind. apply twp_fob_bind.
  eapply twp_fob_mono; [exact (Hm s mo HP)|]. intros [|[a s1]] mo1 H1; cbn in *; [exact I| exact (Hf a s1 mo1 H1)].
Qed.

Lemma mpart_fob_conseq {A} (m : M St A) (P P' : @assn St) (Q Q' : A -> @assn St) :
  mpart_fob P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mpart_fob P' m Q'.
Proof.
  intros Hm HP HQ s mo HP'. eapply twp_fob_mono; [exact (Hm s mo (HP _ _ HP'))|].
  intros [|[a s1]] mo1; cbn; auto.
Qed.

Lemma mpart_fob_pointwise {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) :
  (forall s mo, P s mo -> mpart_fob (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mpart_fob P m Q.
Proof. intros H s mo HP. apply (H s mo HP). auto. Qed.

Lemma mpart_fob_any {A} (P : @assn St) (m : M St A) : mpart_fob P m (fun _ _ _ => True).
Proof. intros s mo _. apply twp_fob_true. intros [|[a s1]] mo1; exact I. Qed.

Lemma mpart_fob_false {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) :
  (forall s mo, P s mo -> False) -> mpart_fob P m Q.
Proof. intros H s mo HP. destruct (H s mo HP). Qed.

Lemma mspec_fob_part {A} (P : @assn St) (m : M St A) (Q Q' : A -> @assn St) :
  mspec_fob P m Q -> mpart_fob P m Q' -> mspec_fob P m (fun a s mo => Q a s mo /\ Q' a s mo).
Proof.
  intros H H' s mo HP. unfold etwf_fob. eapply twf_fob_mono; [exact (twf_twp_fob _ _ _ _ (H s mo HP) (H' s mo HP))|].
  intros [|[a s1]] mo1; cbn; [intros [[] _]| intros [H1 H2]; exact (conj H1 H2)].
Qed.

End MSpecFOB.

Arguments mspec_fob {St A} P m Q.
Arguments mpart_fob {St A} P m Q.
