(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/Spec/MSafe.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 88 of its 140 lines of code are new or changed and 129 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzM/MSafeFO.v of this fuzz target, with its module paths changed. *)
(** * GzM.MSafeFO — the source's model safety ([Spec.MSafe]) at forced_only

    gzio's rows are graded at [Run.forced_only_cfg], whose node relation is GzH/GzioNodesFO's [nstep_fo]
    ([nstep] less the injected refusals the state does not force).  The harness's model needs it: under [nstep]
    mkstemp's open may answer an injected errno and leave a pre-existing file unread-safe (GzSt's open guard).  So
    the model side's top statements are at [nstep_fo]:
    - [twf_fo] / [etwf_fo] / [mspec_fo]: MSafe's [twf] / [etwf] / [mspec] over [nstep_fo];
    - [mspec_fo_of]: every [mspec] (over [nstep]) is an [mspec_fo] ([nstep_fo] is a sub-relation of [nstep]), so the
      file actions', the allocator's and the driver's specs carry over unchanged;
    - MSafe's rules again ([mspec_fo_ret] .. [mspec_fo_sys]) and [mspec_fo_program]: leaves unreachable and
      [tsafe] at [nstep_fo]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodesFO.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Fixpoint twf_fo {R} (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => nsafe n mo /\ forall rsp mo' evs, nstep_fo n mo rsp mo' evs -> twf_fo (k rsp) mo' P
  | Pick k => forall bs, twf_fo (k bs) mo P
  end.

Lemma twf_fo_of : forall {R} (t : itree node R) mo P, twf t mo P -> twf_fo t mo P.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn in *.
  - exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH.
    exact (Hk _ _ _ (nstep_fo_sub _ _ _ _ _ Hst)).
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma twf_fo_mono : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twf_fo t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twf_fo t mo P'.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P P' H HP; cbn in *.
  - apply HP. exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH; eauto.
  - intros bs. eapply IH; eauto.
Qed.

Lemma twf_fo_bind : forall {A B} (t : itree node A) (f : A -> itree node B) mo (P : B -> Model -> Prop),
  twf_fo t mo (fun a mo1 => twf_fo (f a) mo1 P) -> twf_fo (ITree.bind node t f) mo P.
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f mo P H; cbn in *.
  - exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. eapply Hk; eauto.
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma twf_fo_tsafe : forall {R} (t : itree node R) mo P, twf_fo t mo P -> tsafe nstep_fo nsafe t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn in *; [exact I| |].
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH. eapply Hk; eauto.
  - intros bs. eapply IH. exact (H bs).
Qed.

Lemma twf_fo_tpath : forall {R} (t : itree node R) mo P tr r mo',
  twf_fo t mo P -> tpath nstep_fo t mo tr r mo' -> P r mo'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo P tr r mo' H Hp; cbn in *.
  - destruct Hp as (<- & -> & ->). exact H.
  - destruct H as [_ Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & _).
    eapply IH; [eapply Hk; exact Hst| exact Hp].
  - destruct Hp as [bs Hp]. eapply IH; [exact (H bs)| exact Hp].
Qed.

Definition etwf_fo {A} (t : itree node (exc A)) (mo : Model) (Q : A -> Model -> Prop) : Prop :=
  twf_fo t mo (fun r mo1 => match r with Unr => False | Ok a => Q a mo1 end).

Lemma etwf_fo_mono : forall {A} (t : itree node (exc A)) mo (Q Q' : A -> Model -> Prop),
  etwf_fo t mo Q -> (forall a mo1, Q a mo1 -> Q' a mo1) -> etwf_fo t mo Q'.
Proof.
  intros A t mo Q Q' H HQ. unfold etwf_fo in *. eapply twf_fo_mono; [exact H|].
  intros [|a] mo1; cbn; auto.
Qed.

Lemma etwf_fo_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo Q,
  etwf_fo t mo (fun a mo1 => etwf_fo (f a) mo1 Q) -> etwf_fo (ebind t f) mo Q.
Proof.
  intros A B t f mo Q H. unfold etwf_fo, ebind in *. apply twf_fo_bind.
  eapply twf_fo_mono; [exact H|]. intros [|a] mo1 Ha; cbn; [destruct Ha| exact Ha].
Qed.

Lemma etwf_fo_leaves : forall {A} (t : itree node (exc A)) mo,
  etwf_fo t mo (fun _ _ => False) -> leaves_unreachable_m nstep_fo t mo /\ tsafe nstep_fo nsafe t mo.
Proof.
  intros A t mo H. split.
  - intros tr r mo' Hp. pose proof (twf_fo_tpath t mo _ tr r mo' H Hp) as HP. destruct r; exact HP.
  - eapply twf_fo_tsafe. exact H.
Qed.

Section MSpecFO.
Context {St : Type}.

Definition mspec_fo {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) : Prop :=
  forall s mo, P s mo -> etwf_fo (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

(** Every spec over [nstep] holds over [nstep_fo]. *)
Lemma mspec_fo_of {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) : mspec P m Q -> mspec_fo P m Q.
Proof. intros H s mo HP. unfold etwf_fo. apply twf_fo_of. exact (H s mo HP). Qed.

Lemma mspec_fo_ret {A} (a : A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspec_fo P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspec_fo_bind {A B} (m : M St A) (f : A -> M St B) (P : @assn St) (Q1 : A -> @assn St) (Q : B -> @assn St) :
  mspec_fo P m Q1 -> (forall a, mspec_fo (Q1 a) (f a) Q) -> mspec_fo P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind. apply etwf_fo_ebind.
  eapply etwf_fo_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn in *. exact (Hf a s1 mo1 H1).
Qed.

Lemma mspec_fo_conseq {A} (m : M St A) (P P' : @assn St) (Q Q' : A -> @assn St) :
  mspec_fo P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspec_fo P' m Q'.
Proof.
  intros Hm HP HQ s mo HP'. eapply etwf_fo_mono; [exact (Hm s mo (HP _ _ HP'))|].
  intros [a s1] mo1; cbn; auto.
Qed.

Lemma mspec_fo_pre {A} (m : M St A) (P P' : @assn St) (Q : A -> @assn St) :
  mspec_fo P m Q -> (forall s mo, P' s mo -> P s mo) -> mspec_fo P' m Q.
Proof. intros Hm HP. eapply mspec_fo_conseq; eauto. Qed.

Lemma mspec_fo_post {A} (m : M St A) (P : @assn St) (Q Q' : A -> @assn St) :
  mspec_fo P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspec_fo P m Q'.
Proof. intros Hm HQ. eapply mspec_fo_conseq; eauto. Qed.

Lemma mspec_fo_seq {A B} (m : M St A) (f : A -> M St B) (P R : @assn St) (Q : B -> @assn St) :
  mspec_fo P m (fun _ => R) -> (forall a, mspec_fo R (f a) Q) -> mspec_fo P (mbind m f) Q.
Proof. intros Hm Hf. eapply mspec_fo_bind; [exact Hm|]. intros a. apply Hf. Qed.

Lemma mspec_fo_if {A} (b : bool) (m1 m2 : M St A) (P : @assn St) Q :
  (b = true -> mspec_fo P m1 Q) -> (b = false -> mspec_fo P m2 Q) -> mspec_fo P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma mspec_fo_pure {A} (P : @assn St) (phi : Prop) (m : M St A) (Q : A -> @assn St) :
  (phi -> mspec_fo P m Q) -> mspec_fo (fun s mo => P s mo /\ phi) m Q.
Proof. intros H s mo [HP Hphi]. exact (H Hphi s mo HP). Qed.

Lemma mspec_fo_exI {A X} (P : X -> @assn St) (m : M St A) (Q : A -> @assn St) :
  (forall x, mspec_fo (P x) m Q) -> mspec_fo (fun s mo => exists x, P x s mo) m Q.
Proof. intros H s mo [x HP]. exact (H x s mo HP). Qed.

Lemma mspec_fo_pointwise {A} (P : @assn St) (m : M St A) (Q : A -> @assn St) :
  (forall s mo, P s mo -> mspec_fo (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mspec_fo P m Q.
Proof. intros H s mo HP. apply (H s mo HP). auto. Qed.

Lemma mspec_fo_get (P : @assn St) : mspec_fo P mget (fun s' s mo => s' = s /\ P s mo).
Proof. intros s mo HP. cbn. auto. Qed.

Lemma mspec_fo_upd' (P : @assn St) (Q : unit -> @assn St) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mspec_fo P (mupd f) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

(** A node at forced_only: safe, and each answer [nstep_fo] admits decodes. *)
Lemma mspec_fo_sys {A} (n : node) (dec : resp -> option A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo ->
     nsafe n mo /\
     forall rsp mo' evs, nstep_fo n mo rsp mo' evs -> exists a, dec rsp = Some a /\ Q a s mo') ->
  mspec_fo P (msys n dec) Q.
Proof.
  intros H s mo HP. destruct (H s mo HP) as [Hs Hk]. unfold msys. cbn. split; [exact Hs|].
  intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (a & -> & HQ). exact HQ.
Qed.

Lemma mspec_fo_program {A} (P : @assn St) (m : M St A) s mo :
  mspec_fo P m (fun _ _ _ => False) -> P s mo ->
  forall {B} (f : A * St -> itree node (exc B)),
  leaves_unreachable_m nstep_fo (ebind (m s) f) mo /\ tsafe nstep_fo nsafe (ebind (m s) f) mo.
Proof.
  intros Hm HP B f. apply etwf_fo_leaves. apply etwf_fo_ebind.
  eapply etwf_fo_mono; [exact (Hm s mo HP)|]. intros [a s'] mo' [].
Qed.

End MSpecFO.

Arguments mspec_fo {St A} P m Q.
