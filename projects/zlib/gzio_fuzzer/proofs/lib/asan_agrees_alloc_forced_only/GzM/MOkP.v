(* SPDX-License-Identifier: MIT *)
(** * GzM.MOkP — a logic of Ok paths over a node relation, for (A1)'s uniqueness lemma

    [ospec ns P m Q]: every path of [m] at the node relation [ns] from a state in [P] that ends [Ok (a, s')]
    ends in [Q a s'].  Unlike [Spec.MSafe.mspec] it asks nothing of the paths that end [Unr] and no node
    safety, so a guard that answers [munr] costs nothing; it is the form GzM/MUniqP's characterizations take
    ("every NULL-free Ok path of the call ends with this result and this handle").
    - the rules: [ospec_ret] .. [ospec_pick], [ospec_bind], [ospec_conseq], [ospec_conj];
    - [ospec_of_mspec] / [ospec_of_mspec_fo]: a model-side [mspec] (over [nstep]) or [mspec_fo] (over [nstep_fo])
      is an [ospec] at any [ns] inside its relation, so the D rows' posts come with every characterization. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MSafeFO.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

(** A path at a relation is a path at every larger one. *)
Lemma tpath_rel_sub : forall (ns ns' : node -> Model -> resp -> Model -> list event -> Prop),
  (forall n mo rsp mo' evs, ns n mo rsp mo' evs -> ns' n mo rsp mo' evs) ->
  forall {R} (t : itree node R) mo tr r mo', tpath ns t mo tr r mo' -> tpath ns' t mo tr r mo'.
Proof.
  intros ns ns' Hsub R t. induction t as [r0|n k IH|k IH]; intros mo tr r mo' H; cbn [tpath] in H |- *.
  - exact H.
  - destruct H as (rsp & mo1 & evs & tr' & Hst & Hp & ->).
    exists rsp, mo1, evs, tr'. split; [exact (Hsub _ _ _ _ _ Hst)|]. split; [exact (IH _ _ _ _ _ Hp)| reflexivity].
  - destruct H as [bs Hp]. exists bs. exact (IH _ _ _ _ _ Hp).
Qed.

Section OkP.
Context {St : Type}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

Definition ospec {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) : Prop :=
  forall s mo tr a s' mo', P s mo -> tpath ns (m s) mo tr (Ok (a, s')) mo' -> Q a s' mo'.

Lemma ospec_ret {A} (a : A) (P : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) :
  (forall s mo, P s mo -> Q a s mo) -> ospec P (mret a) Q.
Proof.
  intros H s mo tr a' s' mo' HP Hp. cbn in Hp. destruct Hp as (E & -> & ->). injection E as <- <-. exact (H s mo HP).
Qed.

Lemma ospec_unr {A} (P : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) : ospec P munr Q.
Proof. intros s mo tr a s' mo' _ Hp. cbn in Hp. destruct Hp as (E & _). discriminate E. Qed.

Lemma ospec_bind {A B} (m : M St A) (f : A -> M St B) (P : St -> Model -> Prop) (Q1 : A -> St -> Model -> Prop)
    (Q : B -> St -> Model -> Prop) :
  ospec P m Q1 -> (forall a, ospec (Q1 a) (f a) Q) -> ospec P (mbind m f) Q.
Proof.
  intros Hm Hf s mo tr b s' mo' HP Hp. unfold mbind in Hp. apply tpath_ebind in Hp.
  destruct Hp as [[_ E]|(tr1 & [a1 s1] & mo1 & tr2 & H1 & H2 & _)]; [discriminate E|].
  exact (Hf a1 s1 mo1 tr2 b s' mo' (Hm s mo tr1 a1 s1 mo1 HP H1) H2).
Qed.

Lemma ospec_conseq {A} (m : M St A) (P P' : St -> Model -> Prop) (Q Q' : A -> St -> Model -> Prop) :
  ospec P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> ospec P' m Q'.
Proof. intros Hm HP HQ s mo tr a s' mo' HP' Hp. exact (HQ _ _ _ (Hm s mo tr a s' mo' (HP _ _ HP') Hp)). Qed.

Lemma ospec_pre {A} (m : M St A) (P P' : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) :
  ospec P m Q -> (forall s mo, P' s mo -> P s mo) -> ospec P' m Q.
Proof. intros Hm HP. eapply ospec_conseq; eauto. Qed.

Lemma ospec_post {A} (m : M St A) (P : St -> Model -> Prop) (Q Q' : A -> St -> Model -> Prop) :
  ospec P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> ospec P m Q'.
Proof. intros Hm HQ. eapply ospec_conseq; eauto. Qed.

(** Two characterizations of the same call, from the same states, hold together. *)
Lemma ospec_conj {A} (m : M St A) (P : St -> Model -> Prop) (Q1 Q2 : A -> St -> Model -> Prop) :
  ospec P m Q1 -> ospec P m Q2 -> ospec P m (fun a s mo => Q1 a s mo /\ Q2 a s mo).
Proof. intros H1 H2 s mo tr a s' mo' HP Hp. split; [exact (H1 _ _ _ _ _ _ HP Hp)| exact (H2 _ _ _ _ _ _ HP Hp)]. Qed.

Lemma ospec_exI {A X} (P : X -> St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  (forall x, ospec (P x) m Q) -> ospec (fun s mo => exists x, P x s mo) m Q.
Proof. intros H s mo tr a s' mo' [x HP] Hp. exact (H x s mo tr a s' mo' HP Hp). Qed.

Lemma ospec_pure {A} (P : St -> Model -> Prop) (phi : Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  (phi -> ospec P m Q) -> ospec (fun s mo => P s mo /\ phi) m Q.
Proof. intros H s mo tr a s' mo' [HP Hphi] Hp. exact (H Hphi s mo tr a s' mo' HP Hp). Qed.

(** Fix the start state, to case on it. *)
Lemma ospec_pointwise {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  (forall s mo, P s mo -> ospec (fun s' mo' => s' = s /\ mo' = mo) m Q) -> ospec P m Q.
Proof. intros H s mo tr a s' mo' HP Hp. exact (H s mo HP s mo tr a s' mo' (conj eq_refl eq_refl) Hp). Qed.

Lemma ospec_get (P : St -> Model -> Prop) : ospec P mget (fun s' s mo => s' = s /\ P s mo).
Proof.
  intros s mo tr a s' mo' HP Hp. cbn in Hp. destruct Hp as (E & -> & ->). injection E as <- <-.
  split; [reflexivity| exact HP].
Qed.

Lemma ospec_put (P : St -> Model -> Prop) (Q : unit -> St -> Model -> Prop) (s1 : St) :
  (forall s mo, P s mo -> Q tt s1 mo) -> ospec P (mput s1) Q.
Proof.
  intros H s mo tr a s' mo' HP Hp. cbn in Hp. destruct Hp as (E & -> & ->). injection E as <- <-. exact (H s mo HP).
Qed.

Lemma ospec_upd (P : St -> Model -> Prop) (Q : unit -> St -> Model -> Prop) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> ospec P (mupd f) Q.
Proof.
  intros H s mo tr a s' mo' HP Hp. cbn in Hp. destruct Hp as (E & -> & ->). injection E as <- <-. exact (H s mo HP).
Qed.

(** A node: every answer of [ns] that decodes. *)
Lemma ospec_sys {A} (n : node) (dec : resp -> option A) (P : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) :
  (forall s mo rsp mo' evs a, P s mo -> ns n mo rsp mo' evs -> dec rsp = Some a -> Q a s mo') ->
  ospec P (msys n dec) Q.
Proof.
  intros H s mo tr a s' mo' HP Hp. unfold msys in Hp. apply tpath_enode in Hp. destruct Hp as (rsp & Hst & E).
  destruct (dec rsp) as [a1|] eqn:Ed; cbn in E; [|discriminate E]. injection E as E1 E2. subst a s'.
  exact (H s mo rsp mo' tr a1 HP Hst Ed).
Qed.

(** A pick: every choice. *)
Lemma ospec_pick (n : Z) (P : St -> Model -> Prop) (Q : list Z -> St -> Model -> Prop) :
  (forall s mo bs, P s mo -> Q (fit n bs) s mo) -> ospec P (mpick n) Q.
Proof.
  intros H s mo tr a s' mo' HP Hp. cbn in Hp. destruct Hp as (bs & E & -> & ->). injection E as <- <-.
  exact (H s mo bs HP).
Qed.

Lemma ospec_if {A} (b : bool) (m1 m2 : M St A) (P : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) :
  (b = true -> ospec P m1 Q) -> (b = false -> ospec P m2 Q) -> ospec P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

(** The D rows' posts: a spec over [nstep] or [nstep_fo] holds on every Ok path at a relation inside it. *)
Lemma ospec_of_mspec {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  (forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs) ->
  mspec P m Q -> ospec P m Q.
Proof.
  intros Hsub Hm s mo tr a s' mo' HP Hp.
  exact (twf_tpath (m s) mo _ tr (Ok (a, s')) mo' (Hm s mo HP) (tpath_rel_sub ns nstep Hsub _ _ _ _ _ Hp)).
Qed.

Lemma ospec_of_mspec_fo {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  (forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep_fo n mo rsp mo' evs) ->
  mspec_fo P m Q -> ospec P m Q.
Proof.
  intros Hsub Hm s mo tr a s' mo' HP Hp.
  exact (twf_fo_tpath (m s) mo _ tr (Ok (a, s')) mo' (Hm s mo HP) (tpath_rel_sub ns nstep_fo Hsub _ _ _ _ _ Hp)).
Qed.

Lemma ospec_true {A} (P : St -> Model -> Prop) (m : M St A) : ospec P m (fun _ _ _ => True).
Proof. intros s mo tr a s' mo' _ _. exact I. Qed.

(* ------------------------------------------------------------------------- *)
(* Pure posts                                                                *)
(* ------------------------------------------------------------------------- *)

(** [pspec m F]: from any state, every Ok result satisfies [F] (a post that reads no state, as the handle's
    control fields in the characterizations). *)
Definition pspec {A} (m : M St A) (F : A -> Prop) : Prop := ospec (fun _ _ => True) m (fun a _ _ => F a).

Lemma pspec_ospec {A} (m : M St A) (F : A -> Prop) (P : St -> Model -> Prop) :
  pspec m F -> ospec P m (fun a _ _ => F a).
Proof. intros H. eapply ospec_pre; [exact H|]. intros; exact I. Qed.

Lemma pspec_ret {A} (a : A) (F : A -> Prop) : F a -> pspec (mret a) F.
Proof. intros H. apply ospec_ret. intros; exact H. Qed.

Lemma pspec_unr {A} (F : A -> Prop) : pspec munr F.
Proof. apply ospec_unr. Qed.

Lemma pspec_bind {A B} (m : M St A) (f : A -> M St B) (F1 : A -> Prop) (F : B -> Prop) :
  pspec m F1 -> (forall a, F1 a -> pspec (f a) F) -> pspec (mbind m f) F.
Proof.
  intros Hm Hf. eapply ospec_bind; [exact Hm|]. intros a s mo tr b s' mo' H1 Hp.
  exact (Hf a H1 s mo tr b s' mo' I Hp).
Qed.

Lemma pspec_mono {A} (m : M St A) (F F' : A -> Prop) : pspec m F -> (forall a, F a -> F' a) -> pspec m F'.
Proof. intros Hm HF. eapply ospec_post; [exact Hm|]. intros a s mo H. exact (HF a H). Qed.

Lemma pspec_conj {A} (m : M St A) (F1 F2 : A -> Prop) : pspec m F1 -> pspec m F2 -> pspec m (fun a => F1 a /\ F2 a).
Proof. intros H1 H2. exact (ospec_conj m _ _ _ H1 H2). Qed.

Lemma pspec_true {A} (m : M St A) : pspec m (fun _ => True).
Proof. apply ospec_true. Qed.

Lemma pspec_pick (n : Z) (F : list Z -> Prop) : (forall bs, F (fit n bs)) -> pspec (mpick n) F.
Proof. intros H. apply ospec_pick. intros; apply H. Qed.

Lemma pspec_upd (f : St -> St) (F : unit -> Prop) : F tt -> pspec (mupd f) F.
Proof. intros H. apply ospec_upd. intros; exact H. Qed.

Lemma pspec_get_bind {B} (k : St -> M St B) (F : B -> Prop) : (forall s, pspec (k s) F) -> pspec (mbind mget k) F.
Proof. intros H. eapply pspec_bind; [apply pspec_true|]. intros s _. apply H. Qed.

Lemma pspec_sys {A} (n : node) (dec : resp -> option A) (F : A -> Prop) :
  (forall rsp a, dec rsp = Some a -> F a) -> pspec (msys n dec) F.
Proof. intros H. apply ospec_sys. intros s mo rsp mo' evs a _ _ Ha. exact (H rsp a Ha). Qed.

End OkP.

Arguments ospec {St} ns {A} P m Q.
Arguments pspec {St} ns {A} m F.
