(** * MgEq.MgPDW — gzio's word logic (GzEq/PDW) with errno words (       , 2026-11-03; S4)

    GzEq/PDW (learnings-courier, 2026-10-21;             's wt copy, l.28-205), with the bool word replaced by
    MgEq/MgEqStmt's [rword] and the refusal bit by the letter: [wbit n mo w rsp] is [rmatch n mo rsp (hd None w)] at a
    refusable node, [True] elsewhere.  Everything else is PDW's text:
    - [Pn ne]: the node facts a step may assume (node safe, [ne], lps's model invariant, not halted);
    - [twfW X t mo w tr P]: every exit along a path that follows [w] ends in [X], every leaf [Ok a] satisfies [P a];
      [twfW_wtexit]: a whole run of a [tsafe] tree that follows [w] ends in [X];
    - [mspecW]: the Hoare logic (ret, bind, seq, consequence, munr, get, upd, if, pure, pointwise, loop, sys, pick);
    - [wtraceE_wtexit]: MgWordRun's whole runs are [wtexit] runs of a tree whose leaves the model cannot reach. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgWordRun.
Import ListNotations.
Import ITree.Exc.

Section Word.
Variable ne : node -> Model -> Prop.

Definition Pn (n : node) (mo : Model) : Prop := nsafe n mo /\ ne n mo /\ minv mo /\ m_halted mo = None.

(** The word's say at a step: at a refusable node, its refusal bit is the next bit. *)
Definition wbit (n : node) (mo : Model) (w : rword) (rsp : resp) : Prop :=
  if fs_refusable n mo then rmatch n mo rsp (hd None w) else True.
Definition wrest (n : node) (mo : Model) (w : rword) : rword :=
  if fs_refusable n mo then tl w else w.

Definition stepW (n : node) (mo : Model) (w : rword) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  Pn n mo /\ nstep n mo rsp mo' evs /\ wbit n mo w rsp.

(** A whole run that follows [w] and ends in an exit (no leaf). *)
Fixpoint wtexit {R} (t : itree node R) (mo : Model) (w : rword) (tr : list event) : Prop :=
  match t with
  | Ret _ => False
  | Vis n k =>
      (exists code mo', nexit n mo code mo' /\ tr = [ExitEv code (fs_observe (m_fs mo'))])
      \/ (exists rsp mo' evs tr', nstep n mo rsp mo' evs /\ wbit n mo w rsp
            /\ wtexit (k rsp) mo' (wrest n mo w) tr' /\ tr = evs ++ tr')
  | Pick k => exists bs, wtexit (k bs) mo w tr
  end.

Section Logic.
Variable X : list event -> Prop.

Fixpoint twfW {R} (t : itree node (exc R)) (mo : Model) (w : rword) (tr : list event)
    (P : R -> Model -> rword -> list event -> Prop) : Prop :=
  match t with
  | Ret r => match r with Unr => True | Ok a => P a mo w tr end
  | Vis n k => (forall code mo', nexit n mo code mo' -> X (tr ++ [ExitEv code (fs_observe (m_fs mo'))]))
             /\ (forall rsp mo' evs, stepW n mo w rsp mo' evs -> twfW (k rsp) mo' (wrest n mo w) (tr ++ evs) P)
  | Pick k => forall bs, twfW (k bs) mo w tr P
  end.

Lemma twfW_mono : forall {R} (t : itree node (exc R)) mo w tr (P P' : R -> Model -> rword -> list event -> Prop),
  twfW t mo w tr P -> (forall r mo1 w1 tr1, P r mo1 w1 tr1 -> P' r mo1 w1 tr1) -> twfW t mo w tr P'.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo w tr P P' H HP; cbn in *.
  - destruct r; [exact I| apply HP; exact H].
  - destruct H as (Hx & Hk). split; [exact Hx|].
    intros rsp mo' evs Hst. eapply IH; [apply Hk; exact Hst| exact HP].
  - intros bs. eapply IH; [apply H| exact HP].
Qed.

Lemma twfW_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo w tr P,
  twfW t mo w tr (fun a mo1 w1 tr1 => twfW (f a) mo1 w1 tr1 P) -> twfW (ebind t f) mo w tr P.
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f mo w tr P H; cbn in *.
  - destruct r; [exact I| exact H].
  - destruct H as (Hx & Hk). split; [exact Hx|].
    intros rsp mo' evs Hst. apply IH. apply Hk. exact Hst.
  - intros bs. apply IH. apply H.
Qed.

(** A whole run of a safe tree that follows the word ends in [X]. *)
Lemma twfW_wtexit : forall {R} (t : itree node (exc R)) mo w tr0 P tr,
  twfW t mo w tr0 P -> tsafe nstep Pn t mo -> wtexit t mo w tr -> X (tr0 ++ tr).
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo w tr0 P tr H Hs Hx; cbn in *; [destruct Hx| |].
  - destruct H as (HX & Hk). destruct Hs as [Hpn Hks].
    destruct Hx as [(code & mo' & Hex & ->)|(rsp & mo1 & evs & tr' & Hst & Hb & Hx & ->)].
    + exact (HX _ _ Hex).
    + rewrite app_assoc.
      exact (IH rsp mo1 (wrest n mo w) (tr0 ++ evs) P tr' (Hk rsp mo1 evs (conj Hpn (conj Hst Hb))) (Hks rsp mo1 evs Hst) Hx).
  - destruct Hx as [bs Hx]. exact (IH bs mo w tr0 P tr (H bs) (Hs bs) Hx).
Qed.

Section MSpecW.
Context {St : Type}.

Definition assnW : Type := St -> Model -> rword -> list event -> Prop.

Definition mspecW {A} (P : assnW) (m : M St A) (Q : A -> assnW) : Prop :=
  forall s mo w tr, P s mo w tr -> twfW (m s) mo w tr (fun p mo' w' tr' => Q (fst p) (snd p) mo' w' tr').

Lemma mspecW_ret {A} (a : A) (P : assnW) (Q : A -> assnW) :
  (forall s mo w tr, P s mo w tr -> Q a s mo w tr) -> mspecW P (mret a) Q.
Proof. intros H s mo w tr HP. cbn. apply H. exact HP. Qed.

Lemma mspecW_bind {A B} (m : M St A) (f : A -> M St B) (P : assnW) (Q1 : A -> assnW) (Q : B -> assnW) :
  mspecW P m Q1 -> (forall a, mspecW (Q1 a) (f a) Q) -> mspecW P (mbind m f) Q.
Proof.
  intros Hm Hf s mo w tr HP. unfold mbind. apply twfW_ebind.
  eapply twfW_mono; [exact (Hm s mo w tr HP)|]. intros [a s1] mo1 w1 tr1 H1. cbn in *. exact (Hf a s1 mo1 w1 tr1 H1).
Qed.

Lemma mspecW_seq {A B} (m : M St A) (f : A -> M St B) (P R : assnW) (Q : B -> assnW) :
  mspecW P m (fun _ => R) -> (forall a, mspecW R (f a) Q) -> mspecW P (mbind m f) Q.
Proof. intros Hm Hf. eapply mspecW_bind; [exact Hm|]. intros a. apply Hf. Qed.

Lemma mspecW_conseq {A} (m : M St A) (P P' : assnW) (Q Q' : A -> assnW) :
  mspecW P m Q -> (forall s mo w tr, P' s mo w tr -> P s mo w tr) ->
  (forall a s mo w tr, Q a s mo w tr -> Q' a s mo w tr) -> mspecW P' m Q'.
Proof.
  intros Hm HP HQ s mo w tr HP'. eapply twfW_mono; [exact (Hm s mo w tr (HP _ _ _ _ HP'))|].
  intros [a s1] mo1 w1 tr1; cbn; auto.
Qed.

Lemma mspecW_pre {A} (m : M St A) (P P' : assnW) (Q : A -> assnW) :
  mspecW P m Q -> (forall s mo w tr, P' s mo w tr -> P s mo w tr) -> mspecW P' m Q.
Proof. intros Hm HP. eapply mspecW_conseq; eauto. Qed.

Lemma mspecW_post {A} (m : M St A) (P : assnW) (Q Q' : A -> assnW) :
  mspecW P m Q -> (forall a s mo w tr, Q a s mo w tr -> Q' a s mo w tr) -> mspecW P m Q'.
Proof. intros Hm HQ. eapply mspecW_conseq; eauto. Qed.

Lemma mspecW_munr {A} (P : assnW) (Q : A -> assnW) : mspecW P munr Q.
Proof. intros s mo w tr _. exact I. Qed.

Lemma mspecW_get (P : assnW) (Q : St -> assnW) :
  (forall s mo w tr, P s mo w tr -> Q s s mo w tr) -> mspecW P mget Q.
Proof. intros H s mo w tr HP. cbn. apply H. exact HP. Qed.

Lemma mspecW_upd (P : assnW) (f : St -> St) (Q : unit -> assnW) :
  (forall s mo w tr, P s mo w tr -> Q tt (f s) mo w tr) -> mspecW P (mupd f) Q.
Proof. intros H s mo w tr HP. cbn. apply H. exact HP. Qed.

Lemma mspecW_if {A} (b : bool) (m1 m2 : M St A) (P : assnW) Q :
  (b = true -> mspecW P m1 Q) -> (b = false -> mspecW P m2 Q) -> mspecW P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma mspecW_pure {A} (P : assnW) (phi : Prop) (m : M St A) (Q : A -> assnW) :
  (phi -> mspecW P m Q) -> mspecW (fun s mo w tr => P s mo w tr /\ phi) m Q.
Proof. intros H s mo w tr [HP Hphi]. exact (H Hphi s mo w tr HP). Qed.

Lemma mspecW_pointwise {A} (P : assnW) (m : M St A) (Q : A -> assnW) :
  (forall s mo w tr, P s mo w tr -> mspecW (fun s' mo' w' tr' => s' = s /\ mo' = mo /\ w' = w /\ tr' = tr) m Q) ->
  mspecW P m Q.
Proof. intros H s mo w tr HP. apply (H s mo w tr HP). auto. Qed.

Lemma mspecW_loop {Y R} (body : Y -> M St (Y + R)) (I : Y -> assnW) (Q : R -> assnW) :
  (forall y, mspecW (I y) (body y) (fun r => match r with inl y' => I y' | inr v => Q v end)) ->
  forall fuel y, mspecW (I y) (mloop fuel body y) Q.
Proof.
  intros Hb fuel. induction fuel as [|fuel IH]; intros y.
  - apply mspecW_munr.
  - cbn [mloop]. eapply mspecW_bind; [apply Hb|]. intros [y'|v]; [apply IH| apply mspecW_ret; auto].
Qed.

Lemma mspecW_sys {A} (n : node) (dec : resp -> option A) (P : assnW) (Q : A -> assnW) :
  (forall s mo w tr, P s mo w tr ->
     (forall code mo', nexit n mo code mo' -> X (tr ++ [ExitEv code (fs_observe (m_fs mo'))]))
     /\ (forall rsp mo' evs a, stepW n mo w rsp mo' evs -> dec rsp = Some a -> Q a s mo' (wrest n mo w) (tr ++ evs))) ->
  mspecW P (msys n dec) Q.
Proof.
  intros H s mo w tr HP. destruct (H s mo w tr HP) as (Hx & Hk). unfold msys, enode. cbn.
  split; [exact Hx|]. intros rsp mo' evs Hst.
  specialize (Hk rsp mo' evs). destruct (dec rsp) as [a|]; [exact (Hk a Hst eq_refl)| exact I].
Qed.

Lemma mspecW_pick (k : Z) (P : assnW) (Q : list Z -> assnW) :
  (forall s mo w tr bs, P s mo w tr -> Q (fit k bs) s mo w tr) -> mspecW P (mpick k) Q.
Proof. intros H s mo w tr HP bs. cbn. apply H. exact HP. Qed.

End MSpecW.
End Logic.

(** The machine side: a whole run that follows [w] ([MgWordRun.wtraceE], what [word_runE] gives) is a [wtexit] run of a
    tree whose leaves the model cannot reach. *)
Lemma wtraceE_wtexit : forall {R} (t : itree node R) mo w full,
  leaves_unreachable_m nstep t mo -> wtraceE t mo w full -> wtexit t mo w full.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo w full Hl H; cbn in H |- *.
  - exact (leaves_unreachable_m_ret node nstep r mo Hl).
  - destruct H as [H | (rsp & mo' & evs & tr' & Hs & -> & Hk)]; [left; exact H|].
    right. exists rsp, mo', evs, tr'. split; [exact Hs|].
    unfold wbit, wrest. destruct (fs_refusable n mo).
    + split; [exact (proj1 Hk)|]. split; [|reflexivity].
      exact (IH rsp mo' _ _ (leaves_unreachable_m_step node nstep n k mo rsp mo' evs Hl Hs) (proj2 Hk)).
    + split; [exact I|]. split; [|reflexivity].
      exact (IH rsp mo' _ _ (leaves_unreachable_m_step node nstep n k mo rsp mo' evs Hl Hs) Hk).
  - destruct H as [bs H]. exists bs. exact (IH bs mo w full (leaves_unreachable_m_pick node nstep k mo bs Hl) H).
Qed.

End Word.
