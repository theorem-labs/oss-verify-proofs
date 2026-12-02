(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MOkP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** The nodes the model may reach: lps's file nodes at an fd they take, and the nodes with an answer at any model. *)
Definition gnodeb (n : node) : bool :=
  match n with
  | NWriteF fd _ | NRead fd _ _ | NClose fd | NFcntl fd => (3 <=? fd) && (fd <? 2 ^ 32)
  | NLseek fd _ wh => (3 <=? fd) && (fd <? 2 ^ 32) && (0 <=? wh) && (wh <=? 2)
  | NOpen _ | NOpenF _ _ | NUnlinkat _ _ | NCloseNeg => true
  | NWritev _ _ | NIoctl _ _ | NSetTid | NExit _ | NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _
  | NWriteR _ _ => false   (* rw port: b68's plain-model node; the gzio ASan model never emits it *)
  end.

Section Progress.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

(** Every node [t] reaches from [mo] at [ns] is guarded. *)
Fixpoint progf {X} (t : itree node X) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => gnodeb n = true /\ forall rsp mo' evs, ns n mo rsp mo' evs -> progf (k rsp) mo'
  | Pick k => forall bs, progf (k bs) mo
  end.

(** Along a bind: progress of [t], then of [f x] at each end of an [Ok x] path of [t]. *)
Lemma progf_ebind_intro : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo,
  progf t mo -> (forall tr x mo1, tpath ns t mo tr (Ok x) mo1 -> progf (f x) mo1) -> progf (ebind t f) mo.
Proof.
  intros X Y t f. unfold ebind. induction t as [r0|n k IH|k IH]; intros mo H Hf; cbn [bind progf] in H |- *.
  - destruct r0 as [|x]; cbn [progf]; [exact I|]. exact (Hf [] x mo (conj eq_refl (conj eq_refl eq_refl))).
  - destruct H as (Hg & Hk). split; [exact Hg|]. intros rsp m1 evs Hst. apply (IH rsp m1 (Hk rsp m1 evs Hst)).
    intros tr x mo1 Hp. apply (Hf (evs ++ tr) x mo1). cbn [tpath]. exists rsp, m1, evs, tr.
    split; [exact Hst|]. split; [exact Hp| reflexivity].
  - intros bs. apply (IH bs mo (H bs)). intros tr x mo1 Hp. apply (Hf tr x mo1). cbn [tpath]. exists bs. exact Hp.
Qed.

(** ... and its head alone. *)
Lemma progf_ebind_l : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo,
  progf (ebind t f) mo -> progf t mo.
Proof.
  intros X Y t f. unfold ebind. induction t as [r0|n k IH|k IH]; intros mo H; cbn [bind progf] in H |- *.
  - exact I.
  - destruct H as (Hg & Hk). split; [exact Hg|]. intros rsp mo' evs Hst. exact (IH rsp mo' (Hk rsp mo' evs Hst)).
  - intros bs. exact (IH bs mo (H bs)).
Qed.

End Progress.

Section OkPP.
Context {St : Type}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

(** Progress from every state in [P]. *)
Definition prog {A} (P : St -> Model -> Prop) (m : M St A) : Prop := forall s mo, P s mo -> progf ns (m s) mo.

Definition ospecP {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) : Prop :=
  ospec ns P m Q /\ prog P m.

Lemma ospecP_ospec {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  ospecP P m Q -> ospec ns P m Q.
Proof. intros [H _]. exact H. Qed.

Lemma ospecP_prog {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  ospecP P m Q -> prog P m.
Proof. intros [_ H]. exact H. Qed.

Lemma ospecP_of {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  ospec ns P m Q -> prog P m -> ospecP P m Q.
Proof. intros H1 H2. split; assumption. Qed.

Lemma ospecP_ret {A} (a : A) (P : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) :
  (forall s mo, P s mo -> Q a s mo) -> ospecP P (mret a) Q.
Proof. intros H. split; [exact (ospec_ret ns a P Q H)| intros s mo _; exact I]. Qed.

Lemma ospecP_unr {A} (P : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) : ospecP P munr Q.
Proof. split; [exact (ospec_unr ns P Q)| intros s mo _; exact I]. Qed.

Lemma ospecP_bind {A B} (m : M St A) (f : A -> M St B) (P : St -> Model -> Prop) (Q1 : A -> St -> Model -> Prop)
    (Q : B -> St -> Model -> Prop) :
  ospecP P m Q1 -> (forall a, ospecP (Q1 a) (f a) Q) -> ospecP P (mbind m f) Q.
Proof.
  intros [Hm Pm] Hf. split.
  - apply (ospec_bind ns m f P Q1 Q Hm). intros a. exact (proj1 (Hf a)).
  - intros s mo HP. unfold mbind. apply progf_ebind_intro; [exact (Pm s mo HP)|].
    intros tr [a s1] mo1 Hp. cbn [fst snd]. exact (proj2 (Hf a) s1 mo1 (Hm s mo tr a s1 mo1 HP Hp)).
Qed.

Lemma ospecP_conseq {A} (m : M St A) (P P' : St -> Model -> Prop) (Q Q' : A -> St -> Model -> Prop) :
  ospecP P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> ospecP P' m Q'.
Proof.
  intros [Hm Pm] HP HQ. split; [exact (ospec_conseq ns m P P' Q Q' Hm HP HQ)|].
  intros s mo H'. exact (Pm s mo (HP s mo H')).
Qed.

Lemma ospecP_pre {A} (m : M St A) (P P' : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) :
  ospecP P m Q -> (forall s mo, P' s mo -> P s mo) -> ospecP P' m Q.
Proof. intros Hm HP. eapply ospecP_conseq; eauto. Qed.

Lemma ospecP_post {A} (m : M St A) (P : St -> Model -> Prop) (Q Q' : A -> St -> Model -> Prop) :
  ospecP P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> ospecP P m Q'.
Proof. intros Hm HQ. eapply ospecP_conseq; eauto. Qed.

(** A second characterization needs no progress of its own. *)
Lemma ospecP_conj {A} (m : M St A) (P : St -> Model -> Prop) (Q1 Q2 : A -> St -> Model -> Prop) :
  ospecP P m Q1 -> ospec ns P m Q2 -> ospecP P m (fun a s mo => Q1 a s mo /\ Q2 a s mo).
Proof. intros [H1 P1] H2. split; [exact (ospec_conj ns m P Q1 Q2 H1 H2)| exact P1]. Qed.

(** ... nor a first one. *)
Lemma ospecP_conj_r {A} (m : M St A) (P : St -> Model -> Prop) (Q1 Q2 : A -> St -> Model -> Prop) :
  ospec ns P m Q1 -> ospecP P m Q2 -> ospecP P m (fun a s mo => Q1 a s mo /\ Q2 a s mo).
Proof. intros H1 [H2 P2]. split; [exact (ospec_conj ns m P Q1 Q2 H1 H2)| exact P2]. Qed.


Lemma ospecP_pure {A} (P : St -> Model -> Prop) (phi : Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  (phi -> ospecP P m Q) -> ospecP (fun s mo => P s mo /\ phi) m Q.
Proof.
  intros H. split; [apply (ospec_pure ns P phi m Q); intros Hphi; exact (proj1 (H Hphi))|].
  intros s mo [HP Hphi]. exact (proj2 (H Hphi) s mo HP).
Qed.

Lemma ospecP_pointwise {A} (P : St -> Model -> Prop) (m : M St A) (Q : A -> St -> Model -> Prop) :
  (forall s mo, P s mo -> ospecP (fun s' mo' => s' = s /\ mo' = mo) m Q) -> ospecP P m Q.
Proof.
  intros H. split; [apply (ospec_pointwise ns P m Q); intros s mo HP; exact (proj1 (H s mo HP))|].
  intros s mo HP. exact (proj2 (H s mo HP) s mo (conj eq_refl eq_refl)).
Qed.

Lemma ospecP_get (P : St -> Model -> Prop) : ospecP P mget (fun s' s mo => s' = s /\ P s mo).
Proof. split; [exact (ospec_get ns P)| intros s mo _; exact I]. Qed.

Lemma ospecP_put (P : St -> Model -> Prop) (Q : unit -> St -> Model -> Prop) (s1 : St) :
  (forall s mo, P s mo -> Q tt s1 mo) -> ospecP P (mput s1) Q.
Proof. intros H. split; [exact (ospec_put ns P Q s1 H)| intros s mo _; exact I]. Qed.

Lemma ospecP_upd (P : St -> Model -> Prop) (Q : unit -> St -> Model -> Prop) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> ospecP P (mupd f) Q.
Proof. intros H. split; [exact (ospec_upd ns P Q f H)| intros s mo _; exact I]. Qed.

(** A node: guarded, and every answer of [ns] that decodes. *)
Lemma ospecP_sys {A} (n : node) (dec : resp -> option A) (P : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) :
  gnodeb n = true ->
  (forall s mo rsp mo' evs a, P s mo -> ns n mo rsp mo' evs -> dec rsp = Some a -> Q a s mo') ->
  ospecP P (msys n dec) Q.
Proof.
  intros Hg H. split; [exact (ospec_sys ns n dec P Q H)|].
  intros s mo HP. unfold msys, enode. cbn [progf]. split; [exact Hg|].
  intros rsp mo' evs _. destruct (dec rsp); exact I.
Qed.

(** A pick: every choice. *)
Lemma ospecP_pick (n : Z) (P : St -> Model -> Prop) (Q : list Z -> St -> Model -> Prop) :
  (forall s mo bs, P s mo -> Q (fit n bs) s mo) -> ospecP P (mpick n) Q.
Proof. intros H. split; [exact (ospec_pick ns n P Q H)| intros s mo _ bs; exact I]. Qed.

Lemma ospecP_if {A} (b : bool) (m1 m2 : M St A) (P : St -> Model -> Prop) (Q : A -> St -> Model -> Prop) :
  (b = true -> ospecP P m1 Q) -> (b = false -> ospecP P m2 Q) -> ospecP P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

(** A computation with no node and no pick at all makes progress anywhere. *)

End OkPP.

Arguments progf ns {X} t mo.
Arguments prog {St} ns {A} P m.
Arguments ospecP {St} ns {A} P m Q.
