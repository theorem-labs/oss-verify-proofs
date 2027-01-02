(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree RzCPS.
Import ListNotations.
Import ITree.Exc.

Section ImplMA.
Variable segs : list Segment.
Variable node : Type.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.

(** What the nodes read and write of the kernel model (the instance: the fd table and the file system). *)
Variable obs : Model -> Model -> Prop.
Hypothesis obs_refl : forall mo, obs mo mo.
Hypothesis obs_sym : forall mo1 mo2, obs mo1 mo2 -> obs mo2 mo1.
Hypothesis obs_trans : forall mo1 mo2 mo3, obs mo1 mo2 -> obs mo2 mo3 -> obs mo1 mo3.
Hypothesis nstep_obs : forall n mo1 mo2 rsp mo1' evs, obs mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obs mo1' mo2'.

Lemma tpath_obs : forall {R} (t : itree node R) mo1 mo2 tr r mo1', obs mo1 mo2 -> tpath nstep t mo1 tr r mo1' ->
  exists mo2', tpath nstep t mo2 tr r mo2' /\ obs mo1' mo2'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo1 mo2 tr r mo1' Ho Hp; cbn in Hp |- *.
  - destruct Hp as (-> & -> & ->). exists mo2. split; [repeat split| exact Ho].
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & Hp & ->).
    destruct (nstep_obs _ _ _ _ _ _ Ho Hst) as (m2 & Hst2 & Ho2).
    destruct (IH rsp _ _ _ _ _ Ho2 Hp) as (m3 & Hp3 & Ho3).
    exists m3. split; [| exact Ho3]. exists rsp, m2, evs, tr'. repeat split; assumption.
  - (* a pick (the line) *)
    destruct Hp as (bs & Hp). destruct (IH bs _ _ _ _ _ Ho Hp) as (m3 & Hp3 & Ho3).
    exists m3. split; [exists bs; exact Hp3| exact Ho3].
Qed.

Lemma tpath_ebind : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo tr1 x mo1 tr2 r mo2,
  tpath nstep t mo tr1 (Ok x) mo1 -> tpath nstep (f x) mo1 tr2 r mo2 -> tpath nstep (ebind t f) mo (tr1 ++ tr2) r mo2.
Proof.
  intros X Y t f. induction t as [r0|n k IH|k IH]; intros mo tr1 x mo1 tr2 r mo2 H1 H2; cbn in H1.
  - destruct H1 as (-> & -> & ->). exact H2.
  - destruct H1 as (rsp & m1 & evs & tr' & Hst & Hp & ->). unfold ebind. cbn [bind tpath].
    exists rsp, m1, evs, (tr' ++ tr2). split; [exact Hst|]. split; [exact (IH rsp _ _ _ _ _ _ _ Hp H2)|].
    symmetry. apply app_assoc.
  - destruct H1 as (bs & Hp). unfold ebind. cbn [bind tpath]. exists bs. exact (IH bs _ _ _ _ _ _ _ Hp H2).
Qed.

Lemma tpath_ebind_unr : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo tr mo1,
  tpath nstep t mo tr Unr mo1 -> tpath nstep (ebind t f) mo tr Unr mo1.
Proof.
  intros X Y t f. induction t as [r0|n k IH|k IH]; intros mo tr mo1 H; cbn in H.
  - destruct H as (-> & -> & ->). unfold ebind. cbn. repeat split.
  - destruct H as (rsp & m1 & evs & tr' & Hst & Hp & ->). unfold ebind. cbn [bind tpath].
    exists rsp, m1, evs, tr'. split; [exact Hst|]. split; [exact (IH rsp _ _ _ Hp)| reflexivity].
  - destruct H as (bs & Hp). unfold ebind. cbn [bind tpath]. exists bs. exact (IH bs _ _ _ Hp).
Qed.

(** The model reaches no unreachable leaf from [mo]. *)
Definition unr_free {X} (t : itree node (exc X)) (mo : Model) : Prop := forall tr mo', ~ tpath nstep t mo tr Unr mo'.

Lemma unr_free_obs : forall {X} (t : itree node (exc X)) mo1 mo2, obs mo1 mo2 -> unr_free t mo1 -> unr_free t mo2.
Proof.
  intros X t mo1 mo2 Ho H tr mo' Hp. destruct (tpath_obs t mo2 mo1 tr Unr mo' (obs_sym _ _ Ho) Hp) as (m & Hp' & _).
  exact (H tr m Hp').
Qed.

Lemma unr_free_ebind_l : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo,
  unr_free (ebind t f) mo -> unr_free t mo.
Proof. intros X Y t f mo H tr mo' Hp. exact (H tr mo' (tpath_ebind_unr t f mo tr mo' Hp)). Qed.

Lemma unr_free_ebind_r : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo tr1 x mo1,
  unr_free (ebind t f) mo -> tpath nstep t mo tr1 (Ok x) mo1 -> unr_free (f x) mo1.
Proof. intros X Y t f mo tr1 x mo1 H Hp tr mo' Hp2. exact (H (tr1 ++ tr) mo' (tpath_ebind t f mo tr1 x mo1 tr Unr mo' Hp Hp2)). Qed.

Fixpoint prog_free {X} (t : itree node X) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => (exists rsp mo' evs, nstep n mo rsp mo' evs)
               /\ forall rsp mo' evs, nstep n mo rsp mo' evs -> prog_free (k rsp) mo'
  | Pick k => forall bs, prog_free (k bs) mo
  end.

Lemma prog_free_node : forall {X} n (k : resp -> itree node X) mo, prog_free (Vis n k) mo ->
  exists rsp mo' evs, nstep n mo rsp mo' evs.
Proof. intros X n k mo [H _]. exact H. Qed.

Lemma prog_free_obs : forall {X} (t : itree node X) mo1 mo2, obs mo1 mo2 -> prog_free t mo1 -> prog_free t mo2.
Proof.
  intros X t. induction t as [r0|n k IH|k IH]; intros mo1 mo2 Ho H; cbn [prog_free] in H |- *.
  - exact I.
  - destruct H as (Hex & Hk). split.
    + destruct Hex as (rsp & m1 & evs & Hst). destruct (nstep_obs _ _ _ _ _ _ Ho Hst) as (m2 & Hst2 & _).
      exists rsp, m2, evs. exact Hst2.
    + intros rsp m2 evs Hst2. destruct (nstep_obs _ _ _ _ _ _ (obs_sym _ _ Ho) Hst2) as (m1' & Hst1 & Ho1).
      exact (IH rsp m1' m2 (obs_sym _ _ Ho1) (Hk rsp m1' evs Hst1)).
  - intros bs. exact (IH bs mo1 mo2 Ho (H bs)).
Qed.

Lemma prog_free_ebind_l : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo,
  prog_free (ebind t f) mo -> prog_free t mo.
Proof.
  intros X Y t f. unfold ebind. induction t as [r0|n k IH|k IH]; intros mo H; cbn [bind prog_free] in H |- *.
  - exact I.
  - destruct H as (Hex & Hk). split; [exact Hex|]. intros rsp mo' evs Hst. exact (IH rsp mo' (Hk rsp mo' evs Hst)).
  - intros bs. exact (IH bs mo (H bs)).
Qed.

Lemma prog_free_ebind_r : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo tr1 x mo1,
  prog_free (ebind t f) mo -> tpath nstep t mo tr1 (Ok x) mo1 -> prog_free (f x) mo1.
Proof.
  intros X Y t f. unfold ebind. induction t as [r0|n k IH|k IH]; intros mo tr1 x mo1 H Hp; cbn [tpath] in Hp.
  - destruct Hp as (-> & -> & ->). exact H.
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & Hp & ->). cbn [bind prog_free] in H. destruct H as (_ & Hk).
    exact (IH rsp m1 tr' x mo1 (Hk rsp m1 evs Hst) Hp).
  - destruct Hp as (bs & Hp). cbn [bind prog_free] in H. exact (IH bs mo tr1 x mo1 (H bs) Hp).
Qed.

(** Along a bind: progress of [t], then of [f x] at each end of an [Ok x] path of [t]. *)
Lemma prog_free_ebind_intro : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo,
  prog_free t mo -> (forall tr x mo1, tpath nstep t mo tr (Ok x) mo1 -> prog_free (f x) mo1) ->
  prog_free (ebind t f) mo.
Proof.
  intros X Y t f. unfold ebind. induction t as [r0|n k IH|k IH]; intros mo H Hf; cbn [bind prog_free] in H |- *.
  - destruct r0 as [|x]; cbn [prog_free]; [exact I|]. exact (Hf [] x mo (conj eq_refl (conj eq_refl eq_refl))).
  - destruct H as (Hex & Hk). split; [exact Hex|]. intros rsp m1 evs Hst. apply (IH rsp m1 (Hk rsp m1 evs Hst)).
    intros tr x mo1 Hp. apply (Hf (evs ++ tr) x mo1). cbn [tpath]. exists rsp, m1, evs, tr.
    split; [exact Hst|]. split; [exact Hp| reflexivity].
  - intros bs. apply (IH bs mo (H bs)). intros tr x mo1 Hp. apply (Hf tr x mo1). cbn [tpath]. exists bs. exact Hp.
Qed.

(** The state monad over [node] (Spec/Monad's [M], [mret], [mbind], [munr], definitionally). *)
Context {St : Type}.
Definition Mg (A : Type) : Type := St -> itree node (exc (A * St)).
Definition mretg {A} (a : A) : Mg A := fun s => Ret (Ok (a, s)).
Definition mbindg {A B} (m : Mg A) (f : A -> Mg B) : Mg B := fun s => ebind (m s) (fun p => f (fst p) (snd p)).
Definition munrg {A} : Mg A := fun _ => Ret Unr.

Definition implMA {A} (act : Mg A) (s : St) (Q : A -> St -> config -> Prop) (c : config) : Prop :=
  unr_free (act s) (cfg_model c) /\ prog_free (act s) (cfg_model c) ->
  cps segs (eq c) (fun c' => exists a s' mo1, tpath nstep (act s) (cfg_model c) [] (Ok (a, s')) mo1
                                             /\ obs mo1 (cfg_model c') /\ Q a s' c').

Lemma cps_of_each : forall (P1 P2 : config -> Prop), (forall c', P1 c' -> cps segs (eq c') P2) -> cps segs P1 P2.
Proof. intros P1 P2 H T c0 H1 HT. exact (H c0 H1 T c0 eq_refl HT). Qed.

Lemma implMA_ret : forall {A} (a : A) s (Q : A -> St -> config -> Prop) c, Q a s c -> implMA (mretg a) s Q c.
Proof.
  intros A a s Q c HQ _ T c0 E HT. subst c0. apply HT. exists a, s, (cfg_model c).
  split; [cbn; repeat split| split; [apply obs_refl| exact HQ]].
Qed.

Lemma implMA_unr : forall {A} s (Q : A -> St -> config -> Prop) c, implMA munrg s Q c.
Proof. intros A s Q c [Hu _]. exfalso. apply (Hu [] (cfg_model c)). cbn. repeat split. Qed.

Lemma implMA_mono : forall {A} (act : Mg A) s (Q Q' : A -> St -> config -> Prop) c,
  implMA act s Q c -> (forall a s' c', Q a s' c' -> Q' a s' c') -> implMA act s Q' c.
Proof.
  intros A act s Q Q' c H HQ Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp & Ho & Hq). exists a, s', mo1. split; [exact Hp|]. split; [exact Ho| exact (HQ _ _ _ Hq)].
Qed.

Lemma implMA_bind : forall {A B} (m : Mg A) (f : A -> Mg B) s (Q1 : A -> St -> config -> Prop)
                           (Q : B -> St -> config -> Prop) c,
  implMA m s Q1 c -> (forall a s' c', Q1 a s' c' -> implMA (f a) s' Q c') -> implMA (mbindg m f) s Q c.
Proof.
  intros A B m f s Q1 Q c Hm Hf [Hu Hpf]. unfold mbindg in Hu, Hpf |- *.
  eapply cps_seq; [exact (Hm (conj (unr_free_ebind_l _ _ _ Hu) (prog_free_ebind_l _ _ _ Hpf)))|].
  apply cps_of_each. intros c' (a & s' & mo1 & Hp1 & Ho1 & Hq1).
  assert (Hu2 : unr_free (f a s') (cfg_model c')).
  { eapply unr_free_obs; [exact Ho1|]. exact (unr_free_ebind_r _ (fun p => f (fst p) (snd p)) _ _ (a, s') _ Hu Hp1). }
  assert (Hpf2 : prog_free (f a s') (cfg_model c')).
  { eapply prog_free_obs; [exact Ho1|].
    exact (prog_free_ebind_r _ (fun p => f (fst p) (snd p)) _ _ (a, s') _ Hpf Hp1). }
  eapply cps_conseq; [exact (Hf a s' c' Hq1 (conj Hu2 Hpf2))| intros c0 E; exact E|].
  intros c'' (b & s'' & mo2 & Hp2 & Ho2 & Hq2).
  destruct (tpath_obs _ _ _ _ _ _ (obs_sym _ _ Ho1) Hp2) as (mo3 & Hp3 & Ho3).
  exists b, s'', mo3. split; [exact (tpath_ebind _ (fun p => f (fst p) (snd p)) _ [] (a, s') _ [] _ _ Hp1 Hp3)|].
  split; [exact (obs_trans _ _ _ (obs_sym _ _ Ho3) Ho2)| exact Hq2].
Qed.

(** A [cps] step that keeps [obs] (a runtime call; an evt stretch by [ast_evt]) in front of a refinement. *)
Lemma implMA_cps : forall {A} (act : Mg A) s (Q : A -> St -> config -> Prop) (P' : config -> Prop) c,
  cps segs (eq c) P' -> (forall c', P' c' -> obs (cfg_model c) (cfg_model c') /\ implMA act s Q c') -> implMA act s Q c.
Proof.
  intros A act s Q P' c Hc Hk [Hu Hpf]. eapply cps_seq; [exact Hc|]. apply cps_of_each. intros c' HP'.
  destruct (Hk c' HP') as (Ho & Hi).
  eapply cps_conseq; [exact (Hi (conj (unr_free_obs _ _ _ Ho Hu) (prog_free_obs _ _ _ Ho Hpf)))| intros c0 E; exact E|].
  intros c'' (a & s' & mo1 & Hp & Ho1 & Hq).
  destruct (tpath_obs _ _ _ _ _ _ (obs_sym _ _ Ho) Hp) as (mo2 & Hp2 & Ho2).
  exists a, s', mo2. split; [exact Hp2|]. split; [exact (obs_trans _ _ _ (obs_sym _ _ Ho2) Ho1)| exact Hq].
Qed.

End ImplMA.
