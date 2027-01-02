(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtMsim — unit-d           , M2-callees (d2) groundwork: a simulation between two Spec-monad programs
      that lets implM move from one to the other.

    [esim RR t1 t2]: the left tree [t1] may stop at Unr anywhere (its post is then trivial), may make extra Picks
    whose value it chooses, and otherwise follows [t2] node for node and Pick for Pick (choosing its own value as a
    function of [t2]'s), ending in an Ok result related by [RR]. Then any implM proof of [t2] gives one of [t1]
    ([implM_msim]). It is what relates M1's rzc_spec arms (a Pick after each malloc for the address) to W5P's
    compress2Mr / uncompress2Mr. Model-free: nothing here mentions zlib. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
Import ubsan_halts.Lib.ITree.Exc.
Import ListNotations.

Section Esim.
Context {node : Type}.

Inductive esim {A B : Type} (RR : A -> B -> Prop) : itree node (exc A) -> itree node (exc B) -> Prop :=
| es_unr : forall t2, esim RR (Ret Unr) t2
| es_ok : forall a b, RR a b -> esim RR (Ret (Ok a)) (Ret (Ok b))
| es_vis : forall n k1 k2, (forall rsp, esim RR (k1 rsp) (k2 rsp)) -> esim RR (Vis n k1) (Vis n k2)
| es_pick : forall k1 k2 (f : list Z -> list Z), (forall bs, esim RR (k1 (f bs)) (k2 bs)) -> esim RR (Pick k1) (Pick k2)
| es_pickl : forall k1 t2 bs, esim RR (k1 bs) t2 -> esim RR (Pick k1) t2.

Lemma impl_esim : forall segs (at_node : node -> machine_state -> Prop) {A B} (RR : A -> B -> Prop)
    (Q1 : A -> machine_state -> Prop) (Q2 : B -> machine_state -> Prop) t1 t2,
  esim RR t1 t2 -> (forall a b ms, RR a b -> Q2 b ms -> Q1 a ms) ->
  forall ms, impl segs at_node t2 (epost Q2) ms -> impl segs at_node t1 (epost Q1) ms.
Proof.
  intros segs at_node A B RR Q1 Q2 t1 t2 H HQ.
  induction H as [t2| a b Hr| n k1 k2 Hk IH| k1 k2 f Hk IH| k1 t2 bs Hk IH]; intros ms Himpl.
  - apply impl_ret_unr.
  - cbn in *. eapply evt_mono; [exact Himpl|]. intros ms' H'. exact (HQ _ _ _ Hr H').
  - cbn in *. eapply evt_mono; [exact Himpl|]. intros ms1 [Hat Hrest]. split; [exact Hat|].
    intros rsp. apply IH. apply Hrest.
  - cbn in *. destruct Himpl as [bs2 H2]. exists (f bs2). apply IH. exact H2.
  - cbn. exists bs. apply IH. exact Himpl.
Qed.

Lemma esim_ebind : forall {A B A' B'} (RR : A -> B -> Prop) (RR' : A' -> B' -> Prop) t1 t2
    (f1 : A -> itree node (exc A')) (f2 : B -> itree node (exc B')),
  esim RR t1 t2 -> (forall a b, RR a b -> esim RR' (f1 a) (f2 b)) ->
  esim RR' (ebind t1 f1) (ebind t2 f2).
Proof.
  intros A B A' B' RR RR' t1 t2 f1 f2 H Hf.
  induction H as [t2| a b Hr| n k1 k2 Hk IH| k1 k2 f Hk IH| k1 t2 bs Hk IH].
  - apply es_unr.
  - exact (Hf a b Hr).
  - rewrite !ebind_vis. apply es_vis. exact IH.
  - rewrite !ebind_pick. apply (es_pick _ _ _ f). exact IH.
  - rewrite ebind_pick. apply (es_pickl _ _ _ bs). exact IH.
Qed.

Lemma esim_refl : forall {A} (t : itree node (exc A)), esim (@eq A) t t.
Proof.
  intros A t. induction t as [[|a]|n k IH|k IH].
  - apply es_unr.
  - apply es_ok. reflexivity.
  - apply es_vis. exact IH.
  - apply (es_pick _ _ _ (fun bs => bs)). exact IH.
Qed.

(** the left side binds after a tree the right side runs alone (the right side's bind with Ret) *)
Lemma esim_ebind_r : forall {A A'} (RR : A' -> A -> Prop) (t : itree node (exc A)) (f : A -> itree node (exc A')),
  (forall a, esim RR (f a) (Ret (Ok a))) -> esim RR (ebind t f) t.
Proof.
  intros A A' RR t f Hf. induction t as [[|a]|n k IH|k IH].
  - apply es_unr.
  - rewrite ebind_ret_ok. apply Hf.
  - rewrite ebind_vis. apply es_vis. exact IH.
  - rewrite ebind_pick. apply (es_pick _ _ _ (fun bs => bs)). exact IH.
Qed.

Lemma esim_mono : forall {A B} (RR RR' : A -> B -> Prop) t1 t2,
  esim RR t1 t2 -> (forall a b, RR a b -> RR' a b) -> esim RR' t1 t2.
Proof.
  intros A B RR RR' t1 t2 H HR.
  induction H as [t2| a b Hr| n k1 k2 Hk IH| k1 k2 f Hk IH| k1 t2 bs Hk IH].
  - apply es_unr.
  - apply es_ok. exact (HR _ _ Hr).
  - apply es_vis. exact IH.
  - apply (es_pick _ _ _ f). exact IH.
  - apply (es_pickl _ _ _ bs). exact IH.
Qed.
End Esim.

(** ** at the Spec monad: the two programs run from the same state and end in the same state *)
Section Msim.
Context {St : Type}.

Definition msim {A B} (RR : A -> B -> Prop) (m1 : M St A) (m2 : M St B) : Prop :=
  forall s, esim (fun p1 p2 => snd p1 = snd p2 /\ RR (fst p1) (fst p2)) (m1 s) (m2 s).

Lemma implM_msim : forall segs {A B} (RR : A -> B -> Prop) (m1 : M St A) (m2 : M St B) s
    (Q1 : A -> St -> machine_state -> Prop) (Q2 : B -> St -> machine_state -> Prop) ms,
  msim RR m1 m2 -> implM segs m2 s Q2 ms ->
  (forall a b s' ms', RR a b -> Q2 b s' ms' -> Q1 a s' ms') ->
  implM segs m1 s Q1 ms.
Proof.
  intros segs A B RR m1 m2 s Q1 Q2 ms HS H2 HQ. unfold implM in *.
  eapply impl_esim; [exact (HS s)| | exact H2].
  intros [a s1] [b s2] ms' [Es Hr] HQ2. cbn in Es, Hr. subst s2. exact (HQ _ _ _ _ Hr HQ2).
Qed.

Lemma msim_ret : forall {A B} (RR : A -> B -> Prop) a b, RR a b -> msim RR (mret a) (mret b).
Proof. intros A B RR a b H s. unfold mret. apply es_ok. split; [reflexivity| exact H]. Qed.

Lemma msim_bind : forall {A B A' B'} (RR : A -> B -> Prop) (RR' : A' -> B' -> Prop) (m1 : M St A) (m2 : M St B)
    (f1 : A -> M St A') (f2 : B -> M St B'),
  msim RR m1 m2 -> (forall a b, RR a b -> msim RR' (f1 a) (f2 b)) -> msim RR' (mbind m1 f1) (mbind m2 f2).
Proof.
  intros A B A' B' RR RR' m1 m2 f1 f2 H Hf s. unfold mbind.
  apply (esim_ebind _ _ _ _ _ _ (H s)). intros [a s1] [b s2] [Es Hr]. cbn in Es, Hr |- *. subst s2.
  exact (Hf a b Hr s1).
Qed.

(** an extra Pick on the left, its value chosen *)
Lemma msim_pickl : forall {A B} (RR : A -> B -> Prop) n (k : list Z -> M St A) (m2 : M St B) bs,
  msim RR (k (fit n bs)) m2 -> msim RR (mbind (mpick n) k) m2.
Proof.
  intros A B RR n k m2 bs H s. unfold mbind, mpick. rewrite ebind_pick.
  apply (es_pickl _ _ _ bs). rewrite ebind_ret_ok. cbn [fst snd]. exact (H s).
Qed.

Lemma msim_refl : forall {A} (m : M St A), msim (@eq A) m m.
Proof.
  intros A m s. eapply esim_mono; [apply esim_refl|]. intros [a s1] [b s2] E. inversion E. split; reflexivity.
Qed.

Lemma msim_mono : forall {A B} (RR RR' : A -> B -> Prop) m1 m2,
  msim RR m1 m2 -> (forall a b, RR a b -> RR' a b) -> msim RR' m1 m2.
Proof.
  intros A B RR RR' m1 m2 H HR s. eapply esim_mono; [exact (H s)|]. intros p1 p2 [E R]. split; [exact E| exact (HR _ _ R)].
Qed.

(** the left program continues after a program the right side runs alone *)
Lemma msim_bind_r : forall {A A'} (RR : A' -> A -> Prop) (m : M St A) (f : A -> M St A'),
  (forall a, msim RR (f a) (mret a)) -> msim RR (mbind m f) m.
Proof.
  intros A A' RR m f Hf s. unfold mbind.
  apply esim_ebind_r. intros [a s1]. cbn [fst snd]. exact (Hf a s1).
Qed.

(** the left program may stop (Unr) anywhere *)
Lemma msim_unr : forall {A B} (RR : A -> B -> Prop) (m2 : M St B), msim RR (@munr St A) m2.
Proof. intros A B RR m2 s. unfold munr. apply es_unr. Qed.

End Msim.
