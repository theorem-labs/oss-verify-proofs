(** * Spec.MLeaves — a fact of every leaf of a model run, carried into the refinement (       , 2026-11-02; PLAIN-HINV-W
      read side, TL 21:52Z: the gzopen-at-W fact)

    [tleaves P t]: every [Ret] of [t] satisfies [P], whatever the responses and picks.  [impl_leaves]: a refinement of
    [t] may add [P] to its post (the machine's run ends at some leaf).  [mleaves] is the same for [Spec.Monad]'s
    [M St A] at a start state (the [Unr] leaves are free), with one lemma per monad operation, and [implM_leaves] adds
    a model fact proved by [mleaves] to any [implM] post: the model's own behaviour, with no machine walk. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
Import ListNotations.
Import ITree.Exc.

Section Leaves.
Variable nd : Type.

Fixpoint tleaves {R} (P : R -> Prop) (t : itree nd R) : Prop :=
  match t with
  | Ret r => P r
  | Vis _ k => forall rsp, tleaves P (k rsp)
  | Pick k => forall bs, tleaves P (k bs)
  end.

Lemma tleaves_mono : forall {R} (P P' : R -> Prop) (t : itree nd R),
  tleaves P t -> (forall r, P r -> P' r) -> tleaves P' t.
Proof. intros R P P' t. induction t as [r|n k IH|k IH]; cbn; intros H HP; auto. Qed.

Lemma tleaves_bind : forall {A B} (t : itree nd A) (f : A -> itree nd B) (P1 : A -> Prop) (P : B -> Prop),
  tleaves P1 t -> (forall a, P1 a -> tleaves P (f a)) -> tleaves P (bind nd t f).
Proof. intros A B t f P1 P. induction t as [r|n k IH|k IH]; cbn; intros H Hf; auto. Qed.

Variable segs : list Segment.
Variable at_node : nd -> machine_state -> Prop.

(** The machine's run ends at a leaf, so the leaves' fact joins the post. *)
Lemma impl_leaves : forall {R} (t : itree nd R) (P : R -> Prop) (Q : R -> machine_state -> Prop) ms,
  tleaves P t -> impl segs at_node t Q ms -> impl segs at_node t (fun r ms' => Q r ms' /\ P r) ms.
Proof.
  intros R t P Q. induction t as [r|n k IH|k IH]; cbn; intros ms HL H.
  - eapply evt_mono; [exact H|]. intros ms' HQ. split; [exact HQ| exact HL].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH; [apply HL| apply Hk].
  - destruct H as (bs & H). exists bs. apply IH; [apply HL| exact H].
Qed.

End Leaves.

Section MLeaves.
Context {St : Type}.

(** Every [Ok] leaf of [c]'s run from [s] satisfies [P]. *)
Definition mleaves {A} (P : A -> St -> Prop) (c : @M St A) (s : St) : Prop :=
  tleaves node (fun x : exc (A * St) => match x with Ok p => P (fst p) (snd p) | Unr => True end) (c s).

Lemma mleaves_mono : forall {A} (P P' : A -> St -> Prop) (c : @M St A) s,
  mleaves P c s -> (forall a s', P a s' -> P' a s') -> mleaves P' c s.
Proof.
  intros A P P' c s H HP. unfold mleaves in *. eapply tleaves_mono; [exact H|].
  intros [|p] Hp; [exact I| exact (HP _ _ Hp)].
Qed.

Lemma mleaves_ret : forall {A} (P : A -> St -> Prop) (a : A) s, P a s -> mleaves P (mret a) s.
Proof. intros A P a s H. exact H. Qed.

Lemma mleaves_unr : forall {A} (P : A -> St -> Prop) s, mleaves P munr s.
Proof. intros A P s. exact I. Qed.

Lemma mleaves_get : forall (P : St -> St -> Prop) s, P s s -> mleaves P mget s.
Proof. intros P s H. exact H. Qed.

Lemma mleaves_upd : forall (P : unit -> St -> Prop) f s, P tt (f s) -> mleaves P (mupd f) s.
Proof. intros P f s H. exact H. Qed.

Lemma mleaves_put : forall (P : unit -> St -> Prop) s' s, P tt s' -> mleaves P (mput s') s.
Proof. intros P s' s H. exact H. Qed.

Lemma mleaves_bind : forall {A B} (m : @M St A) (f : A -> @M St B) (P1 : A -> St -> Prop) (P : B -> St -> Prop) s,
  mleaves P1 m s -> (forall a s', P1 a s' -> mleaves P (f a) s') -> mleaves P (mbind m f) s.
Proof.
  intros A B m f P1 P s Hm Hf. unfold mleaves, mbind, ebind in *.
  eapply tleaves_bind; [exact Hm|]. intros [|[a s']] H1; cbn in *; [exact I| exact (Hf a s' H1)].
Qed.

Lemma mleaves_sys : forall {A} (P : A -> St -> Prop) n (dec : resp -> option A) s,
  (forall rsp a, dec rsp = Some a -> P a s) -> mleaves P (msys n dec) s.
Proof.
  intros A P n dec s H. unfold mleaves, msys, enode. cbn. intros rsp.
  destruct (dec rsp) as [a|] eqn:E; cbn; [exact (H rsp a E)| exact I].
Qed.

Lemma mleaves_pick : forall (P : list Z -> St -> Prop) n s, (forall bs, P (fit n bs) s) -> mleaves P (mpick n) s.
Proof. intros P n s H. unfold mleaves, mpick. cbn. intros bs. exact (H bs). Qed.

(** A model fact of every leaf joins any refinement's post. *)
Lemma implM_leaves : forall segs {A} (c : @M St A) s (P : A -> St -> Prop) Q ms,
  mleaves P c s -> implM segs c s Q ms -> implM segs c s (fun a s' ms' => Q a s' ms' /\ P a s') ms.
Proof.
  intros segs A c s P Q ms HL H. unfold implM in *.
  eapply impl_mono; [exact (impl_leaves node segs (at_node segs) (c s) _ _ ms HL H)|].
  intros [|p] ms' [HQ HP]; cbn in *; [exact I| split; [exact HQ| exact HP]].
Qed.

End MLeaves.
