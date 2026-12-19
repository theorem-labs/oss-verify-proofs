(** * Mg3.MgSAll — facts of every result of a model computation, from an invariant on the state (       , minigzip
      S3, 2026-11-03)

    [SALL Inv m P]: from every state [Inv] holds at, every leaf of [m] that is not [Unr] returns a value and a state
    [P] holds at.  GzModelE's [MALL] with the state in the pre and the post: the round trip behind minigzip's final
    assert is such a fact of the harness model (an [Unr] leaf is no run of the model, and the machine side's
    [implM] says nothing there either).  The rules below follow the monad's constructors (Spec.Monad). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzModelE.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma all_ret_mono : forall {R} (P P' : R -> Prop) (t : itree node R),
  (forall r, P r -> P' r) -> all_ret P t -> all_ret P' t.
Proof.
  intros R P P' t HP. induction t as [r|n k IH|k IH]; cbn; intros H.
  - exact (HP r H).
  - intros rsp. exact (IH rsp (H rsp)).
  - intros bs. exact (IH bs (H bs)).
Qed.

Lemma all_ret_and : forall {R} (P P' : R -> Prop) (t : itree node R),
  all_ret P t -> all_ret P' t -> all_ret (fun r => P r /\ P' r) t.
Proof.
  intros R P P' t. induction t as [r|n k IH|k IH]; cbn; intros H H'.
  - exact (conj H H').
  - intros rsp. exact (IH rsp (H rsp) (H' rsp)).
  - intros bs. exact (IH bs (H bs) (H' bs)).
Qed.

Section SAll.
Context {St : Type}.

Definition okS {A} (P : A -> St -> Prop) (x : exc (A * St)) : Prop :=
  match x with Unr => True | Ok (a, s) => P a s end.

Definition SALL {A} (Inv : St -> Prop) (m : @M St A) (P : A -> St -> Prop) : Prop :=
  forall s, Inv s -> all_ret (okS P) (m s).

Lemma SALL_ret : forall {A} (Inv : St -> Prop) (a : A) (P : A -> St -> Prop),
  (forall s, Inv s -> P a s) -> SALL Inv (mret a) P.
Proof. intros A Inv a P H s Hs. cbn. exact (H s Hs). Qed.

Lemma SALL_unr : forall {A} (Inv : St -> Prop) (P : A -> St -> Prop), SALL Inv (munr (A:=A)) P.
Proof. intros A Inv P s _. cbn. exact I. Qed.

Lemma SALL_bind : forall {A B} (Inv : St -> Prop) (m : @M St A) (k : A -> @M St B) (Q : A -> St -> Prop)
    (P : B -> St -> Prop),
  SALL Inv m Q -> (forall a, SALL (Q a) (k a) P) -> SALL Inv (mbind m k) P.
Proof.
  intros A B Inv m k Q P Hm Hk s Hs. unfold mbind, ebind.
  eapply all_ret_bind; [exact (Hm s Hs)|].
  intros [|[a s']] H; cbn; [exact I| exact (Hk a s' H)].
Qed.

Lemma SALL_mono : forall {A} (Inv : St -> Prop) (m : @M St A) (P P' : A -> St -> Prop),
  SALL Inv m P -> (forall a s, P a s -> P' a s) -> SALL Inv m P'.
Proof.
  intros A Inv m P P' H HP s Hs. eapply all_ret_mono; [| exact (H s Hs)].
  intros [|[a s']]; cbn; [intros; exact I| apply HP].
Qed.

Lemma SALL_pre : forall {A} (Inv Inv' : St -> Prop) (m : @M St A) (P : A -> St -> Prop),
  (forall s, Inv' s -> Inv s) -> SALL Inv m P -> SALL Inv' m P.
Proof. intros A Inv Inv' m P HI H s Hs. exact (H s (HI s Hs)). Qed.

Lemma SALL_conj : forall {A} (Inv : St -> Prop) (m : @M St A) (P P' : A -> St -> Prop),
  SALL Inv m P -> SALL Inv m P' -> SALL Inv m (fun a s => P a s /\ P' a s).
Proof.
  intros A Inv m P P' H H' s Hs. eapply all_ret_mono; [| exact (all_ret_and _ _ _ (H s Hs) (H' s Hs))].
  intros [|[a s']]; cbn; [intros; exact I| intros [A1 A2]; exact (conj A1 A2)].
Qed.

(** A fact of every state the invariant holds at, kept through. *)
Lemma SALL_frame : forall {A} (Inv : St -> Prop) (m : @M St A) (P : A -> St -> Prop) (R : Prop),
  SALL Inv m P -> SALL (fun s => Inv s /\ R) m (fun a s => P a s /\ R).
Proof.
  intros A Inv m P R H s [Hs HR]. eapply all_ret_mono; [| exact (H s Hs)].
  intros [|[a s']]; cbn; [intros; exact I| intros HP; exact (conj HP HR)].
Qed.

Lemma SALL_ex_pre : forall {A X} (Inv : X -> St -> Prop) (m : @M St A) (P : A -> St -> Prop),
  (forall x, SALL (Inv x) m P) -> SALL (fun s => exists x, Inv x s) m P.
Proof. intros A X Inv m P H s [x Hs]. exact (H x s Hs). Qed.

Lemma SALL_get : forall {A} (Inv : St -> Prop) (k : St -> @M St A) (P : A -> St -> Prop),
  (forall s0, SALL (fun s => Inv s /\ s = s0) (k s0) P) -> SALL Inv (mbind mget k) P.
Proof. intros A Inv k P H s Hs. cbn. exact (H s s (conj Hs eq_refl)). Qed.

Lemma SALL_put : forall (Inv : St -> Prop) (s' : St) (P : unit -> St -> Prop),
  (forall s, Inv s -> P tt s') -> SALL Inv (mput s') P.
Proof. intros Inv s' P H s Hs. cbn. exact (H s Hs). Qed.

Lemma SALL_upd : forall (Inv : St -> Prop) (f : St -> St) (P : unit -> St -> Prop),
  (forall s, Inv s -> P tt (f s)) -> SALL Inv (mupd f) P.
Proof. intros Inv f P H s Hs. cbn. exact (H s Hs). Qed.

Lemma SALL_pick : forall (Inv : St -> Prop) (n : Z) (P : list Z -> St -> Prop),
  (forall s bs, Inv s -> P (fit n bs) s) -> SALL Inv (mpick n) P.
Proof. intros Inv n P H s Hs. cbn. intros bs. exact (H s bs Hs). Qed.

Lemma SALL_sys : forall {A} (Inv : St -> Prop) (nd : node) (dec : resp -> option A) (P : A -> St -> Prop),
  (forall s rsp a, Inv s -> dec rsp = Some a -> P a s) -> SALL Inv (msys nd dec) P.
Proof.
  intros A Inv nd dec P H s Hs. cbn. intros rsp.
  destruct (dec rsp) as [a|] eqn:E; cbn; [exact (H s rsp a Hs E)| exact I].
Qed.

End SAll.
