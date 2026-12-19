(** * Mg3.MgS3TD — the total-correctness interface S3's assembly is written against (       , minigzip S3, 2026-11-03)

    S3 shows that no massert of minigzip's harness model fails.  A failing massert is [munr], the same leaf a
    decoder's rejection leaves, so this needs a "the run is defined" notion that ignores rejections the machine never
    meets (gzio's TOT gets one from a pure reference instance, RTotA's [RD]).  minigzip's form is        's to pick
    (TL 09:2x item 3); S3 is written against this interface, a record [TDI]: a predicate [td Inv m P] (from every
    [Inv] state the run of [m] is defined and its result meets [P]) with the usual rules, and [td_sall], which lets a
    defined run's result meet any SALL post (a defined run ends at one of the leaves SALL covers).  The derived rules
    below are the ones the assembly uses.

    [TDOI] (        12:08Z, `tdo`): the same with the heap blocks a call takes and gives.  [tdo O Inv m O' P]: from
    every [Inv] state where the caller owns [O] (and any frame), the run of [m] is defined, its result [a] meets [P],
    and the caller owns [O' a] (and the same frame).  [tdo_frame] passes blocks the call does not touch;
    [tdo_perm] reorders; [tdo_drop] forgets blocks (lps's OWN is "these blocks are live": a sublist of a live set is
    one), which a harness that leaks a handle needs. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll.
Import ListNotations.
Open Scope Z_scope.

Record TDI : Type := mkTDI {
  td : forall {A : Type}, (GSt -> Prop) -> M GSt A -> (A -> GSt -> Prop) -> Prop;
  td_ret : forall {A} (Inv : GSt -> Prop) (a : A) (P : A -> GSt -> Prop),
    (forall s, Inv s -> P a s) -> td Inv (mret a) P;
  td_bind : forall {A B} (Inv : GSt -> Prop) (m : M GSt A) (k : A -> M GSt B) (Q : A -> GSt -> Prop)
      (P : B -> GSt -> Prop),
    td Inv m Q -> (forall a, td (Q a) (k a) P) -> td Inv (mbind m k) P;
  td_conseq : forall {A} (Inv Inv' : GSt -> Prop) (m : M GSt A) (P P' : A -> GSt -> Prop),
    (forall s, Inv' s -> Inv s) -> td Inv m P -> (forall a s, P a s -> P' a s) -> td Inv' m P';
  td_ex : forall {A X} (Inv : X -> GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
    (forall x, td (Inv x) m P) -> td (fun s => exists x, Inv x s) m P;
  td_sall : forall {A} (Inv : GSt -> Prop) (m : M GSt A) (P P' : A -> GSt -> Prop),
    td Inv m P -> SALL Inv m P' -> td Inv m (fun a s => P a s /\ P' a s)
}.

Section TDFacts.
Variable T : TDI.
Local Notation TD := (td T).

Lemma TD_ret : forall {A} (Inv : GSt -> Prop) (a : A) (P : A -> GSt -> Prop),
  (forall s, Inv s -> P a s) -> TD Inv (mret a) P.
Proof. exact (@td_ret T). Qed.

Lemma TD_bind : forall {A B} (Inv : GSt -> Prop) (m : M GSt A) (k : A -> M GSt B) (Q : A -> GSt -> Prop)
    (P : B -> GSt -> Prop),
  TD Inv m Q -> (forall a, TD (Q a) (k a) P) -> TD Inv (mbind m k) P.
Proof. exact (@td_bind T). Qed.

Lemma TD_pre : forall {A} (Inv Inv' : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  (forall s, Inv' s -> Inv s) -> TD Inv m P -> TD Inv' m P.
Proof. intros A Inv Inv' m P H X. exact (td_conseq T Inv Inv' m P P H X (fun a s Y => Y)). Qed.

Lemma TD_mono : forall {A} (Inv : GSt -> Prop) (m : M GSt A) (P P' : A -> GSt -> Prop),
  TD Inv m P -> (forall a s, P a s -> P' a s) -> TD Inv m P'.
Proof. intros A Inv m P P' X H. exact (td_conseq T Inv Inv m P P' (fun s Y => Y) X H). Qed.

Lemma TD_ex : forall {A X} (Inv : X -> GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  (forall x, TD (Inv x) m P) -> TD (fun s => exists x, Inv x s) m P.
Proof. exact (@td_ex T). Qed.

(** A pure conjunct of the precondition, on the left or on the right. *)
Lemma TD_pure_l : forall {A} (Pr : Prop) (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  (Pr -> TD Inv m P) -> TD (fun s => Pr /\ Inv s) m P.
Proof.
  intros A Pr Inv m P H. apply (TD_pre (fun s => exists _ : Pr, Inv s)).
  - intros s [Hp Hs]. exists Hp. exact Hs.
  - apply (TD_ex (fun (_ : Pr) s => Inv s)). intros Hp. exact (H Hp).
Qed.

Lemma TD_pure_r : forall {A} (Pr : Prop) (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  (Pr -> TD Inv m P) -> TD (fun s => Inv s /\ Pr) m P.
Proof.
  intros A Pr Inv m P H. apply (TD_pre (fun s => Pr /\ Inv s)); [intros s [X Y]; exact (conj Y X)|].
  apply TD_pure_l. exact H.
Qed.

Lemma TD_or : forall {A} (I1 I2 : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  TD I1 m P -> TD I2 m P -> TD (fun s => I1 s \/ I2 s) m P.
Proof.
  intros A I1 I2 m P H1 H2. apply (TD_pre (fun s => exists b : bool, if b then I1 s else I2 s)).
  - intros s [X|X]; [exists true| exists false]; exact X.
  - apply (TD_ex (fun (b : bool) s => if b then I1 s else I2 s)). intros [|]; assumption.
Qed.

(** A precondition no state meets. *)
Lemma TD_false : forall {A} (m : M GSt A) (P : A -> GSt -> Prop), TD (fun _ => False) m P.
Proof.
  intros A m P. apply (TD_pre (fun s => exists x : False, True)); [intros s []|].
  apply (TD_ex (fun (_ : False) _ => True)). intros [].
Qed.

(** [massert true] is [mret tt]. *)
Lemma TD_massert : forall (Inv : GSt -> Prop) (c : bool), c = true -> TD Inv (massert c) (fun _ s => Inv s).
Proof. intros Inv c ->. apply TD_ret. intros s Hs. exact Hs. Qed.

(** Fix the precondition's state. *)
Lemma TD_point : forall {A} (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  (forall s1, Inv s1 -> TD (fun s => s = s1) m P) -> TD Inv m P.
Proof.
  intros A Inv m P H. apply (TD_pre (fun s => exists s1, Inv s1 /\ s = s1)); [intros s Hs; exists s; split; [exact Hs| reflexivity]|].
  apply (TD_ex (fun s1 s => Inv s1 /\ s = s1)). intros s1. apply TD_pure_l. intros Hs1. exact (H s1 Hs1).
Qed.

(** A callee: its defined run, and a SALL post. *)
Lemma TD_call : forall {A} (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  TD Inv m (fun _ _ => True) -> SALL Inv m P -> TD Inv m P.
Proof.
  intros A Inv m P X S. eapply TD_mono; [exact (td_sall T Inv m _ P X S)|]. intros a s [_ H]. exact H.
Qed.

End TDFacts.

(** ** With ownership *)

Record TDOI : Type := mkTDOI {
  tdo : forall {A : Type}, list bptr -> (GSt -> Prop) -> M GSt A -> (A -> list bptr) -> (A -> GSt -> Prop) -> Prop;
  tdo_ret : forall {A} (O : list bptr) (Inv : GSt -> Prop) (a : A) (P : A -> GSt -> Prop),
    (forall s, Inv s -> P a s) -> tdo O Inv (mret a) (fun _ => O) P;
  tdo_bind : forall {A B} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (k : A -> M GSt B) (O1 : A -> list bptr)
      (Q : A -> GSt -> Prop) (O2 : B -> list bptr) (P : B -> GSt -> Prop),
    tdo O Inv m O1 Q -> (forall a, tdo (O1 a) (Q a) (k a) O2 P) -> tdo O Inv (mbind m k) O2 P;
  tdo_conseq : forall {A} (O : list bptr) (Inv Inv' : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
      (P P' : A -> GSt -> Prop),
    (forall s, Inv' s -> Inv s) -> tdo O Inv m O' P -> (forall a s, P a s -> P' a s) -> tdo O Inv' m O' P';
  tdo_ex : forall {A X} (O : list bptr) (Inv : X -> GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
      (P : A -> GSt -> Prop),
    (forall x, tdo O (Inv x) m O' P) -> tdo O (fun s => exists x, Inv x s) m O' P;
  tdo_sall : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
      (P P' : A -> GSt -> Prop),
    tdo O Inv m O' P -> SALL Inv m P' -> tdo O Inv m O' (fun a s => P a s /\ P' a s);
  tdo_frame : forall {A} (O X : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
      (P : A -> GSt -> Prop),
    tdo O Inv m O' P -> tdo (O ++ X) Inv m (fun a => O' a ++ X) P;
  tdo_perm : forall {A} (O1 O2 : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
      (P : A -> GSt -> Prop),
    Permutation O1 O2 -> tdo O1 Inv m O' P -> tdo O2 Inv m O' P;
  tdo_weak : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O1 O2 : A -> list bptr)
      (P : A -> GSt -> Prop),
    (forall a s, P a s -> exists Y, Permutation (O1 a) (O2 a ++ Y)) -> tdo O Inv m O1 P -> tdo O Inv m O2 P
}.

Section TDOFacts.
Variable T : TDOI.
Local Notation TDO := (tdo T).

Lemma TDO_ret : forall {A} (O : list bptr) (Inv : GSt -> Prop) (a : A) (P : A -> GSt -> Prop),
  (forall s, Inv s -> P a s) -> TDO O Inv (mret a) (fun _ => O) P.
Proof. exact (@tdo_ret T). Qed.

(** The returned value fixes the ownership after. *)
Lemma TDO_ret' : forall {A} (O : list bptr) (Inv : GSt -> Prop) (a : A) (O' : A -> list bptr) (P : A -> GSt -> Prop),
  O' a = O -> (forall s, Inv s -> P a s) -> TDO O Inv (mret a) O' P.
Proof.
  intros A O Inv a O' P E H.
  apply (tdo_conseq T O Inv Inv (mret a) O' (fun a' s => a' = a /\ P a s)); [intros s Hs; exact Hs| |intros a' s [-> Hp]; exact Hp].
  apply (tdo_weak T O Inv (mret a) (fun _ => O) O'); [intros a' s [-> _]; exists []; rewrite app_nil_r, E; apply Permutation_refl|].
  apply tdo_ret. intros s Hs. split; [reflexivity| exact (H s Hs)].
Qed.

Lemma TDO_bind : forall {A B} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (k : A -> M GSt B)
    (O1 : A -> list bptr) (Q : A -> GSt -> Prop) (O2 : B -> list bptr) (P : B -> GSt -> Prop),
  TDO O Inv m O1 Q -> (forall a, TDO (O1 a) (Q a) (k a) O2 P) -> TDO O Inv (mbind m k) O2 P.
Proof. exact (@tdo_bind T). Qed.

Lemma TDO_pre : forall {A} (O : list bptr) (Inv Inv' : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall s, Inv' s -> Inv s) -> TDO O Inv m O' P -> TDO O Inv' m O' P.
Proof. intros A O Inv Inv' m O' P H X. exact (tdo_conseq T O Inv Inv' m O' P P H X (fun a s Y => Y)). Qed.

Lemma TDO_mono : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P P' : A -> GSt -> Prop),
  TDO O Inv m O' P -> (forall a s, P a s -> P' a s) -> TDO O Inv m O' P'.
Proof. intros A O Inv m O' P P' X H. exact (tdo_conseq T O Inv Inv m O' P P' (fun s Y => Y) X H). Qed.

Lemma TDO_ex : forall {A X} (O : list bptr) (Inv : X -> GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall x, TDO O (Inv x) m O' P) -> TDO O (fun s => exists x, Inv x s) m O' P.
Proof. exact (@tdo_ex T). Qed.

Lemma TDO_pure_l : forall {A} (Pr : Prop) (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (Pr -> TDO O Inv m O' P) -> TDO O (fun s => Pr /\ Inv s) m O' P.
Proof.
  intros A Pr O Inv m O' P H. apply (TDO_pre O (fun s => exists _ : Pr, Inv s)).
  - intros s [Hp Hs]. exists Hp. exact Hs.
  - apply (TDO_ex O (fun (_ : Pr) s => Inv s)). intros Hp. exact (H Hp).
Qed.

Lemma TDO_false : forall {A} (O : list bptr) (m : M GSt A) (O' : A -> list bptr) (P : A -> GSt -> Prop),
  TDO O (fun _ => False) m O' P.
Proof.
  intros A O m O' P. apply (TDO_pre O (fun s => exists x : False, True)); [intros s []|].
  apply (TDO_ex O (fun (_ : False) _ => True)). intros [].
Qed.

Lemma TDO_massert : forall (O : list bptr) (Inv : GSt -> Prop) (c : bool), c = true ->
  TDO O Inv (massert c) (fun _ => O) (fun _ s => Inv s).
Proof. intros O Inv c ->. apply TDO_ret. intros s Hs. exact Hs. Qed.

Lemma TDO_point : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall s1, Inv s1 -> TDO O (fun s => s = s1) m O' P) -> TDO O Inv m O' P.
Proof.
  intros A O Inv m O' P H.
  apply (TDO_pre O (fun s => exists s1, Inv s1 /\ s = s1)); [intros s Hs; exists s; split; [exact Hs| reflexivity]|].
  apply (TDO_ex O (fun s1 s => Inv s1 /\ s = s1)). intros s1. apply TDO_pure_l. intros Hs1. exact (H s1 Hs1).
Qed.

Lemma TDO_call : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  TDO O Inv m O' (fun _ _ => True) -> SALL Inv m P -> TDO O Inv m O' P.
Proof.
  intros A O Inv m O' P X S. eapply TDO_mono; [exact (tdo_sall T O Inv m O' _ P X S)|]. intros a s [_ H]. exact H.
Qed.

(** A call that takes and gives nothing, at any ownership. *)
Lemma TDO_frame0 : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  TDO [] Inv m (fun _ => []) P -> TDO O Inv m (fun _ => O) P.
Proof. intros A O Inv m P X. exact (tdo_frame T [] O Inv m (fun _ => []) P X). Qed.

Lemma TDO_frame : forall {A} (O X : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  TDO O Inv m O' P -> TDO (O ++ X) Inv m (fun a => O' a ++ X) P.
Proof. exact (@tdo_frame T). Qed.

(** Reorder what the caller owns before, or after. *)
Lemma TDO_permO : forall {A} (O1 O2 : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  Permutation O1 O2 -> TDO O1 Inv m O' P -> TDO O2 Inv m O' P.
Proof. exact (@tdo_perm T). Qed.

Lemma TDO_permO' : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O1' O2' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall a, Permutation (O1' a) (O2' a)) -> TDO O Inv m O1' P -> TDO O Inv m O2' P.
Proof.
  intros A O Inv m O1' O2' P HP X. apply (tdo_weak T O Inv m O1' O2' P); [| exact X].
  intros a s _. exists []. rewrite app_nil_r. exact (HP a).
Qed.

(** Forget blocks after (OWN is "these are live": a part of a live set is one). *)
Lemma TDO_drop : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O1 O2 : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall a, exists Y, Permutation (O1 a) (O2 a ++ Y)) -> TDO O Inv m O1 P -> TDO O Inv m O2 P.
Proof. intros A O Inv m O1 O2 P H X. apply (tdo_weak T O Inv m O1 O2 P); [intros a s _; exact (H a)| exact X]. Qed.

(** Ownership after, rewritten under the post. *)
Lemma TDO_eqO' : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O1 O2 : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall a s, P a s -> O1 a = O2 a) -> TDO O Inv m O1 P -> TDO O Inv m O2 P.
Proof.
  intros A O Inv m O1 O2 P E X. apply (tdo_weak T O Inv m O1 O2 P); [| exact X].
  intros a s Hp. exists []. rewrite app_nil_r, (E a s Hp). apply Permutation_refl.
Qed.

End TDOFacts.
