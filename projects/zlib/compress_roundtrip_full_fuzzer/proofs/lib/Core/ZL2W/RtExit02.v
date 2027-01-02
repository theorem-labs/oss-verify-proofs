(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtExit02 (unit-d,           ; pc-inflate's        finding: the graded halts_plain row allows exits [0; 2]).
    NEW. Route (A) (          s1).
    Semantics-free: [tok P Q t], every node of [t] satisfies [P] and every Ok leaf's value satisfies [Q] (over ALL
    answers, so no lps reasoning), and its rules over Spec/Monad's combinators. Used by ZL2W/RtExit02G / I / M / T. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Section Tok.
Variable P : node -> Prop.

Fixpoint tok {A} (Q : A -> Prop) (t : itree node (exc A)) : Prop :=
  match t with
  | Ret r => match r with Unr => True | Ok a => Q a end
  | Vis n k => P n /\ forall rsp, tok Q (k rsp)
  | Pick k => forall bs, tok Q (k bs)
  end.

Lemma tok_mono : forall {A} (t : itree node (exc A)) (Q Q' : A -> Prop),
  tok Q t -> (forall a, Q a -> Q' a) -> tok Q' t.
Proof.
  intros A t. induction t as [r|n k IH|k IH]; intros Q Q' H HQ; cbn [tok] in *.
  - destruct r as [|a]; [exact I| exact (HQ a H)].
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp. exact (IH rsp Q Q' (Hk rsp) HQ).
  - intros bs. exact (IH bs Q Q' (H bs) HQ).
Qed.

Lemma tok_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) (Q1 : A -> Prop)
    (Q2 : B -> Prop),
  tok Q1 t -> (forall a, Q1 a -> tok Q2 (f a)) -> tok Q2 (ebind t f).
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f Q1 Q2 H Hf; unfold ebind in *; cbn [ITree.bind tok] in *.
  - destruct r as [|a]; cbn [tok]; [exact I| exact (Hf a H)].
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp. exact (IH rsp f Q1 Q2 (Hk rsp) Hf).
  - intros bs. exact (IH bs f Q1 Q2 (H bs) Hf).
Qed.

(** the monadic form: from every state *)
Definition mok {St A} (Q : A -> Prop) (m : @M St A) : Prop := forall s, tok (fun p => Q (fst p)) (m s).

Lemma mok_mono : forall {St A} (m : @M St A) (Q Q' : A -> Prop), mok Q m -> (forall a, Q a -> Q' a) -> mok Q' m.
Proof. intros St A m Q Q' H HQ s. eapply tok_mono; [exact (H s)|]. intros p. apply HQ. Qed.

Lemma mok_ret : forall {St A} (Q : A -> Prop) (a : A), Q a -> mok Q (@mret St A a).
Proof. intros St A Q a H s. unfold mret; cbn [tok fst]; exact H. Qed.

Lemma mok_unr : forall {St A} (Q : A -> Prop), mok Q (@munr St A).
Proof. intros St A Q s. unfold munr; cbn [tok]; exact I. Qed.

Lemma mok_get : forall {St} (Q : St -> Prop), (forall s, Q s) -> mok Q (@mget St).
Proof. intros St Q H s. unfold mget; cbn [tok fst]; apply H. Qed.

Lemma mok_upd : forall {St} (f : St -> St) (Q : unit -> Prop), Q tt -> mok Q (@mupd St f).
Proof. intros St f Q H s. unfold mupd; cbn [tok fst]; exact H. Qed.

Lemma mok_put : forall {St} (s0 : St) (Q : unit -> Prop), Q tt -> mok Q (@mput St s0).
Proof. intros St s0 Q H s. unfold mput; cbn [tok fst]; exact H. Qed.

Lemma mok_pick : forall {St} n (Q : list Z -> Prop), (forall bs, Q (fit n bs)) -> mok Q (@mpick St n).
Proof. intros St n Q H s. unfold mpick; cbn [tok fst]; intros bs. apply H. Qed.

Lemma mok_sys : forall {St A} n (dec : resp -> option A) (Q : A -> Prop),
  P n -> (forall rsp a, dec rsp = Some a -> Q a) -> mok Q (@msys St A n dec).
Proof.
  intros St A n dec Q Hn Hd s. unfold msys, enode. cbn [tok]. split; [exact Hn|]. intros rsp.
  destruct (dec rsp) as [a|] eqn:E; cbn [tok fst]; [exact (Hd rsp a E)| exact I].
Qed.

Lemma mok_bind : forall {St A B} (m : @M St A) (f : A -> @M St B) (Q1 : A -> Prop) (Q2 : B -> Prop),
  mok Q1 m -> (forall a, Q1 a -> mok Q2 (f a)) -> mok Q2 (mbind m f).
Proof.
  intros St A B m f Q1 Q2 H Hf s. unfold mbind.
  apply (tok_ebind (m s) _ (fun p => Q1 (fst p))); [exact (H s)|].
  intros [a s1] Ha. exact (Hf a Ha s1).
Qed.

Lemma mok_if : forall {St A} (b : bool) (m1 m2 : @M St A) (Q : A -> Prop),
  mok Q m1 -> mok Q m2 -> mok Q (if b then m1 else m2).
Proof. intros St A b m1 m2 Q H1 H2. destruct b; assumption. Qed.

Lemma mok_loop : forall {St X R} (I : X -> Prop) (Q : R -> Prop) (body : X -> @M St (X + R)%type) fuel x,
  (forall x, I x -> mok (fun s => match s with inl x' => I x' | inr r => Q r end) (body x)) ->
  I x -> mok Q (mloop fuel body x).
Proof.
  intros St X R I Q body fuel. induction fuel as [|fuel IH]; intros x Hb Hx; cbn [mloop].
  - apply mok_unr.
  - eapply mok_bind; [exact (Hb x Hx)|]. intros [x'|r] H; [exact (IH x' Hb H)| exact (mok_ret Q r H)].
Qed.

End Tok.
