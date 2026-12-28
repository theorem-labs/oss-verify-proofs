(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSim.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: its items tglob to STOT_sys (lines 15-186) without tglob_vis,
   tglob_mono, tglob_substep, STOT_path and STOT_seq, word for word; the rest of that file is left out; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that
   clear unused section variables on 12 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* ck/PATot: two judgments about one program.  [tglob]: every node on the way is safe.  [STOT]: the computation is
   silent and total, and every way through it ends in [Post].  With their rules for the monad.  No axiom, no parameter,
   no unfinished proof. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Notation M := Monad.M.

Section Glob.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.

Fixpoint tglob {R} (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => Phi n mo /\ forall rsp mo' evs, step n mo rsp mo' evs -> tglob (k rsp) mo'
  end.

Lemma tglob_bind_l : forall {A B} (t : itree node A) (f : A -> itree node B) mo,
  tglob (ITree.bind node t f) mo -> tglob t mo.
Proof using step Phi. ltac2:(PinC.pin_clear [@step; @Phi]).
  intros A B t. induction t as [r|n k IH]; intros f mo H; cbn in *; [exact I|].
  destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp mo' evs Hst. eapply IH. exact (Hk _ _ _ Hst).
Qed.

Lemma tglob_bind_r : forall {A B} (t : itree node A) (f : A -> itree node B) mo tr r mo',
  tglob (ITree.bind node t f) mo -> tpath step t mo tr r mo' -> tglob (f r) mo'.
Proof using step Phi. ltac2:(PinC.pin_clear [@step; @Phi]).
  intros A B t. induction t as [r0|n k IH]; intros f mo tr r mo' H Hp; cbn in *.
  - destruct Hp as (<- & -> & ->). exact H.
  - destruct H as [_ Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & ->).
    eapply IH; [exact (Hk _ _ _ Hst)| exact Hp].
Qed.

Lemma tglob_bind : forall {A B} (t : itree node A) (f : A -> itree node B) mo,
  tglob t mo -> (forall tr r mo', tpath step t mo tr r mo' -> tglob (f r) mo') -> tglob (ITree.bind node t f) mo.
Proof using step Phi. ltac2:(PinC.pin_clear [@step; @Phi]).
  intros A B t. induction t as [r0|n k IH]; intros f mo H Hf; cbn in *.
  - apply (Hf []). repeat split; reflexivity.
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp mo' evs Hst. apply IH; [exact (Hk _ _ _ Hst)|].
    intros tr r mo'' Hp. apply (Hf (evs ++ tr)). exists rsp, mo', evs, tr. auto.
Qed.

Lemma tglob_ebind_l : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo,
  tglob (ebind t f) mo -> tglob t mo.
Proof using step Phi. ltac2:(PinC.pin_clear [@step; @Phi]). intros A B t f mo H. unfold ebind in H. eapply tglob_bind_l.
  exact H. Qed.

Lemma tglob_ebind_r : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo tr a mo',
  tglob (ebind t f) mo -> tpath step t mo tr (Ok a) mo' -> tglob (f a) mo'.
Proof using step Phi. ltac2:(PinC.pin_clear [@step; @Phi]). intros A B t f mo tr a mo' H Hp. unfold ebind in H. exact
  (tglob_bind_r _ _ _ _ _ _ H Hp). Qed.

Lemma tglob_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo,
  tglob t mo -> (forall tr a mo', tpath step t mo tr (Ok a) mo' -> tglob (f a) mo') -> tglob (ebind t f) mo.
Proof using step Phi. ltac2:(PinC.pin_clear [@step; @Phi]).
  intros A B t f mo H Hf. unfold ebind. apply tglob_bind; [exact H|].
  intros tr [|a] mo' Hp; cbn; [exact I| exact (Hf _ _ _ Hp)].
Qed.

End Glob.

Lemma tglob_trivial : forall step (Phi : node -> Model -> Prop) {R} (t : itree node R) mo,
  (forall n mo1, Phi n mo1) -> tglob step Phi t mo.
Proof.
  intros step Phi R t. induction t as [r|n k IH]; intros mo HP; cbn; [exact I|].
  split; [apply HP|]. intros; apply IH; exact HP.
Qed.

Section Stot.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable texit_ : forall R, itree node R -> Model -> list event -> Prop.

Definition STOT {A} (t : itree node (exc (A * St))) (mo : Model) (Post : A -> St -> Model -> Prop) : Prop :=
  (forall tr r mo', tpath step t mo tr r mo' -> tr = [] /\ exists a s', r = Ok (a, s') /\ Post a s' mo')
  /\ (forall tr, ~ texit_ _ t mo tr)
  /\ (exists r mo', tpath step t mo [] r mo').

Lemma STOT_mono {A} (t : itree node (exc (A * St))) mo (P P' : A -> St -> Model -> Prop) :
  STOT t mo P -> (forall a s mo1, P a s mo1 -> P' a s mo1) -> STOT t mo P'.
Proof using St step texit_. ltac2:(PinC.pin_clear [@St; @step; @texit_]).
  intros (S1 & S2 & S3) HP. split; [| split; [exact S2| exact S3]].
  intros tr r mo' Hp. destruct (S1 _ _ _ Hp) as (-> & a & s' & -> & H). split; [reflexivity|]. exists a, s'. auto.
Qed.

End Stot.

Arguments STOT {St} step texit_ {A} t mo Post.

Section StotRules.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable exit_ : node -> Model -> word -> Model -> Prop.
Local Notation STOT := (STOT step (fun R0 => texit (R:=R0) step exit_)).

Lemma STOT_ret {A} (a : A) (s : St) mo : STOT (mret a s) mo (fun a' s' mo' => a' = a /\ s' = s /\ mo' = mo).
Proof using St step exit_. ltac2:(PinC.pin_clear [@St; @step; @exit_]).
  split; [| split].
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). split; [reflexivity|]. exists a, s. auto.
  - intros tr Hx. exact Hx.
  - exists (Ok (a, s)), mo. cbn. auto.
Qed.

Lemma STOT_upd (f : St -> St) (s : St) mo : STOT (mupd f s) mo (fun _ s' mo' => s' = f s /\ mo' = mo).
Proof using St step exit_. ltac2:(PinC.pin_clear [@St; @step; @exit_]).
  split; [| split].
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). split; [reflexivity|]. exists tt, (f s). auto.
  - intros tr Hx. exact Hx.
  - exists (Ok (tt, f s)), mo. cbn. auto.
Qed.

Lemma STOT_get (s : St) mo : STOT (mget s) mo (fun a s' mo' => a = s /\ s' = s /\ mo' = mo).
Proof using St step exit_. ltac2:(PinC.pin_clear [@St; @step; @exit_]).
  split; [| split].
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). split; [reflexivity|]. exists s, s. auto.
  - intros tr Hx. exact Hx.
  - exists (Ok (s, s)), mo. cbn. auto.
Qed.

Lemma STOT_bind {A B} (m : M St A) (k : A -> M St B) (s : St) mo (P1 : A -> St -> Model -> Prop) (P : B -> St -> Model -> Prop) :
  STOT (m s) mo P1 -> (forall a s' mo', P1 a s' mo' -> STOT (k a s') mo' P) -> STOT (mbind m k s) mo P.
Proof using St step exit_. ltac2:(PinC.pin_clear [@St; @step; @exit_]).
  intros (S1 & S2 & (r0 & mo0 & S3)) Hk. split; [| split].
  - intros tr r mo' Hp. unfold mbind in Hp. apply tpath_ebind in Hp.
    destruct Hp as [[Hp ->]|(tr1 & [a s1] & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + destruct (S1 _ _ _ Hp) as (_ & a & s' & E & _). discriminate.
    + destruct (S1 _ _ _ Hp1) as (-> & a' & s'' & E & HP1). injection E as <- <-. cbn [fst snd] in Hp2.
      destruct (Hk _ _ _ HP1) as (K1 & _ & _). destruct (K1 _ _ _ Hp2) as (-> & b & s2 & -> & HP). split; [reflexivity|]. exists b, s2. auto.
  - intros tr Hx. unfold mbind in Hx. apply texit_ebind in Hx. destruct Hx as [Hx|(tr1 & [a s1] & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + exact (S2 _ Hx).
    + destruct (S1 _ _ _ Hp1) as (-> & a' & s'' & E & HP1). injection E as <- <-. cbn [fst snd] in Hx2.
      destruct (Hk _ _ _ HP1) as (_ & K2 & _). exact (K2 _ Hx2).
  - destruct (S1 _ _ _ S3) as (_ & a & s' & -> & HP1). destruct (Hk _ _ _ HP1) as (_ & _ & (r1 & mo1 & K3)).
    exists r1, mo1. unfold mbind. apply tpath_ebind. destruct r1 as [|[b s2]].
    + exfalso. destruct (Hk _ _ _ HP1) as (K1 & _ & _). destruct (K1 _ _ _ K3) as (_ & ? & ? & E & _). discriminate.
    + right. exists [], (a, s'), mo0, []. auto.
Qed.

Lemma STOT_sys {A} (n : node) (dec : resp -> option A) (s : St) mo (P : A -> St -> Model -> Prop) :
  (forall rsp mo' evs, step n mo rsp mo' evs -> evs = [] /\ exists a, dec rsp = Some a /\ P a s mo') ->
  (forall code mo', ~ exit_ n mo code mo') ->
  (exists rsp mo' evs, step n mo rsp mo' evs) ->
  STOT (msys n dec s) mo P.
Proof using St step exit_. ltac2:(PinC.pin_clear [@St; @step; @exit_]).
  intros Hst Hne (rsp0 & mo0 & evs0 & Hex). split; [| split].
  - intros tr r mo' Hp. unfold msys in Hp. apply tpath_enode in Hp. destruct Hp as (rsp & Hs & ->).
    destruct (Hst _ _ _ Hs) as (-> & a & -> & HP). split; [reflexivity|]. exists a, s. auto.
  - intros tr Hx. unfold msys in Hx. apply texit_enode in Hx. destruct Hx as (code & mo' & Hx & _). exact (Hne _ _ Hx).
  - destruct (Hst _ _ _ Hex) as (-> & a & Hd & _). exists (Ok (a, s)), mo0. unfold msys. apply tpath_enode. exists rsp0. rewrite Hd. auto.
Qed.

End StotRules.
