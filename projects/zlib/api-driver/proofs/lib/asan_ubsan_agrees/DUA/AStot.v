(*           (ASan row, 7a' / 7b' piece 1; trial, union library e1/envuni;                      ): the bridge from the
   relocated tree's model-level totality of the ASan allocator (Spec.AsanCtrlProps.gtotal: every path, under answers
   that satisfy good_answer, ends in P) to Part D's run-level totality STOT under the lockstep's global guard PhiPA.
   The kernel side is ONE per-event obligation (aev_ok): at an allocator event's node, under the guard and a kernel
   agreement AKL, every response is silent, decodes to a good answer and keeps AKL, there is no exit, and some response
   exists. Part D's raw_malloc_STOT is the same shape over mallocng (Spec/PTotal.membed_stot). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad STree StepB RSim PTotal AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

(** one guarded node followed by a total continuation is total *)
Lemma STOT_ebind_enode {A B} (n : node) (dec : resp -> option A) (g : A -> itree node (exc (B * PStateA))) mo
    (Q : A -> Model -> Prop) (P : B -> PStateA -> Model -> Prop) :
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> evs = [] /\ exists a, dec rsp = Some a /\ Q a mo') ->
  (forall code mo', ~ nexit n mo code mo') ->
  (exists rsp mo' evs, nstep n mo rsp mo' evs) ->
  (forall a mo', Q a mo' -> STOTA (g a) mo' P) ->
  STOTA (ebind (enode n dec) g) mo P.
Proof.
  intros Hst Hne (rsp0 & mo0 & evs0 & Hex) Hg. split; [| split].
  - intros tr r mo' Hp. apply tpath_ebind in Hp. destruct Hp as [[Hp ->]|(tr1 & a & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + apply tpath_enode in Hp. destruct Hp as (rsp & Hs & Hr). destruct (Hst _ _ _ Hs) as (_ & a & Hd & _).
      rewrite Hd in Hr. discriminate.
    + apply tpath_enode in Hp1. destruct Hp1 as (rsp & Hs & Hr). destruct (Hst _ _ _ Hs) as (-> & a' & Hd & HQ).
      rewrite Hd in Hr. injection Hr as <-. destruct (Hg _ _ HQ) as (G1 & _ & _). exact (G1 _ _ _ Hp2).
  - intros tr Hx. apply texit_ebind in Hx. destruct Hx as [Hx|(tr1 & a & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + apply texit_enode in Hx. destruct Hx as (code & mo' & Hx & _). exact (Hne _ _ Hx).
    + apply tpath_enode in Hp1. destruct Hp1 as (rsp & Hs & Hr). destruct (Hst _ _ _ Hs) as (-> & a' & Hd & HQ).
      rewrite Hd in Hr. injection Hr as <-. destruct (Hg _ _ HQ) as (_ & G2 & _). exact (G2 _ Hx2).
  - destruct (Hst _ _ _ Hex) as (-> & a & Hd & HQ). destruct (Hg _ _ HQ) as (_ & _ & (r1 & mo1 & G3)).
    exists r1, mo1. apply tpath_ebind. destruct r1 as [|r1].
    + right. exists [], a, mo0, []. split; [apply tpath_enode; exists rsp0; rewrite Hd; auto|]. auto.
    + right. exists [], a, mo0, []. split; [apply tpath_enode; exists rsp0; rewrite Hd; auto|]. auto.
Qed.

Section AStot. Context {rc : runConstT}.
Variable AV : list (Z * Z).            (* the ranges an anonymous answer must avoid (amalloc_total's AV) *)
Variable AKL : Model -> Prop.          (* the kernel model agrees with the allocator's view *)

(** the kernel obligation of one allocator event (at an event the model's totality already has a good answer) *)
Definition aev_ok (e : aev) : Prop :=
  forall (n : node) (dec : resp -> option Z), aev_tree ATOP e = enode n dec -> (exists a, good_answer AV ATOP e a) ->
  forall mo, AKL mo -> PhiPA n mo ->
    (forall rsp mo' evs, nstep n mo rsp mo' evs ->
       evs = [] /\ exists a, dec rsp = Some a /\ good_answer AV ATOP e a /\ AKL mo')
    /\ (forall code mo', ~ nexit n mo code mo')
    /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).

(** the events a tree may raise (the allocator's own: its fixed and anonymous maps, unmaps, protects); the kernel
    obligation is owed only for them *)
Variable EV : aev -> Prop.
Hypothesis AEV : forall e, EV e -> aev_ok e.

Fixpoint tevents {R} (t : AM R) : Prop :=
  match t with
  | SRet _ => True
  | SVis e k => EV e /\ forall z, tevents (k z)
  end.

Theorem amembed_stot : forall {R} (P : R -> Prop) (t : AM R) m s mo,
  AKL mo -> tevents t -> gtotal AV ATOP P t m -> tglob nstep PhiPA (amembed t s) mo ->
  STOTA (amembed t s) mo (fun r s' mo' => P r /\ s' = s /\ AKL mo').
Proof.
  intros R P t. induction t as [r|e k IH]; intros m s mo HK Hev Hg HT.
  - assert (HP : P r) by (destruct m; exact Hg).
    eapply STOT_mono; [apply STOT_ret|].
    intros a s' mo' (-> & -> & ->). auto.
  - destruct m as [|m]; [destruct Hg|]. destruct Hg as [(a0 & Ha0) Hk].
    assert (NE : exists n dec, aev_tree ATOP e = enode n dec).
    { destruct e; cbn [aev_tree]; try (eexists _, _; reflexivity). cbn [good_answer] in Ha0. destruct Ha0. }
    destruct NE as (n & dec & Hn).
    cbn [amembed] in HT |- *. rewrite Hn in HT |- *.
    unfold ebind, enode in HT. cbn [tglob ITree.bind] in HT. destruct HT as [Hphi HTk].
    destruct Hev as [HEe Hevk].
    destruct (AEV e HEe n dec Hn (ex_intro _ a0 Ha0) mo HK Hphi) as (Hst & Hne & Hex).
    apply (STOT_ebind_enode n dec (fun z => amembed (k z) s) mo (fun a mo' => good_answer AV ATOP e a /\ AKL mo' /\
             tglob nstep PhiPA (amembed (k a) s) mo')).
    + intros rsp mo' evs Hs. destruct (Hst _ _ _ Hs) as (-> & a & Hd & Hga & HK').
      split; [reflexivity|]. exists a. split; [exact Hd|]. split; [exact Hga|]. split; [exact HK'|].
      specialize (HTk _ _ _ Hs). rewrite Hd in HTk. cbn [ITree.bind] in HTk. exact HTk.
    + exact Hne.
    + exact Hex.
    + intros a mo' (Hga & HK' & HT'). exact (IH a m s mo' HK' (Hevk a) (Hk a Hga) HT').
Qed.
End AStot.
