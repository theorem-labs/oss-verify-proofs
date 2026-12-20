(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Service.
Import -(notations) DslState.
Import Exc ListNotations.

Section Callbacks.
Context {St ptr T H : Type}.
Variable env : policy.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
#[local] Abbreviation DS := (dstate ptr T H).
#[local] Abbreviation credit := (nat -> DS -> St -> account env -> State.Model -> Prop).

Definition push (d : DS) b p req :=
  sd_blocks d ((b, (p, req)) :: d_blocks d).
Definition pop (d : DS) b := sd_blocks d (blk_remove b (d_blocks d)).

(* The callback provider budgets individual successful allocations. A refusal
   on an alternative path can reach Unr. A witness path must allocate. *)
Record provider (inv : credit) := {
  balance : forall k d st p mo, inv k d st p mo -> funded env p mo;
  allocate : forall k d st p mo b req, inv (S k) d st p mo -> req_okT (ZA b req) ->
    safe env (liftP (alloc req) d st) p mo
      (fun x p' mo' => match x with
       | ((None, _), _) => funded env p' mo'
       | ((Some v, d'), st') => inv k (push d' b v req) st' p' mo'
       end) /\
    returns env (liftP (alloc req) d st) mo
      (fun x p' mo' => match x with
       | ((None, _), _) => False
       | ((Some v, d'), st') => inv k (push d' b v req) st' p' mo'
       end);
  release : forall k d st p mo b v req, inv k d st p mo ->
    blk_lookup b (d_blocks d) = Some (v, req) ->
    safe env (liftP (free v) d st) p mo
      (fun x p' mo' => inv k (pop (snd (fst x)) b) (snd x) p' mo') /\
    returns env (liftP (free v) d st) mo
      (fun x p' mo' => inv k (pop (snd (fst x)) b) (snd x) p' mo')
}.

Definition completes {A} (t : itree node (exc A)) p mo :=
  safe env t p mo (fun _ _ _ => True) /\ returns env t mo (fun _ _ _ => True).

Lemma serve (inv : credit) (provider_ok : provider inv) es :
  Forall req_okT es ->
  forall k d st p mo, inv k d st p mo -> (nZA es <= k)%nat ->
    completes (replayD alloc free es d st) p mo.
Proof.
  intro Bounds. induction Bounds as [|[b req|tick|b] es Bound Bounds IH];
    intros k d st p mo I0 Count.
  - split.
    + exact (conj (balance inv provider_ok _ _ _ _ _ I0) I).
    + exists ((tt,d),st), p, mo, []. exact (conj (conj eq_refl (conj eq_refl eq_refl)) I).
  - destruct k as [|k]; [inversion Count|]. apply le_S_n in Count.
    destruct (allocate inv provider_ok _ _ _ _ _ _ _ I0 Bound) as (Safe & Success).
    cbn [replayD DslPrimD.bind bindD Monad.mbind]. split.
    + eapply sequence_safe; [exact Safe|]. intros [[[v|] d'] st'] p' mo' Post.
      * exact (proj1 (IH _ _ _ _ _ Post Count)).
      * exact (conj Post I).
    + eapply sequence_returns; [exact Success|]. intros [[[v|] d'] st'] p' mo' Post.
      * exact (proj2 (IH _ _ _ _ _ Post Count)).
      * contradiction.
  - exact (IH k d st p mo I0 Count).
  - cbn [replayD DslPrimD.bind bindD getD Monad.mbind Monad.mret ebind ITree.bind fst snd].
    destruct (blk_lookup b (d_blocks d)) as [[v req]|] eqn:Lookup.
    + destruct (release inv provider_ok _ _ _ _ _ _ _ _ I0 Lookup) as (Safe & Success).
      split.
      * eapply sequence_safe; [exact Safe|]. intros [[[] d'] st'] p' mo' Post.
        exact (proj1 (IH _ _ _ _ _ Post Count)).
      * eapply sequence_returns; [exact Success|]. intros [[[] d'] st'] p' mo' Post.
        exact (proj2 (IH _ _ _ _ _ Post Count)).
    + exact (IH k d st p mo I0 Count).
Qed.
End Callbacks.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.

Lemma cleanup es : Forall req_okT (frees_of es).
Proof.
  induction es as [|[b req|tick|b] es IH]; cbn; try exact IH; try constructor.
  apply Forall_app. split; [exact IH|]. constructor; [exact I|constructor].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require HookRun.

Theorem complete_log {St ptr} env (alloc : Z -> Monad.M St (option ptr)) free
    (d : dstate ptr zt zobj) st p mo inv k {R} (final : R -> zghost) r es :
  provider env alloc free inv -> inv k d st p mo ->
  Forall req_okT es -> (nZA es <= k)%nat ->
  rev (zg_log (final r)) = es ++ frees_of es ->
  completes env (HookRun.callbacks alloc free d final r st) p mo.
Proof.
  intros Ops Credit Bounds Count E.
  unfold HookRun.callbacks. rewrite E. eapply serve; [exact Ops| |exact Credit|].
  - apply Forall_app. exact (conj Bounds (cleanup es)).
  - rewrite nZA_app, nZA_frees_of. lia.
Qed.
