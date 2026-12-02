(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioHarness GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import WPathA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section Generic.
Context {Mo : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops Mo ptr DS IS.
Variable hops : h_ops Mo.
Variable gfuel : nat.
Variable RT : forall A, (A -> Prop) -> Mo A -> Prop.
Hypothesis RT_bind : forall A B (P : B -> Prop) (m : Mo A) (k : A -> Mo B),
  (forall a, RT B P (k a)) -> RT B P (gbind ops m k).
Hypothesis RT_ret : forall A (P : A -> Prop) (a : A), P a -> RT A P (gret ops a).

(** The rest of a call (after mkstemp created the file): 0, or -1 after a [goto exit]. *)
Lemma fuzz_rest_p_rets : forall d, RT Z (fun r => r = 0 \/ r = -1) (fuzz_rest_p ops hops gfuel d).
Proof.
  intros d. unfold fuzz_rest_p. cbv zeta.
  apply RT_bind. intros mcell. apply RT_bind. intros file. apply RT_bind. intros [file' stop].
  apply RT_bind. intros _. apply RT_bind. intros _. apply RT_bind. intros _.
  apply RT_ret. destruct stop; [right| left]; reflexivity.
Qed.

(** fuzz_one_p's result: 0 when mkstemp is refused (patch 05), else the rest's. *)
Lemma fuzz_one_p_rets : forall d, RT Z (fun r => r = 0 \/ r = -1) (fuzz_one_p ops hops gfuel d).
Proof.
  intros d. unfold fuzz_one_p.
  apply RT_bind. intros [fd|e].
  - apply RT_bind. intros _. apply fuzz_rest_p_rets.
  - apply RT_ret. left. reflexivity.
Qed.

End Generic.

(** Every [Ok] leaf of a tree satisfies [P]. *)
Fixpoint etall {R} (P : R -> Prop) (t : itree node (exc R)) : Prop :=
  match t with
  | Ret Unr => True
  | Ret (Ok r) => P r
  | Vis _ k => forall rsp, etall P (k rsp)
  | Pick k => forall bs, etall P (k bs)
  end.

Lemma etall_true : forall {R} (t : itree node (exc R)), etall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH|k IH]; cbn; auto. Qed.

Lemma etall_ebind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (t : itree node (exc A)) (f : A -> itree node (exc B)),
  etall P t -> (forall a, P a -> etall Q (f a)) -> etall Q (ebind t f).
Proof.
  induction t as [[|a]|n k IH|k IH]; cbn; intros f H HF; [exact I| apply HF; exact H| |].
  - intros rsp. apply IH; [apply H| exact HF].
  - intros bs. apply IH; [apply H| exact HF].
Qed.

Section State.
Context {St : Type}.

(** Every result a run from any state can give satisfies [P]. *)
Definition srets {A} (P : A -> Prop) (c : M St A) : Prop := forall s, etall (fun p => P (fst p)) (c s).

Lemma srets_bind : forall {A B} (P : B -> Prop) (m : M St A) (k : A -> M St B),
  (forall a, srets P (k a)) -> srets P (mbind m k).
Proof.
  intros A B P m k H s. unfold mbind. eapply etall_ebind; [apply etall_true|]. intros [a s'] _. apply H.
Qed.

Lemma srets_ret : forall {A} (P : A -> Prop) (a : A), P a -> srets P (@mret St A a).
Proof. intros A P a H s. exact H. Qed.

End State.

Section StateInst.
Context {St ptr DS IS : Type}.
Variable ops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Hypothesis GB : forall A B (m : M St A) (k : A -> M St B), gbind ops m k = mbind m k.
Hypothesis GR : forall A (a : A), gret ops a = mret a.

Lemma srets_fuzz_one_p : forall d, srets (fun r => r = 0 \/ r = -1) (fuzz_one_p ops hops gfuel d).
Proof.
  intros d. apply (fuzz_one_p_rets ops hops gfuel (fun A P c => srets P c)).
  - intros A B P m k H. rewrite GB. apply srets_bind. exact H.
  - intros A P a H. rewrite GR. apply srets_ret. exact H.
Qed.

Lemma fuzz_one_p_ret01 : forall d s r s', fuzz_one_p ops hops gfuel d s = Ret (Ok (r, s')) -> r = 0 \/ r = -1.
Proof.
  intros d s r s' E. pose proof (srets_fuzz_one_p d s) as H. rewrite E in H. exact H.
Qed.

Lemma etall_wpathA : forall (gnstep : node -> Model -> resp -> Model -> list event -> Prop) {R} (P : R -> Prop)
    (t : itree node (exc R)) mo w tr x mo' w',
  etall P t -> wpathA gnstep t mo w tr (Ok x) mo' w' -> P x.
Proof.
  intros gnstep R P t. induction t as [r0|n k IH|k IH]; intros mo w tr x mo' w' H Hp; cbn in Hp.
  - destruct Hp as (-> & _ & _ & _). exact H.
  - destruct Hp as (rsp & mo1 & evs & tr' & _ & _ & Hk).
    destruct (fs_refusable n mo); [destruct Hk as (_ & Hk)|]; exact (IH rsp _ _ _ _ _ _ (H rsp) Hk).
  - destruct Hp as (bs & Hp). exact (IH bs _ _ _ _ _ _ (H bs) Hp).
Qed.

Lemma fuzz_one_p_wpath01 : forall gnstep d s mo w tr r s' mo' w',
  wpathA gnstep (fuzz_one_p ops hops gfuel d s) mo w tr (Ok (r, s')) mo' w' -> r = 0 \/ r = -1.
Proof.
  intros gnstep d s mo w tr r s' mo' w' Hp.
  exact (etall_wpathA gnstep (fun p => fst p = 0 \/ fst p = -1) _ _ _ _ _ _ _ (srets_fuzz_one_p d s) Hp).
Qed.

End StateInst.
