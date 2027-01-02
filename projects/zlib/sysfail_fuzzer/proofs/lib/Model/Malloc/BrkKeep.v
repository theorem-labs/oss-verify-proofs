(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Malloc PState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

 
Fixpoint tall {nd R} (P : R -> Prop) (t : itree nd R) : Prop :=
  match t with
  | Ret r => P r
  | Vis _ k => forall rsp, tall P (k rsp)
  end.

Definition etall {nd A} (P : A -> Prop) (t : itree nd (exc A)) : Prop :=
  tall (fun x => match x with Unr => True | Ok a => P a end) t.

Lemma tall_mono {nd R} (P P' : R -> Prop) (t : itree nd R) : tall P t -> (forall r, P r -> P' r) -> tall P' t.
Proof. induction t as [r|n k IH]; cbn; intros H HP; [exact (HP r H)| intros rsp; exact (IH rsp (H rsp) HP)]. Qed.

Lemma tall_bind {nd A B} (P : B -> Prop) (t : itree nd A) (f : A -> itree nd B) :
  tall (fun r => tall P (f r)) t -> tall P (ITree.bind _ t f).
Proof. induction t as [r|n k IH]; cbn; intros H; [exact H| intros rsp; exact (IH rsp (H rsp))]. Qed.

Lemma etall_mono {nd A} (P P' : A -> Prop) (t : itree nd (exc A)) : etall P t -> (forall a, P a -> P' a) -> etall P' t.
Proof. unfold etall. intros H HP. eapply tall_mono; [exact H|]. intros [|a]; [auto| apply HP]. Qed.

Lemma etall_ebind {nd A B} (P : B -> Prop) (t : itree nd (exc A)) (f : A -> itree nd (exc B)) :
  etall (fun a => etall P (f a)) t -> etall P (ebind t f).
Proof.
  unfold etall, ebind. intros H. apply tall_bind. eapply tall_mono; [exact H|]. intros [|a] Ha; cbn; [exact I| exact Ha].
Qed.

 
Lemma impl_tall {nd R} segs (atn : nd -> machine_state -> Prop) (t : itree nd R) (Q : R -> machine_state -> Prop) (P : R -> Prop) ms :
  impl segs atn t Q ms -> tall P t -> impl segs atn t (fun r ms' => Q r ms' /\ P r) ms.
Proof.
  revert ms. induction t as [r|n k IH]; intros ms H HT; cbn in *.
  - eapply evt_mono; [exact H|]. intros ms' HQ. split; [exact HQ| exact HT].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. exact (IH rsp _ (Hk rsp) (HT rsp)).
Qed.

 
Definition rtried (s : PState) : Prop := c_brk (s_ctx (ps_m s)) <> BrkUntried.

Definition brk_keeps {A} (c : Monad.M PState A) : Prop :=
  forall s, rtried s -> etall (fun p => rtried (snd p)) (c s).

Lemma c_brk_keep_implM {A} segs (c : Monad.M PState A) (st : PState) (Q : A -> PState -> machine_state -> Prop) ms :
  brk_keeps c -> implM segs c st Q ms -> rtried st ->
  implM segs c st (fun r st' ms' => Q r st' ms' /\ rtried st') ms.
Proof.
  intros KP H T. unfold implM in *. eapply impl_mono; [eapply impl_tall; [exact H| exact (KP st T)]|].
  intros [|[a s']] ms' [HQ HP]; cbn in *; [exact I| split; [exact HQ| exact HP]].
Qed.

 
Lemma brk_keeps_ret {A} (a : A) : brk_keeps (mret a).
Proof. intros s T. cbn. exact T. Qed.

Lemma brk_keeps_get : brk_keeps (@mget PState).
Proof. intros s T. cbn. exact T. Qed.

Lemma brk_keeps_unr {A} : brk_keeps (@munr PState A).
Proof. intros s T. cbn. exact I. Qed.

Lemma brk_keeps_sys {A} (n : node) (dec : resp -> option A) : brk_keeps (@msys PState A n dec).
Proof. intros s T. unfold msys, enode, etall. cbn. intros rsp. destruct (dec rsp); cbn; [exact T| exact I]. Qed.

Lemma brk_keeps_upd (f : PState -> PState) : (forall s, rtried s -> rtried (f s)) -> brk_keeps (mupd f).
Proof. intros Hf s T. cbn. exact (Hf s T). Qed.

Lemma brk_keeps_upd_m (f : PState -> PState) : (forall s, ps_m (f s) = ps_m s) -> brk_keeps (mupd f).
Proof. intros Hf. apply brk_keeps_upd. intros s T. unfold rtried in *. rewrite Hf. exact T. Qed.

Lemma brk_keeps_bind {A B} (m : Monad.M PState A) (f : A -> Monad.M PState B) :
  brk_keeps m -> (forall a, brk_keeps (f a)) -> brk_keeps (mbind m f).
Proof.
  intros Hm Hf s T. unfold mbind. apply etall_ebind. eapply etall_mono; [exact (Hm s T)|].
  intros [a s'] T'. exact (Hf a s' T').
Qed.

Lemma brk_keeps_when (b : bool) (m : Monad.M PState unit) : brk_keeps m -> brk_keeps (mwhen b m).
Proof. intros H. destruct b; [exact H| apply brk_keeps_ret]. Qed.

Lemma brk_keeps_loop {X R} (fuel : nat) (body : X -> Monad.M PState (X + R)) (x : X) :
  (forall y, brk_keeps (body y)) -> brk_keeps (mloop fuel body x).
Proof.
  intros HB. revert x. induction fuel as [|f IH]; intros x; cbn [mloop]; [apply brk_keeps_unr|].
  apply brk_keeps_bind; [apply HB|]. intros [y|r]; [apply IH| apply brk_keeps_ret].
Qed.
