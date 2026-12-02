(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Fixpoint noexit {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => match n with NExit _ => False | _ => True end /\ forall rsp, noexit (k rsp)
  end.

Definition noexitM {St A} (m : Monad.M St A) : Prop := forall s, noexit (m s).
Definition noexitD {St ptr T H A} (m : MD St ptr T H A) : Prop := forall d s, noexit (m d s).

 
Definition ARM_NOEXIT_lawS (zstepD : N -> MD PState bptr zt zobj Z)
    (zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit)
    (zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit)
    (zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit) : Prop :=
  (forall op, noexitD (zstepD op)) /\ (forall z ds, noexitD (zkill_def z ds))
  /\ (forall z st, noexitD (zkill_inf z st)) /\ (forall g, noexitD (zkill_gz g)).

Lemma noexit_bind : forall {A B} (t : itree node A) (f : A -> itree node B),
  noexit t -> (forall a, noexit (f a)) -> noexit (ITree.bind node t f).
Proof.
  intros A B t. induction t as [r|n k IH]; intros f Ht Hf; cbn in *; [exact (Hf r)|].
  destruct Ht as [Hn Hk]. split; [exact Hn|]. intros rsp. apply IH; [exact (Hk rsp)| exact Hf].
Qed.

Lemma noexit_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)),
  noexit t -> (forall a, noexit (f a)) -> noexit (ebind t f).
Proof.
  intros A B t f Ht Hf. unfold ebind. apply noexit_bind; [exact Ht|]. intros [|a]; [exact I| exact (Hf a)].
Qed.

Section M.
  Context {St : Type}.
  Lemma noexitM_ret : forall {A} (a : A), noexitM (St:=St) (mret a).
  Proof. intros A a s. exact I. Qed.
  Lemma noexitM_unr : forall {A}, noexitM (St:=St) (munr (A:=A)).
  Proof. intros A s. exact I. Qed.
  Lemma noexitM_get : noexitM (St:=St) mget.
  Proof. intros s. exact I. Qed.
  Lemma noexitM_upd : forall f, noexitM (St:=St) (mupd f).
  Proof. intros f s. exact I. Qed.
  Lemma noexitM_bind : forall {A B} (m : Monad.M St A) (f : A -> Monad.M St B),
    noexitM m -> (forall a, noexitM (f a)) -> noexitM (mbind m f).
  Proof. intros A B m f Hm Hf s. unfold mbind. apply noexit_ebind; [exact (Hm s)|]. intros [a s']. exact (Hf a s'). Qed.
  Lemma noexitM_sys : forall {A} n (dec : resp -> option A),
    match n with NExit _ => False | _ => True end -> noexitM (St:=St) (msys n dec).
  Proof.
    intros A n dec Hn s. unfold msys, enode. cbn. split; [exact Hn|]. intros rsp.
    destruct (dec rsp); exact I.
  Qed.
  Lemma noexitM_loop : forall {X R} fuel (body : X -> Monad.M St (X + R)) x,
    (forall y, noexitM (body y)) -> noexitM (mloop fuel body x).
  Proof.
    intros X R fuel. induction fuel as [|fuel IH]; intros body x Hb; cbn [mloop]; [apply noexitM_unr|].
    apply noexitM_bind; [exact (Hb x)|]. intros [y|r]; [exact (IH body y Hb)| apply noexitM_ret].
  Qed.
End M.

Section D.
  Context {St ptr T H : Type}.
  Lemma noexitD_ret : forall {A} (a : A), noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (retD a).
  Proof. intros A a d s. exact I. Qed.
  Lemma noexitD_bind : forall {A B} (m : MD St ptr T H A) (f : A -> MD St ptr T H B),
    noexitD m -> (forall a, noexitD (f a)) -> noexitD (bindD m f).
  Proof.
    intros A B m f Hm Hf d s. unfold bindD. apply (noexitM_bind (m d) (fun p => f (fst p) (snd p))).
    - intros s'. exact (Hm d s').
    - intros [a d'] s'. exact (Hf a d' s').
  Qed.
  Lemma noexitD_liftP : forall {A} (m : Monad.M St A), noexitM m -> noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (liftP m).
  Proof. intros A m Hm d. unfold liftP. apply noexitM_bind; [exact Hm|]. intros a. apply noexitM_ret. Qed.
  Lemma noexitD_get : noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) getD.
  Proof. intros d s. exact I. Qed.
  Lemma noexitD_put : forall d', noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (putD d').
  Proof. intros d' d s. exact I. Qed.
  Lemma noexitD_modify : forall f, noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (modifyD f).
  Proof. intros f d s. exact I. Qed.
  Lemma noexitD_pure : forall {A} (f : dstate ptr T H -> A * dstate ptr T H), noexitD (St:=St) (pureD f).
  Proof. intros A f d s. exact I. Qed.
  Lemma noexitD_unr : forall {A}, noexitD (St:=St) (ptr:=ptr) (T:=T) (H:=H) (unrD (A:=A)).
  Proof. intros A d s. exact I. Qed.
End D.
