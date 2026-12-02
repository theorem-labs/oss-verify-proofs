(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Spec.STree Spec.Malloc Spec.Monad Spec.Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import PlainE0.GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import PlainE0.GzEq.GzEqStmt PlainE0.GzEq.PDW PlainE0.GzEq.PDNodes PlainE0.GzEq.PDMalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section WP.
Variable P : node -> Model -> Prop.

Fixpoint wpathP {R} (t : itree node R) (mo : Model) (w : list bool) (tr : list event) (r : R) (mo' : Model)
    (w' : list bool) : Prop :=
  match t with
  | Ret r0 => r0 = r /\ mo' = mo /\ tr = [] /\ w' = w
  | Vis n k =>
      P n mo /\
      exists rsp mo1 evs tr', nstep n mo rsp mo1 evs /\ tr = evs ++ tr' /\
        (if fs_refusable n mo then refused n mo rsp = hd false w /\ wpathP (k rsp) mo1 (tl w) tr' r mo' w'
         else wpathP (k rsp) mo1 w tr' r mo' w')
  | Pick k => exists bs, wpathP (k bs) mo w tr r mo' w'
  end.


Lemma wpathP_ebind_inv : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo w tr b mo' w',
  wpathP (ebind t f) mo w tr (Ok b) mo' w' ->
  exists a mo1 w1 tr1 tr2, wpathP t mo w tr1 (Ok a) mo1 w1 /\ wpathP (f a) mo1 w1 tr2 (Ok b) mo' w' /\ tr = tr1 ++ tr2.
Proof.
  intros A B t. induction t as [r0|n k IH|k IH]; intros f mo w tr b mo' w' H.
  - destruct r0 as [|a]; cbn in H.
    + destruct H as [E _]. discriminate E.
    + exists a, mo, w, [], tr. split; [cbn; auto|]. split; [exact H| reflexivity].
  - cbn in H. destruct H as (HP & rsp & mo1 & evs & tr' & Hst & -> & Hk).
    destruct (fs_refusable n mo) eqn:Er.
    + destruct Hk as [Hb Hk]. destruct (IH rsp f mo1 (tl w) tr' b mo' w' Hk) as (a & mo2 & w2 & tr1 & tr2 & H1 & H2 & ->).
      exists a, mo2, w2, (evs ++ tr1), tr2. split; [|split; [exact H2| apply app_assoc]].
      cbn. split; [exact HP|]. exists rsp, mo1, evs, tr1. split; [exact Hst|]. split; [reflexivity|]. rewrite Er. auto.
    + destruct (IH rsp f mo1 w tr' b mo' w' Hk) as (a & mo2 & w2 & tr1 & tr2 & H1 & H2 & ->).
      exists a, mo2, w2, (evs ++ tr1), tr2. split; [|split; [exact H2| apply app_assoc]].
      cbn. split; [exact HP|]. exists rsp, mo1, evs, tr1. split; [exact Hst|]. split; [reflexivity|]. rewrite Er. exact H1.
  - cbn in H. destruct H as [bs H]. destruct (IH bs f mo w tr b mo' w' H) as (a & mo1 & w1 & tr1 & tr2 & H1 & H2 & ->).
    exists a, mo1, w1, tr1, tr2. split; [cbn; exists bs; exact H1|]. split; [exact H2| reflexivity].
Qed.

End WP.


(** [twfW]'s post holds at the end of every path whose steps are [stepW]'s. *)
Lemma twfW_wpathP : forall ne X {R} (t : itree node (exc R)) mo w tr0 Post tr r mo' w',
  twfW ne X t mo w tr0 Post -> wpathP (Pn ne) t mo w tr (Ok r) mo' w' -> Post r mo' w' (tr0 ++ tr).
Proof.
  intros ne X R t. induction t as [r0|n k IH|k IH]; intros mo w tr0 Post tr r mo' w' H Hp; cbn in H, Hp.
  - destruct Hp as (E & -> & -> & ->). rewrite app_nil_r. destruct r0 as [|a]; [discriminate E|]. injection E as ->. exact H.
  - destruct H as (_ & Hk). destruct Hp as (HP & rsp & mo1 & evs & tr' & Hst & -> & Hrest). rewrite app_assoc.
    destruct (fs_refusable n mo) eqn:Er.
    + destruct Hrest as [Hb Hrest]. eapply IH; [apply Hk|].
      * split; [exact HP|]. split; [exact Hst|]. unfold wbit. rewrite Er. exact Hb.
      * unfold wrest. rewrite Er. exact Hrest.
    + eapply IH; [apply Hk|].
      * split; [exact HP|]. split; [exact Hst|]. unfold wbit. rewrite Er. exact I.
      * unfold wrest. rewrite Er. exact Hrest.
  - destruct Hp as [bs Hp]. exact (IH bs mo w tr0 Post tr r mo' w' (H bs) Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* The plain malloc on PnG paths                                             *)
(* ------------------------------------------------------------------------- *)

Section Malloc.
Context {CE__ : Ceiling}.

Lemma g_malloc_pn : forall n s mo w tr r s' mo' w', size_overflows n = false ->
  wpathP PnG (g_malloc n s) mo w tr (Ok (r, s')) mo' w' -> r <> None.
Proof.
  intros n s mo w tr r s' mo' w' Hn Hp.
  assert (HK : fstableG (fun _ _ _ _ => True)) by (unfold fstableG; intros; exact I).
  pose proof (g_malloc_W (fun _ => True) n (fun _ _ _ _ => True) HK Hn s mo w [] I) as Htw.
  exact (proj2 (twfW_wpathP no_enomemG (fun _ => True) _ mo w [] _ tr (r, s') mo' w' Htw Hp)).
Qed.

(** At an overflowing size the plain malloc answers [None] and issues no node. *)
Lemma g_malloc_ovf : forall n s, size_overflows n = true ->
  exists s', g_malloc n s = Ret (Ok (None, s')).
Proof.
  intros n s Hn. unfold g_malloc, lift, raw_malloc, cmalloc, malloc_core. cbn. rewrite Hn. cbn.
  eexists. reflexivity.
Qed.

End Malloc.
