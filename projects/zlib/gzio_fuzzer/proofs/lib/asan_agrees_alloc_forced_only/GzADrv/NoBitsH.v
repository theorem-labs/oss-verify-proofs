(* SPDX-License-Identifier: MIT *)
(** * GzADrv.NoBitsH — the harness segments between refusable traps read no bit of a refusal word


    Over any gz / harness records whose effects issue no refusable node ([GzADrv/NoBitsG.nouM]), every action
    GzM/MPres builds from them is [nouM] too, so its paths follow any word and leave it whole (GzA/WPathA's
    [wpathA] with the same word before and after).  Here, for the walk and MODEL_W's segments:
    c_close, h_vla_open, h_vla_close, run_ops_p and gzclose.  Their effects do not include an open or an unlinkat
    (the refusable ones), so [gsys_open] and [h_unlinkat] need no premise. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP MPres.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import WPathA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzADrv Require Import NoBitsG.

Section NoBitsH.
Context {St ptr DS IS : Type}.
Variable ops : gz_ops (Monad.M St) ptr DS IS.
Variable hops : h_ops (Monad.M St).
Variable gfuel : nat.

Hypothesis Nret : forall A (a : A), nouM (gret ops a).
Hypothesis Nbind : forall A B (m : Monad.M St A) (f : A -> Monad.M St B), nouM m -> (forall a, nouM (f a)) ->
  nouM (gbind ops m f).
Hypothesis Nunr : forall A, nouM (gunr ops (A := A)).
Hypothesis Nmalloc : forall n, nouM (gmalloc ops n).
Hypothesis Nfree : forall p, nouM (gfree ops p).
Hypothesis Nfresh : forall p n, nouM (gfresh ops p n).
Hypothesis Nwrite : forall fd bs, nouM (gsys_write ops fd bs).
Hypothesis Nread : forall fd n, nouM (gsys_read ops fd n).
Hypothesis Nlseek : forall fd off w, nouM (gsys_lseek ops fd off w).
Hypothesis Nclose : forall fd, nouM (gsys_close ops fd).
Hypothesis Nfcntl : forall fd c a, nouM (gsys_fcntl ops fd c a).
Hypothesis Nd_init2 : forall lv sg, nouM (gd_init2 ops lv sg).
Hypothesis Nd_end : forall d, nouM (gd_end ops d).
Hypothesis Ni_init2 : nouM (gi_init2 ops).
Hypothesis Ni_end : forall i, nouM (gi_end ops i).
(* GzM/MPres gained the gz library's own inflate op (Pi_inflate), so P_run_ops_p needs it
   here too, as in GzADrv/NoOUH. *)
Hypothesis Ni_inflate : forall i inb ao, nouM (gi_inflate ops i inb ao).
Hypothesis Nstdout : forall l, nouM (h_stdout hops l).
Hypothesis Nvla_open : forall i, nouM (h_vla_open hops i).
Hypothesis Nvla_close : nouM (h_vla_close hops).

Local Ltac nou_pres L := match goal with |- @nouM _ ?A ?m => change ((fun B (x : Monad.M St B) => @nouM St B x) A m) end; eapply (L (Monad.M St) ptr DS IS); intros; cbv beta; eauto.

Lemma nou_c_close : forall fd, nouM (c_close ops fd).
Proof. intros fd. nou_pres (@P_c_close). Qed.

Lemma nou_run_ops_p : forall os f, nouM (run_ops_p ops hops gfuel f os).
Proof. intros os f. nou_pres (@P_run_ops_p). Qed.

Lemma nou_gzclose : forall f, nouM (gzclose ops gfuel f).
Proof. intros f. nou_pres (@P_gzclose). Qed.

(** form: a path of the action follows any word and leaves it whole. *)
Lemma nobits_of_nou : forall gnstep {A} (m : Monad.M St A), nouM m ->
  forall s mo tr r mo', tpath gnstep (m s) mo tr r mo' -> forall w, wpathA gnstep (m s) mo w tr r mo' w.
Proof. intros gnstep A m Hm s. exact (nouT_wpathA gnstep (m s) (Hm s)). Qed.

End NoBitsH.
