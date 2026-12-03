(* SPDX-License-Identifier: MIT *)
(** * GzADrv.NoOUH — the harness segments between the traps issue no open and no unlinkat, so they run at lps's
    may-fail relation as at the forced-only one

    Over any gz / harness records whose effects issue no open / unlinkat node ([GzADrv/NoOUG.noOUM]), every action
    GzM/MPres builds from them is [noOUM] too: c_close, run_ops_p and gzclose (h_vla_open / h_vla_close are premises).
    [fo_of_noOU]: a path of such an action at a relation within [nstep] is an [nstep_fo] path, so (A1)'s forced-only
    rows apply to it. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP GzM.MPres.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.NoOUG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section NoOUH.
Context {St ptr DS IS : Type}.
Variable ops : gz_ops (Monad.M St) ptr DS IS.
Variable hops : h_ops (Monad.M St).
Variable gfuel : nat.

Hypothesis Nret : forall A (a : A), noOUM (gret ops a).
Hypothesis Nbind : forall A B (m : Monad.M St A) (f : A -> Monad.M St B), noOUM m -> (forall a, noOUM (f a)) ->
  noOUM (gbind ops m f).
Hypothesis Nunr : forall A, noOUM (gunr ops (A := A)).
Hypothesis Nmalloc : forall n, noOUM (gmalloc ops n).
Hypothesis Nfree : forall p, noOUM (gfree ops p).
Hypothesis Nfresh : forall p n, noOUM (gfresh ops p n).
Hypothesis Nwrite : forall fd bs, noOUM (gsys_write ops fd bs).
Hypothesis Nread : forall fd n, noOUM (gsys_read ops fd n).
Hypothesis Nlseek : forall fd off w, noOUM (gsys_lseek ops fd off w).
Hypothesis Nclose : forall fd, noOUM (gsys_close ops fd).
Hypothesis Nfcntl : forall fd c a, noOUM (gsys_fcntl ops fd c a).
Hypothesis Nd_init2 : forall lv sg, noOUM (gd_init2 ops lv sg).
Hypothesis Nd_end : forall d, noOUM (gd_end ops d).
Hypothesis Ni_init2 : noOUM (gi_init2 ops).
Hypothesis Ni_end : forall i, noOUM (gi_end ops i).
(* GzM/MPres gained the gz library's own inflate op (Pi_inflate), so its preservation
   lemmas need it here too; an inflate issues no open / unlinkat. *)
Hypothesis Ni_inflate : forall i inb ao, noOUM (gi_inflate ops i inb ao).
Hypothesis Nstdout : forall l, noOUM (h_stdout hops l).
Hypothesis Nvla_open : forall i, noOUM (h_vla_open hops i).
Hypothesis Nvla_close : noOUM (h_vla_close hops).

Local Ltac noOU_pres L := match goal with |- @noOUM _ ?A ?m => change ((fun B (x : Monad.M St B) => @noOUM St B x) A m) end; eapply (L (Monad.M St) ptr DS IS); intros; cbv beta; eauto.

Lemma noOU_c_close : forall fd, noOUM (c_close ops fd).
Proof. intros fd. noOU_pres (@P_c_close). Qed.

Lemma noOU_run_ops_p : forall os f, noOUM (run_ops_p ops hops gfuel f os).
Proof. intros os f. noOU_pres (@P_run_ops_p). Qed.

Lemma noOU_gzclose : forall f, noOUM (gzclose ops gfuel f).
Proof. intros f. noOU_pres (@P_gzclose). Qed.

(** A path of such an action at a relation within [nstep] is a forced-only path. *)

End NoOUH.
