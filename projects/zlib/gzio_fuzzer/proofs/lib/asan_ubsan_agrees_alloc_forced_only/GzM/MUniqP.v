(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section Uniq.
Context {CE__ : Ceiling} {DS IS : Type}.
Variable ops : gz_ops (M GSt) gptr DS IS.
Variable hops : h_ops (M GSt).
Variable gfuel : nat.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

(** The node relation answers only as the forced-only one does. *)
Definition ns_fo : Prop := forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep_fo n mo rsp mo' evs.

(** An Ok path of one patched call with no event. *)
Definition hpath (d : list Z) (s : GSt) (mo : Model) (r : Z) (s' : GSt) (mo' : Model) : Prop :=
  tpath ns (fuzz_one_p ops hops gfuel d s) mo [] (Ok (r, s')) mo'.

(** The allocator never answers NULL on an Ok path (what the ASan instance's pick allocator gives). *)
Definition malloc_never_null : Prop :=
  forall n s mo tr s' mo', tpath ns (gmalloc ops n s) mo tr (Ok (None, s')) mo' -> False.

(** (A1)'s model-side lemma, to be proved for the ASan instance's [ops] and [ns]. *)
Definition harness_unique : Prop :=
  forall d s1 s2 mo1 mo2 r1 r2 s1' s2' mo1' mo2',
    m_fds mo1 = m_fds mo2 -> m_fs mo1 = m_fs mo2 ->
    hpath d s1 mo1 r1 s1' mo1' -> hpath d s2 mo2 r2 s2' mo2' ->
    r1 = r2 /\ m_fds mo1' = m_fds mo2' /\ m_fs mo1' = m_fs mo2'.

End Uniq.

(** The patched mode cell is no pick: GzSt's [VZero] cell is the copied prefix, then zeros, then the NUL. *)
Lemma vzero_det : forall v s, g_vla_open (VZero v) s = Ret (Ok (vla_bytes v [], s)).
Proof. reflexivity. Qed.
