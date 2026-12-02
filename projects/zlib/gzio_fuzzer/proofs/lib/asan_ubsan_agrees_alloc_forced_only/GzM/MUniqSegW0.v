(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import WPathA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

(** GzM/MSoundW's [call_pre_g]: the ghost is lps's model, and the two name premises hold. *)
Definition call_pre_gA (s : GSt) (mo : Model) : Prop :=
  gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ gzio_name_ok (m_fs mo) /\ gzio_name_canon (m_fs mo).

Section SimW.
Context {DS IS : Type}.
Variable gops : gz_ops (Monad.M GSt) gptr DS IS.
Variable gfuel : nat.
Variable gnstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable rcall : list Z -> list (word * FdEntry) -> Fs.Fs -> list bool ->
  option (Z * list (word * FdEntry) * Fs.Fs * list bool).

Definition SIM_W : Prop :=
  forall out d s mo w tr r s' mo' w',
    Forall (fun b => 0 <= b < 256) d -> minv mo -> m_halted mo = None -> call_pre_gA s mo ->
    wpathA gnstep (fuzz_one_p gops (hzops out) gfuel d s) mo w tr (Ok (r, s')) mo' w' ->
    tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
    /\ rcall d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_gA s' mo'.

End SimW.
