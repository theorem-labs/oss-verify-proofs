(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ReadCallsA.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable read_stack : Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable rd_eof : St -> Z -> Prop.

Local Notation call := (call_contract_A addr env frame cl_live cl_frames RT nstep).

Definition read_eof_specA : Prop :=
  forall (O : list (ptr * Z)) (fd Bf n : Z),
  0 <= fd < 2 ^ 31 -> 0 <= n < 2 ^ 31 ->
  call e_read read_stack 0 0 0 O (gsys_read gops fd n) [] (fp_of addr O) (fun _ => O)
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ => rd_eof s fd /\ wr_at bsegs m Bf n /\ a0 = wz fd /\ a1 = wz Bf /\ a2 = wz n
       /\ ((exists p k, In (p, k) O /\ addr p <= Bf /\ Bf + n <= addr p + k) \/ bv_unsigned sp <= Bf))
    (fun _ _ _ _ => [(Bf, n)])
    (fun r s' _ a0' => r = (0, []) /\ a0' = wz 0 /\ rd_eof s' fd).

End ReadCallsA.
