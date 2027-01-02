(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB IcptSnB GzLibContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section StrlenAF.
Context {St ptr DS IS Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.

Local Notation call := (call_contract_A addr env frame cl_live cl_frames RT nstep).

(** strlen(P), the string in the client's fake frame [(fP, kP)]: no effect, the length in a0. *)
Definition strlen_cspecAF : Prop :=
  forall (O : list (ptr * Z)) (P fP : Z) (kP : nat) (bs : list Z),
  zlen bs < 2 ^ 40 ->
  call (cpc_of CStrlen) (cstack_of CStrlen) 0 0 0 O (mret (zlen bs)) []
    (fp_of addr O) (fun _ => O)
    (fun c _ m _ a0 _ _ _ _ _ _ _ => cstr bsegs m P bs /\ In (fP, kP) (cl_frames c) /\ fP <= P
                                     /\ P + zlen bs + 1 <= fP + fs_size kP - 8 /\ str_slackA m P bs /\ a0 = wz P)
    (fun _ _ _ _ => [(P, zlen bs + 1)])
    (fun r _ _ a0' => a0' = wz r).

End StrlenAF.
