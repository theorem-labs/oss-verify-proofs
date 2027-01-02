(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require PropExec StreamSimAnd8More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec StreamSimAnd8More.CatExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
  Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require RefMemcpyLib.
Import StreamSimAnd8More.Hoare
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.RefMemcpyLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Checksum Require Import Direct ScalarABI Null.
Open Scope Z_scope.

Definition at_pc L pc := Build_layout (segments L) pc (depth L) (constants L).
Definition arguments a s (_ : unit) :=
  getr (regs s) 11 = Z_to_bv 64 0 /\
  match a with Adler32 => getr (regs s) 12 = Z_to_bv 64 0 | Crc32 => True end.

Section Link.
Context {fx : FPState}.
Definition image L a := D.image L (arguments a).
End Link.

Ltac connect proof :=
  apply ProtectedAnd6More.Scalar.lift; [apply D.frame|];
  intros [regs m rom ret top raw] [] (R & K & SP & _ & B & W) [P Len];
  let run := constr:(proof regs m rom ret top R K SP P) in
  first [destruct (run Len B W) as (r & n & H)|destruct (run B W) as (r & n & H)];
  do 2 eexists; eassumption.

Ltac unpack proof :=
  intros regs m rom ret top R K SP P;
  intros;
  destruct (ProtectedAnd6More.Scalar.lower _ _ _ _ _ _ proof
    (Build_call regs m rom ret top 0) tt) as (n & r & E);
  [split; [exact R|]; split; [exact K|]; split; [exact SP|];
   split; [vm_compute; discriminate|split; assumption]
  |split; [exact P|first [assumption|exact I]]
  |do 2 eexists; eassumption].

(* The uninstrumented null branch returns without touching the stack. *)
Section Leaf.
Context {fx : FPState} (L : layout).
Definition valid s := getr (regs s) 1 = ra s /\ ret_ok (ra s).
Definition leaf_return s (z : Z) n :=
  n = ram s /\ exists r,
    msteps (segments L) (mkst (regs s) (entry L) (ram s) (rom s)) (mkst r (ra s) n (rom s)) /\
    getr r 10 = Z_to_bv 64 z /\ keeps_cs (regs s) r.
Definition leaf a :=
  ProtectedAnd6More.Scalar.abi ram (fun _ _ => False) valid leaf_return (arguments a).
End Leaf.

Ltac connect_leaf proof :=
  apply ProtectedAnd6More.Scalar.lift; [intros s z n _ [-> _] x _; reflexivity|];
  intros [regs m rom ret top raw] [] [R K] [P Len];
  exists m; split; [reflexivity|];
  first [exact (proof regs m rom ret R K P Len)|exact (proof regs m rom ret R K P)].

Ltac unpack_leaf proof :=
  intros regs m rom ret R K P; intros;
  destruct (ProtectedAnd6More.Scalar.lower _ _ _ _ _ _ proof
    (Build_call regs m rom ret 0%Z 0%Z) tt) as (n & -> & Result);
  [exact (conj R K)|split; [exact P|first [assumption|exact I]]|exact Result].
