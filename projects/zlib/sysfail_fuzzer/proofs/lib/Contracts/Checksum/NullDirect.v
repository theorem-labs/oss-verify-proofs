(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Scalar.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Direct ScalarABI Null.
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
  apply Scalar.lift; [apply D.frame|];
  intros [regs m rom ret top raw] [] (R & K & SP & _ & B & W) [P Len];
  let run := constr:(proof regs m rom ret top R K SP P) in
  first [destruct (run Len B W) as (r & n & H)|destruct (run B W) as (r & n & H)];
  do 2 eexists; eassumption.

Ltac unpack proof :=
  intros regs m rom ret top R K SP P;
  intros;
  destruct (Scalar.lower _ _ _ _ _ _ proof
    (Build_call regs m rom ret top 0) tt) as (n & r & E);
  [split; [exact R|]; split; [exact K|]; split; [exact SP|];
   split; [vm_compute; discriminate|split; assumption]
  |split; [exact P|first [assumption|exact I]]
  |do 2 eexists; eassumption].
