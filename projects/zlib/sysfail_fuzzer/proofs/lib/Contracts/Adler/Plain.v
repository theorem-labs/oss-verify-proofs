(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS P6Adler P6AdlerIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import P6AdlerBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Adler Require Import Spec.
Open Scope Z_scope.

Definition image := Build_layout RSEGS (waddr! AddrPS.f_adler32) 32 P6AdlerBase.img_ok.

Section Link.
Context {fx : FPState}.
Theorem verified : contract (abi image).
Proof. apply lift; [compute; discriminate | exact P6Adler.p6_adler32]. Qed.

(* Expose the concrete stack bound and checksum at the call site. *)
Definition call : ltac:(
  let ty := type of (lower image checksum verified) in
  let concrete := eval cbv beta iota zeta delta
    [native image segments entry depth constants decode placement checksum
     seed contents framed stack_frame] in ty in exact concrete) :=
  lower image checksum verified.
End Link.
