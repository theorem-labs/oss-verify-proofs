(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS U6Adler U6AdlerIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U6AdlerBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Adler Require Import Spec.
Open Scope Z_scope.

Definition image := Build_layout USEGS (waddr! AddrUS.f_adler32) 128 U6AdlerBase.img_ok.

Section Link.
Context {fx : FPState}.
Theorem verified : contract (abi image).
Proof. apply lift; [compute; discriminate | exact U6Adler.u6_adler32]. Qed.

(* Expose the concrete stack bound and checksum at the call site. *)
Definition call : ltac:(
  let ty := type of (lower image checksum verified) in
  let concrete := eval cbv beta iota zeta delta
    [native image segments entry depth constants decode placement checksum
     seed contents framed stack_frame] in ty in exact concrete) :=
  lower image checksum verified.
End Link.
