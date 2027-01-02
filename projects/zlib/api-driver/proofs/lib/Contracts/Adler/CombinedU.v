(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b Require U6Adler U6AdlerIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b Require Import U6AdlerBase.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Direct Layout.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require DirectCombined.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require Import Spec.
Open Scope Z_scope.

Section Link.
Context {fx : FPState}.
Definition image : layout := ltac:(derive DirectCombined.instance U6AdlerIface.U6_adler32_stmt U6AdlerBase.img_ok msteps mkst).

Theorem verified : contract (abi image).
Proof. apply lift; [compute; discriminate | exact U6Adler.u6_adler32]. Qed.

(* Expose the concrete stack bound and checksum at the call site. *)
Definition call : ltac:(
  let ty := type of (lower image checksum verified) in
  let concrete := eval cbv beta iota zeta delta
    [native image DirectCombined.instance semantics register return_ok read_n slice preserved footprint
     segments entry depth constants execute initial decode placement checksum
     seed contents framed stack_frame] in ty in exact concrete) :=
  lower image checksum verified.
End Link.
