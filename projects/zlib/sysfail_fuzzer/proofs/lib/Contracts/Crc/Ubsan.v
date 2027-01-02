(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2 AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require Import U0FuzzBase U0Fuzz_crc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Crc Require Import Spec.
Open Scope Z_scope.

Definition image := Build_layout USEGS (waddr! AddrUS.f_crc32) 112 U0FuzzBase.img_ok.

Section Link.
Context {fx : FPState}.
Theorem verified : contract (abi image).
Proof. apply lift; [compute; discriminate|exact u0_crc32]. Qed.

Theorem call : U0FuzzIface.U0_crc32_stmt.
Proof.
  intros r m ro ret top a p v len R1 Ret R2 R10 R11 R12 V Len A P Bound Stack Ok Dis Img Read.
  destruct (lower image digest verified r m ro ret top a p v len
    R1 Ret R2 R10 R11 R12 V Len A P Bound Stack Ok Dis Img Read)
    as (r' & n & Run & Val & Keep & Mod & _).
  exists r', n. exact (conj Run (conj Val (conj Keep Mod))).
Qed.
End Link.
