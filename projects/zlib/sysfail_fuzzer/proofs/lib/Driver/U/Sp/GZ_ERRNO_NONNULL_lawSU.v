(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMallocRep.
Open Scope Z_scope.

 
Definition GZ_ERRNO_NONNULL (RATPS : Z) : Prop := 164 < bv_unsigned (Z_to_bv 64 RATPS).

 
Lemma gz_errno_nonnull_U : GZ_ERRNO_NONNULL RMallocRep.RATP.
Proof. unfold GZ_ERRNO_NONNULL, RMallocRep.RATP. rewrite unsigned_lit by lia. lia. Qed.
