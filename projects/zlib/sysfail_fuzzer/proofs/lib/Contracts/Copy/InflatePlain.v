(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Spec Model Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiCopyL2PE ZiCopyWalkPE ZiCopyP.

Section Link.
Context {rc : runConstT}.
Variable walk : ZiCopyWalkPE.copy_walkP23_e.
Variable ranges : forall s, ZiRepP.isk_ranges s ->
  ZiCopyP.cp_ok (is_lencode s) /\ ZiCopyP.cp_ok (is_distcode s).

Theorem verified : Copy.Spec.contract (Copy.Plain.image ZiRepP.srep_inf).
Proof. exact (Copy.Plain.lift _ (ZiCopyL2PE.zi_copy_P_e walk ranges)). Qed.

Definition provider : Copy.Model.implementation :=
  Total.link Copy.Spec.model (Copy.Plain.image ZiRepP.srep_inf) verified
    (Copy.Plain.semantics ZiRepP.srep_inf).

Definition copy := Copy.Plain.lower _ (Total.verified provider).
End Link.
