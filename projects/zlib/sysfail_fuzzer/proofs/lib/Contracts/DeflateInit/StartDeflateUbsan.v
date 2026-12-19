(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdInit2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof.

Section Link.
Context {rc : runConstT}.

Theorem verified : DeflateInit.Spec.contract (DeflateInit.Ubsan.image ZdRepU.srep_def false).
Proof.
  apply (DeflateInit.Ubsan.lift _ false). eapply ZdInit2U.init2_ok.
  - intros F fc. exact (CkLibDU.ck_libDU_all _).
  - exact HookRawUProof.zalloc_hook_denied_ok.
  - exact (HookRawUProof.zalloc_hook_granted_ok U.RF_malloc_spec.rmalloc_spec).
  - exact (HookRawUProof.zfree_hook_raw_ok U.RF_free_spec.rfree_spec_proof).
Qed.

Definition provider : Total.implementation DeflateInit.Spec.model :=
  Total.link DeflateInit.Spec.model (DeflateInit.Ubsan.image ZdRepU.srep_def false) verified
    (DeflateInit.Ubsan.semantics ZdRepU.srep_def false).

Definition lower := DeflateInit.Ubsan.lower ZdRepU.srep_def false (Total.verified provider).
End Link.
