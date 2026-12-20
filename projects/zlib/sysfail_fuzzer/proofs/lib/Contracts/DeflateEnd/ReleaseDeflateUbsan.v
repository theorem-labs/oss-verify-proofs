(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require Spec Behavior Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndHkUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.

Section Link.
Context {rc : runConstT}.

Theorem verified : DeflateEnd.Spec.contract (DeflateEnd.Ubsan.image ZRepU.HK_ZC).
Proof.
  exact (DeflateEnd.Ubsan.lift ZRepU.HK_ZC ZHooksD.req_zc
    (ZdEndHkUE.deflateEnd_zc_e_ok
      BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free RF_free_spec.rfree_spec_proof)).
Qed.

Definition provider : DeflateEnd.Behavior.implementation :=
  Total.link DeflateEnd.Spec.model (DeflateEnd.Ubsan.image ZRepU.HK_ZC) verified
    (DeflateEnd.Ubsan.semantics ZRepU.HK_ZC).

Definition finish := DeflateEnd.Ubsan.lower ZRepU.HK_ZC ZHooksD.req_zc (Total.verified provider).
End Link.
