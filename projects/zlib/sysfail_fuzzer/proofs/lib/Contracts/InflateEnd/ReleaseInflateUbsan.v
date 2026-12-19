(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateEnd Require Spec Behavior Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndHkUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.

Section Link.
Context {rc : runConstT}.

Theorem verified : InflateEnd.Spec.contract (InflateEnd.Ubsan.image ZRepU.HK_ZC).
Proof.
  exact (InflateEnd.Ubsan.lift ZRepU.HK_ZC ZHooksD.req_zc
    (ZiEndHkUE.inflateEnd_zc_e_ok
      BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free RF_free_spec.rfree_spec_proof)).
Qed.

Definition provider : InflateEnd.Behavior.implementation :=
  Total.link InflateEnd.Spec.model (InflateEnd.Ubsan.image ZRepU.HK_ZC) verified
    (InflateEnd.Ubsan.semantics ZRepU.HK_ZC).

Definition finish := InflateEnd.Ubsan.lower ZRepU.HK_ZC ZHooksD.req_zc (Total.verified provider).
End Link.
