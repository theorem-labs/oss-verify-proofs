(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateEnd Require Spec Behavior Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiEndHkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.

Section Link.
Context {rc : runConstT}.

Theorem verified : InflateEnd.Spec.contract (InflateEnd.Plain.image ZRepP.HK_ZC).
Proof.
  exact (InflateEnd.Plain.lift ZRepP.HK_ZC ZHooksD.req_zc
    (ZiEndHkP.inflateEnd_zcP_ok RF_free_spec.rfree_spec_proof)).
Qed.

Definition provider : InflateEnd.Behavior.implementation :=
  Total.link InflateEnd.Spec.model (InflateEnd.Plain.image ZRepP.HK_ZC) verified
    (InflateEnd.Plain.semantics ZRepP.HK_ZC).

Definition finish := InflateEnd.Plain.lower ZRepP.HK_ZC ZHooksD.req_zc (Total.verified provider).
End Link.
