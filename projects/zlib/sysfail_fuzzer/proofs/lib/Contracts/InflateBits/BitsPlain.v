(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiMarkPE ZiApiPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require Spec Plain.

Section Link.
Context {rc : runConstT}.

Theorem mark_contract : Spec.mark (Plain.mark_image ZiRepP.srep_inf).
Proof. exact (Plain.mark_lift ZiRepP.srep_inf ZiMarkPE.mark_P_e). Qed.
Definition mark_e := Plain.mark_lower ZiRepP.srep_inf mark_contract.
Definition mark := ZiStmt2DPE.inflateMark_stmtP_of_e _ mark_e.

Theorem prime_contract : Spec.prime (Plain.prime_image ZiRepP.srep_inf).
Proof. exact (Plain.prime_lift ZiRepP.srep_inf ZiApiPE.prime_P_e). Qed.
Definition prime_e := Plain.prime_lower ZiRepP.srep_inf prime_contract.
Definition prime := ZiStmt2DPE.inflatePrime_stmtP_of_e _ prime_e.
End Link.
