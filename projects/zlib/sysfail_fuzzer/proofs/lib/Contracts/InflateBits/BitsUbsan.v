(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiMarkUE ZiApiUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require Spec Ubsan.

Section Link.
Context {rc : runConstT}.

Theorem mark_contract : Spec.mark (Ubsan.mark_image ZiRepU.srep_inf).
Proof. exact (Ubsan.mark_lift ZiRepU.srep_inf ZiMarkUE.mark_U_e). Qed.
Definition mark_e := Ubsan.mark_lower ZiRepU.srep_inf mark_contract.
Definition mark := ZiStmt2DUE.inflateMark_stmtU_of_e _ mark_e.

Theorem prime_contract : Spec.prime (Ubsan.prime_image ZiRepU.srep_inf).
Proof. exact (Ubsan.prime_lift ZiRepU.srep_inf ZiApiUE.prime_U_e). Qed.
Definition prime_e := Ubsan.prime_lower ZiRepU.srep_inf prime_contract.
Definition prime := ZiStmt2DUE.inflatePrime_stmtU_of_e _ prime_e.
End Link.
