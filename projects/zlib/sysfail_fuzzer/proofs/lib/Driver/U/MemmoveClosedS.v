(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memcpy F_memmoveS.

 
Lemma memcpy_proofS : F_memmoveS.memcpy_stmtS.
Proof. exact F_memcpy.memcpy_spec. Qed.

 
Theorem memmove_closedS : F_memmoveS.memmove_stmtS.
Proof. exact (F_memmoveS.memmove_proofS memcpy_proofS). Qed.
