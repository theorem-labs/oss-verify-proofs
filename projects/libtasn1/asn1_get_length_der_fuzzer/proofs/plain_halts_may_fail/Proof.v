From OSSVerify.libtasn1.asn1_get_length_der_fuzzer Require Statements.
From OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.B Require HaltsMayFail.

Theorem plain_halts_may_fail_holds : OSSVerify.libtasn1.asn1_get_length_der_fuzzer.Statements.plain_halts_may_fail.
Proof. exact OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.B.HaltsMayFail.halts_plain_may_fail. Qed.
