From OSSVerify.libtasn1.asn1_get_length_der_fuzzer Require Statements.
From OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.B Require HaltsUbsan.

Theorem ubsan_halts_may_fail_holds : OSSVerify.libtasn1.asn1_get_length_der_fuzzer.Statements.ubsan_halts_may_fail.
Proof. exact OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.B.HaltsUbsan.halts_ubsan_may_fail. Qed.
