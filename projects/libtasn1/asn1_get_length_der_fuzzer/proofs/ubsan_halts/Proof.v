From OSSVerify.libtasn1.asn1_get_length_der_fuzzer Require Statements.
From OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.B Require HaltsUbsan.

Theorem ubsan_halts_holds : OSSVerify.libtasn1.asn1_get_length_der_fuzzer.Statements.ubsan_halts.
Proof. exact OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.B.HaltsUbsan.halts_ubsan_forced_only. Qed.
