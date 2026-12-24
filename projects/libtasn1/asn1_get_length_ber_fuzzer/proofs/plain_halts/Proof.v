From OSSVerify.libtasn1.asn1_get_length_ber_fuzzer Require Statements.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.B Require HaltsTops.

Theorem plain_halts_holds : OSSVerify.libtasn1.asn1_get_length_ber_fuzzer.Statements.plain_halts.
Proof. exact OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.B.HaltsTops.halts_plain_forced_only. Qed.
