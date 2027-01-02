(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require CombineCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require WideCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require NullCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Crc Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import CkAIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CrcA_z CrcA_comb CrcA_gen CrcA_cop AdlA_comb AdlA_wrap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import ck_call_siteSA.

Theorem ck_call_siteSA_of : adler32_z_stmtA -> adler32_z_null_stmtA -> ck_call_siteSA_stmt.
Proof.
  intros ADLZ ADLZ0. constructor.
  - exact ADLZ.
  - first [ exact (AdlA_wrap.adler32_proofA ADLZ) | exact (AdlA_wrap.adler32_proofA ADLZ ADLZ0)
          | exact (AdlA_wrap.adler32_proofA ADLZ0) | exact AdlA_wrap.adler32_proofA ].
  - exact Contracts.Checksum.WideCombined.crc32_z.
  - exact Contracts.Crc.Combined.crc32_A.
  - exact ADLZ0.
  - first [ exact (AdlA_wrap.adler32_null_proofA ADLZ0) | exact (AdlA_wrap.adler32_null_proofA ADLZ ADLZ0)
          | exact (AdlA_wrap.adler32_null_proofA ADLZ) | exact AdlA_wrap.adler32_null_proofA ].
  - exact Contracts.Checksum.NullCombined.crc32_z_null.
  - exact Contracts.Checksum.NullCombined.crc32_null.
  - exact Contracts.Checksum.CombineCombined.crc.
  - exact Contracts.Checksum.CombineCombined.generate.
  - exact Contracts.Checksum.CombineCombined.apply_op.
  - exact Contracts.Checksum.CombineCombined.adler.
Qed.
