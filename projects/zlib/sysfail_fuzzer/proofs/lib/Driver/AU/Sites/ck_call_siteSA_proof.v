(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import CkAIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CrcA_z CrcA_comb CrcA_gen CrcA_cop AdlA_comb AdlA_wrap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import ck_call_siteSA.

Theorem ck_call_siteSA_of : adler32_z_stmtA -> adler32_z_null_stmtA -> ck_call_siteSA_stmt.
Proof.
  intros ADLZ ADLZ0. constructor.
  - exact ADLZ.
  - first [ exact (AdlA_wrap.adler32_proofA ADLZ) | exact (AdlA_wrap.adler32_proofA ADLZ ADLZ0)
          | exact (AdlA_wrap.adler32_proofA ADLZ0) | exact AdlA_wrap.adler32_proofA ].
  - exact CrcA_z.crc32_z_proofA.
  - exact CrcA_z.crc32_proofA.
  - exact ADLZ0.
  - first [ exact (AdlA_wrap.adler32_null_proofA ADLZ0) | exact (AdlA_wrap.adler32_null_proofA ADLZ ADLZ0)
          | exact (AdlA_wrap.adler32_null_proofA ADLZ) | exact AdlA_wrap.adler32_null_proofA ].
  - exact CrcA_z.crc32_z_null_proofA.
  - exact CrcA_z.crc32_null_proofA.
  - exact CrcA_comb.crc32_combine_proofA.
  - exact CrcA_gen.crc32_combine_gen_proofA.
  - exact CrcA_cop.crc32_combine_op_proofA.
  - exact AdlA_comb.adler32_combine_proofA.
Qed.
