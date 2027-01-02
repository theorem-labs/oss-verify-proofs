(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require AdlA_closed CrcA_z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Null WideShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require NullCombined.

Theorem verified a : implements (image NullCombined.layout_of a) (digest a).
Proof.
  destruct a.
  - connect OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.AdlA_closed.adler32_z_A.
  - connect OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CrcA_z.crc32_z_proofA.
Qed.

Theorem adler32_z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CkAIface.adler32_z_stmtA.
Proof. unpack (verified Adler32). Qed.
Theorem crc32_z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CkAIface.crc32_z_stmtA.
Proof. unpack (verified Crc32). Qed.
