(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require AdlA_closed CrcA_z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Null NullShadow Shadow.

Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CkAImg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CkAShadow OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CkAIface.
Definition adler := Build_layout asegs ACK_ADLER32 CK_ADLER32Z_STACK
  (fun m => rt_got m) (fun m => rt_shbase m) (fun r => rng_aimg r).

Definition crc := Build_layout asegs ACK_CRC32 CK_CRC32Z_STACK
  (fun m => rt_got m) (fun m => rt_shbase m /\ ck_sh m) (fun r => rng_aimg r /\ rng_aimg_sh r).

Definition layout_of a w :=
  match a, w with
  | Adler32, Narrow => adler
  | Crc32, Narrow => crc
  | Adler32, Wide => at_pc adler ACK_ADLER32Z
  | Crc32, Wide => at_pc crc ACK_CRC32Z
  end.

Theorem wide a : contract a (image (layout_of a Wide) a).
Proof.
  destruct a.
  - connect OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.AdlA_closed.adler32_z_null_A.
  - connect OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CrcA_z.crc32_z_null_proofA.
Qed.

Theorem adler32_z_null : adler32_z_null_stmtA.
Proof. unpack (wide Adler32). Qed.

Theorem crc32_z_null : crc32_z_null_stmtA.
Proof. unpack (wide Crc32). Qed.

Theorem narrow a : contract a (image (layout_of a Narrow) a).
Proof.
  destruct a.
  - connect (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.AdlA_wrap.adler32_null_proofA adler32_z_null).
  - connect (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CrcA_z.crc32_null_from_wide crc32_z_null).
Qed.

Theorem adler32_null : adler32_null_stmtA.
Proof. unpack (narrow Adler32). Qed.

Theorem crc32_null : crc32_null_stmtA.
Proof. unpack (narrow Crc32). Qed.
