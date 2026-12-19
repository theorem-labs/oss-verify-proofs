(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AU21e.CkA Require CrcA_z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require NullAsan WideAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Crc Require Import Spec ShadowCall.

Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AU21e.CkA.CkAIface.
Definition image := NullAsan.crc.
Theorem verified : contract (abi image).
Proof. lift_crc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AU21e.CkA.CrcA_z.crc32_from_wide WideAsan.crc32_z). Qed.
Theorem crc32_A : crc32_stmtA.
Proof. recover image verified. Qed.
