(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_halts_any_exit.CkU Require AdlA_wrap AdlA_z.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_halts_any_exit.CkU Require Import CkAShadow CkAIface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Checksum Require Null NullShadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Adler Require Import Spec ShadowCall.

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CkU Require Import CkAImg.

Definition image pc := Build_layout OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.ExecF.mstepsF asegs pc CK_ADLER32Z_STACK
  (fun m => rt_got m) (fun m => rt_shbase m) (fun r => rng_aimg r).

Theorem verified : contract (abi (image ACK_ADLER32)).
Proof. lift_machine (AdlA_wrap.adler32_proofA AdlA_z.adler32_z_proofA). Qed.

Theorem adler32_A : adler32_stmtA.
Proof. recover (image ACK_ADLER32) verified. Qed.

Theorem verified_null : Null.contract Null.Adler32 (NullShadow.image (image ACK_ADLER32) Null.Adler32).
Proof. NullShadow.connect (AdlA_wrap.adler32_null_proofA AdlA_z.adler32_z_null_proofA). Qed.
Theorem adler32_null_A : adler32_null_stmtA.
Proof. NullShadow.unpack verified_null. Qed.
