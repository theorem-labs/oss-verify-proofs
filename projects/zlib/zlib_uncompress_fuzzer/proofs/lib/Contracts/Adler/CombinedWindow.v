(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.CkUB Require AdlB_wrap AdlB_z.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.CkUB Require Import CkBImg CkBShadow CkBIface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Checksum Require Null NullShadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Adler Require Import Spec ShadowCall.

Definition image pc := Build_layout OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA.ExecF.mstepsF asegs pc CK_ADLER32Z_STACK
  (fun m => rt_got m) (fun m => rt_shbase m) (fun r => rng_aimg r).

Theorem verified : contract (abi (image ACK_ADLER32)).
Proof. lift_machine (AdlB_wrap.adler32_proofA AdlB_z.adler32_z_proofA). Qed.

Theorem adler32_A : adler32_stmtA.
Proof. recover (image ACK_ADLER32) verified. Qed.

Theorem verified_null : Null.contract Null.Adler32 (NullShadow.image (image ACK_ADLER32) Null.Adler32).
Proof. NullShadow.connect (AdlB_wrap.adler32_null_proofA AdlB_z.adler32_z_null_proofA). Qed.
Theorem adler32_null_A : adler32_null_stmtA.
Proof. NullShadow.unpack verified_null. Qed.
