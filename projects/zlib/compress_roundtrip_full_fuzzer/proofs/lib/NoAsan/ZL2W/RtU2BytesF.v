(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtU2BytesF —                           (          s2). NEW.

    [u2_bytes : RtCuSpec.U2_BYTES]: a Spec uncompress2 run that ends with code 0 wrote bytes, with no premise.
    RtU2Bytes.[u2_bytes_of_fresh] at         ZL2.Z2IH6S.[fresh_state] (its statement is FRESH word for word: UIc and
    WCL of the translated fresh Z state).  With it, RtCuSpecEq.cu_u2win_spec_eqs u2_bytes gives unit-d four RtU2Arm
    equalities at cu_spec / u2win_spec with no premise. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtU2Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.Z2IH6S.

Theorem u2_bytes : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.U2_BYTES.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtU2Bytes.u2_bytes_of_fresh
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.Z2IH6S.fresh_state).
Qed.
