(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (          s1, round B of the 1.4 top): rt14 REPLACE of live M0J/DRebaseRD.v; the RD half
   is the 1.4 one, M0J/DShiftE14.rd_shift_call14 (RD_SHIFT_CALL14 at D4d14.rt_dcall14 RtDeflate14.deflate, Closed);
   edits marked [14]. *)
(** * M0J.DRebaseRD — W3: the RD half plugged into the rebasing (              ,           , r0).

    With DShiftE14.rd_shift_call14 (RD_SHIFT_CALL14, Closed) and DRebaseTz.dm0_tz (DM0_TZ, Closed), one harness
    deflate() call keeps M0 modulo the output total with NO output-total premise, given only              S5 half
    (DS_CORE_SHIFT = DTotShiftS.ds_core_shift).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DRebaseStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DRebaseTz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DShiftE14.   (* [14] *)

Corollary dm0w_call_rd : DS_CORE_SHIFT -> DM0W_CALL.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseTz.dm0w_call_sh
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftE14.rd_shift_call14).   (* [14] *)
Qed.
