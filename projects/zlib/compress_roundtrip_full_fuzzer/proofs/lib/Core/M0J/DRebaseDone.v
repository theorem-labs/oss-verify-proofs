(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DRebaseDone — W3 CLOSED (              ,           , r0, NEW): one harness deflate() call keeps M0
    modulo the output total, with NO output-total premise and no named hypothesis left.

    [DRebaseRD.dm0w_call_rd : DS_CORE_SHIFT -> DM0W_CALL] (                the RD half DShiftE.rd_shift_call_proved
    and the rebasing DRebaseTz.dm0_tz, both Closed) at             's S5 half [DTotShiftS.ds_core_shift] (hand-back
    handback-w3s1,          b47eaf3c, DTotShiftS r2 008e81eb; its shiftS is the same text as DRebaseStmt.shiftS, so
    the two statements convert).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DRebaseStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DRebaseRD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTotShiftS.

Lemma ds_core_shift_m0 : DS_CORE_SHIFT.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTotShiftS.ds_core_shift. Qed.

Theorem dm0w_call : DM0W_CALL.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseRD.dm0w_call_rd
  ds_core_shift_m0). Qed.
