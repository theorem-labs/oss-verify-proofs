(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2BTStmtS — IH3 (d), form (C) (       ,           ): the stop bound for contexts (ii) / (iii).
    Text as proposed in        's        note with its        erratum premise (1 <= zc_avail_out zc), CO-SIGNED by
    pc-inflate        for use at its slow machine; Z2BTStmt.v (        ) is unchanged. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.InflateInv ubsan_halts.ZlibSpec.zmodel.InflateInvW
  Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z2Stall Core.ZL2.Z2BTStmt.
Import ListNotations.
Local Open Scope Z_scope.

(** (d1-S) A call at Z_BLOCK / Z_TREES with room, that takes and gives no byte, answers Z_OK / Z_BUF_ERROR and ends
    in a state that is not a stall (SCN), ends at a stop and lowers bphi. *)
Definition BT_STOP_DECR_S : Prop :=
  forall iv ans st zc fl s1 zr asked,
    iv_flush_exits iv = true ->
    UI st -> zcall_ok zc -> WCL st -> inflateStateCheck st = false ->
    (fl = Z_BLOCK \/ fl = Z_TREES) ->
    inflate_p iv ans st zc fl = ((s1, zr), asked) ->
    (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) ->
    zr_consumed zr = 0 -> zlength (zr_output zr) = 0 ->
    1 <= zc_avail_out zc ->
    ~ SCN s1 (is_hold s1) (is_bits s1) ->
    bt_stop (is_mode s1) /\ bphi s1 < bphi st.
