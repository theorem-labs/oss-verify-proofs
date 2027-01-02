(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * R2.ZS2Defs2 — one more shared definition of Z1's piece (3) (pc-inflate,           ; amendment 4,       ) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms.
Import ListNotations.
Local Open Scope Z_scope.

(** The window is written only by updatewindow at the exit. *)
Definition WinEq (w w1 : iw) : Prop :=
  is_window (w_s w1) = is_window (w_s w) /\ is_window_blk (w_s w1) = is_window_blk (w_s w)
  /\ is_wsize (w_s w1) = is_wsize (w_s w) /\ is_whave (w_s w1) = is_whave (w_s w) /\ is_wnext (w_s w1) = is_wnext (w_s w).
