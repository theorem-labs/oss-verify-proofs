(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * R2.ZS2Defs3 — the phase fact shared with Z1's piece (3) (pc-inflate,           ; amendment 5,       ) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms.
Import ListNotations.
Local Open Scope Z_scope.

(** After CHECK's accounting ([out := left]) nothing is written: at LENGTH and DONE, [out = left]. *)
Definition PH (w : iw) : Prop :=
  is_mode (w_s w) = LENGTH \/ is_mode (w_s w) = DONE -> ir_out (w_r w) = ir_left (w_r w).
