(** * R2.ZS2Defs2 — one more shared definition of Z1's piece (3) (pc-inflate,           ; amendment 4,       ) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms.
Import ListNotations.
Local Open Scope Z_scope.

(** The window is written only by updatewindow at the exit. *)
Definition WinEq (w w1 : iw) : Prop :=
  is_window (w_s w1) = is_window (w_s w) /\ is_window_blk (w_s w1) = is_window_blk (w_s w)
  /\ is_wsize (w_s w1) = is_wsize (w_s w) /\ is_whave (w_s w1) = is_whave (w_s w) /\ is_wnext (w_s w1) = is_wnext (w_s w).
