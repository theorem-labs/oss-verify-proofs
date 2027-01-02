(** * R2.ZS2Defs2 — one more shared definition of Z1's piece (3) (pc-inflate, 2026-11-03; amendment 4, 15:31Z) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms.
Import ListNotations.
Local Open Scope Z_scope.

(** The window is written only by updatewindow at the exit. *)
Definition WinEq (w w1 : iw) : Prop :=
  is_window (w_s w1) = is_window (w_s w) /\ is_window_blk (w_s w1) = is_window_blk (w_s w)
  /\ is_wsize (w_s w1) = is_wsize (w_s w) /\ is_whave (w_s w1) = is_whave (w_s w) /\ is_wnext (w_s w1) = is_wnext (w_s w).
