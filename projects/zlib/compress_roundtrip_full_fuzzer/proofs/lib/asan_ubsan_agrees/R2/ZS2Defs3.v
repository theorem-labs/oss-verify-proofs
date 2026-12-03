(** * R2.ZS2Defs3 — the phase fact shared with Z1's piece (3) (pc-inflate,           ; amendment 5,       ) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms.
Import ListNotations.
Local Open Scope Z_scope.

(** After CHECK's accounting ([out := left]) nothing is written: at LENGTH and DONE, [out = left]. *)
Definition PH (w : iw) : Prop :=
  is_mode (w_s w) = LENGTH \/ is_mode (w_s w) = DONE -> ir_out (w_r w) = ir_left (w_r w).
