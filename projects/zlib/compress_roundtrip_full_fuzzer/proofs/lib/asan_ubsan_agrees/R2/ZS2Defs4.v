(** * R2.ZS2Defs4 — CHECK's pre-accounting fact (pc-inflate,           ;        's        fit item) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms.
Import ListNotations.
Local Open Scope Z_scope.

(** A state at CHECK has not done the accounting yet: [out - left = put]. (The accounting and the move past CHECK are
    in the same trip.) *)
Definition PHC (w : iw) : Prop :=
  is_mode (w_s w) = CHECK -> ir_out (w_r w) - ir_left (w_r w) = ir_put (w_r w).
