(** * R2.ZS2Defs5 — what a trip keeps (pc-inflate, 2026-11-03; asks of 16:18Z and 16:33Z to        ) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms.
Import ListNotations.
Local Open Scope Z_scope.

(** A trip keeps wbits, the input array, the output buffer's length, and the four stream counters that LOAD copies
    into the registers and only RESTORE writes back. *)
Definition KEEP (w w1 : iw) : Prop :=
  is_wbits (w_s w1) = is_wbits (w_s w) /\ ic_input (w_c w1) = ic_input (w_c w)
  /\ arr_len (ic_outbuf (w_c w1)) = arr_len (ic_outbuf (w_c w))
  /\ ic_next_in (w_c w1) = ic_next_in (w_c w) /\ ic_avail_in (w_c w1) = ic_avail_in (w_c w)
  /\ ic_next_out (w_c w1) = ic_next_out (w_c w) /\ ic_avail_out (w_c w1) = ic_avail_out (w_c w).
