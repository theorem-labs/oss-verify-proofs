(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import Prog ZIface InflateState InflateInv InflateInvW.
Local Open Scope Z_scope.

Definition WLOW (s : inflate_state) : Prop := Z.land (is_wrap s) 3 = 0 -> is_wrap s = 0.
(** InflateInvCall.UR's body, verbatim *)
Definition CUR (s : inflate_state) : Prop :=
  SRNGq s
  /\ (0 <= is_bits s < 64 /\ 0 <= is_hold s < 2 ^ is_bits s)
  /\ match is_window_blk s with
     | Some _ => arr_len (is_window s) = 2 ^ is_wbits s /\ (is_wsize s = 0 \/ is_wsize s = 2 ^ is_wbits s)
     | None => arr_len (is_window s) = 0 /\ is_wsize s = 0
     end.
(** the walk's SAFE body, with CUR for UR *)
Definition CUIc (s : inflate_state) : Prop := CUR s /\ sinv s /\ is_bits s <= 39 /\ cks s.
(** the off-SYNC stream
    facts. LXSm spells out live_mode and bk_ok;
    the carrier holds LXSw below, which relaxes only at SYNC (a failed inflateSync keeps windowBits 0's wbits = 0 and
    flags = -1), and gives `is_mode s = SYNC \/ LXSm s` (the lift's need). *)
Definition LXSm (s : inflate_state) : Prop :=
  (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
  /\ ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23)
  /\ is_mode s <> SYNC
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ (is_flags s = -1 /\ is_wrap s = 0)
      \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
  /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ ((is_mode s = LENEXT -> 0 <= is_back s <= 64) /\ (is_mode s = DIST -> 0 <= is_back s <= 128))
  /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).
(** the carrier's copy: LXSm with SYNC added to the two mode-relaxed clauses (wbits = 0, flags = -1), live_mode
    dropped; every other clause kept, so a reset or a successful sync out of SYNC restores LXSm
    (off SYNC, LXSw is LXSm) *)
Definition LXSw (s : inflate_state) : Prop :=
  (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
  /\ ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = SYNC)) \/ 8 <= is_wbits s <= 23)
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = SYNC)) \/ (is_flags s = -1 /\ is_wrap s = 0)
      \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
  /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ ((is_mode s = LENEXT -> 0 <= is_back s <= 64) /\ (is_mode s = DIST -> 0 <= is_back s <= 128))
  /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).
(** LXS4's back clause (bk_ok), LXSw's 5th clause. kept through inflate *)
Definition BKm (s : inflate_state) : Prop :=
  (is_mode s = LENEXT -> 0 <= is_back s <= 64) /\ (is_mode s = DIST -> 0 <= is_back s <= 128).
Definition CAR (s : inflate_state) : Prop := CUIc (iset_head s 0) /\ WCL s /\ is_wbits s <= 15 /\ WLOW s /\ LXSw s.
