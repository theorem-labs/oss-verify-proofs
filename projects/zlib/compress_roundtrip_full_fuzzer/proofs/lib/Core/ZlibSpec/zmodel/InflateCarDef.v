(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* pc-inflate             the inflate carrier's DEFINITION alone (                   ), so LibRepU / LibRepP import it
   without the per-API proofs (InflateCarrier.v), and a change in a car_* proof rebuilds no arm.
   CAR st is what an inflate stream's state keeps between dsl API calls (ruled B''        /       ): UIc on the
   head-erased state, WCL, wbits <= 15, and WLOW (       F1: wrap's low two bits are 0 only when wrap is 0; without it
   inflateValidate(0) takes wbits = 0, wrap = 4 to wrap = 0 and breaks WCL).
                      (            's LIA_LEAK row,       ): LIA-NEUTRAL. InflateInvC loads InflateInvCall, which loads
   InflateInvKit, whose `Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false)` takes effect on
   Require. Through ZtInvU / LibRepU it changed lia under every arm (15 red files on env25, gdw2). So this file loads only
   InflateState, InflateInv (SRNGq, sinv, cks) and InflateInvW (WCL), and spells UIc out: CUR is InflateInvCall.UR's
   body verbatim and CUIc is InflateInvC.UIc's with CUR for UR. CAR is convertible to
   `UIc (iset_head s 0) /\ WCL s /\ is_wbits s <= 15 /\ WLOW s`. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateInv
  ubsan_halts.ZlibSpec.zmodel.InflateInvW.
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
(** InflateInvC.UIc's body, with CUR for UR *)
Definition CUIc (s : inflate_state) : Prop := CUR s /\ sinv s /\ is_bits s <= 39 /\ cks s.
(** CAR v3 (pc-inflate           ,                     /               /                    ): the off-SYNC stream
    facts. LXSm is J6U/FlInf6u.LXS4's text word for word (live_mode and bk_ok spelled out: the carrier imports no J6U);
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
    (InflateCarrier.lxsw_lxsm: off SYNC, LXSw is LXSm) *)
Definition LXSw (s : inflate_state) : Prop :=
  (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
  /\ ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = SYNC)) \/ 8 <= is_wbits s <= 23)
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = SYNC)) \/ (is_flags s = -1 /\ is_wrap s = 0)
      \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
  /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ ((is_mode s = LENEXT -> 0 <= is_back s <= 64) /\ (is_mode s = DIST -> 0 <= is_back s <= 128))
  /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).
(** LXS4's back clause (bk_ok), LXSw's 5th clause. CAR v4: kept through inflate by        's InflateBkOk *)
Definition BKm (s : inflate_state) : Prop :=
  (is_mode s = LENEXT -> 0 <= is_back s <= 64) /\ (is_mode s = DIST -> 0 <= is_back s <= 128).
Definition CAR (s : inflate_state) : Prop := CUIc (iset_head s 0) /\ WCL s /\ is_wbits s <= 15 /\ WLOW s /\ LXSw s.
