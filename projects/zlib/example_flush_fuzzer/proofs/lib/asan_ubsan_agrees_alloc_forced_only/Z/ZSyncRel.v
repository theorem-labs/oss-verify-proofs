(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD RefInflateEqD RefInflateEqS RefInflateEqU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** compress's UWS (Z/RefInflateEqS l.243) with wrap in {5, 1} *)
Definition UWSF (s : inflate_state) : Prop :=
  (is_wrap s = 5 \/ is_wrap s = 1) /\ gzb (is_mode s) = false
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = MEM))).

(** compress's ICALL (Z/RefInflateEqU l.46) with UWSF, and reqwrap / reqbits equal *)
Definition ICALLF (s1 s2 : inflate_state) : Prop :=
  IEQ s1 s2 /\ UWSF s1 /\ INV s1 /\ INV s2
  /\ is_reqwrap s2 = is_reqwrap s1 /\ is_reqbits s2 = is_reqbits s1.

(** compress's PATIq (P/Z_irep l.111) with wrap in {5, 1}, plus reqwrap = 5 and reqbits = 15 *)
Definition PATIqF (s : inflate_state) : Prop :=
  (is_wrap s = 5 \/ is_wrap s = 1) /\ is_wbits s = 15 /\ is_head s = 0
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)))
  /\ ~ (FLAGS <= is_mode s <= HCRC)
  /\ (is_last s = 0 \/ is_last s = 1) /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ is_reqwrap s = 5 /\ is_reqbits s = 15.
