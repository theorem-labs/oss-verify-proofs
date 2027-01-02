(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * UB.GzI.IRealSU -- P5 of every size (pc-inflate,           ): the three IRealS definitions the never-wrap model
    changes, under their own names, so that a U twin that Imports IRealS and then IRealSU reads these:
    - [izc_ok]: the same test with 2^64 for 2^32 (beyond any file under the lps cap), so the model proofs that open
      it keep their shape;
    - [lv_preI]: the leave's in and out counts without wrap32;
    - [inflate_den]: over the U loop (InflateArmsU.inf_loop) and this lv_preI.
    UB.ZL2.ZstepU proves them equal to IRealS's on every call the model accepts. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU
  Core.UB.ZlibSpec.zmodel.HarnessFactsU.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{RB : RtBud}.

Definition izc_ok (inb : list Z) (ao : Z) : bool :=
  (Z.of_nat (length inb) + 4 <? rt_bud) && (0 <=? ao) && (ao <? 2 ^ 64).

Definition lv_preI (w : iw) : inflate_state * icall :=
  let w := RESTORE w in
  let s := w_s w in let c := w_c w in let r := w_r w in
  let in_ := ir_in r - ic_avail_in c in
  let out := ir_out r - ic_avail_out c in
  let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
  let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
  let s := iset_total s (wrap64 (is_total s + out)) in
  let '(s, c) :=
    if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
      let v := UPDATE_CHECK_bytes s (is_check s)
                 (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
      (iset_check s v, icset_adler c v)
    else (s, c) in
  let c := icset_data_type c
             (is_bits s + (if negb (is_last s =? 0) then 64 else 0) +
              (if is_mode s =? TYPE then 128 else 0) +
              (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0)) in
  (s, c).

Definition inflate_den (iv : ivariant) (s : inflate_state) (zc : ZCall) (flush : Z) : inflate_state * ZRet :=
  let c := icall_of_zcall zc in
  if inflateStateCheck s then (s, zret_of_icall c Z_STREAM_ERROR)
  else
    let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
    let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
    let w := LOAD w in
    let w := wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK) in
    let '(stop, w) := inf_loop iv flush w in
    match stop with
    | SRet rc => (w_s w, zret_of_icall (w_c w) rc)
    | SLeave => let '(s', c') := lv_preI w in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR)
    end.

End RtBudS.
