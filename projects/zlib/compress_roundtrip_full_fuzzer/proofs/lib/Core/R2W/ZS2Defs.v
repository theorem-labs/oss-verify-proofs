(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* R2W twin of              (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2Defs — the shared definitions of Z1's pieces (1) and (3) (pc-inflate,           )

           's bridge and exit files and pc-inflate's induction both import these, so the statements are the same
    text on both sides (pc-inflate's spec                         and its amendments 1523 / 1526 / 1528). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms.
Import ListNotations.
Local Open Scope Z_scope.

(** The window clause the induction keeps between the next big call [y] and the partner [u]. *)
Definition JR (D a b : Z) (y u : iw) : Prop :=
  D <= is_wsize (w_s y) \/ (b = 0 /\ is_whave (w_s u) <= is_wsize (w_s y)).

(** gzip only (init31: wrap 6, so wrap & 1 = 0): no dictionary modes, wrap <> 0, flags <> 0 past the header. *)
Definition GZ (w : iw) : Prop :=
  let s := w_s w in
  Z.land (is_wrap s) 1 = 0 /\ is_wrap s <> 0
  /\ is_mode s <> DICTID /\ is_mode s <> DICT
  /\ (is_mode s <> HEAD -> is_mode s <> FLAGS -> is_mode s <> BAD -> is_mode s <> MEM -> is_mode s <> SYNC ->
      is_flags s <> 0).

(** The output buffer is zero from put on. *)
Definition Z0 (w : iw) : Prop := forall i, ir_put (w_r w) <= i -> arr_get (ic_outbuf (w_c w)) i = 0.

(** A trip writes the output buffer only at [put, put'). *)
Definition OFr (w w1 : iw) : Prop :=
  ir_put (w_r w) <= ir_put (w_r w1)
  /\ (forall i, i < ir_put (w_r w) -> arr_get (ic_outbuf (w_c w1)) i = arr_get (ic_outbuf (w_c w)) i)
  /\ (Z0 w -> Z0 w1).

(** inflate_p's call start, without inflateStateCheck (HarnessFacts.inflate_p's prefix, word for word). *)
Definition call_start (s : inflate_state) (zc : ZCall) : iw :=
  let c := icall_of_zcall zc in
  let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
  let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
  let w := LOAD w in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).
