(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IRealS — zlib's inflate in gzio's gz_ops instance, on the LINE's model (       , gzio H1d;        's
      GzI/IReal moved onto spec/zmodel,                 )

    GzI/IReal's design over spec/zmodel at [ivar_ref] (pc-inflate         gzio's HEAD stores wbits before the size
    check, which is ivar_ref's branch). GzI/IReal (on gzio's Z/ model) stays as it is for its users.
    - [istate ptr]: the line's [inflate_state]; the z_stream fields inflate keeps ([zstrm]: totals, adler,
      data_type, msg); the state block; the window, once inflate allocated it.
    - [gi_init2_of]: inflateInit2(strm, 31): zcalloc(1, 7160) = malloc(7160); the block's bytes as the oracle
      ([fresh]); the line's inflateInit2 on them ([init31]: the fresh state with no window and mode HEAD, then
      inflateReset2's wrap 6 / wbits 15 and inflateReset, as the line's HarnessFacts.iinit_state does at
      DEF_WBITS); a NULL is Z_MEM_ERROR.
    - [gi_inflate_of]: the line's [HarnessFacts.inflate_p] with the window's malloc as updatewindow's answer. The call
      reports the window size it asks for; the wrapper mallocs it and runs again with the answer, as IReal does. A
      NULL window returns [inflate_den]'s MEM result, the binary's (       (a),       ).
    - [gi_reset_of]: [Inflate.inflateReset ivar_ref]; [gi_end_of]: the window if any, then the block.
    - [iz0]: the z_stream fields before inflateInit2. The reset sets the totals, adler and msg; data_type is
      malloc junk that zri does not track (D4 core change 3), 0 here.
    - [imsg]: GzI/IRealP's message table (zlib 1.3.1's strings by code; the line's codes are the same). *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRealP.
Import ListNotations.
Local Open Scope Z_scope.

(** inflateInit2's windowBits in gz_look: 15 + 16 (gzip only). *)
Definition GI_WBITS : Z := 31.

(** A fresh allocation's bytes as the line's junk oracle. *)
Definition jorc (j : list Z) (i : Z) : Z := nth (Z.to_nat i) j 0.

(** The model's names for the two blocks; the gz layer's handles are kept beside them in [istate]. *)
Definition IB_STATE : blk := 5%N.
Definition IB_WINDOW : blk := 6%N.

Definition iz0 : zstrm := mkZS 0 0 0 0 MSG_NULL.

(** inflateInit2(strm, 31) on the block's bytes [j]: inflateReset2 sets wrap 6 and wbits 15 (no window to free), then
    inflateReset. *)
Definition init31_pre (j : list Z) : inflate_state :=
  (* zlib 1.4 (unit-d, A2 option (b)): inflateInit2_ memsets the state, so the fresh bytes [j] are not read *)
  iset_wbits (iset_wrap (iinit_pre ivar_ref (fun _ => 0) IB_STATE) 6) 15.
Definition init31 (j : list Z) : inflate_state * zstrm := fst (inflateReset ivar_ref (init31_pre j) iz0).

Definition imsg : Z -> option (list Z) := IRealP.imsg.

Record istate (ptr : Type) : Type := mkIState {
  ii_x : inflate_state;
  ii_z : zstrm;
  ii_s : ptr;
  ii_w : option ptr
}.
Arguments mkIState {ptr} _ _ _ _.
Arguments ii_x {ptr} _.
Arguments ii_z {ptr} _.
Arguments ii_s {ptr} _.
Arguments ii_w {ptr} _.

(** The call's stream: the avail_in bytes (read mod 256), avail_out bytes of room, the fields inflate keeps. *)
Definition izc {ptr} (i : istate ptr) (inb : list Z) (ao : Z) : ZCall :=
  mkZCall (map (fun v => v mod 256) inb) ao (ii_z i).

(** avail_in and avail_out are C's uInt: a call outside that range has no C counterpart. The input also leaves 4 bytes
    of room below 2^32 (          route (b),        ): the invariant step's padded view needs it, and gzio's inflate
    input, its own `in` buffer, is at most 2^31 bytes at every call, so the arm this adds is never reached. *)
Definition izc_ok (inb : list Z) (ao : Z) : bool :=
  (Z.of_nat (length inb) + 4 <? 2 ^ 32) && (0 <=? ao) && (ao <? 2 ^ 32).

(** What gz_decomp reads back: the state, the bytes consumed, the bytes written at next_out, the return code, and
    strm->msg's bytes ([None] = NULL). *)
Definition ifin {ptr} (i : istate ptr) (w : option ptr) (r : inflate_state * ZRet)
  : istate ptr * Z * list Z * Z * option (list Z) :=
  let '(s', zr) := r in
  (mkIState s' (zr_strm zr) (ii_s i) w, zr_consumed zr, zr_output zr, zr_rc zr, imsg (zs_msg (zr_strm zr))).

Definition gi_reset_of {ptr} (i : istate ptr) : istate ptr :=
  let '(s, z, _) := inflateReset ivar_ref (ii_x i) (ii_z i) in mkIState s z (ii_s i) (ii_w i).

Definition iblocks {ptr} (i : istate ptr) : list (ptr * Z) :=
  (ii_s i, SIZEOF_inflate_state) :: match ii_w i with Some w => [(w, arr_len (is_window (ii_x i)))] | None => [] end.
Definition i_tin {ptr} (i : istate ptr) : Z := zs_total_in (ii_z i).
Definition i_tout {ptr} (i : istate ptr) : Z := zs_total_out (ii_z i).

(** The binary's denied window (pc-inflate               (a),               ;                measurement): gzio's
    inflate stores total_in, total_out, state->total, check / adler and data_type BEFORE it calls updatewindow, so a
    NULL window leaves them in memory and adds only window := 0 and mode := MEM. HarnessFacts.inf_leave_p's MEM arm
    (RESTORE's state and call, none of those) does not describe it; the hooked model's MEM return does.
    - [lv_preI]: InflateHmBridge.lv_pre's text word for word (a local copy, so IRealS stays off that closure;
      GzI/IRealSBr.lv_preI_eq is the equality).
    - [inflate_den]: inflate_p's run with that MEM return at the leave. It re-runs the loop rather than read the
      denied result back, because data_type is computed from the mode before MEM, which the result has lost. *)
Definition lv_preI (w : iw) : inflate_state * icall :=
  let w := RESTORE w in
  let s := w_s w in let c := w_c w in let r := w_r w in
  let in_ := wrap32 (ir_in r - ic_avail_in c) in
  let out := wrap32 (ir_out r - ic_avail_out c) in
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

Section Instance.
Context {St ptr : Type}.
Variable mal : Z -> @M St (option ptr).
Variable fre : option ptr -> @M St unit.
Variable fresh : ptr -> Z -> @M St (list Z).

(** The allocation first (IInstance.gi_init2_of's shape, so its call contract carries over), then the oracle: the
    block's bytes as inflateInit2 leaves them answer [fresh] (any bytes do: the junk fields are dead at HEAD). *)
Definition gi_init2_of : @M St (istate ptr + Z) :=
  mbind (mbind (mal SIZEOF_inflate_state) (fun r =>
         match r with Some p => mret (inl p) | None => mret (inr Z_MEM_ERROR) end)) (fun r =>
  match r with
  | inr rc => mret (inr rc)
  | inl p =>
      mbind (fresh p SIZEOF_inflate_state) (fun j =>
      let '(s, z) := init31 j in mret (inl (mkIState s z p None)))
  end).

(** inflate(strm, Z_NO_FLUSH).  A handle that holds a window never asks for another (updatewindow allocates only
    while state->window is NULL), so the window's malloc is taken only at [ii_w i = None]. *)
Definition gi_inflate_of (i : istate ptr) (inb : list Z) (ao : Z)
  : @M St (istate ptr * Z * list Z * Z * option (list Z)) :=
  if negb (izc_ok inb ao) then mret (i, 0, [], Z_STREAM_ERROR, None) else
  let zc := izc i inb ao in
  let r0 := inflate_p ivar_ref None (ii_x i) zc Z_NO_FLUSH in
  match ii_w i with
  | Some _ => mret (ifin i (ii_w i) (fst r0))
  | None =>
      match snd r0 with
      | Some n =>
          mbind (mal n) (fun rw =>
          match rw with
          | None => mret (ifin i None (inflate_den ivar_ref (ii_x i) zc Z_NO_FLUSH))   (* the binary's MEM return *)
          | Some pw =>
              mbind (fresh pw n) (fun jw =>
              mret (ifin i (Some pw) (fst (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) zc Z_NO_FLUSH))))
          end)
      | None => mret (ifin i None (fst r0))
      end
  end.

(** inflateEnd: ZFREE the window if inflate allocated one, then the state block. *)
Definition gi_end_of (i : istate ptr) : @M St Z :=
  if inflateStateCheck (ii_x i) then mret Z_STREAM_ERROR
  else
    mbind (match ii_w i with Some w => fre (Some w) | None => mret tt end) (fun _ =>
    mbind (fre (Some (ii_s i))) (fun _ => mret Z_OK)).

End Instance.

(** inflateInit2(strm, 31)'s state, field by field: the reset of the twin-free pre-state (           's model). *)
Lemma init31_pre_check : forall j, inflateStateCheck (init31_pre j) = false.
Proof. intros j. reflexivity. Qed.
