(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * spec/zmodel/InflateApi2 — the inflate.c API calls only the dsl driver makes.

    The four read-only accessors the driver's serializer needs (inflateMark, inflateCodesUsed, inflateSyncPoint,
    inflateGetDictionary) are             's seed (          ); the rest are pc-inflate's (          ): inflateReset,
    inflateResetKeep and inflateReset2 at the reference variant, inflateGetHeader, inflatePrime, inflateValidate,
    inflateUndermine and inflateCopy.               1.3.1 inflate.c as issued (the functions start at:
    inflateResetKeep 106, inflateReset 130, inflateReset2 141, inflatePrime 223, inflateGetHeader 1330,
    inflateCopy 1439, inflateUndermine 1483, inflateValidate 1498, inflateMark 1510, inflateCodesUsed 1521).
    The issued build does not define INFLATE_ALLOW_INVALID_DISTANCE_TOOFAR_ARRR. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  Core.ZlibSpec.zmodel.GzHeader.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.

(** [inflateMark]: [(long)((unsigned long)(long)back << 16) + (COPY ? length : MATCH ? was - length : 0)];
    [back] is an int >= -1, so the 64-bit shift is the product (no wrap). *)
Definition inflateMark_m (s : inflate_state) : Z :=
  if inflateStateCheck s then - 65536
  else is_back s * 65536
       + (if is_mode s =? COPY then is_length s
          else if is_mode s =? MATCH then (is_was s - is_length s) mod 2^32 else 0).   (* zi_mark (a): unsigned *)

(** [inflateCodesUsed]: [state->next - state->codes], entries of the code table in use *)
Definition inflateCodesUsed_m (s : inflate_state) : Z :=
  if inflateStateCheck s then 18446744073709551615 else is_next s.

(** [inflateSyncPoint]: [mode == STORED && bits == 0] *)
Definition inflateSyncPoint_m (s : inflate_state) : Z :=
  if inflateStateCheck s then Z_STREAM_ERROR
  else if (is_mode s =? STORED) && (is_bits s =? 0) then 1 else 0.

(** [inflateGetDictionary(strm, dictionary, dictLength)]: the [whave] window bytes, oldest first
    ([window + wnext .. whave), then [window .. wnext)); the model returns the bytes a non-NULL [dictionary]
    receives (none when [whave = 0]). *)
Definition inflateGetDictionary_m (s : inflate_state) : Z * list Z :=
  if inflateStateCheck s then (Z_STREAM_ERROR, [])
  else if is_whave s =? 0 then (Z_OK, [])
  else (Z_OK, arr_slice (is_window s) (is_wnext s) (is_whave s - is_wnext s) ++ arr_slice (is_window s) 0 (is_wnext s)).

(** [inflateResetKeep] / [inflateReset]: Inflate.v's models at the reference variant (the struct of the issued
    zlib: [dmax], [sane] and [back] all present). *)
Definition inflateResetKeep_m (s : inflate_state) (z : zstrm) : inflate_state * zstrm * Z :=
  inflateResetKeep ivar_ref s z.
Definition inflateReset_m (s : inflate_state) (z : zstrm) : inflate_state * zstrm * Z :=
  inflateReset ivar_ref s z.

(** [inflateReset2]: Inflate.v's model at the reference variant; it may free the window ([zfree]). *)
Definition inflateReset2_m {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (windowBits : Z)
  : SM St (inflate_state * zstrm * Z) :=
  inflateReset2 ivar_ref hooks s z windowBits.

(** [inflateGetHeader(strm, head)]: Z_STREAM_ERROR unless the wrapper allows gzip ([wrap & 2]); otherwise
    [state->head = head] (the header's id [hid]) and [head->done = 0] (the struct [h], returned). *)
Definition inflateGetHeader_m (s : inflate_state) (hid : Z) (h : gz_header) : inflate_state * Z * gz_header :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR, h)
  else if Z.land (is_wrap s) 2 =? 0 then (s, Z_STREAM_ERROR, h)
  else (iset_head s hid, Z_OK, gzh_set_done h 0).

(** [inflatePrime(strm, bits, value)]: [bits == 0] does nothing; [bits < 0] empties the bit buffer; otherwise,
    unless [bits > 16 || state->bits + bits > 32], the low [bits] bits of [value] go in above the held bits.
    ([value & ((1L << bits) - 1)] is below [2^bits], and [state->bits + bits <= 32], so the unsigned 32-bit
    shift [(unsigned)value << state->bits] does not wrap.) *)
Definition inflatePrime_m (s : inflate_state) (bits value : Z) : inflate_state * Z :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR)
  else if bits =? 0 then (s, Z_OK)
  else if bits <? 0 then (iset_bits (iset_hold s 0) 0, Z_OK)
  else if (16 <? bits) || (32 <? is_bits s + bits) then (s, Z_STREAM_ERROR)
  else (iset_bits (iset_hold s (is_hold s + Z.shiftl (Z.land value (Z.ones bits)) (is_bits s))) (is_bits s + bits),
        Z_OK).

(** [inflateValidate(strm, check)]: [check && state->wrap] sets the "check the trailer" bit 4 of [wrap], else
    clears it. *)
Definition inflateValidate_m (s : inflate_state) (check : Z) : inflate_state * Z :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR)
  else if negb (check =? 0) && negb (is_wrap s =? 0)
  then (iset_wrap s (Z.lor (is_wrap s) 4), Z_OK)
  else (iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)), Z_OK).

(** [inflateUndermine(strm, subvert)], issued build (the ..._TOOFAR_ARRR macro undefined): [subvert] is ignored,
    [state->sane = 1], and the call returns Z_DATA_ERROR. *)
Definition inflateUndermine_m (s : inflate_state) (subvert : Z) : inflate_state * Z :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR)
  else (iset_sane s 1, Z_DATA_ERROR).

(** [inflateCopy(dest, source)] for a non-NULL [dest] (the driver's): a fresh state block; a fresh window of
    [1 << wbits] bytes when the source has one (freeing the state block if that fails); then the state is copied
    whole ([lencode] / [distcode] / [next] point into the copy's own [codes] at the same offsets, which the
    model's offsets already are) and the window's [1 << wbits] bytes are copied, so the copy is the source with
    its two blocks replaced.  The z_stream is copied by the caller's [zmemcpy(dest, source)]; the model returns
    only the new state and the code. *)
Definition inflateCopy_m {St : Type} (hooks : zhooks St) (s : inflate_state) : SM St (option inflate_state * Z) :=
  if inflateStateCheck s then sret (None, Z_STREAM_ERROR)
  else
    do r <- zalloc hooks 1 SIZEOF_inflate_state ;
    match r with
    | None => sret (None, Z_MEM_ERROR)
    | Some (b, _) =>
        match is_window_blk s with
        | Some _ =>
            do r2 <- zalloc hooks (shl32 1 (is_wbits s)) 1 ;
            match r2 with
            | None => zfree hooks b ;; sret (None, Z_MEM_ERROR)
            | Some (wb, _) => sret (Some (iset_window_blk (iset_self_blk s b) (Some wb)), Z_OK)
            end
        | None => sret (Some (iset_self_blk s b), Z_OK)
        end
    end.
