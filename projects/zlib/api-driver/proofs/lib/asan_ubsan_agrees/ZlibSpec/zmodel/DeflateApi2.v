(** * spec/zmodel/DeflateApi2 — the deflate.c API calls only the dsl driver makes (zlib 1.3.1, as issued).

    SEED by              (          ): the two read-only accessors the driver's serializer needs
    (deflateGetDictionary, deflatePending).  The rest by              (                          ), from the m1b
    kit's use sites (DslSpec/ZArmsDef2.v, ZDefKeepG.v, ZArmsGen.v): deflateTune, deflatePrime, deflateReset /
    deflateResetKeep as the driver calls them, deflateSetHeader, deflateCopy, deflateBound with a header record.
    deflate() and deflateParams() with a header record are in DeflateGz. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface GzHeader DeflateState Trees DeflateLz Deflate.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.

(** [deflateGetDictionary(strm, dictionary, dictLength)]: the last [min(strstart + lookahead, w_size)] window
    bytes ending at [strstart + lookahead]; the model returns the bytes a non-NULL [dictionary] receives. *)
Definition deflateGetDictionary_m (s : deflate_state) : Z * list Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, [])
  else
    let len := Z.min (ds_strstart s + ds_lookahead s) (ds_w_size s) in
    (Z_OK, arr_slice (ds_window s) (ds_strstart s + ds_lookahead s - len) len).

(** [deflatePending(strm, &pending, &bits)]: (rc, pending, bi_valid).  On Z_STREAM_ERROR zlib writes neither
    output; the driver initialises both to 0, so the model returns 0s there. *)
Definition deflatePending_m (s : deflate_state) : Z * Z * Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, 0, 0)
  else (Z_OK, ds_pending s, ds_bi_valid s).

(** zlib 1.4 (deflate.c l.736-748;             ,           ): when [pending] does not fit an unsigned, [*pending]
    gets [(unsigned)-1] and the call returns Z_BUF_ERROR ([*bits] is written first).  [deflatePending_m] keeps the
    1.3.1 form (~20 citers unfold it); the two agree whenever pending < 2^32, which every state meets (pending is
    at most the pending buffer, under 2^18). *)
Definition deflatePending14_m (s : deflate_state) : Z * Z * Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, 0, 0)
  else if negb (wrap32 (ds_pending s) =? ds_pending s) then (Z_BUF_ERROR, 4294967295, ds_bi_valid s)
  else (Z_OK, ds_pending s, ds_bi_valid s).

Lemma deflatePending_m_14 : forall s, 0 <= ds_pending s < 2^32 -> deflatePending_m s = deflatePending14_m s.
Proof.
  intros s P. unfold deflatePending_m, deflatePending14_m.
  destruct (deflateStateCheck s); [reflexivity|].
  rewrite wrap32_mod, (Z.mod_small (ds_pending s)) by lia. rewrite Z.eqb_refl. reflexivity.
Qed.

(** the four fields of a configuration_table row, as projections (the kit's ZArmsDef2.lm_init_shape rewrites with
    it so that lm_init's [let '(good, lazy, nice, chain) := ...] reduces on a symbolic level) *)
Lemma cfg_eta : forall l, configuration_table l =
  (fst (fst (fst (configuration_table l))), snd (fst (fst (configuration_table l))),
   snd (fst (configuration_table l)), snd (configuration_table l)).
Proof. intros l. destruct (configuration_table l) as [[[a b] c] d]. reflexivity. Qed.

(** [deflateTune(strm, good_length, max_lazy, nice_length, max_chain)]: four stores; [good_match],
    [max_lazy_match] and [max_chain_length] are uInt, [nice_match] is int. *)
Definition deflateTune_m (s : deflate_state) (good lazy nice chain : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else
    let s := set_good_match s (wrap32 good) in
    let s := set_max_lazy_match s (wrap32 lazy) in
    let s := set_nice_match s nice in
    let s := set_max_chain_length s (wrap32 chain) in
    (s, Z_OK).

(** [deflatePrime]'s [do { ... } while (bits);]: put up to [Buf_size - bi_valid] low bits of [value] into
    [bi_buf], then [_tr_flush_bits].  [bits <= 16] and each trip moves at least one bit after a full buffer is
    flushed, so 20 trips suffice. *)
Fixpoint deflatePrime_loop (fuel : nat) (s : deflate_state) (bits value : Z) : deflate_state :=
  match fuel with
  | O => s
  | S f =>
      let put := if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s in
      let s := set_bi_buf s (Z.lor (ds_bi_buf s)
                                   (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) (ds_bi_valid s)))) in
      let s := set_bi_valid s (ds_bi_valid s + put) in
      let s := tr_flush_bits s in
      if bits - put =? 0 then s else deflatePrime_loop f s (bits - put) (Z.shiftr value put)
  end.

(** [deflatePrime(strm, bits, value)] (no LIT_MEM: the check is [s->sym_buf < s->pending_out + ((Buf_size + 7) >> 3)],
    with [sym_buf = pending_buf + lit_bufsize]) *)
Definition deflatePrime_m (s : deflate_state) (bits value : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else if (bits <? 0) || (16 <? bits) || (ds_lit_bufsize s <? ds_pending_out s + Z.shiftr (Buf_size + 7) 3)
  then (s, Z_BUF_ERROR)
  else (deflatePrime_loop 20%nat s bits value, Z_OK).

(** [deflateReset(strm)] / [deflateResetKeep(strm)] on the driver's z_stream *)
Definition deflateReset_m (s : deflate_state) (zc : ZCall) : deflate_state * ZRet :=
  let '(s, rc) := deflateReset (set_strm s (cstrm_of_call zc)) in
  (s, zret_of_cs (ds_strm s) rc).

Definition deflateResetKeep_m (s : deflate_state) (zc : ZCall) : deflate_state * ZRet :=
  let '(s, rc) := deflateResetKeep (set_strm s (cstrm_of_call zc)) in
  (s, zret_of_cs (ds_strm s) rc).

(** [deflateSetHeader(strm, head)]: only a gzip stream takes a header; the state keeps the header's id
    ([ds_gzhead]), the driver keeps the struct *)
Definition deflateSetHeader_m (s : deflate_state) (hid : Z) : deflate_state * Z :=
  if deflateStateCheck s || negb (ds_wrap s =? 2) then (s, Z_STREAM_ERROR)
  else (set_gzhead s hid, Z_OK).

(** [deflateBound(strm, sourceLen)] with the record the stream's [gzhead] names (zlib 1.4's [deflateBound_z]): a
    gzip stream with a non-NULL header adds its extra field, its NUL-terminated name and comment, and the header
    CRC.  [Deflate.deflateBound_m] (no header) is still the 1.3.1 form; the driver never calls it. *)
Fixpoint zstrlen (l : list Z) : nat :=
  match l with [] => O | c :: r => if c =? 0 then O else S (zstrlen r) end.

(** [if (str != Z_NULL) do { wraplen++; } while ( *str++ );]: the bytes up to and including the NUL
    (0 past the buffer's end, as [DeflateGz.buf_get]) *)
Definition gz_strlen1 (o : option (list Z)) : Z :=
  match o with
  | Some l => Z.of_nat (zstrlen l) + 1
  | None => 0
  end.

(* zlib 1.4 (            ,           ; deflate.c 1.4 l.875-951, the same arithmetic as compress's Z/Deflate.v
   deflateBound_m, plus the user header): every bound is computed in z_size_t (64 bits on riscv64, so wrap64) and
   SATURATES to 2^64 - 1 when it wraps; a rejected state returns the larger bound + 18 (1.3.1: + 6); the wrapper
   switch reads |wrap| (1.3.1: wrap, so a finished stream's negative wrap took the default) and its default is 18
   (1.3.1: 6).  deflateBound is the uLong wrapper of deflateBound_z, the identity on riscv64. *)
Definition SAT64 : Z := 18446744073709551615.
Definition sat_add64 (b k : Z) : Z := if Z.ltb (wrap64 (b + k)) b then SAT64 else wrap64 (b + k).
Definition sat_bound64 (sourceLen v : Z) : Z := if Z.ltb (wrap64 v) sourceLen then SAT64 else wrap64 v.

Definition deflateBound_gm (gzh : gz_header) (s : deflate_state) (sourceLen : Z) : Z :=
  let fixedlen :=
    sat_bound64 sourceLen (sourceLen + Z.shiftr sourceLen 3 + Z.shiftr sourceLen 8 + Z.shiftr sourceLen 9 + 4) in
  let storelen :=
    sat_bound64 sourceLen (sourceLen + Z.shiftr sourceLen 5 + Z.shiftr sourceLen 7 + Z.shiftr sourceLen 11 + 7) in
  if deflateStateCheck s then sat_add64 (if Z.ltb storelen fixedlen then fixedlen else storelen) 18
  else
    let w := Z.abs (ds_wrap s) in
    let wraplen :=
      if Z.eqb w 0 then 0
      else if Z.eqb w 1 then 6 + (if negb (Z.eqb (ds_strstart s) 0) then 4 else 0)
      else if Z.eqb w 2 then
        if ds_gzhead s =? 0 then 18
        else 18 + (match gzh_extra gzh with Some _ => wrap32 (2 + wrap32 (gzh_extra_len gzh)) | None => 0 end)
                + gz_strlen1 (gzh_name gzh) + gz_strlen1 (gzh_comment gzh)
                + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
      else 18 in
    if negb (Z.eqb (ds_w_bits s) 15) || negb (Z.eqb (ds_hash_bits s) (8 + 7)) then
      sat_add64 (if Z.leb (ds_w_bits s) (ds_hash_bits s) && negb (Z.eqb (ds_level s) 0)
                 then fixedlen else storelen) wraplen
    else
      sat_bound64 sourceLen
        (sourceLen + Z.shiftr sourceLen 12 + Z.shiftr sourceLen 14 + Z.shiftr sourceLen 25 + 13 - 6 + wraplen).

(** [Deflate.compressBound_m] stays in the 1.3.1 form (wrap64, no saturation; ~25 citers); 1.4's compressBound_z
    saturates, and the two agree for every sourceLen below 2^63 (the driver's lengths are under 2^21). *)
Lemma compressBound_m_sat : forall n, 0 <= n < 2^63 ->
  compressBound_m n = sat_bound64 n (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13).
Proof.
  intros n N. unfold compressBound_m, sat_bound64. rewrite wrap64_mod.
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (A : 0 <= n / 2^12 < 2^52) by (split; [apply Z.div_pos| apply Z.div_lt_upper_bound]; lia).
  assert (B : 0 <= n / 2^14 < 2^50) by (split; [apply Z.div_pos| apply Z.div_lt_upper_bound]; lia).
  assert (C : 0 <= n / 2^25 < 2^39) by (split; [apply Z.div_pos| apply Z.div_lt_upper_bound]; lia).
  rewrite Z.mod_small by lia.
  match goal with |- _ = (if Z.ltb ?a ?b then _ else _) => destruct (Z.ltb_spec a b); [lia| reflexivity] end.
Qed.

(** [deflateCopy(dest, source)] for the driver's non-NULL [dest]: a fresh state block, then the window, prev,
    head and pending buffers ([deflateEnd(dest)] frees the ones it got when any of the four is refused, in
    deflateEnd's order); the state, the four arrays and the [pending_out] offset are copied, so the copy is the
    source with its five blocks replaced.  The z_stream is copied by [zmemcpy(dest, source)]; the model returns
    only the new state and the code.  ZALLOC's [items] are the uInt fields [w_size] / [hash_size] / [lit_bufsize],
    hence the [wrap32] (the identity on every reachable state). *)
Section WithHooks.
  Context {St : Type}.
  Variable hooks : zhooks St.

  Definition deflateCopy_m (s : deflate_state) : SM St (option deflate_state * Z) :=
    if deflateStateCheck s then sret (None, Z_STREAM_ERROR)
    else
      do r0 <- zalloc hooks 1 SIZEOF_deflate_state ;
      match r0 with
      | None => sret (None, Z_MEM_ERROR)
      | Some (b0, _) =>
          do rw <- zalloc hooks (wrap32 (ds_w_size s)) 2 ;
          do rp <- zalloc hooks (wrap32 (ds_w_size s)) 2 ;
          do rh <- zalloc hooks (wrap32 (ds_hash_size s)) 2 ;
          do rb <- zalloc hooks (wrap32 (ds_lit_bufsize s)) LIT_BUFS ;
          match rw, rp, rh, rb with
          | Some (bw, _), Some (bp, _), Some (bh, _), Some (bb, _) =>
              let d := set_self_blk s b0 in
              let d := set_window_blk d (Some bw) in
              let d := set_prev_blk d (Some bp) in
              let d := set_head_blk d (Some bh) in
              let d := set_pending_buf_blk d (Some bb) in
              sret (Some d, Z_OK)
          | _, _, _, _ =>
              try_free hooks (option_map fst rb) ;;
              try_free hooks (option_map fst rh) ;;
              try_free hooks (option_map fst rp) ;;
              try_free hooks (option_map fst rw) ;;
              zfree hooks b0 ;;
              sret (None, Z_MEM_ERROR)
          end
      end.
End WithHooks.
