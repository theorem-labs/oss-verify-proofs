(** * spec/zmodel/Api14 — zlib 1.4's versions of the API calls the scripted driver makes, where 1.4 changed them
    (            ,           ; read from the 1.4 source of the checksum fuzzer against the zlib git tag v1.3.1 with
                          ).  NEW rows beside the 1.3.1 ones, by the team     's 11-08        method (compress's
    Z/DeflateReset14): the 1.3.1 definitions stay for every proof that reads them, nothing green moves, and the
    driver's arms (DslSpec, s4) switch to these.  A leaf text: only its importers rebuild.

    - [inflateValidate14_m] (inflate.c l.1411-1425): 1.4 also sets / clears bit 4 of [reqwrap], which inflateReset
      copies back into [wrap];
    - [deflatePrime14_m] (deflate.c l.759-790): the room test is now [pending_buf_size - pending < (bi_valid + bits) >> 3]
      after moving a partly flushed pending output to the buffer start (1.3.1: the sym_buf test);
    - [deflateSetDictionary14_m] (deflate.c l.578-580): also Z_STREAM_ERROR for a raw stream ([wrap = 0]) whose
      strstart is not block_start;
    - [deflateResetKeep14] / [lm_init14] / [deflateReset14] (deflate.c l.644-719): compress's Z/DeflateReset14 text
      (mmap-port, 11-08; md5 of that file in the header of [deflateResetKeep14_eq]), ported: after [last_flush = -2]
      1.4 clears [gzhead], keeps [matches] across [_tr_init] at level 0, then [block_start = strstart],
      [lookahead = 0], [match_length = prev_length = MIN_MATCH - 1], [match_available = 0]; lm_init also zeroes
      [matches];
    - the driver's call shapes ([deflateReset14_m], [deflateResetKeep14_m]), as DeflateApi2's;
    - [deflateInit2_14_m] (the state zeroed, the 1.4 reset) and [compress2_14_m] / [compress14_m] over it.
    Not here yet (their shape is being settled with the walk owners): deflateCopy and inflateCopy, which at 1.4 copy
    only the live part of each buffer and clear dest->state on every failure. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateApi2 DeflateApi2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* as compress's Z/DeflateReset14: the agreement proofs compare records field by field; arr_fill / arr_set at the
   trees' concrete lengths would otherwise be unrolled by conversion *)
Local Opaque arr_fill arr_set.

(** ** inflateValidate *)

Definition inflateValidate14_m (s : inflate_state) (check : Z) : inflate_state * Z :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR)
  else
    let s := if negb (check =? 0) && negb (is_wrap s =? 0)
             then iset_wrap s (Z.lor (is_wrap s) 4) else iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)) in
    let s := if negb (check =? 0) && negb (is_reqwrap s =? 0)
             then iset_reqwrap s (Z.lor (is_reqwrap s) 4) else iset_reqwrap s (Z.land (is_reqwrap s) (Z.lnot 4)) in
    (s, Z_OK).

(** 1.4's = 1.3.1's, then the reqwrap update *)
Lemma inflateValidate14_eq : forall s check,
  inflateValidate14_m s check
  = let '(s', rc) := InflateApi2.inflateValidate_m s check in
    if inflateStateCheck s then (s', rc)
    else (if negb (check =? 0) && negb (is_reqwrap s' =? 0)
          then iset_reqwrap s' (Z.lor (is_reqwrap s') 4) else iset_reqwrap s' (Z.land (is_reqwrap s') (Z.lnot 4)), rc).
Proof.
  intros s check. unfold inflateValidate14_m, InflateApi2.inflateValidate_m.
  destruct (inflateStateCheck s); [reflexivity|].
  destruct (negb (check =? 0) && negb (is_wrap s =? 0)); reflexivity.
Qed.

(** ** deflatePrime *)

(** the 1.4 pending move: [pending] bytes from [pending_out] to the buffer start (the forward byte copy reads each
    source byte before any write reaches it, as [arr_slice] reads the old buffer), then [pending_out = pending_buf] *)
Definition pend_to_start (s : deflate_state) : deflate_state :=
  if negb (ds_pending_out s =? 0)
  then set_pending_out
         (set_pending_buf s (arr_upd (ds_pending_buf s) 0 (arr_slice (ds_pending_buf s) (ds_pending_out s) (ds_pending s))))
         0
  else s.

Definition deflatePrime14_m (s : deflate_state) (bits value : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else if (bits <? 0) || (16 <? bits) then (s, Z_BUF_ERROR)
  else
    let s := pend_to_start s in
    if ds_pending_buf_size s - ds_pending s <? Z.shiftr (ds_bi_valid s + bits) 3 then (s, Z_BUF_ERROR)
    else (DeflateApi2.deflatePrime_loop 20%nat s bits value, Z_OK).

(** ** deflateSetDictionary *)

Definition deflateSetDictionary14_m (s : deflate_state) (zc : ZCall) (dictionary : list Z) : deflate_state * ZRet :=
  if (ds_wrap s =? 0) && negb (ds_strstart s =? ds_block_start s)
  then (set_strm s (cstrm_of_call zc), zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR)
  else deflateSetDictionary_m s zc dictionary.

(** ** deflateResetKeep / deflateReset (compress's Z/DeflateReset14, ported) *)

(** the lines 1.3.1 and 1.4 share, through [last_flush = -2] *)
Definition rk_prefix (s : deflate_state) : deflate_state :=
  let st := ds_strm s in
  let st := cset_total_in st 0 in
  let st := cset_total_out st 0 in
  let st := cset_msg st MSG_NULL in
  let st := cset_data_type st Z_UNKNOWN in
  let s := set_strm s st in
  let s := set_pending s 0 in
  let s := set_pending_out s 0 in
  let s := if Z.ltb (ds_wrap s) 0 then set_wrap s (- ds_wrap s) else s in
  let s := set_status s (if Z.eqb (ds_wrap s) 2 then GZIP_STATE else INIT_STATE) in
  let s := set_strm s (cset_adler (ds_strm s) (if Z.eqb (ds_wrap s) 2 then crc32_init else adler32_init)) in
  set_last_flush s (-2).

Definition deflateResetKeep14 (s : deflate_state) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else
    let s := rk_prefix s in
    let s := set_gzhead s 0 in
    let matches := if Z.eqb (ds_level s) 0 then ds_matches s else 0 in
    let s := tr_init s in
    let s := set_matches s matches in
    (* compress's note: the binary loads strstart as an unsigned word and stores it as the long block_start *)
    let s := set_block_start s (ds_strstart s mod 2 ^ 32) in
    let s := set_lookahead s 0 in
    let s := set_match_length s (MIN_MATCH - 1) in
    let s := set_prev_length s (MIN_MATCH - 1) in
    let s := set_match_available s 0 in
    (s, Z_OK).

Definition lm_init14_c (cfg : Z * Z * Z * Z) (s : deflate_state) : deflate_state :=
  let s := set_window_size s (2 * ds_w_size s) in
  let s := clear_hash s in
  let s := set_matches s 0 in
  let '(good, lazy, nice, chain) := cfg in
  let s := set_max_lazy_match s lazy in
  let s := set_good_match s good in
  let s := set_nice_match s nice in
  let s := set_max_chain_length s chain in
  let s := set_strstart s 0 in
  let s := set_block_start s 0 in
  let s := set_lookahead s 0 in
  let s := set_insert s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  set_ins_h s 0.

Definition lm_init14 (s : deflate_state) : deflate_state := lm_init14_c (configuration_table (ds_level s)) s.

Definition deflateReset14 (s : deflate_state) : deflate_state * Z :=
  let '(s, ret) := deflateResetKeep14 s in
  if Z.eqb ret Z_OK then (lm_init14 s, ret) else (s, ret).

(** the driver's call shapes, as DeflateApi2.deflateReset_m / deflateResetKeep_m *)
Definition deflateReset14_m (s : deflate_state) (zc : ZCall) : deflate_state * ZRet :=
  let '(s, rc) := deflateReset14 (set_strm s (cstrm_of_call zc)) in
  (s, zret_of_cs (ds_strm s) rc).

Definition deflateResetKeep14_m (s : deflate_state) (zc : ZCall) : deflate_state * ZRet :=
  let '(s, rc) := deflateResetKeep14 (set_strm s (cstrm_of_call zc)) in
  (s, zret_of_cs (ds_strm s) rc).

(** agreement with the 1.3.1 rows (compress's lemmas, the same proofs) *)
Lemma deflateResetKeep_prefix : forall s, deflateStateCheck s = false ->
  deflateResetKeep s = (tr_init (rk_prefix s), Z_OK).
Proof. intros s H. unfold deflateResetKeep, rk_prefix. rewrite H. reflexivity. Qed.

Lemma rk_prefix_keeps : forall s,
  ds_level (rk_prefix s) = ds_level s /\ ds_matches (rk_prefix s) = ds_matches s
  /\ ds_strstart (rk_prefix s) = ds_strstart s.
Proof. intros s. unfold rk_prefix. cbv zeta. destruct (_ <? 0); repeat split; reflexivity. Qed.

Lemma deflateResetKeep14_ret : forall s,
  snd (deflateResetKeep14 s) = if deflateStateCheck s then Z_STREAM_ERROR else Z_OK.
Proof. intros s. unfold deflateResetKeep14. destruct (deflateStateCheck s); reflexivity. Qed.

Lemma deflateResetKeep14_gzhead : forall s,
  deflateStateCheck s = false -> ds_gzhead (fst (deflateResetKeep14 s)) = 0.
Proof. intros s H. unfold deflateResetKeep14. rewrite H. reflexivity. Qed.

Lemma deflateReset14_ret : forall s,
  snd (deflateReset14 s) = if deflateStateCheck s then Z_STREAM_ERROR else Z_OK.
Proof.
  intros s. unfold deflateReset14. unfold deflateResetKeep14.
  destruct (deflateStateCheck s); reflexivity.
Qed.

(** ** deflateInit2_ and compress2 (deflate.c deflateInit2_, compress.c compress2_z)

    1.4's deflateInit2_ zeroes the fresh state block (zmemzero) before it sets it up, so the state is built from
    (fun _ => 0), not from the allocator's junk (as               's 1.4 inflateInit2); it no longer stores gzhead
    (the reset does: [s_setup]'s gzhead := 0 gives the same value), and its reset is [deflateReset14].  The four
    buffers are not zeroed.  compress2_z (behind compress2 / compress, the identity wrappers on riscv64) is 1.3.1's
    loop over this init; its new NULL checks need a NULL buffer the driver never passes, and its
    [*destLen = next_out - dest] is 1.3.1's total_out from a fresh init. *)
Local Open Scope sm_scope.
Section WithHooks.
  Context {St : Type}.
  Variable hooks : zhooks St.

  Definition dinit14_k5 (cs : cstrm) (lvl method strategy : Z) (s5 : deflate_state)
    : SM St (option deflate_state * ZRet) :=
    match ds_window_blk s5, ds_prev_blk s5, ds_head_blk s5, ds_pending_buf_blk s5 with
    | Some _, Some _, Some _, Some _ =>
        let '(s, rc) := deflateReset14 (s_fin s5 lvl strategy method) in
        sret (Some s, zret_of_cs (ds_strm s) rc)
    | _, _, _, _ =>
        let s := s_fail s5 in
        do _ <- deflateEnd_core hooks s ;
        sret (None, zret_of_cs (ds_strm s) Z_MEM_ERROR)
    end.
  Definition dinit14_k4 (cs : cstrm) (lvl method memLevel strategy : Z) (s4 : deflate_state)
    : SM St (option deflate_state * ZRet) :=
    do rb <- zalloc hooks (ds_lit_bufsize s4) LIT_BUFS ; dinit14_k5 cs lvl method strategy (s_pb s4 rb).
  Definition dinit14_k3 (cs : cstrm) (lvl method memLevel strategy : Z) (s3 : deflate_state)
    : SM St (option deflate_state * ZRet) :=
    do rh <- zalloc hooks (ds_hash_size s3) 2 ; dinit14_k4 cs lvl method memLevel strategy (s_lbs (s_hd s3 rh) memLevel).
  Definition dinit14_k2 (cs : cstrm) (lvl method memLevel strategy : Z) (s2 : deflate_state)
    : SM St (option deflate_state * ZRet) :=
    do rp <- zalloc hooks (ds_w_size s2) 2 ; dinit14_k3 cs lvl method memLevel strategy (s_prv s2 rp).
  Definition dinit14_k1 (cs : cstrm) (lvl method memLevel strategy : Z) (s1 : deflate_state)
    : SM St (option deflate_state * ZRet) :=
    do rw <- zalloc hooks (ds_w_size s1) 2 ; dinit14_k2 cs lvl method memLevel strategy (s_win s1 rw).
  Definition dinit14_body (cs : cstrm) (lvl method wrp wb9 memLevel strategy : Z)
    : SM St (option deflate_state * ZRet) :=
    do r0 <- zalloc hooks 1 SIZEOF_deflate_state ;
    match r0 with
    | None => sret (None, zret_of_cs cs Z_MEM_ERROR)
    | Some (b0, _) => dinit14_k1 cs lvl method memLevel strategy (s_setup (fun _ => 0) b0 cs wrp wb9 memLevel)
    end.

  Definition deflateInit2_14_m (zc : ZCall) (level method windowBits memLevel strategy : Z)
    : SM St (option deflate_state * ZRet) :=
    if di_bad level method windowBits memLevel strategy
    then sret (None, zret_of_cs (cs_init zc) Z_STREAM_ERROR)
    else dinit14_body (cs_init zc) (di_level level) method (di_wrap windowBits) (di_wb9 windowBits) memLevel strategy.

  Definition compress2_14_m (destLen : Z) (source : list Z) (level : Z) : SM St (Z * list Z * Z) :=
    let left0 := destLen in
    do ri <- deflateInit2_14_m (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY ;
    let '(os, r) := ri in
    match os with
    | None => sret (zr_rc r, [], 0)
    | Some s =>
        let x0 := mkC2 s (zr_strm r) left0 (zlength source) 0 0 0 [] Z_OK in
        let x := compress2_loop (Z.to_nat (destLen + zlength source + 2)) source x0 in
        let destLen' := zs_total_out (c2_z x) in
        do _ <- deflateEnd_m hooks (c2_s x) (mkZCall [] 0 (c2_z x)) ;
        sret ((if Z.eqb (c2_err x) Z_STREAM_END then Z_OK else c2_err x), List.rev_append (c2_out_rev x) [], destLen')
    end.

  Definition compress14_m (destLen : Z) (source : list Z) : SM St (Z * list Z * Z) :=
    compress2_14_m destLen source Z_DEFAULT_COMPRESSION.

  (** zlib 1.4 inflateCopy (inflate.c l.1360-1393;             ,           ): as 1.3.1's [InflateApi2.inflateCopy_m],
      but the window copy is [zmemcpy(window, state->window, state->whave)] (1.3.1: [1 << wbits] bytes), so the
      copy's window is the source's first [whave] bytes over its own allocation's bytes ([iarr_u8_of g], as
      updatewindow's fresh window).  1.4's zmemzero of the state copy is overwritten by the whole-state zmemcpy, and
      its [dest->state = Z_NULL] on a failure is on the caller's z_stream, which the driver drops on failure
      (dsl.c OP_INF_COPY). *)
  Definition inflateCopy14_m (s : inflate_state) : SM St (option inflate_state * Z) :=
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
              | Some (wb, g) =>
                  sret (Some (iset_window (iset_window_blk (iset_self_blk s b) (Some wb))
                                (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))),
                        Z_OK)
              end
          | None => sret (Some (iset_self_blk s b), Z_OK)
          end
      end.

  (** zlib 1.4 deflateCopy (deflate.c;             ,           , from       's code read of the 1.4 ASan image,
                        ): as 1.3.1's [DeflateApi2.deflateCopy_m] (allocations through the SOURCE's hooks, in the
      order state, window, prev, head, pending_buf; a refused one frees the others in that order reversed, then the
      state), but on success the four arrays are each NEW block's bytes with only the source's in-use runs copied over
      them: the window's first [high_water] bytes; prev's first [dcopy14_prev_n] entries; head whole; pending_buf the
      pending run [pending_out, pending_out + pending) and the symbol run [lit_bufsize, lit_bufsize + sym_next)
      (sym_buf = pending_buf + lit_bufsize).  The state copy keeps the source's [slid].  1.4's [dest->state = Z_NULL]
      on a failure is on the caller's z_stream, which the driver drops on failure (dsl.c OP_DEF_COPY).
      The slid test reads [wrap32 (ds_slid s)] (                              ): slid is a C int, its memory cell
      holds [ds_slid s] modulo 2 ^ 32, and no invariant of the model bounds the field, so the test is on the value
      the C code reads.  On every state the model reaches, slid is 0 or 1 (clear_hash / slide_hash are its only
      writers), where this is [ds_slid s =? 0]: lemma [dcopy14_prev_n_01]. *)
  Definition dcopy14_prev_n (s : deflate_state) : Z :=
    let d := wrap32 (ds_strstart s - ds_insert s) in
    if negb (wrap32 (ds_slid s) =? 0) || (ds_w_size s <? d) then ds_w_size s else d.

  Lemma dcopy14_prev_n_01 : forall s, ds_slid s = 0 \/ ds_slid s = 1 ->
    dcopy14_prev_n s = (let d := wrap32 (ds_strstart s - ds_insert s) in
                        if negb (ds_slid s =? 0) || (ds_w_size s <? d) then ds_w_size s else d).
  Proof. intros s [E|E]; unfold dcopy14_prev_n; rewrite E; reflexivity. Qed.

  Definition deflateCopy14_m (s : deflate_state) : SM St (option deflate_state * Z) :=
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
          | Some (bw, gw), Some (bp, gp), Some (bh, _), Some (bb, gb) =>
              let d := set_self_blk s b0 in
              let d := set_window_blk
                         (set_window d (arr_blit (blk_bytes gw (2 * ds_w_size s)) 0 (ds_window s) 0 (ds_high_water s)))
                         (Some bw) in
              let d := set_prev_blk
                         (set_prev d (arr_blit (blk_ush gp (ds_w_size s)) 0 (ds_prev s) 0 (dcopy14_prev_n s)))
                         (Some bp) in
              let d := set_head_blk d (Some bh) in
              let pb := arr_blit (blk_bytes gb (ds_lit_bufsize s * 4)) (ds_pending_out s) (ds_pending_buf s)
                          (ds_pending_out s) (ds_pending s) in
              let pb := arr_blit pb (ds_lit_bufsize s) (ds_pending_buf s) (ds_lit_bufsize s) (ds_sym_next s) in
              let d := set_pending_buf_blk (set_pending_buf d pb) (Some bb) in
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
