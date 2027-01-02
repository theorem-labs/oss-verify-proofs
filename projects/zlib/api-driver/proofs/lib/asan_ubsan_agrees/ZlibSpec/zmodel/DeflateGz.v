(** * spec/zmodel/DeflateGz — deflate() and deflateParams() with a gzip header record (zlib 1.3.1 deflate.c, as issued).

    Written for Part D (            ,           ) from the m1b kit's use sites (DslSpec/ZDefKeepG.v, ZArmsDef2.v,
    ZArmsGen.v), which shipped clients but not this module.  [Deflate.deflate_core] models deflate() for a stream whose
    [gzhead] is Z_NULL; [deflate_core_g] is the same function with the header record [gzh] the stream's
    [ds_gzhead] names (the driver keeps the struct and passes it in): the GZIP_STATE header with the record's fields,
    then the EXTRA / NAME / COMMENT / HCRC states, each of which may stop with [s->last_flush = -1; return Z_OK] when
    the pending buffer cannot be drained.  The shapes (names, argument order, [let]/[match] nesting) are the ones the
    kit's proofs unfold; the contents follow deflate.c lines 946-1180 as issued.

    Buffers: the record's [extra] / [name] / [comment] hold the bytes the caller's pointers address ([None] =
    Z_NULL); [buf_get] reads byte [i] of such a buffer, 0 past its end (the driver's buffers are zero-padded). *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateParams.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** Buffers of the header record *)
(* ===================================================================== *)

(** byte [i] of a caller buffer; 0 past its end *)
Definition buf_get (l : list Z) (i : Z) : Z := nth (Z.to_nat i) l 0.

(** [n] bytes of a caller buffer from offset [i] *)
Definition buf_take (l : list Z) (i n : Z) : list Z :=
  map (fun k => buf_get l (i + Z.of_nat k)) (seq 0 (Z.to_nat n)).

(* ===================================================================== *)
(** ** The header-state helpers *)
(* ===================================================================== *)

(** [strm->adler = crc32(strm->adler, s->pending_buf + beg, s->pending - beg)] *)
Definition crc_pending (s : deflate_state) (beg : Z) : deflate_state :=
  set_strm s (cset_adler (ds_strm s)
                (crc32_upd (cs_adler (ds_strm s)) (arr_slice (ds_pending_buf s) beg (ds_pending s - beg)))).

(** [HCRC_UPDATE(beg)]: [if (s->gzhead->hcrc && s->pending > (beg)) strm->adler = crc32(...)] *)
Definition hcrc_update (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state :=
  if negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s) then crc_pending s beg else s.

(** [zmemcpy(s->pending_buf + s->pending, s->gzhead->extra + s->gzindex, n)] (the pointer is non-NULL here) *)
Definition copy_extra (gzh : gz_header) (s : deflate_state) (n : Z) : deflate_state :=
  let ex := match gzh_extra gzh with Some l => l | None => [] end in
  set_pending_buf s (arr_upd (ds_pending_buf s) (ds_pending s) (buf_take ex (ds_gzindex s) n)).

(** [s->last_flush = -1; return Z_OK;] *)
Definition need_room (s : deflate_state) : deflate_state * option Z := (set_last_flush s (-1), Some Z_OK).

(** the EXTRA_STATE copy loop: [while (s->pending + left > s->pending_buf_size) { ... }].  [inl (s, beg, left)]
    is the state when the loop ends; [inr s] is a [return Z_OK] from inside it.  Each trip either returns or
    drains the buffer, so [left + 2] trips suffice. *)
Fixpoint extra_loop (fuel : nat) (gzh : gz_header) (s : deflate_state) (beg lft : Z)
  : (deflate_state * Z * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg, lft)
  | S f =>
      if ds_pending_buf_size s <? ds_pending s + lft then
        let copy := wrap32 (ds_pending_buf_size s - ds_pending s) in
        let s := copy_extra gzh s copy in
        let s := set_pending s (ds_pending_buf_size s) in
        let s := hcrc_update gzh s beg in
        let s := set_gzindex s (ds_gzindex s + copy) in
        let s := flush_pending s in
        if negb (ds_pending s =? 0) then inr (set_last_flush s (-1))
        else extra_loop f gzh s 0 (wrap32 (lft - copy))
      else inl (s, beg, lft)
  end.

(** the NAME_STATE / COMMENT_STATE loop: [do { if (s->pending == s->pending_buf_size) { HCRC_UPDATE(beg);
    flush_pending(strm); if (s->pending != 0) { s->last_flush = -1; return Z_OK; } beg = 0; }
    val = str[s->gzindex++]; put_byte(s, val); } while (val != 0);].  [inl (s, beg)] after the NUL; [inr s] is the
    [return Z_OK]. *)
Fixpoint str_loop (fuel : nat) (gzh : gz_header) (str : list Z) (s : deflate_state) (beg : Z)
  : (deflate_state * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg)
  | S f =>
      let '(s1, beg1, stop) :=
        if ds_pending s =? ds_pending_buf_size s then
          let x := flush_pending (hcrc_update gzh s beg) in
          if negb (ds_pending x =? 0) then (set_last_flush x (-1), beg, true) else (x, 0, false)
        else (s, beg, false) in
      if stop then inr s1
      else
        let val := buf_get str (ds_gzindex s1) in
        let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
        if val =? 0 then inl (s2, beg1) else str_loop f gzh str s2 beg1
  end.

(* ===================================================================== *)
(** ** The header states *)
(* ===================================================================== *)

(** GZIP_STATE: Deflate.deflate_gzip_header for a Z_NULL [gzhead]; else the 10-byte header from the record (and
    the extra length), an optional header CRC so far, [gzindex = 0], status EXTRA_STATE *)
Definition deflate_gzip_header_g (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if ds_gzhead s =? 0 then deflate_gzip_header s
  else
    let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
    let s := put_byte s 31 in
    let s := put_byte s 139 in
    let s := put_byte s 8 in
    let s := put_byte s ((if negb (gzh_text gzh =? 0) then 1 else 0)
                         + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
                         + (match gzh_extra gzh with Some _ => 4 | None => 0 end)
                         + (match gzh_name gzh with Some _ => 8 | None => 0 end)
                         + (match gzh_comment gzh with Some _ => 16 | None => 0 end)) in
    let s := put_byte s (Z.land (gzh_time gzh) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 8) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 16) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 24) 255) in
    let s := put_byte s (if Z.eqb (ds_level s) 9 then 2
                         else if Z.leb Z_HUFFMAN_ONLY (ds_strategy s) || Z.ltb (ds_level s) 2 then 4
                         else 0) in
    let s := put_byte s (Z.land (gzh_os gzh) 255) in
    let s := match gzh_extra gzh with
             | Some _ =>
                 let s := put_byte s (Z.land (gzh_extra_len gzh) 255) in
                 put_byte s (Z.land (Z.shiftr (gzh_extra_len gzh) 8) 255)
             | None => s
             end in
    let s := if negb (gzh_hcrc gzh =? 0) then crc_pending s 0 else s in
    let s := set_gzindex s 0 in
    (set_status s EXTRA_STATE, None).

(** EXTRA_STATE *)
Definition deflate_extra_state (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if negb (ds_status s =? EXTRA_STATE) then (s, None)
  else
    match gzh_extra gzh with
    | None => (set_status s NAME_STATE, None)
    | Some _ =>
        let beg := ds_pending s in
        let lft := wrap32 (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s) in
        match extra_loop (S (S (Z.to_nat lft))) gzh s beg lft with
        | inl (s1, beg1, lft1) =>
            let s1 := copy_extra gzh s1 lft1 in
            let s1 := set_pending s1 (ds_pending s1 + lft1) in
            let s1 := hcrc_update gzh s1 beg1 in
            let s1 := set_gzindex s1 0 in
            (set_status s1 NAME_STATE, None)
        | inr s1 => (s1, Some Z_OK)
        end
    end.

(** the buffer of a non-NULL string field (the loop calls name it through the field, not a pattern variable, so
    the kit's [lazymatch] finds them after [destruct (gzh_name gzh)]) *)
Definition gz_str (o : option (list Z)) : list Z := match o with Some l => l | None => [] end.

(** NAME_STATE *)
Definition deflate_name_state (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if negb (ds_status s =? NAME_STATE) then (s, None)
  else
    match gzh_name gzh with
    | None => (set_status s COMMENT_STATE, None)
    | Some _ =>
        match str_loop (S (length (gz_str (gzh_name gzh)))) gzh (gz_str (gzh_name gzh)) s (ds_pending s) with
        | inl (s1, beg1) =>
            let s1 := hcrc_update gzh s1 beg1 in
            let s1 := set_gzindex s1 0 in
            (set_status s1 COMMENT_STATE, None)
        | inr s1 => (s1, Some Z_OK)
        end
    end.

(** COMMENT_STATE *)
Definition deflate_comment_state (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if negb (ds_status s =? COMMENT_STATE) then (s, None)
  else
    match gzh_comment gzh with
    | None => (set_status s HCRC_STATE, None)
    | Some _ =>
        match str_loop (S (length (gz_str (gzh_comment gzh)))) gzh (gz_str (gzh_comment gzh)) s (ds_pending s) with
        | inl (s1, beg1) =>
            let s1 := hcrc_update gzh s1 beg1 in
            (set_status s1 HCRC_STATE, None)
        | inr s1 => (s1, Some Z_OK)
        end
    end.

(** HCRC_STATE: the optional two CRC bytes (after making room), then status BUSY_STATE and a flush that must drain *)
Definition deflate_hcrc_state (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if negb (ds_status s =? HCRC_STATE) then (s, None)
  else
    let '(s2, r2) :=
      (if negb (gzh_hcrc gzh =? 0) then
         let '(s3, r3) :=
           (if ds_pending_buf_size s <? ds_pending s + 2 then
              let x := flush_pending s in
              if negb (ds_pending x =? 0) then need_room x else (x, None)
            else (s, None)) in
         match r3 with
         | Some rc => (s3, Some rc)
         | None =>
             let a := cs_adler (ds_strm s3) in
             let s3 := put_byte s3 (Z.land a 255) in
             let s3 := put_byte s3 (Z.land (Z.shiftr a 8) 255) in
             (set_strm s3 (cset_adler (ds_strm s3) crc32_init), None)
         end
       else (s, None)) in
    match r2 with
    | Some rc => (s2, Some rc)
    | None =>
        let s2 := set_status s2 BUSY_STATE in
        let x := flush_pending s2 in
        if negb (ds_pending x =? 0) then need_room x else (x, None)
    end.

(* ===================================================================== *)
(** ** deflate() *)
(* ===================================================================== *)

(** [deflate_core] with the header record: identical up to the zlib header, then the gzip header states *)
Definition deflate_core_g (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
  if deflateStateCheck s || Z.ltb Z_BLOCK flush || Z.ltb flush 0 then (s, Z_STREAM_ERROR)
  else if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb flush Z_FINISH) then err_return s Z_STREAM_ERROR
  else if Z.eqb (cs_avail_out (ds_strm s)) 0 then err_return s Z_BUF_ERROR
  else
    let old_flush := ds_last_flush s in
    let s := set_last_flush s flush in
    let '(s, r) :=
      if negb (Z.eqb (ds_pending s) 0) then
        let s := flush_pending s in
        if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None)
      else if Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb (RANK flush) (RANK old_flush)
              && negb (Z.eqb flush Z_FINISH)
      then let '(s, rc) := err_return s Z_BUF_ERROR in (s, Some rc)
      else (s, None) in
    match r with Some rc => (s, rc) | None =>
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_extra_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_name_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_comment_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_hcrc_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end end end end end end end end.

(** [deflate(strm, flush)] as the driver calls it *)
Definition deflate_gm (gzh : gz_header) (s : deflate_state) (zc : ZCall) (flush : Z) : deflate_state * ZRet :=
  let s := set_strm s (cstrm_of_call zc) in
  let '(s, rc) := deflate_core_g gzh s flush in
  (s, zret_of_cs (ds_strm s) rc).

(* ===================================================================== *)
(** ** deflateParams() (its inner flush is deflate() with the header record) *)
(* ===================================================================== *)

Definition deflateParams_pcore (gzh : gz_header) (s : deflate_state) (level strategy : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else
    let level := if Z.eqb level Z_DEFAULT_COMPRESSION then 6 else level in
    if (level <? 0) || (9 <? level) || (strategy <? 0) || (Z_FIXED <? strategy)
    then (s, Z_STREAM_ERROR)
    else
      let func := cfg_func (ds_level s) in
      let '(s, r) :=
        if (negb (Z.eqb strategy (ds_strategy s)) || negb (Z.eqb func (cfg_func level)))
           && negb (Z.eqb (ds_last_flush s) (-2))
        then
          let '(s, err) := deflate_core_g gzh s Z_BLOCK in
          if Z.eqb err Z_STREAM_ERROR then (s, Some err)
          else if negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
                  || negb (Z.eqb (ds_strstart s - ds_block_start s + ds_lookahead s) 0)
          then (s, Some Z_BUF_ERROR)
          else (s, None)
        else (s, None) in
      match r with
      | Some rc => (s, rc)
      | None => (deflateParams_switch s level strategy, Z_OK)
      end.

Definition deflateParams_pm (gzh : gz_header) (s : deflate_state) (zc : ZCall) (level strategy : Z)
  : deflate_state * ZRet :=
  let s := set_strm s (cstrm_of_call zc) in
  let '(s, rc) := deflateParams_pcore gzh s level strategy in
  (s, zret_of_cs (ds_strm s) rc).

(** with a Z_NULL [gzhead] the header record is never read: [deflate_core_g] is [deflate_core] *)
Lemma deflate_gzip_header_g_null : forall gzh s, ds_gzhead s = 0 -> deflate_gzip_header_g gzh s = deflate_gzip_header s.
Proof. intros gzh s H. unfold deflate_gzip_header_g. rewrite H. reflexivity. Qed.
