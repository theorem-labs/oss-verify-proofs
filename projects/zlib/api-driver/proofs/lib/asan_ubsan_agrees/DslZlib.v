(** * DslZlib — the zlib target of the dsl driver (checksum_fuzzer_dsl, dsl.c): its type layer.

    Reconstructed for Part D (            ,           ).  The m1b kit used this module but did not ship it.
    The kit's driver model lives in DslSpec: ZArmsGen.v holds the 28 operation arms, generated from this
    file's lost "Section Target", and DslZlibD.v holds the target record.  From this file it takes only
    what is here: the target's state [zt], the handle payloads [zobj], dsl.c's constants, the hex printers,
    the gz_header / header-buffer maps, and the two stream serializers (dsl.c 1627-1886).

    Every choice not forced by dsl.c is a MODEL choice.  Both dsl binaries refine this one model, so the choice
    only has to be consistent with the kit's proofs: the header ids, the order of the id maps, and the window
    contents after dsl_end. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate Inflate
     GzHeader ZApiMisc DeflateApi2 InflateApi2.
Import -(notations) ZIface DeflateState InflateState Deflate Inflate GzHeader ZApiMisc DeflateApi2 InflateApi2.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(** ** dsl.c's constants                                                      *)
(* ------------------------------------------------------------------------- *)

(** dsl.h's budgets with dsl.c's one override, [#define DSL_STEPS 1024u] *)
Definition Lz : dsl_limits := {|
  DSL_BUF_MAX  := 65536;
  DSL_LIVE_MAX := 4194304;
  DSL_STEPS    := 1024;
  DSL_HANDLES  := 16;
  DSL_KIND_MAX := 64;
  DSL_OUT_MAX  := 262144;
  DSL_LINE_MAX := 240;
  DSL_SER_MAX  := 4194304;
  DSL_ARENA_HDR := 16 |}.

(** handle kinds (dsl.c 259-262) *)
Definition K_RAW  : Z := 1.
Definition K_ZBUF : Z := 2.
Definition K_DEF  : Z := 3.
Definition K_INF  : Z := 4.

(** a stream handle's [n] is windowBits + WB_BIAS, plus DEF_USED once deflate() has run (dsl.c 269-300) *)
Definition WB_BIAS : Z := 64.
Definition WB_OF (n : Z) : Z := Z.land n 255 - WB_BIAS.
Definition DEF_USED : Z := 256.

(** the four driver statics (dsl.c 382-385) and the keep cap (386) *)
Definition SC_IN   : N := 8192.
Definition SC_OUT  : N := 16384.
Definition SC_DICT : N := 32768.
Definition SC_WIN  : N := 32768.
Definition KEEP_MAX : N := 8192.

(** deflateTune's operand caps (dsl.c 341-342) and inflateBack's output stop (343) *)
Definition TUNE_LEN_MAX : N := 258.
Definition TUNE_CHAIN_MAX : N := 128.
Definition IB_OUT_MAX : Z := 262144.

(** [sizeof(z_stream)] on riscv64 LP64 *)
Definition SIZEOF_z_stream : N := 112.

(* ------------------------------------------------------------------------- *)
(** ** printing: "%08lx" / "%02x" (zero-padded lower-case hex) and "\n"       *)
(* ------------------------------------------------------------------------- *)
Fixpoint hexdigits_aux (fuel : nat) (v : Z) (acc : list Z) : list Z :=
  match fuel with
  | O => acc
  | S f => if v =? 0 then acc else hexdigits_aux f (Z.shiftr v 4) (DslBytes.hexdigit (Z.land v 15) :: acc)
  end.
(** at least [w] digits, '0'-padded on the left; 0 prints as all zeros *)
Definition hexw (w : nat) (v : Z) : list Z :=
  let d := hexdigits_aux 20 v [] in
  repeatN (N.of_nat (w - List.length d)) 48 ++ d.
Definition hex8 (v : Z) : list Z := hexw 8 v.
Definition hex2 (v : Z) : list Z := hexw 2 v.
Definition nl : list Z := [10].

(** OP_INFO's "crctab=%016llx" (dsl.c 797-800): FNV-1a over get_crc_table()'s first 256 entries' VALUES,
    [h ^= tab[i]; h *= prime] *)
Fixpoint crctab_fold (k : nat) (i h : Z) : Z :=
  match k with
  | O => h
  | S k' => crctab_fold k' (i + 1) (fnv_step h (crc_tab i))
  end.
Definition crctab_digest : Z := crctab_fold 256 0 fnv_basis.

(* ------------------------------------------------------------------------- *)
(** ** handle payloads                                                        *)
(* ------------------------------------------------------------------------- *)

(** what a live handle's pointer denotes: the arena bytes (K_RAW / K_ZBUF; [n] is their length) or a stream
    (K_DEF / K_INF: the z_stream's counters and msg, and zlib's internal state) *)
Inductive zobj : Type :=
  | ZO_raw (bs : list Z)
  | ZO_zbuf (bs : list Z)
  | ZO_def (z : zstrm) (ds : deflate_state)
  | ZO_inf (z : zstrm) (st : inflate_state).

Definition zobj_bytes (o : zobj) : list Z :=
  match o with ZO_raw bs | ZO_zbuf bs => bs | _ => [] end.

(** the byte kinds [stage] / [keep] / mutate store *)
Definition obj_of_kind (kind : Z) (bs : list Z) : zobj :=
  if kind =? K_ZBUF then ZO_zbuf bs else ZO_raw bs.

(* ------------------------------------------------------------------------- *)
(** ** the gz_header structs the driver allocated, and inflate's header buffers *)
(* ------------------------------------------------------------------------- *)

(** the driver-side view of the three buffers an op_inf_header struct points at *)
Record ibufs := {
  ib_extra : option (list Z);
  ib_name : option (list Z);
  ib_comm : option (list Z) }.
Definition ib_empty : ibufs := {| ib_extra := None; ib_name := None; ib_comm := None |}.

(** id -> struct; an unknown id (0 = Z_NULL included) denotes the all-zero struct *)
Fixpoint hd_lookup (l : list (Z * gz_header)) (id : Z) : gz_header :=
  match l with
  | [] => gz_header_zero
  | (i, h) :: r => if i =? id then h else hd_lookup r id
  end.
Fixpoint hd_update (l : list (Z * gz_header)) (id : Z) (h : gz_header) : list (Z * gz_header) :=
  match l with
  | [] => [(id, h)]
  | (i, x) :: r => if i =? id then (i, h) :: r else (i, x) :: hd_update r id h
  end.

Fixpoint ib_lookup (l : list (Z * ibufs)) (id : Z) : ibufs :=
  match l with
  | [] => ib_empty
  | (i, b) :: r => if i =? id then b else ib_lookup r id
  end.
Fixpoint ib_update (l : list (Z * ibufs)) (id : Z) (b : ibufs) : list (Z * ibufs) :=
  match l with
  | [] => [(id, b)]
  | (i, x) :: r => if i =? id then (i, b) :: r else (i, x) :: ib_update r id b
  end.

(** after inflate() wrote through the struct: a pointer inflate cleared (absent field: EXLEN / NAME / COMMENT
    set it to Z_NULL) leaves the driver's buffer as it was; a pointer still set shows what inflate wrote *)
Definition ib_sync (b : ibufs) (h : gz_header) : ibufs :=
  {| ib_extra := match gzh_extra h with Some c => Some c | None => ib_extra b end;
     ib_name := match gzh_name h with Some c => Some c | None => ib_name b end;
     ib_comm := match gzh_comment h with Some c => Some c | None => ib_comm b end |}.

(* ------------------------------------------------------------------------- *)
(** ** the target's state                                                     *)
(* ------------------------------------------------------------------------- *)

(** dsl.c's statics: which of sc_in / sc_out / sc_dict / sc_win the arena granted, sc_win's contents (the
    inflateBack window), [ihdr] (the id of the header op_inf_header last attached, 0 = none), and the model's
    header-id allocator and maps *)
Record zt := {
  zt_in_ok : bool;
  zt_out_ok : bool;
  zt_dict_ok : bool;
  zt_win_ok : bool;
  zt_win : parr Z;
  zt_ihdr : Z;
  zt_next_hid : Z;
  zt_heads : list (Z * gz_header);
  zt_ibufs : list (Z * ibufs) }.

(** before dsl_begin and after dsl_end: no static granted, no header *)
Definition zt_init : zt := {|
  zt_in_ok := false; zt_out_ok := false; zt_dict_ok := false; zt_win_ok := false;
  zt_win := arr_make (Z.of_N SC_WIN) 0; zt_ihdr := 0; zt_next_hid := 1; zt_heads := []; zt_ibufs := [] |}.

Definition zt_set_heads (t : zt) (v : list (Z * gz_header)) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := zt_win t; zt_ihdr := zt_ihdr t; zt_next_hid := zt_next_hid t; zt_heads := v; zt_ibufs := zt_ibufs t |}.
Definition zt_set_ibufs (t : zt) (v : list (Z * ibufs)) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := zt_win t; zt_ihdr := zt_ihdr t; zt_next_hid := zt_next_hid t; zt_heads := zt_heads t; zt_ibufs := v |}.
Definition zt_set_ihdr (t : zt) (v : Z) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := zt_win t; zt_ihdr := v; zt_next_hid := zt_next_hid t; zt_heads := zt_heads t; zt_ibufs := zt_ibufs t |}.
Definition zt_set_win (t : zt) (v : parr Z) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := v; zt_ihdr := zt_ihdr t; zt_next_hid := zt_next_hid t; zt_heads := zt_heads t; zt_ibufs := zt_ibufs t |}.

(** a fresh header id for a new struct *)
Definition zt_new_head (t : zt) (h : gz_header) : Z * zt :=
  let id := zt_next_hid t in
  (id, {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
          zt_win := zt_win t; zt_ihdr := zt_ihdr t; zt_next_hid := id + 1;
          zt_heads := hd_update (zt_heads t) id h; zt_ibufs := zt_ibufs t |}).

(* ------------------------------------------------------------------------- *)
(** ** the serializers (dsl.c 1729-1881)                                      *)
(* ------------------------------------------------------------------------- *)

(** a C string's bytes up to, not including, its first NUL *)
Fixpoint cstr_of (l : list Z) : list Z :=
  match l with
  | [] => []
  | c :: r => if c =? 0 then [] else c :: cstr_of r
  end.

Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition obytes (o : option (list Z)) : list Z := match o with Some l => l | None => [] end.

(** [ser_gzhead(S, h, reading)]: NULL -> one 0 byte; else the scalars, then the buffers, read the way the
    side that uses the struct reads them *)
Definition ser_gzhead (oh : option gz_header) (reading : bool) : list Z :=
  match oh with
  | None => ser_u8 0
  | Some h =>
      ser_u8 1 ++ ser_i64 (gzh_text h) ++ ser_u64 (gzh_time h) ++ ser_i64 (gzh_xflags h) ++ ser_i64 (gzh_os h)
      ++ ser_i64 (gzh_hcrc h) ++ ser_i64 (gzh_done h)
      ++ ser_u32 (gzh_extra_len h) ++ ser_u32 (gzh_extra_max h) ++ ser_u32 (gzh_name_max h) ++ ser_u32 (gzh_comm_max h)
      ++ ser_u8 (b2z (is_some (gzh_extra h)))
      ++ (if reading then
            zfirstn (gzh_extra_max h) (obytes (gzh_extra h))
            ++ ser_u8 (b2z (is_some (gzh_name h))) ++ zfirstn (gzh_name_max h) (obytes (gzh_name h))
            ++ ser_u8 (b2z (is_some (gzh_comment h))) ++ zfirstn (gzh_comm_max h) (obytes (gzh_comment h))
          else
            zfirstn (Z.land (gzh_extra_len h) 65535) (obytes (gzh_extra h))
            ++ ser_str (option_map cstr_of (gzh_name h)) ++ ser_str (option_map cstr_of (gzh_comment h)))
  end.

(** [strm->msg]: NULL, or the bytes of the static string it points at *)
Definition ser_msg (z : zstrm) : list Z :=
  ser_str (if zs_msg z =? MSG_NULL then None else Some (zmsg (zs_msg z))).

(** a window accessor's result: u32 length then the bytes, or 0xFFFFFFFF *)
Definition ser_window (r : Z * list Z) : list Z :=
  let '(rc, d) := r in
  if (rc =? Z_OK) && (zlength d <=? 32768) then ser_u32 (zlength d) ++ d else ser_u32 4294967295.

(** K_DEF: tag 'D', the driver's [n], the z_stream counters and msg, the deflate_state scalars, the header
    [gzhead] points at ([h] is the struct its id denotes), the pending bytes, the symbol buffer (LIT_MEM off:
    [pending_buf + lit_bufsize]), the window through deflateGetDictionary.
    VARIANT (driver patch 13,                        ): the window is serialized only when
    [strstart + lookahead <= high_water], i.e. when deflateGetDictionary reads no byte zlib never wrote; else as
    unavailable, as when the call fails (dsl.c:1830 patched) *)
Definition ser_def (n : Z) (z : zstrm) (ds : deflate_state) (h : gz_header) : list Z :=
  ser_tag 68 ++ ser_u32 n ++ ser_u64 (zs_total_in z) ++ ser_u64 (zs_total_out z) ++ ser_u64 (zs_adler z)
  ++ ser_i64 (zs_data_type z) ++ ser_msg z
  ++ ser_tag 1
  ++ ser_i64 (ds_status ds) ++ ser_i64 (ds_wrap ds) ++ ser_u32 (ds_w_bits ds) ++ ser_u32 (ds_w_size ds)
  ++ ser_u32 (ds_hash_bits ds) ++ ser_u32 (ds_lit_bufsize ds) ++ ser_i64 (ds_level ds) ++ ser_i64 (ds_strategy ds)
  ++ ser_u8 (ds_method ds) ++ ser_u64 (ds_high_water ds) ++ ser_u64 (ds_pending ds) ++ ser_i64 (ds_last_flush ds)
  ++ ser_u64 (ds_window_size ds) ++ ser_u32 (ds_max_lazy_match ds) ++ ser_u32 (ds_good_match ds)
  ++ ser_i64 (ds_nice_match ds) ++ ser_u32 (ds_max_chain_length ds) ++ ser_u32 (ds_strstart ds)
  ++ ser_i64 (ds_block_start ds) ++ ser_u32 (ds_lookahead ds) ++ ser_u32 (ds_insert ds)
  ++ ser_u32 (ds_match_length ds) ++ ser_u32 (ds_prev_length ds) ++ ser_i64 (ds_match_available ds)
  ++ ser_u32 (ds_ins_h ds) ++ ser_u32 (ds_bi_buf ds) ++ ser_i64 (ds_bi_valid ds) ++ ser_u32 (ds_sym_next ds)
  ++ ser_u32 (ds_sym_end ds) ++ ser_u64 (ds_opt_len ds) ++ ser_u64 (ds_static_len ds) ++ ser_u32 (ds_matches ds)
  ++ ser_gzhead (if ds_gzhead ds =? 0 then None else Some h) false
  ++ (if ds_pending ds =? 0 then [] else arr_slice (ds_pending_buf ds) (ds_pending_out ds) (ds_pending ds))
  ++ (if ds_sym_next ds =? 0 then [] else arr_slice (ds_pending_buf ds) (ds_lit_bufsize ds) (ds_sym_next ds))
  ++ (if ds_strstart ds + ds_lookahead ds <=? ds_high_water ds then ser_window (deflateGetDictionary_m ds)
      else ser_u32 4294967295).

(** K_INF: tag 'I', the driver's [n], the z_stream counters and msg, the inflate_state scalars, the header
    [head] points at, inflateMark / inflateCodesUsed / inflateSyncPoint, the window through inflateGetDictionary *)
Definition ser_inf (n : Z) (z : zstrm) (st : inflate_state) (h : gz_header) : list Z :=
  ser_tag 73 ++ ser_u32 n ++ ser_u64 (zs_total_in z) ++ ser_u64 (zs_total_out z) ++ ser_u64 (zs_adler z)
  ++ ser_i64 (zs_data_type z) ++ ser_msg z
  ++ ser_tag 1
  ++ ser_u64 (is_total st) ++ ser_i64 (is_mode st) ++ ser_i64 (is_last st) ++ ser_i64 (is_wrap st)
  ++ ser_i64 (is_havedict st) ++ ser_i64 (is_flags st) ++ ser_u32 (is_dmax st) ++ ser_u64 (is_hold st)
  ++ ser_u32 (is_bits st) ++ ser_i64 (is_sane st) ++ ser_i64 (is_back st) ++ ser_u32 (is_wbits st)
  ++ ser_u32 (is_wsize st) ++ ser_u32 (is_whave st) ++ ser_u32 (is_wnext st)
  ++ ser_gzhead (if is_head st =? 0 then None else Some h) true
  ++ ser_i64 (inflateMark_m st) ++ ser_u64 (inflateCodesUsed_m st) ++ ser_i64 (inflateSyncPoint_m st)
  ++ ser_window (inflateGetDictionary_m st).
