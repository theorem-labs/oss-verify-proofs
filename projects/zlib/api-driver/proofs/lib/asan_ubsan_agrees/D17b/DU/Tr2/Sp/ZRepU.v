(*                        port of the 11-15 DU module to the r2 DU vocabulary (D17b/DU/Tr2/ArmStmtP for ArmStmtU, D17b.DU.Tr2.LibRepP for LibRepU,
   Tr2.Sp for the sibling zlib statement modules); urelro_cells0 -> prelro_cells0 (same body); statements and names otherwise
   unchanged. Edits: 1 x Zi Require HookU; 0 x LibRepU. qualified. *)
(*              (Part D M4,           ): the parts of the stream representations that deflate's srep_def
   (DU/Zd/ZdRepU.v) and inflate's srep_inf (pc-inflate) share, split out of ZdRepU on             's fit check (Q1,
         ): a grant of the hook allocator ([grant_at] / [ogrant_at]), the header-id map's address ([gzh_addr]; inflate
   has state->head too), strm->msg by the table's content-keyed names ([zmsgU]) and the z_stream struct ([zsrep]).
   Addresses through AddrU only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.   (* HOOK_HDR: the 32-byte header before every grant *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** *** the hook kind (unit-d HOOK_KIND,                            on the ZC census): the zalloc / zfree a stream
    carries and where a grant's payload sits in its malloc block. dsl.c's fault-injection hooks (every dsl stream,
    new_stream) put a 32-byte header first; zlib's zcalloc / zcfree (the streams compress2 / uncompress2 make) hand out
    the block itself. Each representation below has a body over Z parameters [X_hz], a form [X_h hk] for statements,
    and its old name [X] = the dsl's instance with the literals in place, so `unfold X, X_hz` shows the old body. *)
Record hook_kind : Type := mkHK { hk_za : Z; hk_zf : Z; hk_hdr : Z }.
Definition HK_FA : hook_kind := mkHK AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook HookU.HOOK_HDR.
Definition HK_ZC : hook_kind := mkHK AddrU.f_zcalloc AddrU.f_zcfree 0.

(** *** the blocks *)
(** a block [b] of the D-state's table holds a grant: the payload sits HookU.HOOK_HDR bytes in, with room for [n] bytes
    (the room bound also puts the payload's cells inside a heap block, which is where their writability comes from) *)
Definition grant_at_hz (hdr : Z) (L : N -> option block) (b : N) (ptr n : Z) : Prop :=
  exists blk, L b = Some blk /\ ptr = blk_addr blk + hdr /\ ptr + n <= blk_addr blk + blk_size blk.
Definition grant_at_h (hk : hook_kind) := grant_at_hz (hk_hdr hk).
Definition grant_at (L : N -> option block) (b : N) (ptr n : Z) : Prop := grant_at_hz HookU.HOOK_HDR L b ptr n.
(** an optional block: absent = Z_NULL *)
Definition ogrant_at_hz (hdr : Z) (L : N -> option block) (ob : option N) (ptr n : Z) : Prop :=
  match ob with Some b => grant_at_hz hdr L b ptr n | None => ptr = 0 end.
Definition ogrant_at_h (hk : hook_kind) := ogrant_at_hz (hk_hdr hk).
Definition ogrant_at (L : N -> option block) (ob : option N) (ptr n : Z) : Prop := ogrant_at_hz HookU.HOOK_HDR L ob ptr n.

(** *** a gz header pointer *)
(** the header-id map files a nonzero id under its gz_header struct's (non-NULL) address; id 0 is Z_NULL. So a walk's
    "pointer = NULL" test is the model's "id = 0" test (ZdModelU.deflateBound_gm_eq passes the id). r2 (            
          ): a nonzero id is positive (model header ids come from zt_next_hid, from 1; ZtRepU's HA files only header
    ids at positive keys) *)
Definition gzh_addr (HA : Z -> option Z) (id a : Z) : Prop :=
  if id =? 0 then a = 0 else 0 < id /\ HA id = Some a /\ 0 < a < 2^64.

(** *** the z_stream struct *)
(** strm->msg: Z_NULL or one of z_errmsg's strings (zutil.c), by the table's content-keyed names. Option-valued (fit
    check Q2): inflate.c's own messages (MSG_incorrect_header_check ..) get branches when M0 names them; deflate never
    sets them. z_errmsg's two "" entries (Z_OK, the out-of-range slot) have no name either. *)
(** inflate.c's own messages (codes 10 .. 27): their rodata strings (FP1,        10-30; the map of J6U's
    InflCtx6.msg6_addr, by string content) *)
Definition zlit_addr (msg : Z) : Z :=
  if msg =? MSG_incorrect_header_check then AddrU.a_inflate_11
  else if msg =? MSG_unknown_compression_method then AddrU.a_inflate_6
  else if msg =? MSG_invalid_window_size then AddrU.a_inflate_19
  else if msg =? MSG_unknown_header_flags_set then AddrU.a_inflate_2
  else if msg =? MSG_header_crc_mismatch then AddrU.a_inflate_15
  else if msg =? MSG_invalid_block_type then AddrU.a_inflate_8
  else if msg =? MSG_invalid_stored_block_lengths then AddrU.a_inflate_5
  else if msg =? MSG_too_many_length_or_distance_symbols then AddrU.a_inflate_7
  else if msg =? MSG_invalid_code_lengths_set then AddrU.a_inflate_3
  else if msg =? MSG_invalid_bit_length_repeat then AddrU.a_inflate_20
  else if msg =? MSG_invalid_code_missing_end_of_block then AddrU.a_inflate_9
  else if msg =? MSG_invalid_literal_lengths_set then AddrU.a_inflate_4
  else if msg =? MSG_invalid_distances_set then AddrU.a_inflate_12
  else if msg =? MSG_invalid_literal_length_code then AddrU.a_inflate_18
  else if msg =? MSG_invalid_distance_code then AddrU.a_inflate_17
  else if msg =? MSG_invalid_distance_too_far_back then AddrU.a_inflate_16
  else if msg =? MSG_incorrect_data_check then AddrU.a_inflate_14
  else if msg =? MSG_incorrect_length_check then AddrU.a_inflate_13
  else 0.

Definition zmsgU (msg : Z) : option Z :=
  if msg =? MSG_NULL then Some 0
  else if msg =? MSG_ERR Z_NEED_DICT then Some AddrU.d_lit_zerr_need_dictionary
  else if msg =? MSG_ERR Z_STREAM_END then Some AddrU.d_lit_zerr_stream_end
  else if msg =? MSG_ERR Z_ERRNO then Some AddrU.d_lit_zerr_file_error
  else if msg =? MSG_ERR Z_STREAM_ERROR then Some AddrU.d_lit_zerr_stream_error
  else if msg =? MSG_ERR Z_DATA_ERROR then Some AddrU.d_lit_zerr_data_error
  else if msg =? MSG_ERR Z_MEM_ERROR then Some AddrU.d_lit_zerr_insufficient_memory
  else if msg =? MSG_ERR Z_BUF_ERROR then Some AddrU.d_lit_zerr_buffer_error
  else if msg =? MSG_ERR (-6) then Some AddrU.d_lit_zerr_incompatible_version   (* Z_VERSION_ERROR *)
  else if (10 <=? msg) && (msg <=? 27) then Some (zlit_addr msg)   (* FP1 (       10-30): inflate's literals *)
  else None.

(** the z_stream at [pv] between two calls: state = [S], the hooks dsl.c's new_stream stored (ZdStmtDU.fresh_zstream_cells),
    opaque = 0, the counters / msg / data_type / adler of [z]; next_in / avail_in / next_out / avail_out / reserved are
    whatever the last call left (dsl.c sets the cursors before each call; they are writable cells all the same). The
    struct is 8-aligned (deflateStateCheck / inflateStateCheck trap otherwise) and far from the top of the address
    space (the cells alone bound no address: rdn wraps) *)
Definition zsrep_hz (za zf : Z) (m : mem) (pv S : Z) (z : zstrm) : Prop :=
  rw_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 S)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__opaque) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))]
  /\ (exists ma, zmsgU (zs_msg z) = Some ma /\ rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 ma)])
  /\ (exists ni ai no ao rs : word,
        rw_cells psegs m (pv + AddrU.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 ai]
        /\ rw_cells psegs m (pv + AddrU.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_out) [C4 ao]
        /\ rw_cells psegs m (pv + AddrU.o_z_stream__reserved) [C8 rs])
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ 0 <= zs_adler z < 2^64 /\ -2^31 <= zs_data_type z < 2^31
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64.
Definition zsrep_h (hk : hook_kind) := zsrep_hz (hk_za hk) (hk_zf hk).
Definition zsrep (m : mem) (pv S : Z) (z : zstrm) : Prop := zsrep_hz AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook m pv S z.
