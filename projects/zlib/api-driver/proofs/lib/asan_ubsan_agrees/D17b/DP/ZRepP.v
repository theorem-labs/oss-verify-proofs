(* mmap-port            (the team     's        move, srep_infP): the P twin of             's          (the parts of the
   stream representations that deflate's srep_def and inflate's srep_inf share): a grant of the hook allocator
   ([grant_at] / [ogrant_at]), the header-id map's address ([gzh_addr]), strm->msg by the table's content-keyed names
   ([zmsgP]) and the z_stream struct ([zsrep]), on the plain image (DPImg.psegs). U's text with AddrU -> AddrP and
   DUImg -> DPImg; two P-side choices:
   - [HOOK_HDR] is local (32, HookU.HOOK_HDR's value): no HookP exists; re-point when one does.
   - [zmsgP] is ZdStmtDP.zmsgP's text (that file's "to be re-pointed when the owners' P twins exist"): the two are
     convertible, so a statement over either reads the other.
   Addresses through AddrP only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the 32-byte header before every grant (HookU.HOOK_HDR's value; no HookP yet) *)
Definition HOOK_HDR : Z := 32.

(** *** the hook kind (unit-d HOOK_KIND,                            on the ZC census): the zalloc / zfree a stream
    carries and where a grant's payload sits in its malloc block. dsl.c's fault-injection hooks (every dsl stream,
    new_stream) put a 32-byte header first; zlib's zcalloc / zcfree (the streams compress2 / uncompress2 make) hand out
    the block itself. Each representation below has a body over Z parameters [X_hz], a form [X_h hk] for statements,
    and its old name [X] = the dsl's instance with the literals in place, so `unfold X, X_hz` shows the old body. *)
Record hook_kind : Type := mkHK { hk_za : Z; hk_zf : Z; hk_hdr : Z }.
Definition HK_FA : hook_kind := mkHK AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook HOOK_HDR.
Definition HK_ZC : hook_kind := mkHK AddrP.f_zcalloc AddrP.f_zcfree 0.

(** *** the blocks *)
(** a block [b] of the D-state's table holds a grant: the payload sits HOOK_HDR bytes in, with room for [n] bytes
    (the room bound also puts the payload's cells inside a heap block, which is where their writability comes from) *)
Definition grant_at_hz (hdr : Z) (L : N -> option block) (b : N) (ptr n : Z) : Prop :=
  exists blk, L b = Some blk /\ ptr = blk_addr blk + hdr /\ ptr + n <= blk_addr blk + blk_size blk.
Definition grant_at_h (hk : hook_kind) := grant_at_hz (hk_hdr hk).
Definition grant_at (L : N -> option block) (b : N) (ptr n : Z) : Prop := grant_at_hz HOOK_HDR L b ptr n.
(** an optional block: absent = Z_NULL *)
Definition ogrant_at_hz (hdr : Z) (L : N -> option block) (ob : option N) (ptr n : Z) : Prop :=
  match ob with Some b => grant_at_hz hdr L b ptr n | None => ptr = 0 end.
Definition ogrant_at_h (hk : hook_kind) := ogrant_at_hz (hk_hdr hk).
Definition ogrant_at (L : N -> option block) (ob : option N) (ptr n : Z) : Prop := ogrant_at_hz HOOK_HDR L ob ptr n.

(** *** a gz header pointer *)
(** the header-id map files a nonzero id under its gz_header struct's (non-NULL) address; id 0 is Z_NULL; a nonzero id is
    positive (model header ids come from zt_next_hid, from 1) *)
Definition gzh_addr (HA : Z -> option Z) (id a : Z) : Prop :=
  if id =? 0 then a = 0 else 0 < id /\ HA id = Some a /\ 0 < a < 2^64.

(** *** the z_stream struct *)
(** strm->msg: Z_NULL or one of z_errmsg's strings (zutil.c), by the table's content-keyed names (ZdStmtDP.zmsgP's text) *)
(** inflate.c's own messages (codes 10 .. 27): their rodata strings (FP1,        10-30; the map of J6U's
    InflCtx6.msg6_addr, by string content) *)
Definition zlit_addrP (msg : Z) : Z :=
  if msg =? MSG_incorrect_header_check then AddrP.a_inflate_11
  else if msg =? MSG_unknown_compression_method then AddrP.a_inflate_7
  else if msg =? MSG_invalid_window_size then AddrP.a_inflate_19
  else if msg =? MSG_unknown_header_flags_set then AddrP.a_inflate_2
  else if msg =? MSG_header_crc_mismatch then AddrP.a_inflate_15
  else if msg =? MSG_invalid_block_type then AddrP.a_inflate_8
  else if msg =? MSG_invalid_stored_block_lengths then AddrP.a_inflate_5
  else if msg =? MSG_too_many_length_or_distance_symbols then AddrP.a_inflate_6
  else if msg =? MSG_invalid_code_lengths_set then AddrP.a_inflate_3
  else if msg =? MSG_invalid_bit_length_repeat then AddrP.a_inflate_20
  else if msg =? MSG_invalid_code_missing_end_of_block then AddrP.a_inflate_9
  else if msg =? MSG_invalid_literal_lengths_set then AddrP.a_inflate_4
  else if msg =? MSG_invalid_distances_set then AddrP.a_inflate_12
  else if msg =? MSG_invalid_literal_length_code then AddrP.a_inflate_18
  else if msg =? MSG_invalid_distance_code then AddrP.a_inflate_16
  else if msg =? MSG_invalid_distance_too_far_back then AddrP.a_inflate_17
  else if msg =? MSG_incorrect_data_check then AddrP.a_inflate_14
  else if msg =? MSG_incorrect_length_check then AddrP.a_inflate_13
  else 0.

Definition zmsgP (msg : Z) : option Z :=
  if msg =? MSG_NULL then Some 0
  else if msg =? MSG_ERR Z_NEED_DICT then Some AddrP.d_lit_zerr_need_dictionary
  else if msg =? MSG_ERR Z_STREAM_END then Some AddrP.d_lit_zerr_stream_end
  else if msg =? MSG_ERR Z_ERRNO then Some AddrP.d_lit_zerr_file_error
  else if msg =? MSG_ERR Z_STREAM_ERROR then Some AddrP.d_lit_zerr_stream_error
  else if msg =? MSG_ERR Z_DATA_ERROR then Some AddrP.d_lit_zerr_data_error
  else if msg =? MSG_ERR Z_MEM_ERROR then Some AddrP.d_lit_zerr_insufficient_memory
  else if msg =? MSG_ERR Z_BUF_ERROR then Some AddrP.d_lit_zerr_buffer_error
  else if msg =? MSG_ERR (-6) then Some AddrP.d_lit_zerr_incompatible_version
  else if (10 <=? msg) && (msg <=? 27) then Some (zlit_addrP msg)   (* FP1 (       10-30): inflate's literals *)
  else None.

(** the z_stream at [pv] between two calls: state = [S], the hooks dsl.c's new_stream stored, opaque = 0, the counters /
    msg / data_type / adler of [z]; next_in / avail_in / next_out / avail_out / reserved are whatever the last call left
    (dsl.c sets the cursors before each call; they are writable cells all the same). The struct is 8-aligned and far from
    the top of the address space *)
Definition zsrep_hz (za zf : Z) (m : mem) (pv S : Z) (z : zstrm) : Prop :=
  rw_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 S)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__opaque) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))]
  /\ (exists ma, zmsgP (zs_msg z) = Some ma /\ rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)])
  /\ (exists ni ai no ao rs : word,
        rw_cells psegs m (pv + AddrP.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_in) [C4 ai]
        /\ rw_cells psegs m (pv + AddrP.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_out) [C4 ao]
        /\ rw_cells psegs m (pv + AddrP.o_z_stream__reserved) [C8 rs])
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ 0 <= zs_adler z < 2^64 /\ -2^31 <= zs_data_type z < 2^31
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64.
Definition zsrep_h (hk : hook_kind) := zsrep_hz (hk_za hk) (hk_zf hk).
Definition zsrep (m : mem) (pv S : Z) (z : zstrm) : Prop := zsrep_hz AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook m pv S z.
