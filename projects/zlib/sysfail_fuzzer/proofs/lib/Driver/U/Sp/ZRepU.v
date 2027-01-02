(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookHdrU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).



Record hook_kind : Type := mkHK { hk_za : Z; hk_zf : Z; hk_hdr : Z }.
Definition HK_FA : hook_kind := mkHK AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook HookHdrU.HOOK_HDR.
Definition HK_ZC : hook_kind := mkHK AddrUS.f_zcalloc AddrUS.f_zcfree 0.

 


Definition grant_at_hz (hdr : Z) (L : N -> option block) (b : N) (ptr n : Z) : Prop :=
  exists blk, L b = Some blk /\ ptr = blk_addr blk + hdr /\ ptr + n <= blk_addr blk + blk_size blk.
Definition grant_at_h (hk : hook_kind) := grant_at_hz (hk_hdr hk).
Definition grant_at (L : N -> option block) (b : N) (ptr n : Z) : Prop := grant_at_hz HookHdrU.HOOK_HDR L b ptr n.
 
Definition ogrant_at_hz (hdr : Z) (L : N -> option block) (ob : option N) (ptr n : Z) : Prop :=
  match ob with Some b => grant_at_hz hdr L b ptr n | None => ptr = 0 end.
Definition ogrant_at_h (hk : hook_kind) := ogrant_at_hz (hk_hdr hk).
Definition ogrant_at (L : N -> option block) (ob : option N) (ptr n : Z) : Prop := ogrant_at_hz HookHdrU.HOOK_HDR L ob ptr n.

 


Definition gzh_addr (HA : Z -> option Z) (id a : Z) : Prop :=
  if id =? 0 then a = 0 else 0 < id /\ HA id = Some a /\ 0 < a < 2^64.

 




Definition zlit_addr (msg : Z) : Z :=
  if msg =? MSG_incorrect_header_check then AddrUS.a_inflate_11
  else if msg =? MSG_unknown_compression_method then AddrUS.a_inflate_6
  else if msg =? MSG_invalid_window_size then AddrUS.a_inflate_19
  else if msg =? MSG_unknown_header_flags_set then AddrUS.a_inflate_2
  else if msg =? MSG_header_crc_mismatch then AddrUS.a_inflate_15
  else if msg =? MSG_invalid_block_type then AddrUS.a_inflate_8
  else if msg =? MSG_invalid_stored_block_lengths then AddrUS.a_inflate_5
  else if msg =? MSG_too_many_length_or_distance_symbols then AddrUS.a_inflate_7
  else if msg =? MSG_invalid_code_lengths_set then AddrUS.a_inflate_3
  else if msg =? MSG_invalid_bit_length_repeat then AddrUS.a_inflate_20
  else if msg =? MSG_invalid_code_missing_end_of_block then AddrUS.a_inflate_9
  else if msg =? MSG_invalid_literal_lengths_set then AddrUS.a_inflate_4
  else if msg =? MSG_invalid_distances_set then AddrUS.a_inflate_12
  else if msg =? MSG_invalid_literal_length_code then AddrUS.a_inflate_18
  else if msg =? MSG_invalid_distance_code then AddrUS.a_inflate_17
  else if msg =? MSG_invalid_distance_too_far_back then AddrUS.a_inflate_16
  else if msg =? MSG_incorrect_data_check then AddrUS.a_inflate_14
  else if msg =? MSG_incorrect_length_check then AddrUS.a_inflate_13
  else 0.

Definition zmsgU (msg : Z) : option Z :=
  if msg =? MSG_NULL then Some 0
  else if msg =? MSG_ERR Z_NEED_DICT then Some AddrUS.d_lit_zerr_need_dictionary
  else if msg =? MSG_ERR Z_STREAM_END then Some AddrUS.d_lit_zerr_stream_end
  else if msg =? MSG_ERR Z_ERRNO then Some AddrUS.d_lit_zerr_file_error
  else if msg =? MSG_ERR Z_STREAM_ERROR then Some AddrUS.d_lit_zerr_stream_error
  else if msg =? MSG_ERR Z_DATA_ERROR then Some AddrUS.d_lit_zerr_data_error
  else if msg =? MSG_ERR Z_MEM_ERROR then Some AddrUS.d_lit_zerr_insufficient_memory
  else if msg =? MSG_ERR Z_BUF_ERROR then Some AddrUS.d_lit_zerr_buffer_error
  else if msg =? MSG_ERR (-6) then Some AddrUS.d_lit_zerr_incompatible_version    
  else if (10 <=? msg) && (msg <=? 27) then Some (zlit_addr msg)    
  else None.



Definition zsrep_hz (za zf : Z) (m : mem) (pv S : Z) (z : zstrm) : Prop :=
  rw_cells psegsUS m (pv + AddrUS.o_z_stream__state) [C8 (Z_to_bv 64 S)]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__zalloc) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__zfree) [C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__opaque) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))]
  /\ (exists ma, zmsgU (zs_msg z) = Some ma /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)])
  /\ (exists ni ai no ao rs : word,
        rw_cells psegsUS m (pv + AddrUS.o_z_stream__next_in) [C8 ni] /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__avail_in) [C4 ai]
        /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__next_out) [C8 no] /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__avail_out) [C4 ao]
        /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__reserved) [C8 rs])
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ 0 <= zs_adler z < 2^64 /\ -2^31 <= zs_data_type z < 2^31
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64.
Definition zsrep_h (hk : hook_kind) := zsrep_hz (hk_za hk) (hk_zf hk).
Definition zsrep (m : mem) (pv S : Z) (z : zstrm) : Prop := zsrep_hz AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook m pv S z.
