(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DS6u.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.   
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 


Definition sgrant_at_hz (hdr : Z) (L : N -> option block) (ob : option N) (ptr n : Z) : Prop :=
  exists b, ob = Some b /\ grant_at_hz hdr L b ptr n.
Definition sgrant_at_h (hk : hook_kind) := sgrant_at_hz (hk_hdr hk).
Definition sgrant_at (L : N -> option block) (ob : option N) (ptr n : Z) : Prop := sgrant_at_hz HookHdrU.HOOK_HDR L ob ptr n.


Definition blk_out (blk : block) : Prop :=
  0 < blk_addr blk /\ (blk_addr blk + blk_size blk <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr blk).
Definition dsk_bout (L : N -> option block) (ds : deflate_state) : Prop :=
  forall b blk, In b (LibInvD.def_blks ds) -> L b = Some blk -> blk_out blk.
Definition dsk_blocks_hz (hdr : Z) (L : N -> option block) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  grant_at_hz hdr L (ds_self_blk ds) S DS6u.ds6u_SIZE
  /\ sgrant_at_hz hdr L (ds_window_blk ds) (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ sgrant_at_hz hdr L (ds_prev_blk ds) (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ sgrant_at_hz hdr L (ds_head_blk ds) (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ sgrant_at_hz hdr L (ds_pending_buf_blk ds) (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))
  /\ dsk_bout L ds.
Definition dsk_blocks_h (hk : hook_kind) := dsk_blocks_hz (hk_hdr hk).
Definition dsk_blocks (L : N -> option block) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop := dsk_blocks_hz HookHdrU.HOOK_HDR L ds S p.



Definition dsk_ranges (ds : deflate_state) : Prop :=
  -2^31 <= ds_status ds < 2^31 /\ 0 <= ds_pending ds < 2^64 /\ -2^31 <= ds_bi_valid ds < 2^31
  /\ -2^31 <= ds_wrap ds < 2^31 /\ 0 <= ds_strstart ds < 2^31 /\ 0 <= ds_w_bits ds < 2^31
  /\ 0 <= ds_hash_bits ds < 2^31 /\ -2^31 <= ds_level ds < 2^31.



Definition dsizesU (ds : deflate_state) : Prop :=
  9 <= ds_w_bits ds <= 15 /\ 8 <= ds_hash_bits ds <= 16
  /\ ds_w_size ds = 2 ^ ds_w_bits ds /\ ds_w_mask ds = ds_w_size ds - 1
  /\ ds_hash_size ds = 2 ^ ds_hash_bits ds /\ ds_hash_mask ds = ds_hash_size ds - 1
  /\ ds_hash_shift ds = (ds_hash_bits ds + 2) / 3
  /\ ds_lit_bufsize ds = 2 ^ (ds_hash_bits ds - 1)
  /\ ds_window_size ds = 2 * ds_w_size ds
  /\ arr_len (ds_window ds) = 2 * ds_w_size ds /\ arr_len (ds_prev ds) = ds_w_size ds
  /\ arr_len (ds_head ds) = ds_hash_size ds /\ arr_len (ds_pending_buf ds) = 4 * ds_lit_bufsize ds
  /\ ds_pending_buf_size ds = 4 * ds_lit_bufsize ds.



Definition dsk_wr (m : mem) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  wr_at psegsUS m S DS6u.ds6u_SIZE
  /\ wr_at psegsUS m (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ wr_at psegsUS m (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ wr_at psegsUS m (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ wr_at psegsUS m (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))
   
  /\ wr_at psegsUS m (DSLayout.p_strm p) 112.



Fixpoint all_apart (l : list (Z * Z)) : Prop :=
  match l with
  | [] => True
  | (a, n) :: r => Forall (fun bk => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ all_apart r
  end.
Definition dsk_apart (pv S : Z) (p : DSLayout.ds_ptrs) (ds : deflate_state) : Prop :=
  all_apart [(pv, 112); (S, DS6u.ds6u_SIZE); (DSLayout.p_window p, arr_len (ds_window ds));
             (DSLayout.p_prev p, 2 * arr_len (ds_prev ds)); (DSLayout.p_head p, 2 * arr_len (ds_head ds));
             (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds))].



Definition dsk_bytes (ds : deflate_state) : Prop :=
  (forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256)
  /\ (forall i, 0 <= i < arr_len (ds_pending_buf ds) -> 0 <= arr_get (ds_pending_buf ds) i < 256).



Definition dsk_inv (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  -2 <= ds_wrap ds <= 2 /\ 0 <= ds_level ds <= 9
  /\ 0 <= ds_bi_valid ds <= 16 /\ 0 <= ds_bi_buf ds < 2^16
  /\ 0 <= ds_pending_out ds /\ ds_pending_out ds + ds_pending ds <= ds_pending_buf_size ds
  /\ 0 <= ds_strstart ds /\ 0 <= ds_lookahead ds < 2^31    
  /\ ds_strstart ds <= ds_window_size ds    
  /\ DSLayout.p_prev p mod 2 = 0 /\ DSLayout.p_head p mod 2 = 0
  /\ ((0 < S /\ S + DS6u.ds6u_SIZE <= AddrUS.img_lo) \/ AddrUS.img_hi <= S) /\ S + DS6u.ds6u_SIZE <= 2^47
  /\ ((0 < DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= AddrUS.img_lo)
      \/ AddrUS.img_hi <= DSLayout.p_window p)
  /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^47
  /\ ((0 < DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= AddrUS.img_lo)
      \/ AddrUS.img_hi <= DSLayout.p_prev p)
  /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^47
  /\ ((0 < DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= AddrUS.img_lo)
      \/ AddrUS.img_hi <= DSLayout.p_head p)
  /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^47
  /\ ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= AddrUS.img_lo)
      \/ AddrUS.img_hi <= DSLayout.p_pending_buf p)
  /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^47
  /\ 0 <= ds_high_water ds <= ds_window_size ds
  /\ 0 <= ds_insert ds <= ds_strstart ds.



Definition srep_at_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop :=
    zsrep_hz za zf m pv S z
    /\ DSLayout.p_strm p = pv                      
    /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64      
    /\ gzh_addr HA (ds_gzhead ds) gh
    /\ DS6u.ds6u_scalars m S p (set_gzhead ds gh) /\ DS6u.ds6u_arrays m S ds /\ tree_lens ds /\ dsk_ranges ds
    /\ dsizesU ds /\ dsk_bytes ds
    /\ DS6u.ds6u_windowA m p ds /\ DS6u.ds6u_prevA m p ds /\ DS6u.ds6u_headA m p ds /\ DS6u.ds6u_pendA m p ds
    /\ dsk_blocks_hz hdr L ds S p /\ dsk_wr m ds S p /\ dsk_apart pv S p ds /\ dsk_inv ds S p.
Definition srep_at_h (hk : hook_kind) := srep_at_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_at (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop := srep_at_hz AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook HookHdrU.HOOK_HDR m L HA pv z ds S p gh.


Definition srep_def0_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop :=
  exists (S : Z) (p : DSLayout.ds_ptrs) (gh : Z), srep_at_hz za zf hdr m L HA pv z ds S p gh.
Definition srep_def0_h (hk : hook_kind) := srep_def0_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_def0 (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop := srep_def0_hz AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook HookHdrU.HOOK_HDR m L HA pv z ds.

 
Definition dsk_ranges4 (ds : deflate_state) : Prop :=
  -2^31 <= ds_strategy ds < 2^31 /\ -2^31 <= ds_last_flush ds < 2^31
  /\ -2^31 <= ds_nice_match ds < 2^31 /\ -2^31 <= ds_match_available ds < 2^31.



Definition dsk_legal (ds : deflate_state) : Prop :=
  Deflate.deflateStateCheck ds = false /\ 0 <= ds_matches ds <= 2
  /\ -2 <= ds_last_flush ds <= 5
  /\ -2^63 <= ds_block_start ds
  

  /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE \/ ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE
       \/ ds_status ds = COMMENT_STATE \/ ds_status ds = HCRC_STATE) -> ds_bi_valid ds < 8).



Definition dsk_sym (ds : deflate_state) : Prop :=
  0 <= ds_sym_next ds /\ ds_lit_bufsize ds + ds_sym_next ds <= ds_pending_buf_size ds.



Definition srep_def_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop :=
  exists ds' : deflate_state, ZdDeqU.DEQs ds ds' /\ srep_def0_hz za zf hdr m L HA pv z ds' /\ dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds
                              /\ ZdRdiDefU.dsk_rdi ds z.
Definition srep_def_h (hk : hook_kind) := srep_def_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_def (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop := srep_def_hz AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook HookHdrU.HOOK_HDR m L HA pv z ds.
