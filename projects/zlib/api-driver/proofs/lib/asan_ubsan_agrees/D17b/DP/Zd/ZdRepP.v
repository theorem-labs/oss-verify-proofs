(* mmap-port            (the team     's restart-wave item, srep_defP): [srep_def] on the plain image, the P twin of
               's DU/Zd/ZdRepU r12 (LibRepP's deflate stream representation; the top's srep_defP). U's text with
   AddrU -> AddrP, DUImg -> DPImg, ZRepU -> DP/ZRepP, D6U/DS6u -> DP/Zd/DS6p (names ds6u_ to ds6p_), dsizesU -> dsizesP;
   nothing else changes. The twin relation is U's own image-free ZdDeqU.DEQs. ZdRepU's account holds as written there:
   the model state ds has a twin ds' (DEQs ds ds') that memory holds exactly ([srep_def0]): the z_stream ([zsrep]); the
   state struct's scalars (gzhead = the address the header-id map files the id under) and in-struct arrays; tree_lens;
   [dsk_ranges]; [dsizesP]; [dsk_bytes]; the window / prev / head / pending_buf arrays; the five blocks with their room
   ([dsk_blocks]); writable ([dsk_wr]); pairwise disjoint ([dsk_apart]); [dsk_inv]. Plus, of ds itself, [dsk_ranges4]
   and [dsk_legal] (deflateStateCheck passes; 0 <= matches <= 2).
   Addresses through AddrP only. NEW.
   r13 + r14 (            ,           , mmap-port's word "you make them"): the twins of ZdRepU r13 ([dsk_sym], appended
   to srep_def last) and r14 ([dsk_inv]'s five ranges OUTSIDE the image, positive when below it); r14b (            
           P takes it in the same revision): [dsk_blocks] also places the five blocks themselves outside it.
   r16 DRAFT (E15 M3,                        ): the twin of ZdRepU r16: [dsk_legal] drops di_live (deflate may return in
   a gzip header state, E15) and r14e covers every header state (INIT, GZIP, EXTRA, NAME, COMMENT, HCRC).
   r17 (          ): the twin of ZdRepU r17: [ZdRdiDefU.dsk_rdi ds z] (the RDI text, model level) appended last. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.   (* deflateStateCheck (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.     (* the plain-image DS6u twin *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.  (* the twin DEQs (image free; qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.  (* r14b: def_blks (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.  (* r17: dsk_rdi (image free; qualified only) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** *** the blocks: the five client blocks are the grants the model's ids name (LibInvD.def_blks, in its order); the four
    arrays' blocks are present *)
Definition sgrant_at_hz (hdr : Z) (L : N -> option block) (ob : option N) (ptr n : Z) : Prop :=
  exists b, ob = Some b /\ grant_at_hz hdr L b ptr n.
Definition sgrant_at_h (hk : hook_kind) := sgrant_at_hz (hk_hdr hk).
Definition sgrant_at (L : N -> option block) (ob : option N) (ptr n : Z) : Prop := sgrant_at_hz HOOK_HDR L ob ptr n.
(** r14b twin: a block outside the image, whole (rblock_range's first and last conjuncts) *)
Definition blk_out (blk : block) : Prop :=
  0 < blk_addr blk /\ (blk_addr blk + blk_size blk <= AddrP.img_lo \/ AddrP.img_hi <= blk_addr blk).
Definition dsk_bout (L : N -> option block) (ds : deflate_state) : Prop :=
  forall b blk, In b (LibInvD.def_blks ds) -> L b = Some blk -> blk_out blk.
Definition dsk_blocks_hz (hdr : Z) (L : N -> option block) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  grant_at_hz hdr L (ds_self_blk ds) S DS6p.ds6p_SIZE
  /\ sgrant_at_hz hdr L (ds_window_blk ds) (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ sgrant_at_hz hdr L (ds_prev_blk ds) (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ sgrant_at_hz hdr L (ds_head_blk ds) (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ sgrant_at_hz hdr L (ds_pending_buf_blk ds) (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))
  /\ dsk_bout L ds.
Definition dsk_blocks_h (hk : hook_kind) := dsk_blocks_hz (hk_hdr hk).
Definition dsk_blocks (L : N -> option block) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop := dsk_blocks_hz HOOK_HDR L ds S p.

(** *** the scalars the API walks read, inside their C types *)
Definition dsk_ranges (ds : deflate_state) : Prop :=
  -2^31 <= ds_status ds < 2^31 /\ 0 <= ds_pending ds < 2^64 /\ -2^31 <= ds_bi_valid ds < 2^31
  /\ -2^31 <= ds_wrap ds < 2^31 /\ 0 <= ds_strstart ds < 2^31 /\ 0 <= ds_w_bits ds < 2^31
  /\ 0 <= ds_hash_bits ds < 2^31 /\ -2^31 <= ds_level ds < 2^31.

(** *** the sizes deflateInit2_ sets, as functions of the state's own fields *)
Definition dsizesP (ds : deflate_state) : Prop :=
  9 <= ds_w_bits ds <= 15 /\ 8 <= ds_hash_bits ds <= 16
  /\ ds_w_size ds = 2 ^ ds_w_bits ds /\ ds_w_mask ds = ds_w_size ds - 1
  /\ ds_hash_size ds = 2 ^ ds_hash_bits ds /\ ds_hash_mask ds = ds_hash_size ds - 1
  /\ ds_hash_shift ds = (ds_hash_bits ds + 2) / 3
  /\ ds_lit_bufsize ds = 2 ^ (ds_hash_bits ds - 1)
  /\ ds_window_size ds = 2 * ds_w_size ds
  /\ arr_len (ds_window ds) = 2 * ds_w_size ds /\ arr_len (ds_prev ds) = ds_w_size ds
  /\ arr_len (ds_head ds) = ds_hash_size ds /\ arr_len (ds_pending_buf ds) = 4 * ds_lit_bufsize ds
  /\ ds_pending_buf_size ds = 4 * ds_lit_bufsize ds.

(** *** the state struct and the four arrays are writable memory *)
Definition dsk_wr (m : mem) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  wr_at psegs m S DS6p.ds6p_SIZE
  /\ wr_at psegs m (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ wr_at psegs m (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ wr_at psegs m (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ wr_at psegs m (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))
  (* r15 (ZdRepU r15's twin): the z_stream's 112 bytes, padding included *)
  /\ wr_at psegs m (DSLayout.p_strm p) 112.

(** *** the z_stream, the state struct and the four arrays occupy pairwise disjoint ranges *)
Fixpoint all_apart (l : list (Z * Z)) : Prop :=
  match l with
  | [] => True
  | (a, n) :: r => Forall (fun bk => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ all_apart r
  end.
Definition dsk_apart (pv S : Z) (p : DSLayout.ds_ptrs) (ds : deflate_state) : Prop :=
  all_apart [(pv, 112); (S, DS6p.ds6p_SIZE); (DSLayout.p_window p, arr_len (ds_window ds));
             (DSLayout.p_prev p, 2 * arr_len (ds_prev ds)); (DSLayout.p_head p, 2 * arr_len (ds_head ds));
             (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds))].

(** *** the window and pending_buf hold bytes *)
Definition dsk_bytes (ds : deflate_state) : Prop :=
  (forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256)
  /\ (forall i, 0 <= i < arr_len (ds_pending_buf ds) -> 0 <= arr_get (ds_pending_buf ds) i < 256).

(** *** the model invariants and alignments the small calls' code reads; the struct and the arrays OUTSIDE the image
    (r14: above 0 and below img_lo, or at img_hi and above; below 2^47); high_water in [0, window_size]; r14b:
    0 <= insert <= strstart (di_ins) *)
Definition dsk_inv (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  -2 <= ds_wrap ds <= 2 /\ 0 <= ds_level ds <= 9
  /\ 0 <= ds_bi_valid ds <= 16 /\ 0 <= ds_bi_buf ds < 2^16
  /\ 0 <= ds_pending_out ds /\ ds_pending_out ds + ds_pending ds <= ds_pending_buf_size ds
  /\ 0 <= ds_strstart ds /\ 0 <= ds_lookahead ds < 2^31   (* r15: the sum gave its readers this bound *)
  /\ ds_strstart ds <= ds_window_size ds   (* r15: was strstart + lookahead <= window_size (              ) *)
  /\ DSLayout.p_prev p mod 2 = 0 /\ DSLayout.p_head p mod 2 = 0
  /\ ((0 < S /\ S + DS6p.ds6p_SIZE <= AddrP.img_lo) \/ AddrP.img_hi <= S) /\ S + DS6p.ds6p_SIZE <= 2^47
  /\ ((0 < DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_window p)
  /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^47
  /\ ((0 < DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_prev p)
  /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^47
  /\ ((0 < DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_head p)
  /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^47
  /\ ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_pending_buf p)
  /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^47
  /\ 0 <= ds_high_water ds <= ds_window_size ds
  /\ 0 <= ds_insert ds <= ds_strstart ds.

(** *** the exact representation, at given witnesses (LibRepP's argument order: memory, block map, header-id map,
    z_stream address, the z_stream scalars, the state) *)
Definition srep_at_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop :=
    zsrep_hz za zf m pv S z
    /\ DSLayout.p_strm p = pv                     (* s->strm == strm: deflateStateCheck *)
    /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64     (* the state struct: 8-aligned (checked), below the top *)
    /\ gzh_addr HA (ds_gzhead ds) gh
    /\ DS6p.ds6p_scalars m S p (set_gzhead ds gh) /\ DS6p.ds6p_arrays m S ds /\ tree_lens ds /\ dsk_ranges ds
    /\ dsizesP ds /\ dsk_bytes ds
    /\ DS6p.ds6p_windowA m p ds /\ DS6p.ds6p_prevA m p ds /\ DS6p.ds6p_headA m p ds /\ DS6p.ds6p_pendA m p ds
    /\ dsk_blocks_hz hdr L ds S p /\ dsk_wr m ds S p /\ dsk_apart pv S p ds /\ dsk_inv ds S p.
Definition srep_at_h (hk : hook_kind) := srep_at_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_at (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop := srep_at_hz AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook HOOK_HDR m L HA pv z ds S p gh.
(** the witnesses are existential: the EXACT representation of a state *)
Definition srep_def0_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop :=
  exists (S : Z) (p : DSLayout.ds_ptrs) (gh : Z), srep_at_hz za zf hdr m L HA pv z ds S p gh.
Definition srep_def0_h (hk : hook_kind) := srep_def0_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_def0 (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop := srep_def0_hz AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook HOOK_HDR m L HA pv z ds.

(** four more int fields inside their C type *)
Definition dsk_ranges4 (ds : deflate_state) : Prop :=
  -2^31 <= ds_strategy ds < 2^31 /\ -2^31 <= ds_last_flush ds < 2^31
  /\ -2^31 <= ds_nice_match ds < 2^31 /\ -2^31 <= ds_match_available ds < 2^31.

(** the model state passes deflateStateCheck, and deflate_stored's slide counter is in [0, 2]; r14c twin: dinvR's di_lf
    and di_live; r14d twin: block_start's signed 64-bit lower bound *)
Definition dsk_legal (ds : deflate_state) : Prop :=
  Deflate.deflateStateCheck ds = false /\ 0 <= ds_matches ds <= 2
  /\ -2 <= ds_last_flush ds <= 5
  /\ -2^63 <= ds_block_start ds
  (* r14e (                   ,        's S6.1), r16 (E15 M3): no deflatePrime bits held before the header is out, in
     every header state *)
  /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE \/ ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE
       \/ ds_status ds = COMMENT_STATE \/ ds_status ds = HCRC_STATE) -> ds_bi_valid ds < 8).

(** r13 twin: the symbol buffer (from lit_bufsize, sym_next entries) lies inside pending_buf *)
Definition dsk_sym (ds : deflate_state) : Prop :=
  0 <= ds_sym_next ds /\ ds_lit_bufsize ds + ds_sym_next ds <= ds_pending_buf_size ds.

(** srep_def (LibRepP's Variable, the top's srep_defP): memory represents a twin ds' of the model state ds *)
Definition srep_def_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop :=
  exists ds' : deflate_state, ZdDeqU.DEQs ds ds' /\ srep_def0_hz za zf hdr m L HA pv z ds' /\ dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds
                              /\ ZdRdiDefU.dsk_rdi ds z.
Definition srep_def_h (hk : hook_kind) := srep_def_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_def (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop := srep_def_hz AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook HOOK_HDR m L HA pv z ds.
