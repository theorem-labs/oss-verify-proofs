(*              (Part D M4,           ): [srep_def], LibRepU's deflate stream representation, over the DU-image DS6u
   (team                   ; B3 stage 0 binds Segs6u.s6u_segs := DUImg.psegs), after             's sketch of        
   Fit-checked by                     (   to prove) with one rider, [dsizesU] (r4). What it says, beyond the sketch:
   (1) LibRepU's [HA] is the HEADER-ID map: the state's gzhead field holds the address [HA (ds_gzhead ds)] files the id
       under (0 for id 0), so DS6u is read at [set_gzhead ds gh]; the block facts ([dsk_blocks]) use [L] alone.
   (2) [dsk_blocks] carries each block's ROOM: LibRepU's srep_def_frame (footprint = the z_stream + the blocks of
       [def_blks ds]) then follows from the parts' frame lemmas, and every DS6u cell lies in a heap block (writability).
   (3) the z_stream struct ([ZRepU.zsrep], shared with srep_inf).
   (4) [tree_lens ds] as in FlLibIfaceU.FL_DREP; (5) [dsk_ranges ds], the scalars the API walks read inside their C
   types; (6) the z_stream and the state struct 8-aligned and below the top of the address space (r3);
   (7) r4: [dsizesU ds], the sizes deflateInit2_ sets, as functions of the state's own fields (the rider: LibInvD
   carries no size facts from one call to the next, so the internals' walks take them from here).
   (8) r5: [dsk_wr], the struct and the arrays are writable (the state-changing calls store into them), and
   [dsk_apart], the z_stream, the struct and the four arrays are pairwise disjoint.
   (9) r6: [dsk_bytes]; r7: the four arrays' blocks are present ([sgrant_at]); r8: [dsk_inv], the model invariants
   and alignments the remaining small calls' code needs; r9: [dsk_inv] also places the struct and the arrays in
   [img_hi, 2^47); r10: and bounds high_water.
   r11 (E2a, the allocation oracle,                     /       ): the TWIN form. r10's body is [srep_def0]; [srep_def]
   says it of a state ds' with [ZdDeqU.DEQs ds ds'], so the dsl model's state ds (allocation oracle G0) is represented
   by memory holding the real allocation bytes (deflateInit2_ leaves window junk; no exact representation of the G0
   state holds after it). Also [dsk_ranges4]: four more int fields inside their C type (strategy, last_flush,
   nice_match, match_available:        's SREP_DEF_SER_R4, and dslp_params_flush's reads).
   r12 (KILL_DEF_U,           ): [dsk_legal], appended last: the model state passes deflateStateCheck (a legal status;
   without it deflateEnd on a represented stream may refuse and free nothing, so no destructor meets kill_postU: the
   slot's blocks stay in the table with no slot naming them; srep_inf carries the inflate twin, its mode range), and
   0 <= ds_matches <= 2 (arm 13's patch-17x guard reads matches).
   r13 (       's SREP_DEF_KD,           ): [dsk_sym], appended last: 0 <= sym_next and the symbol buffer inside
   pending_buf (lit_bufsize + sym_next <= pending_buf_size).
   r14 (          ): [dsk_inv] places the struct and the arrays OUTSIDE the image, not above it; r14b: and
   [dsk_blocks] places the five blocks themselves outside it ([dsk_bout]); r14c: [dsk_legal] gains di_lf and di_live.
   r15 (                    /       ): [dsk_wr] gains the z_stream's 112 bytes (zsrep's field cells leave 12 padding
   bytes uncovered; D6U's ZRH6u maps the whole struct); [dsk_inv]'s strstart + lookahead <= window_size becomes
   strstart <= window_size (false on a reachable state: keep-reset, deflateParams(0) without a flush, a level-0
   deflate;               ); [dsk_legal] gains r14e. di_live and r14e hold until E15 (gzhead <> NULL).
   r16 DRAFT (E15 M3,                        ): [dsk_legal] drops di_live (deflate may return in a gzip header state,
   E15) and r14e covers every header state (INIT, GZIP, EXTRA, NAME, COMMENT, HCRC).
   r17 (the RDI text,          ,                     design (i),           ): [ZdRdiDefU.dsk_rdi ds z], appended last:
   dwf, DI / DIG, HWI, DADLER2 of the stream's adler, BS_ROOM and LF2 of the model state (the ZD2 / C1 binders'
   projections; each call's post re-establishes it). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.   (* r12: deflateStateCheck (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DS6u.     (* the DU-image DS6u (B3) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.  (* r11: the twin DEQs (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.  (* r14b: def_blks (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.  (* r17: dsk_rdi (model level, qualified only) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** *** the blocks *)
(** the five client blocks of a deflate state are the grants the model's ids name (LibInvD.def_blks, in its order): the
    state struct (ds_self_blk, sizeof(deflate_state) = DS6u.ds6u_SIZE) and the four arrays deflateInit2_ allocates, each
    with room for the cells DS6u reads (window: bytes; prev / head: u16; pending_buf: bytes). Shared by deflatePending /
    Bound / Init2_ and the kill path (KILL_DEF_U). r7: the four arrays' blocks are PRESENT (a live stream always has
    them: deflateInit2_ / deflateCopy fail and free everything otherwise), so their cells always lie in a block. *)
Definition sgrant_at_hz (hdr : Z) (L : N -> option block) (ob : option N) (ptr n : Z) : Prop :=
  exists b, ob = Some b /\ grant_at_hz hdr L b ptr n.
Definition sgrant_at_h (hk : hook_kind) := sgrant_at_hz (hk_hdr hk).
Definition sgrant_at (L : N -> option block) (ob : option N) (ptr n : Z) : Prop := sgrant_at_hz HookU.HOOK_HDR L ob ptr n.
(** r14b: a block outside the image, whole (RMalloc_iface.rblock_range's first and last conjuncts, which every heap block
    has: RHEAP_block_range_proof). deflateReset's write set is the blocks (ZdStmt2DU.strm_ivls) and its lm_init reads
    configuration_table after the stores; [dsk_inv] places only the cells, and below the image a block's room may run
    past them. *)
Definition blk_out (blk : block) : Prop :=
  0 < blk_addr blk /\ (blk_addr blk + blk_size blk <= AddrU.img_lo \/ AddrU.img_hi <= blk_addr blk).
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
Definition dsk_blocks (L : N -> option block) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop := dsk_blocks_hz HookU.HOOK_HDR L ds S p.

(** *** the scalars the API walks read, inside their C types. DS6u's cells store only the low bytes ([cell] is
    [Z_to_le_bytes w v] for any v), so without these the code and the model can disagree: ds_status = 42 + 2^32 reads
    as 42 (deflateStateCheck accepts) while the model rejects it. int fields: signed 32; uInt / ulg: unsigned. Only
    what ZdRawU's walks read (deflatePending: status, pending, bi_valid; deflateBound: status, wrap, strstart, w_bits,
    hash_bits, level); a later contract adds what it reads. *)
Definition dsk_ranges (ds : deflate_state) : Prop :=
  -2^31 <= ds_status ds < 2^31 /\ 0 <= ds_pending ds < 2^64 /\ -2^31 <= ds_bi_valid ds < 2^31
  /\ -2^31 <= ds_wrap ds < 2^31 /\ 0 <= ds_strstart ds < 2^31 /\ 0 <= ds_w_bits ds < 2^31
  /\ 0 <= ds_hash_bits ds < 2^31 /\ -2^31 <= ds_level ds < 2^31.

(** *** the sizes deflateInit2_ sets (Deflate.s_setup / s_win / s_prv / s_hd / s_lbs / s_pb, and lm_init's
    window_size), each checked against the model: w_bits = di_wb9 wb in [9, 15], hash_bits = memLevel + 7 in [8, 16]
    (MAX_MEM_LEVEL 9), lit_bufsize = 1 << (memLevel + 6) = 2^(hash_bits - 1), hash_shift = (hash_bits + MIN_MATCH - 1) /
    MIN_MATCH. No later call changes them. *)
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

(** *** r5: the state struct and the four arrays are WRITABLE memory. DS6u's cells say nothing about writes, and every
    call that changes the state (deflateTune, Prime, Reset, deflate, ..) stores into it; the producers get it from the
    grants (HookU r4's body cells are rw_cells), every call keeps it (wmono). *)
Definition dsk_wr (m : mem) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  wr_at psegs m S DS6u.ds6u_SIZE
  /\ wr_at psegs m (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ wr_at psegs m (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ wr_at psegs m (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ wr_at psegs m (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))
  (* r15 (E7.0c item 3): the z_stream's 112 bytes, padding included (D6U's deflate maps the whole struct) *)
  /\ wr_at psegs m (DSLayout.p_strm p) 112.

(** *** r5: the z_stream, the state struct and the four arrays occupy pairwise disjoint ranges (they are six distinct
    heap allocations; the producers get it from RHEAP). Every state-changing walk frames the parts it does not write
    across the stores it does. *)
Fixpoint all_apart (l : list (Z * Z)) : Prop :=
  match l with
  | [] => True
  | (a, n) :: r => Forall (fun bk => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ all_apart r
  end.
Definition dsk_apart (pv S : Z) (p : DSLayout.ds_ptrs) (ds : deflate_state) : Prop :=
  all_apart [(pv, 112); (S, DS6u.ds6u_SIZE); (DSLayout.p_window p, arr_len (ds_window ds));
             (DSLayout.p_prev p, 2 * arr_len (ds_prev ds)); (DSLayout.p_head p, 2 * arr_len (ds_head ds));
             (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds))].

(** *** r6: the window and pending_buf hold bytes (the model's arrays are total over Z; DS6u's one-byte cells keep only
    the low byte). deflateGetDictionary's dictionary and deflate's output are slices of them, and the arms report them
    (report_site needs bytes). The producers fill them from memory (the oracle,              ) and from input bytes. *)
Definition dsk_bytes (ds : deflate_state) : Prop :=
  (forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256)
  /\ (forall i, 0 <= i < arr_len (ds_pending_buf ds) -> 0 <= arr_get (ds_pending_buf ds) i < 256).

(** *** r8: what the code of the remaining small calls reads beyond [dsk_ranges], all model invariants already stated in
    spec/zmodel/DeflateInv (dcfg's cf_wrap / cf_level, dinvR's di_bv / di_bb / di_pout / di_pop / di_str / di_look /
    di_sl), plus the u16 arrays' alignment (the producers get it from the allocator: blocks 16-aligned, HOOK_HDR 32).
    Who needs what: deflateResetKeep negates a negative wrap under the UBSan overflow check (wrap <> INT_MIN);
    deflateReset's lm_init indexes configuration_table[level] (bounds-checked, < 10) and stores into head (alignment
    check); deflatePrime shifts by bi_valid (exponent checks) and compares sym_buf with pending_out + 2 as pointers;
    deflateGetDictionary adds strstart + lookahead in 32 bits and offsets window by it.
    r9: the struct and the four arrays lie above the image and below 2^47 (heap blocks: the arena is above the image
    and below ATOP <= 0x7FFFFF800000). The E1 contracts of the internals the calls make (TrApi6u's _tr_init /
    _tr_flush_bits: BRH, UBT, mapped) need them.
    r10: high_water in [0, window_size] (DeflateInv dinvR's di_hw), for patch 13's inline read (       's arm 7).
    r14 (                     , fit-checked by                    ): each range lies OUTSIDE the image (above 0 and
    below img_lo, or at img_hi and above), which is what the heap model gives (RHEAP_block_range_proof: 0 < A); r9 said
    above it, which a grant below the image breaks (deflateInit2_'s post). The positivity keeps r9's readers' `0 < X`.
    r14b (                            ): 0 <= insert <= strstart (DeflateInv dinvR's di_ins), appended last, for        's
    E17 DEQ_deflateSetDictionary lift; deflateInit2_ / deflateReset set both to 0, the other calls keep both. *)
Definition dsk_inv (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  -2 <= ds_wrap ds <= 2 /\ 0 <= ds_level ds <= 9
  /\ 0 <= ds_bi_valid ds <= 16 /\ 0 <= ds_bi_buf ds < 2^16
  /\ 0 <= ds_pending_out ds /\ ds_pending_out ds + ds_pending ds <= ds_pending_buf_size ds
  /\ 0 <= ds_strstart ds /\ 0 <= ds_lookahead ds < 2^31   (* r15: the sum gave its readers this bound *)
  /\ ds_strstart ds <= ds_window_size ds   (* r15: was strstart + lookahead <= window_size (              ) *)
  /\ DSLayout.p_prev p mod 2 = 0 /\ DSLayout.p_head p mod 2 = 0
  /\ ((0 < S /\ S + DS6u.ds6u_SIZE <= AddrU.img_lo) \/ AddrU.img_hi <= S) /\ S + DS6u.ds6u_SIZE <= 2^47
  /\ ((0 < DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= AddrU.img_lo)
      \/ AddrU.img_hi <= DSLayout.p_window p)
  /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^47
  /\ ((0 < DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= AddrU.img_lo)
      \/ AddrU.img_hi <= DSLayout.p_prev p)
  /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^47
  /\ ((0 < DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= AddrU.img_lo)
      \/ AddrU.img_hi <= DSLayout.p_head p)
  /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^47
  /\ ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= AddrU.img_lo)
      \/ AddrU.img_hi <= DSLayout.p_pending_buf p)
  /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^47
  /\ 0 <= ds_high_water ds <= ds_window_size ds
  /\ 0 <= ds_insert ds <= ds_strstart ds.

(** *** srep_def (LibRepU's Variable, same argument order: memory, block map, header-id map, z_stream address, the
    z_stream scalars, the state) *)
Definition srep_at_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop :=
    zsrep_hz za zf m pv S z
    /\ DSLayout.p_strm p = pv                     (* s->strm == strm: deflateStateCheck *)
    /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64     (* the state struct: 8-aligned (checked), below the top *)
    /\ gzh_addr HA (ds_gzhead ds) gh
    /\ DS6u.ds6u_scalars m S p (set_gzhead ds gh) /\ DS6u.ds6u_arrays m S ds /\ tree_lens ds /\ dsk_ranges ds
    /\ dsizesU ds /\ dsk_bytes ds
    /\ DS6u.ds6u_windowA m p ds /\ DS6u.ds6u_prevA m p ds /\ DS6u.ds6u_headA m p ds /\ DS6u.ds6u_pendA m p ds
    /\ dsk_blocks_hz hdr L ds S p /\ dsk_wr m ds S p /\ dsk_apart pv S p ds /\ dsk_inv ds S p.
Definition srep_at_h (hk : hook_kind) := srep_at_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_at (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop := srep_at_hz AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook HookU.HOOK_HDR m L HA pv z ds S p gh.
(** the witnesses (the state struct's address, its four array pointers, the gzhead pointer) are existential. r11: this is
    r10's srep_def, the EXACT representation of a state, now named srep_def0 *)
Definition srep_def0_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop :=
  exists (S : Z) (p : DSLayout.ds_ptrs) (gh : Z), srep_at_hz za zf hdr m L HA pv z ds S p gh.
Definition srep_def0_h (hk : hook_kind) := srep_def0_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_def0 (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop := srep_def0_hz AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook HookU.HOOK_HDR m L HA pv z ds.

(** r11: four more int fields inside their C type (the code reads them with lw and widens them) *)
Definition dsk_ranges4 (ds : deflate_state) : Prop :=
  -2^31 <= ds_strategy ds < 2^31 /\ -2^31 <= ds_last_flush ds < 2^31
  /\ -2^31 <= ds_nice_match ds < 2^31 /\ -2^31 <= ds_match_available ds < 2^31.

(** r12: the model state passes deflateStateCheck (a legal status: deflateEnd frees, KILL_DEF_U), and deflate_stored's
    slide counter is in [0, 2] (DeflateInv dinvR's di_matches: arm 13's patch-17x guard reads it,        's
    SREP_DEF_P17). r14c (                   ,        's GUARD_BAD rows): dinvR's di_lf (last_flush in [-2, 5]: UBSan's
    `f*2` in dslp_rank) and di_live (no gzip header state: the EXTRA / NAME / COMMENT paths read gzindex), appended.
    r14d (       's GUARD_BAD bridge,                    ): block_start's signed 64-bit lower bound (the guard's
    `ld; bgez` on the 8-byte cell; the upper half is DEQs' block_start <= strstart), appended *)
Definition dsk_legal (ds : deflate_state) : Prop :=
  Deflate.deflateStateCheck ds = false /\ 0 <= ds_matches ds <= 2
  /\ -2 <= ds_last_flush ds <= 5
  /\ -2^63 <= ds_block_start ds
  (* r14e (                   ,        's S6.1), r16 (E15 M3): no deflatePrime bits held before the header is out, in
     every header state *)
  /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE \/ ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE
       \/ ds_status ds = COMMENT_STATE \/ ds_status ds = HCRC_STATE) -> ds_bi_valid ds < 8).

(** r13: the symbol buffer (from lit_bufsize, sym_next entries) lies inside pending_buf (DeflateInv's di_room with
    cf_symend in the model);        's K_DEF serializer reads that slice (SREP_DEF_KD) *)
Definition dsk_sym (ds : deflate_state) : Prop :=
  0 <= ds_sym_next ds /\ ds_lit_bufsize ds + ds_sym_next ds <= ds_pending_buf_size ds.

(** r11: srep_def, LibRepU's Variable: memory represents a TWIN ds' of the model state ds. r12: [dsk_legal ds].
    r13: [dsk_sym ds]. r17: [ZdRdiDefU.dsk_rdi ds z] *)
Definition srep_def_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop :=
  exists ds' : deflate_state, ZdDeqU.DEQs ds ds' /\ srep_def0_hz za zf hdr m L HA pv z ds' /\ dsk_ranges4 ds /\ dsk_legal ds /\ dsk_sym ds
                              /\ ZdRdiDefU.dsk_rdi ds z.
Definition srep_def_h (hk : hook_kind) := srep_def_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_def (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop := srep_def_hz AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook HookU.HOOK_HDR m L HA pv z ds.
