(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Zd/ZdRepA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Zd/ZdRepA.v (            unreplayed edition, md5
   a732214e4106944b7d4daef6cb570516) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* pc-inflate (the ASan librep instance, ZdRepA r0,           ,          ): [srep_defA], LibRepA's deflate stream
   representation on the dsl ASan image, the twin of             's              r15 (the TWIN form: the model state ds
   has a twin ds' in memory, ZdDeqU.DEQs ds ds'). The state layer is        's          (         on the ASan image).
   What differs from U:
   - the z_stream part is ZRepA.zsrepA with [zmsg_defA]: strm->msg is Z_NULL or what ERR_MSG reads, z_errmsg[2 - err]
     in the image (stated as the table's ROM word, as U's Defl6u_E8.errmsg7_cell reads it), so no string is named;
   - the five blocks are grants in LibRepA's ablk3 block map (ZRepA.grant_atA); ASan's heap blocks lie above the image
     (U's r14 allowed below it), so [dsk_invA] places every range above the image, 16-aligned (ASan's chunks are), in
     client memory (amem_rng);
   - [dsk_shA], appended last: the shadow is zero over the z_stream's 112 bytes, the struct's 5968 and the four arrays
     (every length is a multiple of 8 by dsizesA), as ZiRepA's isk_shA; LibRepA's frame allows exactly this.
   The rest is ZdRepU's text with AddrA in place of AddrU.
   r1 (       , W4c,           route (i): the ASan RDI twin): srep_defA_hz gains             's RDI conjunct
   [ZdRdiDefU.dsk_rdi ds z], appended LAST, as U's ZdRepU r17. Every producer of srep_defA re-proves it from the RDI
   rows (ZdRdiStmtU: the model is shared with U). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.   (* deflateStateCheck (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.   (* the twin DEQs: model only (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.   (* r1 (W4c): the RDI conjunct, model only (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.   (* def_blksA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** sizeof(deflate_state) *)
Definition DS_SIZE_A : Z := DS6a.ds6a_SIZE.

(** *** strm->msg: Z_NULL, or ERR_MSG(err) = z_errmsg[Z_NEED_DICT - err], the table's entry in the image (a ROM word:
    the memory argument reads nothing) *)
Definition zmsg_defA (msg p : Z) : Prop :=
  (msg = MSG_NULL /\ p = 0)
  \/ (exists err, msg = MSG_ERR err /\ -6 <= err <= 2
                  /\ MemRel.cell Segs6a.s6a_segs (fun _ => None) (AddrAU.d_z_errmsg + 8 * (2 - err)) 8 p).

(** *** the blocks: the state struct and the four arrays are grants of the model's ids (LibRepA.def_blksA's order); the
    arrays' blocks are present (a live stream always has them) *)
Definition sgrant_atA (hdr : Z) (L : N -> option ablk3) (ob : option N) (ptr n : Z) : Prop :=
  exists b, ob = Some b /\ ZRepA.grant_atA hdr L b ptr n.
(** a heap block above the image, whole *)
Definition blk_outA (blk : ablk3) : Prop := AddrAU.img_hi <= snd (fst blk).
Definition dsk_boutA (L : N -> option ablk3) (ds : deflate_state) : Prop :=
  forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> blk_outA blk.
Definition dsk_blocksA (hdr : Z) (L : N -> option ablk3) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  ZRepA.grant_atA hdr L (ds_self_blk ds) S DS_SIZE_A
  /\ sgrant_atA hdr L (ds_window_blk ds) (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ sgrant_atA hdr L (ds_prev_blk ds) (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ sgrant_atA hdr L (ds_head_blk ds) (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ sgrant_atA hdr L (ds_pending_buf_blk ds) (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))
  /\ dsk_boutA L ds.

(** *** the scalars the API walks read, inside their C types (U's dsk_ranges) *)
Definition dsk_rangesA (ds : deflate_state) : Prop :=
  -2^31 <= ds_status ds < 2^31 /\ 0 <= ds_pending ds < 2^64 /\ -2^31 <= ds_bi_valid ds < 2^31
  /\ -2^31 <= ds_wrap ds < 2^31 /\ 0 <= ds_strstart ds < 2^31 /\ 0 <= ds_w_bits ds < 2^31
  /\ 0 <= ds_hash_bits ds < 2^31 /\ -2^31 <= ds_level ds < 2^31.

(** *** the sizes deflateInit2_ sets (U's dsizesU) *)
Definition dsizesA (ds : deflate_state) : Prop :=
  9 <= ds_w_bits ds <= 15 /\ 8 <= ds_hash_bits ds <= 16
  /\ ds_w_size ds = 2 ^ ds_w_bits ds /\ ds_w_mask ds = ds_w_size ds - 1
  /\ ds_hash_size ds = 2 ^ ds_hash_bits ds /\ ds_hash_mask ds = ds_hash_size ds - 1
  /\ ds_hash_shift ds = (ds_hash_bits ds + 2) / 3
  /\ ds_lit_bufsize ds = 2 ^ (ds_hash_bits ds - 1)
  /\ ds_window_size ds = 2 * ds_w_size ds
  /\ arr_len (ds_window ds) = 2 * ds_w_size ds /\ arr_len (ds_prev ds) = ds_w_size ds
  /\ arr_len (ds_head ds) = ds_hash_size ds /\ arr_len (ds_pending_buf ds) = 4 * ds_lit_bufsize ds
  /\ ds_pending_buf_size ds = 4 * ds_lit_bufsize ds.

(** *** the struct, the four arrays and the z_stream are writable (U's dsk_wr r15) *)
Definition dsk_wrA (m : mem) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  Mem.wr_at psegs m S DS_SIZE_A
  /\ Mem.wr_at psegs m (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ Mem.wr_at psegs m (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ Mem.wr_at psegs m (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ Mem.wr_at psegs m (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))
  /\ Mem.wr_at psegs m (DSLayout.p_strm p) 112.

(** *** the six ranges are pairwise disjoint (U's all_apart / dsk_apart) *)
Fixpoint all_apartA (l : list (Z * Z)) : Prop :=
  match l with
  | [] => True
  | (a, n) :: r => Forall (fun bk => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ all_apartA r
  end.
Definition dsk_apartA (pv S : Z) (p : DSLayout.ds_ptrs) (ds : deflate_state) : Prop :=
  all_apartA [(pv, 112); (S, DS_SIZE_A); (DSLayout.p_window p, arr_len (ds_window ds));
              (DSLayout.p_prev p, 2 * arr_len (ds_prev ds)); (DSLayout.p_head p, 2 * arr_len (ds_head ds));
              (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds))].

(** *** the window and pending_buf hold bytes (U's dsk_bytes) *)
Definition dsk_bytesA (ds : deflate_state) : Prop :=
  (forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256)
  /\ (forall i, 0 <= i < arr_len (ds_pending_buf ds) -> 0 <= arr_get (ds_pending_buf ds) i < 256).

(** *** the model invariants and placement the small calls read (U's dsk_inv r15; placement: above the image,
    16-aligned, in client memory, below 2^47) *)
Definition dsk_invA (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  -2 <= ds_wrap ds <= 2 /\ 0 <= ds_level ds <= 9
  /\ 0 <= ds_bi_valid ds <= 16 /\ 0 <= ds_bi_buf ds < 2^16
  /\ 0 <= ds_pending_out ds /\ ds_pending_out ds + ds_pending ds <= ds_pending_buf_size ds
  /\ 0 <= ds_strstart ds /\ 0 <= ds_lookahead ds < 2^31
  /\ ds_strstart ds <= ds_window_size ds
  /\ S mod 16 = 0 /\ AddrAU.img_hi <= S /\ S + DS_SIZE_A <= 2^47 /\ amem_rng S DS_SIZE_A
  /\ DSLayout.p_window p mod 16 = 0 /\ AddrAU.img_hi <= DSLayout.p_window p
  /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^47 /\ amem_rng (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ DSLayout.p_prev p mod 16 = 0 /\ AddrAU.img_hi <= DSLayout.p_prev p
  /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^47 /\ amem_rng (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ DSLayout.p_head p mod 16 = 0 /\ AddrAU.img_hi <= DSLayout.p_head p
  /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^47 /\ amem_rng (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ DSLayout.p_pending_buf p mod 16 = 0 /\ AddrAU.img_hi <= DSLayout.p_pending_buf p
  /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^47
  /\ amem_rng (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))
  /\ AddrAU.img_hi <= DSLayout.p_strm p /\ amem_rng (DSLayout.p_strm p) 112
  /\ 0 <= ds_high_water ds <= ds_window_size ds
  /\ 0 <= ds_insert ds <= ds_strstart ds.

(** *** the shadow (ASan): zero over the z_stream, the struct and the four arrays *)
Definition dsk_shA (m : mem) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  shz0 psegs m (DSLayout.p_strm p) 112 /\ shz0 psegs m S DS_SIZE_A
  /\ shz0 psegs m (DSLayout.p_window p) (arr_len (ds_window ds))
  /\ shz0 psegs m (DSLayout.p_prev p) (2 * arr_len (ds_prev ds))
  /\ shz0 psegs m (DSLayout.p_head p) (2 * arr_len (ds_head ds))
  /\ shz0 psegs m (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)).

(** *** the exact part at its witnesses (LibRepA's argument order) *)
Definition srep_defA_at_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop :=
  ZRepA.zsrepA zmsg_defA za zf m pv S z
  /\ DSLayout.p_strm p = pv
  /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
  /\ ZRepA.gzh_addrA HA (ds_gzhead ds) gh
  /\ DS6a.ds6a_scalars m S p (set_gzhead ds gh) /\ DS6a.ds6a_arrays m S ds /\ tree_lens ds /\ dsk_rangesA ds
  /\ dsizesA ds /\ dsk_bytesA ds
  /\ DS6a.ds6a_windowA m p ds /\ DS6a.ds6a_prevA m p ds /\ DS6a.ds6a_headA m p ds /\ DS6a.ds6a_pendA m p ds
  /\ dsk_blocksA hdr L ds S p /\ dsk_wrA m ds S p /\ dsk_apartA pv S p ds /\ dsk_invA ds S p
  /\ dsk_shA m ds S p.
Definition srep_defA0_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds : deflate_state) : Prop :=
  exists (S : Z) (p : DSLayout.ds_ptrs) (gh : Z), srep_defA_at_hz za zf hdr m L HA pv z ds S p gh.

(** U's r11-r14e: four more int fields in their C type, the legal-status facts, the symbol buffer inside pending_buf *)
Definition dsk_ranges4A (ds : deflate_state) : Prop :=
  -2^31 <= ds_strategy ds < 2^31 /\ -2^31 <= ds_last_flush ds < 2^31
  /\ -2^31 <= ds_nice_match ds < 2^31 /\ -2^31 <= ds_match_available ds < 2^31.
(* r16 (                       , U's ZdRepU r16 / E15 M3, word for word): no di_live; the held-bits clause covers every
   header status. ZdLiftU's RS_* lemmas apply to it by conversion, as before r16 *)
Definition dsk_legalA (ds : deflate_state) : Prop :=
  Deflate.deflateStateCheck ds = false /\ 0 <= ds_matches ds <= 2
  /\ -2 <= ds_last_flush ds <= 5
  /\ -2^63 <= ds_block_start ds
  /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE \/ ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE
       \/ ds_status ds = COMMENT_STATE \/ ds_status ds = HCRC_STATE) -> ds_bi_valid ds < 8).
Definition dsk_symA (ds : deflate_state) : Prop :=
  0 <= ds_sym_next ds /\ ds_lit_bufsize ds + ds_sym_next ds <= ds_pending_buf_size ds.

(** srep_defA_hz: memory represents a TWIN ds' of the model state; [srep_defA]: the dsl's hooks *)
Definition srep_defA_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds : deflate_state) : Prop :=
  exists ds' : deflate_state, ZdDeqU.DEQs ds ds' /\ srep_defA0_hz za zf hdr m L HA pv z ds'
                              /\ dsk_ranges4A ds /\ dsk_legalA ds /\ dsk_symA ds
                              /\ ZdRdiDefU.dsk_rdi ds z.   (* r1 (W4c): the RDI conjunct, LAST *)
Definition srep_defA (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state) : Prop :=
  srep_defA_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m L HA pv z ds.
