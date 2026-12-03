(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Zi/ZiRepA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Zi/ZiRepA.v (            unreplayed edition, md5
   240f6c467d1c6678153e82b819f4d5d3) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1 (           ): AddrA.d_inflate__fixedtables__lenfix / distfix (an 11-15 AddrA hand alias of d_lenfix /
   d_distfix: zlib 1.4 keeps one copy of the fixed tables in inftrees.c) -> AddrAU.d_lenfix / d_distfix (same objects,
   same sizes 2560 / 160;       AddrAU has no alias rows). *)
(* RETARGET r1 G1 (                  ): struct offsets AddrA.o_<x> -> D17b/DUAU/Tr2/AddrAUo.o_<x> (      AddrAU has no o_ rows;
   AddrAUo = the 121 identical rows of r2 DUA AddrA). *)
(* pc-inflate (the ASan librep instance, ZiRepA r0,           ,          ): [srep_infA], LibRepA's inflate stream
   representation on the dsl ASan image, the twin of              r7 (the TWIN form: the arm-level state [s] has an
   exact twin [s'] in memory; since zlib 1.4 ZiSeqR.SEQr s s': InflateIeq.SEQ and the same requested pair). The exact
   part, as on U:
   (1) the z_stream: ZRepA.zsrepA (shared with srep_defA), strm->msg Z_NULL or one of inflate's texts in any file's copy
       (J6A/MsgA.msgA_addrs: inflate_fast stores inffast.c's);
   (2) the state struct's scalars: J6S/ISLayout.isl_scalars on the ASan segments with inflate.c's fixed tables at
       AddrA's lenfix / distfix (what g-residue's J6A/InflCtx6a LMEMA reads), state->strm = pv, state->head = the
       header-id map's address of the model's header id, state->window = W;
   (3) lens / work / codes cell by cell (LMEMA's la_lens / la_work / la_codes);
   (4) the window: W = 0 exactly when the model has no window block, else its bytes cell by cell;
   (5) the struct and the window are grants of is_self_blk / is_window_blk (ZRepA.grant_atA, the hook's 32-byte header);
   (6) every scalar and array entry inside its C type, the mode a valid one (U's isk_ranges, word for word);
   (7) the struct, the window and the z_stream writable, pairwise disjoint.
   What differs from U:
   - (8) placement: the struct and the window are heap grants, so they lie above the image, 16-aligned (ASan's chunks
     are, AsanW/ABase), in client memory (amem_rng), as InflCtx6a's ictxA asks;
   - (9) the shadow: zero over the z_stream's 112 bytes and the struct's 7176, addressable over the window (shz: a
     1-byte window after inflateSync's raw switch has a partial granule), as InflCtx6a's iashA asks. LibRepA's frame
     law allows exactly this (the shadow of the z_stream and of the stream's blocks).
   Addresses through AddrA only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.   (* SEQ: equal modulo never-written bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.   (* SEQr: SEQ and the same requested pair (zlib 1.4) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (*             G1: struct offsets *)   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** sizeof(struct inflate_state) (inflateInit2_'s zalloc, inflateCopy's memcpy); inflate.c's fixed tables *)
Definition IS_SIZE_A : Z := ISLayout.isl_SIZE.
Definition LENFIX_A : Z := AddrAU.d_lenfix.
Definition DISTFIX_A : Z := AddrAU.d_distfix.

(** *** (5) the blocks: the state struct and the window are grants of the model's ids (in inf_blks' order) *)
Definition isk_blocksA (hdr : Z) (L : N -> option ablk3) (s : inflate_state) (S W : Z) : Prop :=
  ZRepA.grant_atA hdr L (is_self_blk s) S IS_SIZE_A
  /\ ZRepA.ogrant_atA hdr L (is_window_blk s) W (arr_len (is_window s)).

(** *** (6) every scalar inside its C type, the arrays' entries in theirs, a valid mode (U's isk_ranges r4) *)
Definition isk_rangesA (s : inflate_state) : Prop :=
  HEAD <= is_mode s <= SYNC
  /\ -2^31 <= is_last s < 2^31 /\ -2^31 <= is_wrap s < 2^31 /\ -2^31 <= is_havedict s < 2^31
  /\ -2^31 <= is_flags s < 2^31 /\ 0 <= is_dmax s < 2^32 /\ 0 <= is_check s < 2^64 /\ 0 <= is_total s < 2^64
  /\ 0 <= is_wbits s < 2^32 /\ 0 <= is_wsize s < 2^32 /\ 0 <= is_whave s < 2^32 /\ 0 <= is_wnext s < 2^32
  /\ 0 <= is_hold s < 2^64 /\ 0 <= is_bits s < 2^32
  /\ 0 <= is_length s < 2^32 /\ 0 <= is_offset s < 2^32 /\ 0 <= is_extra s < 2^32
  /\ match is_lencode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ match is_distcode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ 0 <= is_lenbits s < 2^32 /\ 0 <= is_distbits s < 2^32
  /\ 0 <= is_ncode s < 2^32 /\ 0 <= is_nlen s < 2^32 /\ 0 <= is_ndist s < 2^32 /\ 0 <= is_have s < 2^32
  /\ 0 <= is_next s <= 1444
  /\ -2^31 <= is_sane s < 2^31 /\ -2^31 <= is_back s < 2^31 /\ 0 <= is_was s < 2^32
  /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 2^16)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 2^16)
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2^32)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ is_bits s < 64 /\ is_hold s < 2 ^ is_bits s.

(** *** (7) writable; pairwise disjoint *)
Definition isk_wrA (m : mem) (s : inflate_state) (S W pv : Z) : Prop :=
  Mem.wr_at psegs m S IS_SIZE_A /\ (W <> 0 -> Mem.wr_at psegs m W (arr_len (is_window s))) /\ Mem.wr_at psegs m pv 112.
Definition isk_apartA (pv S W : Z) (s : inflate_state) : Prop :=
  (pv + 112 <= S \/ S + IS_SIZE_A <= pv)
  /\ (W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s) <= pv) /\ (S + IS_SIZE_A <= W \/ W + arr_len (is_window s) <= S)).

(** *** (8) placement and the window facts the code reads (U's isk_inv, with ASan's heap placement) *)
Definition isk_invA (s : inflate_state) (S W pv : Z) : Prop :=
  S mod 16 = 0 /\ AddrAU.img_hi <= S /\ S + IS_SIZE_A <= 2^47 /\ amem_rng S IS_SIZE_A
  /\ AddrAU.img_hi <= pv /\ amem_rng pv 112
  /\ (W = 0 <-> is_window_blk s = None)
  /\ (W <> 0 -> 0 <= is_wbits s <= 23 /\ arr_len (is_window s) = 2 ^ is_wbits s
                /\ W mod 16 = 0 /\ AddrAU.img_hi <= W /\ W + arr_len (is_window s) <= 2^47
                /\ amem_rng W (arr_len (is_window s)))
  /\ (is_wsize s = 0 \/ (W <> 0 /\ is_wsize s = arr_len (is_window s)))
  /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s)
  /\ (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s).

(** *** (9) the shadow *)
Definition isk_shA (m : mem) (s : inflate_state) (S W pv : Z) : Prop :=
  shz0 psegs m pv 112 /\ shz0 psegs m S IS_SIZE_A /\ (W <> 0 -> shz psegs m W (arr_len (is_window s))).

(** *** (1) strm->msg: Z_NULL, or one of inflate's own texts (codes 10 .. 27) in some file's copy *)
Definition zmsg_infA (msg p : Z) : Prop :=
  (msg = MSG_NULL /\ p = 0) \/ (10 <= msg <= 27 /\ In p (MsgA.msgA_addrs msg)).

(** *** the exact part at given witnesses (the struct's address, the window's, the header's); LibRepA's argument order:
    memory, block map, header-id map, z_stream address, the z_stream scalars, the state *)
Definition srep_infA_at_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (s : inflate_state) (S W h : Z) : Prop :=
  ZRepA.zsrepA zmsg_infA za zf m pv S z
  /\ ZRepA.gzh_addrA HA (is_head s) h
  /\ ISLayout.isl_scalars Segs6a.s6a_segs LENFIX_A DISTFIX_A m S (ISLayout.ISP pv W) (iset_head s h)
  (* zlib 1.4 (                 ): lens / work / codes at 168 / 808 / 1384 (AddrAUo.o_inflate_state__lens / work / codes;
     1.3.1: 152 / 792 / 1368) *)
  /\ MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s))
  /\ MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s))
  /\ MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s))
  /\ (W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s)) (arr_get (is_window s)))
  /\ isk_rangesA s /\ isk_blocksA hdr L s S W /\ isk_wrA m s S W pv /\ isk_apartA pv S W s /\ isk_invA s S W pv
  /\ isk_shA m s S W pv.
Definition srep_infA_x_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (s : inflate_state) : Prop :=
  exists (S W h : Z), srep_infA_at_hz za zf hdr m L HA pv z s S W h.
(** srep_infA_hz: the arm-level state [s] has an exact twin in memory; [srep_infA]: the dsl's hooks.
    zlib 1.4 (                 , STATEMENT EDIT; the     's rulings of        and       ; mirrors       's
                            ): the twin relation is ZiSeqR.SEQr s s' = InflateIeq.SEQ s s' /\ ZiSeqR.rqp s' =
    ZiSeqR.rqp s (the same requested pair). SEQ says nothing of reqwrap / reqbits (it predates them), and zlib 1.4's
    inflateReset and inflateValidate read them from the state in memory, the twin's: without the pair the model's
    answer and the twin's part. Still one conjunct in this place; a site that opens it takes SEQ by
    ZiSeqR.seqr_seq and the pair by ZiSeqR.seqr_reqwrap / seqr_reqbits, and a site that builds it uses
    ZiSeqR.seqr_mk. *)
Definition srep_infA_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (s : inflate_state) : Prop :=
  exists s' : inflate_state, ZiSeqR.SEQr s s' /\ srep_infA_x_hz za zf hdr m L HA pv z s'.
Definition srep_infA (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop :=
  srep_infA_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m L HA pv z s.
