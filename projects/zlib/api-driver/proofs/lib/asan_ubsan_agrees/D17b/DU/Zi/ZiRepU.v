(* pc-inflate (Part D B-lib,           ): [srep_inf], LibRepU's inflate stream representation, on the dsl's image
   (DUImg.psegs), on the pattern of             's ZdRepU.srep_def (                     pc-inflate proves the laws for
   the concrete srep_inf). r2: the TWIN form of             's oracle design (      , team            ): the arm-level
   state [s] is the G0 model's, and the memory holds EXACTLY a twin [s'] that equals [s] modulo never-written bytes
   (efl's InflateIeq.SEQ s s'); [srep_inf_x] is the exact part (r1's srep_inf). r3 (                   ): a window's
   wbits is 0..23, not 8..15 (wbits 0 with a 1-byte window after inflateSync's raw switch; 16..23 left by a failed
   zlib header check), as SEQ's WDW. r4 (                   , pc-inflate's zi_prime ask): isk_ranges also says
   `is_bits s < 64 /\ is_hold s < 2 ^ is_bits s` (InflateInvCall.UR's middle part): without it inflatePrime's 32-bit
   bits sum can wrap into the UBSan shift trap, and its 64-bit hold sum can wrap. r5 (              ): isk_inv places
   the struct and the window as RHEAP places a block, `0 < A /\ (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A)`, not
   `AddrU.img_hi <= A`: a fresh grant may lie below the image. r7 (         ,                    ): isk_wr also
   says the z_stream's 112 bytes are writable (pv is its last argument), as srep_def r15.
   What the exact part says about [s']:
   (1) the z_stream struct: ZRepU.zsrep, shared with srep_def (state = S). Inflate's own 18 messages need zmsgU's
       branches over M0 r12's d_lit_imsg_* names (a ZRepU change, laid with r12); until then a stream whose msg is one of
       them has no representation.
   (2) the state struct: the J6U state layer's 32 scalar fields at S (J6U/IS6.is6_scalars = J6S/ISLayout's on the dsl's
       image, offsets = AddrU's o_inflate_state__ ones, fixed tables = AddrU's inflate.c lenfix / distfix), state->strm = pv (inflateStateCheck),
       state->head = the address the header-id map files the model's header id under ([ZRepU.gzh_addr], as srep_def's
       gzhead), state->window = W.
   (3) lens / work / codes cell by cell, all 320 / 288 / 1444 entries (the twin holds the real bytes, so even the
       entries inflate_table has not written yet are the twin's; SEQ ties only the live ones to [s]).
   (4) the window: W = 0 exactly when the model has no window block; else its bytes cell by cell.
   (5) [isk_blocks]: the struct is the grant of is_self_blk with room for sizeof(struct inflate_state) = 7160 bytes, the
       window the grant of is_window_blk with room for its bytes (so every cell lies in a heap block).
   (6) [isk_ranges]: every scalar inside its C type, and the arrays' entries inside theirs (a cell keeps only the low
       bytes, so without these the code and the model can disagree); the mode is a valid one (inflateStateCheck).
   (7) [isk_wr]: the struct and the window are writable; [isk_apart]: the z_stream, the struct and the window are
       pairwise disjoint (three distinct allocations).
   (8) [isk_inv]: the struct 8-aligned (UBSan's alignment checks on every state->field access) and in [img_hi, 2^47);
       the window, when present, 2^wbits bytes (wbits in 0..23: r3) in [img_hi, 2^47); wsize is 0 or the window's size;
       whave / wnext inside wsize (inflateGetDictionary and inflateCopy read the window by them).
   Addresses through AddrU only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.   (* SEQ: equal modulo never-written bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6.     (* the J6U (B3) state layer on the dsl's image *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.   (* SEQr: SEQ and the same requested pair (zlib 1.4) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** sizeof(struct inflate_state) (inflateCopy's memcpy, inflateInit2_'s zalloc) *)
Definition IS_SIZE : Z := ISLayout.isl_SIZE.

(** *** the blocks: the state struct and the window are grants of the model's ids (LibInvD.inf_blks, in its order) *)
Definition isk_blocks_hz (hdr : Z) (L : N -> option block) (s : inflate_state) (S W : Z) : Prop :=
  grant_at_hz hdr L (is_self_blk s) S IS_SIZE /\ ogrant_at_hz hdr L (is_window_blk s) W (arr_len (is_window s)).
Definition isk_blocks_h (hk : hook_kind) := isk_blocks_hz (hk_hdr hk).
Definition isk_blocks (L : N -> option block) (s : inflate_state) (S W : Z) : Prop := isk_blocks_hz HookU.HOOK_HDR L s S W.

(** *** every scalar inside its C type (int: signed 32; unsigned: 32; unsigned long: 64; the code pointers and next
    inside codes[]), the arrays' entries in theirs (lens / work: unsigned short; codes: the 4-byte code struct; window:
    bytes). The mode is one of inflate_mode's values: a live stream passes inflateStateCheck. *)
Definition isk_ranges (s : inflate_state) : Prop :=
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

(** *** the struct and the window are writable memory (the calls store into them; the producers get it from the grants:
    HookU r4's body cells are rw_cells) *)
Definition isk_wr (m : mem) (s : inflate_state) (S W pv : Z) : Prop :=
  wr_at psegs m S IS_SIZE /\ (W <> 0 -> wr_at psegs m W (arr_len (is_window s)))
  (* r7 (         ,       's fit point 2): the z_stream's 112 bytes, padding included (J6U's call layer maps
     the whole struct), as srep_def r15's dsk_wr *)
  /\ wr_at psegs m pv 112.

(** r7: the z_stream's 112 bytes are writable when its 17 pieces are (the 14 fields and the padding at 12, 36
    and 92), for the producers that build the struct piece by piece *)
Lemma wr_at_strm_parts : forall (m : mem) pv,
  wr_at psegs m pv 8 -> wr_at psegs m (pv + 8) 4 -> wr_at psegs m (pv + 12) 4 -> wr_at psegs m (pv + 16) 8 ->
  wr_at psegs m (pv + 24) 8 -> wr_at psegs m (pv + 32) 4 -> wr_at psegs m (pv + 36) 4 -> wr_at psegs m (pv + 40) 8 ->
  wr_at psegs m (pv + 48) 8 -> wr_at psegs m (pv + 56) 8 -> wr_at psegs m (pv + 64) 8 -> wr_at psegs m (pv + 72) 8 ->
  wr_at psegs m (pv + 80) 8 -> wr_at psegs m (pv + 88) 4 -> wr_at psegs m (pv + 92) 4 -> wr_at psegs m (pv + 96) 8 ->
  wr_at psegs m (pv + 104) 8 ->
  wr_at psegs m pv 112.
Proof.
  intros m pv W0 W8 W12 W16 W24 W32 W36 W40 W48 W56 W64 W72 W80 W88 W92 W96 W104.
  assert (P : forall o n, wr_at psegs m (pv + o) n -> forall i, 0 <= i - o < n ->
            wr_at psegs m (pv + i) 1).
  { intros o n (A0 & A1 & H) i Hi. split; [lia|]. split; [lia|]. intros j Hj.
    replace (pv + i + j) with (pv + o + (i - o)) by lia. apply H. exact Hi. }
  pose proof W0 as (B0 & _ & _). pose proof W104 as (_ & B1 & _).
  split; [exact B0|]. split; [lia|]. intros i Hi.
  assert (G : wr_at psegs m (pv + i) 1).
  { rewrite <- (Z.add_0_r pv) in W0.
    destruct (Z_lt_dec i 8); [apply (P 0 8 W0); lia|].
    destruct (Z_lt_dec i 12); [apply (P 8 4 W8); lia|].
    destruct (Z_lt_dec i 16); [apply (P 12 4 W12); lia|].
    destruct (Z_lt_dec i 24); [apply (P 16 8 W16); lia|].
    destruct (Z_lt_dec i 32); [apply (P 24 8 W24); lia|].
    destruct (Z_lt_dec i 36); [apply (P 32 4 W32); lia|].
    destruct (Z_lt_dec i 40); [apply (P 36 4 W36); lia|].
    destruct (Z_lt_dec i 48); [apply (P 40 8 W40); lia|].
    destruct (Z_lt_dec i 56); [apply (P 48 8 W48); lia|].
    destruct (Z_lt_dec i 64); [apply (P 56 8 W56); lia|].
    destruct (Z_lt_dec i 72); [apply (P 64 8 W64); lia|].
    destruct (Z_lt_dec i 80); [apply (P 72 8 W72); lia|].
    destruct (Z_lt_dec i 88); [apply (P 80 8 W80); lia|].
    destruct (Z_lt_dec i 92); [apply (P 88 4 W88); lia|].
    destruct (Z_lt_dec i 96); [apply (P 92 4 W92); lia|].
    destruct (Z_lt_dec i 104); [apply (P 96 8 W96); lia|].
    apply (P 104 8 W104); lia. }
  destruct G as (_ & _ & G). specialize (G 0 ltac:(lia)). rewrite Z.add_0_r in G. exact G.
Qed.

(** *** the z_stream, the struct and the window are pairwise disjoint (three distinct allocations; the producers get it
    from RHEAP) *)
Definition isk_apart (pv S W : Z) (s : inflate_state) : Prop :=
  (pv + 112 <= S \/ S + IS_SIZE <= pv)
  /\ (W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s) <= pv) /\ (S + IS_SIZE <= W \/ W + arr_len (is_window s) <= S)).

(** *** alignment, placement, and the window facts the code reads *)
Definition isk_inv (s : inflate_state) (S W : Z) : Prop :=
  S mod 8 = 0 /\ (0 < S /\ (S + IS_SIZE <= AddrU.img_lo \/ AddrU.img_hi <= S)) /\ S + IS_SIZE <= 2^47
  /\ (W = 0 <-> is_window_blk s = None)
  /\ (W <> 0 -> 0 <= is_wbits s <= 23 /\ arr_len (is_window s) = 2 ^ is_wbits s
                /\ (0 < W /\ (W + arr_len (is_window s) <= AddrU.img_lo \/ AddrU.img_hi <= W))
                /\ W + arr_len (is_window s) <= 2^47)
  /\ (is_wsize s = 0 \/ (W <> 0 /\ is_wsize s = arr_len (is_window s)))
  /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s)
  /\ (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s).

(** *** the exact part, at given witnesses (the struct's address, the window's, the header's); LibRepU's argument order:
    memory, block map, header-id map, z_stream address, the z_stream scalars, the state *)
Definition srep_inf_at_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state)
    (S W h : Z) : Prop :=
  zsrep_hz za zf m pv S z
  /\ gzh_addr HA (is_head s) h
  /\ IS6.is6_scalars m S (ISLayout.ISP pv W) (iset_head s h)
  /\ IS6.is6_arrays m S s
  /\ (W <> 0 -> MemRel.cells Segs6u.s6u_segs m W 1 1 (arr_len (is_window s)) (arr_get (is_window s)))
  /\ isk_ranges s /\ isk_blocks_hz hdr L s S W /\ isk_wr m s S W pv /\ isk_apart pv S W s /\ isk_inv s S W.
Definition srep_inf_at_h (hk : hook_kind) := srep_inf_at_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_inf_at (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state)
    (S W h : Z) : Prop := srep_inf_at_hz AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook HookU.HOOK_HDR m L HA pv z s S W h.
(** the exact part: the memory holds exactly [s]; the witnesses are existential *)
Definition srep_inf_x_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop :=
  exists (S W h : Z), srep_inf_at_hz za zf hdr m L HA pv z s S W h.
Definition srep_inf_x_h (hk : hook_kind) := srep_inf_x_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_inf_x (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop := srep_inf_x_hz AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook HookU.HOOK_HDR m L HA pv z s.
(** *** srep_inf (LibRepU's Variable): the G0 model's state [s] has an exact twin in memory.
    zlib 1.4 (the     's       , board                  , option (b)): the twin also holds the model's REQUESTED pair
    (reqwrap, reqbits: S + 20, S + 64), which SEQ does not see and the 1.4 inflateReset / inflateSync read.
    ZiSeqR.SEQr s s' = InflateIeq.SEQ s s' /\ ZiSeqR.rqp s' = ZiSeqR.rqp s: still one middle conjunct; a site
    that reads it as a SEQ opens it with `(s' & (SQ & RQ) & X)`. *)
Definition srep_inf_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop :=
  exists s' : inflate_state, ZiSeqR.SEQr s s' /\ srep_inf_x_hz za zf hdr m L HA pv z s'.
Definition srep_inf_h (hk : hook_kind) := srep_inf_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_inf (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop := srep_inf_hz AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook HookU.HOOK_HDR m L HA pv z s.

(** isk_wr r7: a represented stream's z_stream is writable, all 112 bytes (SREP_WR of the uncompress2 tops) *)
Lemma srep_inf_hz_wr : forall za zf hdr m L HA pv z s, srep_inf_hz za zf hdr m L HA pv z s -> wr_at psegs m pv 112.
Proof.
  (* step by step: the one-line intro pattern over srep_inf_hz ran past 5 min (pc-inflate      ,       ) *)
  intros za zf hdr m L HA pv z s H.
  unfold srep_inf_hz in H. destruct H as (s' & _ & X).
  unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
  unfold srep_inf_at_hz in SAt. destruct SAt as (_ & _ & _ & _ & _ & _ & _ & IW & _).
  unfold isk_wr in IW. destruct IW as (_ & _ & WZ). exact WZ.
Qed.
Lemma srep_inf_h_wr : forall hk m L HA pv z s, srep_inf_h hk m L HA pv z s -> wr_at psegs m pv 112.
Proof. intros hk. exact (srep_inf_hz_wr (hk_za hk) (hk_zf hk) (hk_hdr hk)). Qed.
