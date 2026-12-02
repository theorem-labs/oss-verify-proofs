(** * J2M2.M2L0Session — M2's session class at level 0 (deflate_stored, any strategy): the invariant and the three
      obligations, STATEMENTS r2 (pc-inflate,           ,           item 3; r1: the split with             's
      marker calls,           item 1, as [M2L0Stored] / [M2L0Marker]; r2: the parked-slide counter's range,
      [0 <= matches <= 2], in the open state, and [matches = 0] at init; [M2L0Stored] from a drained queue, as
      deflate() calls it; the open state's writer is [bw_wf], not [< 8] bits; the closing state carries no
      configuration fact)

    M2's operations ([m2_op]: M1's two flushes plus Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK) on a
    level-0 session.  The class is        's [M1ClsHR.m1_l0_b]; the shape is SF0's (M2Inv): start, keep, end over
    [sess_face_cls], the ended state M1Session's [m1_ended] (so [sess_end] is        's [M1End.m1_end]), the
    FINISH_STATE fin / dead states M1Session's.  The level-0 states are mine:
    - [m2_init0]: deflateInit2 done at level 0, no call yet (M1 level 0's [m1_init0], plus the walk invariant
      [DsInv] at the reset state, for a later level change);
    - [m2_open0]: M2's [m2_open] shape (            's item chain [EvChainI] and tiling [ItTile], over ANY earlier
      items, so M3 can land here after a level change), with level 0's window: everything consumed is in an item or
      in the window's pending tail [[block_start, strstart)].  The writer may hold bits (after a
      Z_PARTIAL_FLUSH's [SAlign], or an M3 entry); a stored block then starts mid-byte.
    - [m2_closing0]: the final stored block is out (FINISH_STATE), the trailer waits.

    THE WALK INVARIANT AT LEVEL 0.  [DsInv] read at [l0_view t]: [block_start := strstart] (the pending tail
    counted as if emitted, so the token spine [di_res] holds with no tokens), the parked slides undone as
    deflateParams would ([M3Gen.park_view]), the parked inserts read away ([SwPend.ins_view]); plus [pend_ok].
    At a call boundary with [strstart = block_start] (after Z_BLOCK, as deflateParams makes it) the view is
    [ins_view (park_view t)], M3Bnd's [m3_bnd] form.  CresChain's [ChainInv] is a soundness invariant, so it rides
    level 0's window moves: appends above [strstart], a [strstart] advance with no insert ([flr_advance]), a parked
    slide ([slide_inv] under park_view's [slide_hash]), a second slide or a supplant (a cleared hash, no inserted
    position), and Z_FULL_FLUSH's [CLEAR_HASH].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut BwStream Trees Deflate DeflateParams CresChain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1ClsHR M1L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Pend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M3 Require Import M3Gen.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The final stored block, on any writer (M2Ledger's [bw_storedD] with [last = 1]) *)

Definition bw_storedF (d : list Z) (b : BW) : BW :=
  let b3 := bw_put_short (u16 (- zlen d - 1))
              (bw_put_short (zlen d) (bw_windup (bw_send_bits (Z.shiftl STORED_BLOCK 1 + 1) 3 b))) in
  {| bw_out := bw_out b3 ++ map u8 d; bw_buf := bw_buf b3; bw_valid := bw_valid b3 |}.

Lemma ts_bw_storedF : forall d ts, ts_bw (tr_stored_block d (zlen d) 1 ts) = bw_storedF d (ts_bw ts).
Proof. intros d ts. reflexivity. Qed.

(** ** 2. The view the walk invariant is read at *)

Definition l0_view (t : DSt) : DSt :=
  ins_view (park_view (setD_ls (setL_blockstart (ls_strstart (d_ls t)) (d_ls t)) t)).

Lemma setL_blockstart_eta : forall l, setL_blockstart (ls_blockstart l) l = l.
Proof. intros []. reflexivity. Qed.

(** At a block boundary the view is M3Bnd's. *)
Lemma l0_view_bnd : forall t, ls_strstart (d_ls t) = ls_blockstart (d_ls t) -> l0_view t = ins_view (park_view t).
Proof.
  intros t E. unfold l0_view. rewrite E, setL_blockstart_eta, M2Pend.setD_ls_eta. reflexivity.
Qed.

(** ** 3. The level-0 session states *)

Definition m2_init0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_init0 wbits t fed
  /\ DsInv (d_cfg t) (m1_wrap wbits) 0 (fun _ => False) [] (l0_view t)
  /\ pend_ok (fun _ => False) t
  /\ DfSnap (d_ts t)
  /\ ts_matches (d_ts t) = 0.

Definition m2_open0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr its slid Ins,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    /\ EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t))
    (* the walk invariant, read at the view; it carries WinInv and CkInv *)
    /\ DsInv (d_cfg t) (m1_wrap wbits) slid Ins [] (l0_view t)
    /\ pend_ok Ins t
    (* level 0's window: the pending tail, no lookahead *)
    /\ 0 <= ls_blockstart (d_ls t) <= ls_strstart (d_ls t) /\ ls_lookahead (d_ls t) = 0
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg0 (d_cfg t)
    (* r2 (                    item 2): the writer is well formed (0-16 bits held), as every class's boundary
       gives it through the chain (M2Frame.chain_wfI) *)
    /\ bw_wf (ts_bw (d_ts t))
    /\ DfSnap (d_ts t)
    /\ 0 <= zs_availout (d_strm t)
    (* r2: the parked-slide counter (zlib's [matches] at level 0: 0, 1, or 2 = clear) *)
    /\ 0 <= ts_matches (d_ts t) <= 2
    (* D3 (b) (g-residue,           ): the writer holds at most 13 bits, or 2 * w_size <= pending_buf_size.  A
       level-0 session's own calls leave at most 7 bits (stored blocks end byte-aligned, _tr_align ends with
       bi_flush); M3's entries, with up to 15 bits after a Huffman block, are at gzio's geometry (2 * 32768 = 65536).
       deflate_stored's FIN2 needs it: with 14-16 bits held and w_size >= pending_buf_size, a Z_FINISH call can
       leave room (M3L0Fill). *)
    /\ (bw_valid (ts_bw (d_ts t)) <= 13 \/ 2 * dg_w_size (d_cfg t) <= dg_pending_buf_size (d_cfg t)).

Definition m2_closing0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr its fin b0 o0,
    m1_hdr_ok wbits hdr
    /\ d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits
    /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = fed
    /\ zs_totalin (d_strm t) = zlen fed /\ CkInv (m1_wrap wbits) (d_strm t)
    /\ m1_evs_ok wbits (d_cfg t) fed (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    (* the items, then the final stored block of [fin] *)
    /\ EvChainI its (mkBW hdr 0 0) [] b0 o0
    /\ st_blk_ok fin
    /\ bwo_eq (bw_storedF fin b0) o0 (ts_bw (d_ts t)) (zs_out (d_strm t))
    (* [fin] is the tail of what was fed: it tiles as a data block would *)
    /\ ItTile fed (its ++ [SStoredD fin]) 0 (zlen fed)
    /\ bw_valid (ts_bw (d_ts t)) = 0
    (* r2 (                    item 2): no configuration fact, so deflateParams at FINISH_STATE keeps it *)
    /\ Forall (fun b => 0 <= b < 256) fed.

Definition m2_inv0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_wb_ok wbits
  /\ (m2_init0 wbits t fed \/ m2_open0 wbits t fed \/ m2_closing0 wbits t fed \/ m1_fin wbits t fed
      \/ m1_dead wbits t fed).

(** ** 4. The split with              (          item 1), as two interface statements

    [M2L0Stored] (pc-inflate): deflate_stored from the level-0 open state, at ANY of gzio's six flushes, ends open
    (NeedMore; BlockDone at a block boundary with the input drained), or with the final block out (FinishStarted /
    FinishDone, at Z_FINISH only: the closing state once deflate_run marks FINISH_STATE).
    [M2L0Marker] (            ): deflate_run's BlockDone arm at the four marker flushes ([m2_marker_post], verbatim
    Deflate.v's [sc], then the drain) keeps the open state.  The keep ([M2_keep0]) assembles both. *)

Definition m2_marker_flush (f : Z) : Prop :=
  f = Z_PARTIAL_FLUSH \/ f = Z_SYNC_FLUSH \/ f = Z_FULL_FLUSH \/ f = Z_BLOCK.

(** Deflate.v's [deflate_run], the [BlockDone] arm's [sc]. *)
Definition m2_marker_post (flush : Z) (sb : DSt) : DSt :=
  if Z.eqb flush Z_PARTIAL_FLUSH then setD_ts (tr_align (d_ts sb)) sb
  else if negb (Z.eqb flush Z_BLOCK) then
    let sd := setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb in
    if Z.eqb flush Z_FULL_FLUSH then
      let le := clear_hash (d_cfg sd) (d_ls sd) in
      setD_ls (if Z.eqb (ls_lookahead le) 0
               then setL_insert 0 (setL_blockstart 0 (setL_strstart 0 le))
               else le) sd
    else sd
  else sb.

Definition M2L0Stored : Prop :=
  forall wbits s fed f bs t', m1_wb_ok wbits -> m2_open0 wbits s fed -> m2_flush f ->
    bw_out (ts_bw (d_ts s)) = [] ->
    deflate_stored f s = (bs, t') ->
    match bs with
    | NeedMore => m2_open0 wbits t' fed
    | BlockDone => m2_open0 wbits t' fed /\ m2_marker_flush f
                   /\ zs_in (d_strm t') = [] /\ ls_strstart (d_ls t') = ls_blockstart (d_ls t')
    | FinishStarted => f = Z_FINISH /\ m2_closing0 wbits (setD_status FINISH_STATE t') fed
    (* D1 r7: FinishDone left the queue empty (raw answers Z_STREAM_END right there) *)
    | FinishDone => f = Z_FINISH /\ m2_closing0 wbits (setD_status FINISH_STATE t') fed /\ bw_out (ts_bw (d_ts t')) = []
    end.

Definition M2L0Marker : Prop :=
  forall wbits s fed f, m1_wb_ok wbits -> m2_open0 wbits s fed -> m2_marker_flush f ->
    zs_in (d_strm s) = [] -> ls_strstart (d_ls s) = ls_blockstart (d_ls s) ->
    m2_open0 wbits (flush_pending (m2_marker_post f s)) fed.

(** ** 5. The three obligations and the face *)

Definition M2_start0 : Prop := sess_start_cls m2_inv0 m1_l0_b true.
Definition M2_keep0 : Prop := sess_keep m2_op m2_inv0 m1_ended.

(** M2's face for the level-0 class (       's class boolean, M1ClsHR). *)
Definition M2_face_L0 : Prop := rt_sess_face_cls m1_l0_b true m2_op.

Theorem m2_face_l0_of : M2_start0 -> M2_keep0 -> M1_end -> M2_face_L0.
Proof. exact (sess_face_cls m2_op m2_inv0 m1_ended m1_l0_b true). Qed.
