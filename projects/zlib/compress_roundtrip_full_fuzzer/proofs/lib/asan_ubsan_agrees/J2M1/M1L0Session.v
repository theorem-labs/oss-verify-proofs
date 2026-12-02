(** * J2M1.M1L0Session — M1's session class at level 0 (deflate_stored, any strategy): the invariant and the three
      obligations, STATEMENTS r0 (pc-inflate,           ,           item 3)

    The class and the face are        's ([M1ClsHR.m1_l0_b], [M1ClsHR.M1_face_L0]).  The shape is SF0's: start,
    keep, end over [sess_face_cls].  The ended state is M1Session's [m1_ended] (so [sess_end] is        's
    [M1End.m1_end]); the FINISH_STATE fin / dead states are M1Session's too.  The level-0 states are mine:
    - [m1_init0]: deflateInit2 done at level 0, no call yet;
    - [m1_open0]: the header is out, then non-final stored blocks [blks]; everything consumed is either in a block
      or in the window's pending tail [block_start, strstart) (SwWin's [WinInv]: the window is the last strstart
      bytes consumed); the writer is byte-aligned (every stored block ends with bi_windup);
    - [m1_closing0]: dst_tail's finish_started: the final stored block is out, FINISH_STATE, the trailer waits.
    At level 0 a stored block is its 5-byte header (ZReproL0.zr_stored_hdr) and its bytes, from a byte boundary. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut BwStream Trees Deflate DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require ZReproL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require D3Geom.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1ClsHR M1Tail.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Stored blocks at a byte boundary *)

Definition st_enc (last : Z) (dat : list Z) : list Z := ZReproL0.zr_stored_hdr last (zlen dat) ++ dat.

(** The non-final blocks, in order. *)
Definition st_body (blks : list (list Z)) : list Z := concat (map (st_enc 0) blks).

Definition st_blk_ok (dat : list Z) : Prop := zlen dat < 65536 /\ Forall (fun b => 0 <= b < 256) dat.

(** ** 2. The level-0 configuration *)

(** D3 (b) (g-residue,           ): every geometry deflateInit2 builds at level 0 (was gzio's alone: windowBits 15,
    memLevel 8).  windowBits 9..15 (8 is read as 9), memLevel 1..9, so pending_buf_size = 2^(memLevel+8) in
    512..131072 and sym_end = 3 * (2^(memLevel+6) - 1) <=      ; min_block = min(pending_buf_size - 5, w_size).
    Level 0 never hashes, so GeomOk2's hash bits are left free.  [m1_cfg0_of_init2] / [m1_cfg0_gzio] below build it. *)
Definition m1_cfg0 (g : DeflGeom) : Prop :=
  (exists hb, GeomOk2 g (dg_w_bits g) hb) /\ dg_level g = 0
  /\ 512 <= dg_pending_buf_size g <= 131072 /\ dg_sym_end g <= 98301
  /\ 9 <= dg_w_bits g <= 15.

Lemma cfg0_ws : forall g, m1_cfg0 g -> dg_w_size g = 2 ^ dg_w_bits g.
Proof. intros g ((hb & G) & _). exact (g2_ws _ _ _ G). Qed.

Lemma cfg0_ws_rng : forall g, m1_cfg0 g -> 512 <= dg_w_size g <= 32768.
Proof.
  intros g ((hb & G) & _). pose proof (go_ws_lo _ (g2_geom _ _ _ G)). pose proof (g2_u16 _ _ _ G). lia.
Qed.

Lemma cfg0_pbs : forall g, m1_cfg0 g -> 512 <= dg_pending_buf_size g <= 131072.
Proof. intros g (_ & _ & H & _). exact H. Qed.

Lemma cfg0_lvl : forall g, m1_cfg0 g -> dg_level g = 0.
Proof. intros g (_ & H & _). exact H. Qed.

Lemma cfg0_geom : forall g, m1_cfg0 g -> GeomOk g.
Proof. intros g ((hb & G) & _). exact (g2_geom _ _ _ G). Qed.

(** deflate_stored's min_block, [zmin (pending_buf_size - 5) w_size]: positive, at most w_size and at most
    pending_buf_size - 5. *)
Lemma cfg0_mb : forall g, m1_cfg0 g ->
  0 < zmin (dg_pending_buf_size g - 5) (dg_w_size g)
  /\ zmin (dg_pending_buf_size g - 5) (dg_w_size g) <= dg_w_size g
  /\ zmin (dg_pending_buf_size g - 5) (dg_w_size g) <= dg_pending_buf_size g - 5.
Proof.
  intros g H. pose proof (cfg0_ws_rng g H). pose proof (cfg0_pbs g H).
  unfold zmin. destruct (Z.ltb_spec (dg_w_size g) (dg_pending_buf_size g - 5)); lia.
Qed.

(** gzio's geometry (windowBits 15, memLevel 8) is one of them: the five conjuncts [m1_cfg0] had before D3 (b). *)
Lemma m1_cfg0_gzio : forall g, GeomOk2 g 15 15 -> dg_level g = 0 -> dg_pending_buf_size g = 65536 ->
  dg_sym_end g = 49149 -> dg_w_bits g = 15 -> m1_cfg0 g.
Proof.
  intros g G L P Y W. split; [exists 15; rewrite W; exact G|]. split; [exact L|]. lia.
Qed.

(** What deflateInit2 builds at level 0, at any arguments it accepts (DH's [dh_reach] reads this). *)
Lemma m1_cfg0_of_init2 : forall level wbits memLevel strategy g,
  defl_init2 level Z_DEFLATED wbits memLevel strategy = Some g -> zdefl_level level = 0 -> m1_cfg0 g.
Proof.
  intros level wbits memLevel strategy g E Hl.
  unfold defl_init2 in E. cbv zeta in E. rewrite Hl in E.
  destruct (defl_wrap wbits) as [[wrap wb]|]; [|discriminate E].
  destruct (defl_args_ok 0 Z_DEFLATED wb memLevel strategy wrap) eqn:Ea; [|discriminate E].
  injection E as <-.
  unfold defl_args_ok in Ea.
  repeat match type of Ea with (_ && _) = true => apply andb_prop in Ea; destruct Ea as [Ea ?] end.
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  set (wb' := if wb =? 8 then 9 else wb).
  assert (Hw : 9 <= wb' <= 15) by (unfold wb'; destruct (Z.eqb_spec wb 8); lia).
  assert (Hm : 1 <= memLevel <= 9) by lia.
  pose proof (D3Geom.d3_geom2 wrap 0 strategy wb' memLevel Hw Hm) as G.
  split; [exists (memLevel + 7); exact G|].
  split; [reflexivity|].
  assert (Hx : 2 ^ 7 <= 2 ^ (memLevel + 6) <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  change (2 ^ 7) with 128 in Hx. change (2 ^ 15) with 32768 in Hx.
  unfold defl_geom_wrap. cbn [dg_pending_buf_size dg_sym_end dg_w_bits].
  rewrite Z.shiftl_1_l. lia.
Qed.

(** ** 3. The level-0 session states *)

Definition m1_init0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  d_status t = (if 15 <? wbits then GZIP_STATE else INIT_STATE)
  /\ d_wrap t = m1_wrap wbits
  /\ fed = [] /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = [] /\ zs_out (d_strm t) = []
  /\ ts_bw (d_ts t) = mkBW [] 0 0
  /\ WinInv (d_cfg t) 0 (d_ls t) (d_strm t)
  /\ ls_blockstart (d_ls t) = 0 /\ ls_lookahead (d_ls t) = 0
  /\ CkInv (m1_wrap wbits) (d_strm t)
  /\ m1_cfg0 (d_cfg t)
  (* D1 r7: the window the framing keeps, which the zlib header's CINFO writes *)
  /\ dg_w_bits (d_cfg t) = m1_w wbits.

Definition m1_open0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr blks slid,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    (* the stream so far: the header and the non-final stored blocks, byte-aligned *)
    /\ zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)) = hdr ++ st_body blks
    /\ bw_valid (ts_bw (d_ts t)) = 0 /\ bw_buf (ts_bw (d_ts t)) = 0
    /\ Forall st_blk_ok blks
    (* what the blocks hold: everything consumed before the window's pending tail *)
    /\ concat blks = firstn (Z.to_nat (slid + ls_blockstart (d_ls t))) (zs_done (d_strm t))
    /\ WinInv (d_cfg t) slid (d_ls t) (d_strm t)
    /\ 0 <= ls_blockstart (d_ls t) <= ls_strstart (d_ls t) /\ ls_lookahead (d_ls t) = 0
    /\ CkInv (m1_wrap wbits) (d_strm t)
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg0 (d_cfg t).

Definition m1_closing0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr blks fin,
    m1_hdr_ok wbits hdr
    /\ d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits
    /\ zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)) = hdr ++ st_body blks ++ st_enc 1 fin
    /\ bw_valid (ts_bw (d_ts t)) = 0 /\ bw_buf (ts_bw (d_ts t)) = 0
    /\ Forall st_blk_ok (blks ++ [fin])
    /\ concat blks ++ fin = fed
    /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = fed
    /\ zs_totalin (d_strm t) = zlen fed /\ CkInv (m1_wrap wbits) (d_strm t)
    /\ m1_cfg0 (d_cfg t).

(** r1: in        's kit shape (init \/ open \/ closing \/ fin \/ dead), with level 0's open and closing states in
    the open slot, so the kit's FINISH_STATE keeps (fin, dead, and M1Session's closing, which a level-0 session never
    reaches) serve as they stand.  r2 (                 ): on        's [M1Tail.inv_ioc] at [C := m1_closing], the
    same predicate as M1Kit r1's [inv_io], which M1Kit r2 moved out. *)
Definition m1_opc0 (wbits : Z) (t : DSt) (fed : list Z) : Prop := m1_open0 wbits t fed \/ m1_closing0 wbits t fed.
Definition m1_inv0 : Z -> DSt -> list Z -> Prop := inv_ioc m1_init0 m1_opc0 m1_closing.

(** ** 4. The three obligations and the face *)

Definition M1_start0 : Prop := sess_start_cls m1_inv0 m1_l0_b true.
Definition M1_keep0 : Prop := sess_keep m1_op m1_inv0 m1_ended.

Theorem m1_face_l0_of : M1_start0 -> M1_keep0 -> M1_end -> M1_face_L0.
Proof. exact (sess_face_cls m1_op m1_inv0 m1_ended m1_l0_b true). Qed.
