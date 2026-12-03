(** * J2M2.M2L0Step — deflate_stored's copy loop at level 0 over M2's item chain: the stored block at ANY writer
      alignment, and the loop's invariant (pc-inflate,           , J2-M2 level 0)

    M1 level 0's [dl_inv] (J2M1.M1L0Step) read the output as bytes from an aligned writer.  Here:
    - [st_hdr_len]: dst_step's dummy header [tr_stored_block [] 0 last] at a writer holding [v < 8] bits (queue
      drained) is [(v + 42) >> 3] bytes, zlib's [have];
    - [st_patch_bridge]: patching its LEN / NLEN ([patch_len4]) and appending the data is exactly
      [tr_stored_block d (zlen d) last] at the same writer (so M2Ledger's [bw_storedD] / M2L0Session's [bw_storedF]);
    - [chain_snoc_blk] / [chain_fin_blk]: a fully drained block extends the item chain by [SStoredD d] (or ends it
      with the final block);
    - [dl2_inv] / [dl2_fin]: the loop's invariant and its final-block exit, over the items before the call [its0]
      (tiling [0, p0)) and the call's blocks [blks];
    - [tile_blks]: the call's blocks as item tiles.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require G3Stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1L0Session M1L0Dec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2L0Session M2L0View.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The stored block at any alignment *)

Lemma wf_range : forall b, bw_wf b -> 0 <= bw_valid b <= 16.
Proof. intros b (H & _). change Buf_size with 16 in H. exact H. Qed.

Lemma st_hdr_len : forall last ts, bw_out (ts_bw ts) = [] -> 0 <= bw_valid (ts_bw ts) <= 16 ->
  zlen (bw_out (ts_bw (tr_stored_block [] 0 last ts))) = Z.shiftr (bw_valid (ts_bw ts) + 42) 3.
Proof.
  intros last ts Hq Hv.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  unfold tr_stored_block, set_bw. cbn [ts_bw].
  unfold bw_windup, bw_send_bits. cbv zeta. unfold bw_put_short, bw_put_byte. change Buf_size with 16.
  destruct (Z.ltb_spec (16 - 3) (bw_valid (ts_bw ts))) as [C|C].
  { cbn [bw_out bw_valid bw_buf]. rewrite Hq.
    destruct (Z.ltb_spec 8 (bw_valid (ts_bw ts) + 3 - 16)) as [C8|C8]; [lia|].
    destruct (Z.ltb_spec 0 (bw_valid (ts_bw ts) + 3 - 16)) as [_|C0]; [|lia].
    cbn [bw_out map]. rewrite ?app_nil_r. unfold zlen. rewrite !length_app. cbn [length].
    Z.div_mod_to_equations. lia. }
  cbn [bw_out bw_valid bw_buf]. rewrite Hq.
  destruct (Z.ltb_spec 8 (bw_valid (ts_bw ts) + 3)) as [C8|C8].
  - cbn [bw_out map]. rewrite ?app_nil_r. unfold zlen. rewrite !length_app. cbn [length].
    Z.div_mod_to_equations. lia.
  - destruct (Z.ltb_spec 0 (bw_valid (ts_bw ts) + 3)) as [_|C0]; [|lia].
    cbn [bw_out map]. rewrite ?app_nil_r. unfold zlen. rewrite !length_app. cbn [length].
    Z.div_mod_to_equations. lia.
Qed.

Lemma st_hdr_vb : forall x n last ts,
  bw_valid (ts_bw (tr_stored_block x n last ts)) = 0 /\ bw_buf (ts_bw (tr_stored_block x n last ts)) = 0.
Proof. intros x n last ts. split; reflexivity. Qed.

Lemma patch_len4_app : forall len (X : list Z) a b c e,
  patch_len4 len (X ++ [a; b; c; e])
  = X ++ [u8 len; u8 (Z.shiftr len 8); u8 (Z.lnot len); u8 (Z.shiftr (u32 (Z.lnot len)) 8)].
Proof.
  intros len X a b c e. unfold patch_len4. rewrite length_app. cbn [length].
  replace (length X + 4 - 4)%nat with (length X) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

Lemma st_patch_bridge : forall last ts d, st_blk_ok d ->
  patch_len4 (zlen d) (bw_out (ts_bw (tr_stored_block [] 0 last ts))) ++ d
  = bw_out (ts_bw (tr_stored_block d (zlen d) last ts)).
Proof.
  intros last ts d [Hn Hby].
  assert (Hz : 0 <= zlen d) by (unfold zlen; lia).
  set (W := bw_windup (bw_send_bits (Z.shiftl STORED_BLOCK 1 + last) 3 (ts_bw ts))).
  assert (E1 : bw_out (ts_bw (tr_stored_block [] 0 last ts))
               = bw_out W ++ [u8 0; u8 (Z.shiftr (u16 0) 8); u8 (u16 (- 0 - 1));
                              u8 (Z.shiftr (u16 (u16 (- 0 - 1))) 8)]).
  { unfold tr_stored_block, set_bw. cbv zeta. cbn [ts_bw]. fold W.
    unfold bw_put_short, bw_put_byte. cbn [bw_out map]. rewrite app_nil_r, <- !app_assoc. reflexivity. }
  assert (E2 : bw_out (ts_bw (tr_stored_block d (zlen d) last ts))
               = bw_out W ++ [u8 (zlen d); u8 (Z.shiftr (u16 (zlen d)) 8); u8 (u16 (- zlen d - 1));
                              u8 (Z.shiftr (u16 (u16 (- zlen d - 1))) 8)] ++ d).
  { unfold tr_stored_block, set_bw. cbv zeta. cbn [ts_bw]. fold W.
    unfold bw_put_short, bw_put_byte. cbn [bw_out]. rewrite (G3Stored.map_u8_id d Hby), <- !app_assoc.
    reflexivity. }
  rewrite E1, E2, patch_len4_app, (stored_len_bytes (zlen d)) by lia. rewrite <- app_assoc. reflexivity.
Qed.

(** The block of [last] (0 = M2Ledger's [SStoredD], 1 = the final block). *)
Lemma bw_storedD_tr : forall d ts, bw_storedD d (ts_bw ts) = ts_bw (tr_stored_block d (zlen d) 0 ts).
Proof. reflexivity. Qed.

Lemma bw_storedF_tr : forall d ts, bw_storedF d (ts_bw ts) = ts_bw (tr_stored_block d (zlen d) 1 ts).
Proof. reflexivity. Qed.

(** ** 2. A drained block on the item chain *)

Lemma bwo_eq_flat : forall b out, bw_valid b = 0 -> bwo_eq b out (mkBW [] 0 0) (out ++ bw_out b).
Proof.
  intros b out Hv. split; [|split].
  - unfold bw_stream. rewrite Hv. cbn [bw_out bw_valid bw_buf]. rewrite !zwrite_0, bytes_bits_app.
    cbn [bytes_bits]. rewrite !app_nil_r. reflexivity.
  - intros _. unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia.
  - intros H. cbn [bw_out]. rewrite app_nil_r. exact H.
Qed.

Lemma chain_snoc_blk : forall X hdr ts out d, st_blk_ok d ->
  EvChainI X (mkBW hdr 0 0) [] (ts_bw ts) out ->
  EvChainI (X ++ [SStoredD d]) (mkBW hdr 0 0) [] (mkBW [] 0 0)
           (out ++ bw_out (ts_bw (tr_stored_block d (zlen d) 0 ts))).
Proof.
  intros X hdr ts out d [Hn Hby] H.
  apply (EvChainI_app X [SStoredD d] _ _ _ _ _ _ H).
  cbn [EvChainI]. refine (conj Hn (conj Hby _)). exists (ts_bw ts), out.
  split; [apply bwo_eq_refl|].
  rewrite bw_storedD_tr. apply bwo_eq_flat. exact (proj1 (st_hdr_vb d (zlen d) 0 ts)).
Qed.

Lemma chain_fin_blk : forall ts out d,
  bwo_eq (bw_storedF d (ts_bw ts)) out (mkBW [] 0 0) (out ++ bw_out (ts_bw (tr_stored_block d (zlen d) 1 ts))).
Proof.
  intros ts out d. rewrite bw_storedF_tr. apply bwo_eq_flat. exact (proj1 (st_hdr_vb d (zlen d) 1 ts)).
Qed.

(** ** 3. The loop's invariant *)

Record dl2_inv (wbits : Z) (fed : list Z) (st0 : ZStrm) (t0 : DSt) (hdr : list Z) (its0 : list SItem) (p0 : Z)
               (slid : Z) (blks : list (list Z)) (t : DSt) : Prop := mkDl2 {
  d2_hdr : m1_hdr_ok wbits hdr;
  d2_st  : d_status t = BUSY_STATE;
  d2_wr  : d_wrap t = m1_wrap wbits;
  d2_cfg : m1_cfg0 (d_cfg t);
  d2_ch  : EvChainI (its0 ++ map SStoredD blks) (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t));
  d2_q   : bw_out (ts_bw (d_ts t)) = [];
  d2_v   : bw_wf (ts_bw (d_ts t));
  d2_ok  : Forall st_blk_ok blks;
  d2_win : WinInv (d_cfg t) slid (d_ls t) st0;
  d2_cp  : exists copied, zs_done (d_strm t) = zs_done st0 ++ copied
             /\ firstn (Z.to_nat p0) (zs_done st0) ++ concat blks
                = firstn (Z.to_nat (slid + ls_blockstart (d_ls t))) (zs_done st0) ++ copied
             /\ (copied = [] \/ ls_blockstart (d_ls t) = ls_strstart (d_ls t));
  d2_p0  : 0 <= p0 <= slid + ls_blockstart (d_ls t);
  d2_bs  : 0 <= ls_blockstart (d_ls t) <= ls_strstart (d_ls t);
  d2_la  : ls_lookahead (d_ls t) = 0;
  d2_tin : zs_totalin (d_strm t) = zlen (zs_done (d_strm t));
  d2_db  : Forall (fun b => 0 <= b < 256) (zs_done (d_strm t));
  d2_ib  : Forall (fun b => 0 <= b < 256) (zs_in (d_strm t));
  d2_ck  : CkInv (m1_wrap wbits) (d_strm t);
  d2_fed : zs_done (d_strm t) ++ zs_in (d_strm t) = fed;
  d2_ao  : 0 <= zs_availout (d_strm t);
  (* what the loop never moves, against the call's start state *)
  d2_ls  : d_ls t = setL_blockstart (ls_blockstart (d_ls t)) (d_ls t0);
  d2_ts  : ts_same (d_ts t0) (d_ts t);
  d2_mt  : ts_matches (d_ts t) = ts_matches (d_ts t0);
  d2_cf  : d_cfg t = d_cfg t0
}.

(** The final block is out: everything fed is in [its0]'s span, the call's blocks, or [fin]. *)
Record dl2_fin (wbits : Z) (fed : list Z) (st0 : ZStrm) (t0 : DSt) (hdr : list Z) (its0 : list SItem) (p0 : Z)
               (blks : list (list Z)) (fin : list Z) (t : DSt) : Prop := mkDf2 {
  f2_hdr : m1_hdr_ok wbits hdr;
  f2_st  : d_status t = BUSY_STATE;
  f2_wr  : d_wrap t = m1_wrap wbits;
  f2_cfg : m1_cfg0 (d_cfg t);
  f2_ch  : exists b0 o0, EvChainI (its0 ++ map SStoredD blks) (mkBW hdr 0 0) [] b0 o0
             /\ bwo_eq (bw_storedF fin b0) o0 (ts_bw (d_ts t)) (zs_out (d_strm t));
  f2_v   : bw_valid (ts_bw (d_ts t)) = 0;
  f2_ok  : Forall st_blk_ok (blks ++ [fin]);
  f2_cat : firstn (Z.to_nat p0) (zs_done st0) ++ concat blks ++ fin = fed;
  f2_la  : ls_lookahead (d_ls t) = 0;
  f2_in  : zs_in (d_strm t) = [];
  f2_dn  : zs_done (d_strm t) = fed;
  f2_tin : zs_totalin (d_strm t) = zlen fed;
  f2_ck  : CkInv (m1_wrap wbits) (d_strm t);
  f2_cf  : d_cfg t = d_cfg t0
}.

Lemma setL_blockstart_blockstart : forall a b l, setL_blockstart a (setL_blockstart b l) = setL_blockstart a l.
Proof. intros a b []. reflexivity. Qed.

(** ** 4. The call's blocks as tiles *)

Lemma firstn_firstn_le : forall (l : list Z) n m, (n <= m)%nat -> firstn n (firstn m l) = firstn n l.
Proof. intros l n m H. rewrite firstn_firstn. f_equal. lia. Qed.

Lemma tile_blks : forall (D : list Z) blks p, 0 <= p <= zlen D -> Forall st_blk_ok blks ->
  firstn (Z.to_nat p) D ++ concat blks = firstn (Z.to_nat (p + zlen (concat blks))) D ->
  ItTile D (map SStoredD blks) p (p + zlen (concat blks)).
Proof.
  intros D blks. induction blks as [|d r IH]; intros p Hp Hok E.
  - cbn [map ItTile concat]. change (zlen (@nil Z)) with 0. lia.
  - cbn [map ItTile concat] in *.
    assert (Hd0 : 0 <= zlen d) by (unfold zlen; lia).
    assert (Hr0 : 0 <= zlen (concat r)) by (unfold zlen; lia).
    assert (Ezl : zlen (d ++ concat r) = zlen d + zlen (concat r)) by (unfold zlen; rewrite length_app; lia).
    rewrite Ezl in E |- *.
    (* the lengths: everything fits in D *)
    assert (Hfit : p + zlen d + zlen (concat r) <= zlen D).
    { assert (L := f_equal (@length Z) E). rewrite length_app, !length_firstn, length_app in L.
      unfold zlen in *. lia. }
    assert (E1 : firstn (Z.to_nat p) D ++ d = firstn (Z.to_nat (p + zlen d)) D).
    { assert (L := f_equal (firstn (Z.to_nat (p + zlen d))) E).
      rewrite firstn_firstn_le in L by lia.
      rewrite firstn_app in L. rewrite length_firstn in L.
      replace (Z.to_nat (p + zlen d) - Nat.min (Z.to_nat p) (length D))%nat with (length d) in L
        by (unfold zlen in *; lia).
      rewrite firstn_app, firstn_all, Nat.sub_diag in L. cbn [firstn] in L. rewrite app_nil_r in L.
      rewrite firstn_all2 in L by (rewrite length_firstn; unfold zlen in *; lia).
      exact L. }
    split; [split; [lia | exact E1]|].
    replace (p + (zlen d + zlen (concat r))) with ((p + zlen d) + zlen (concat r)) by lia.
    apply IH; [lia | exact (Forall_inv_tail Hok) |].
    rewrite <- E1, <- app_assoc. rewrite E. f_equal. lia.
Qed.
