(** * J2M1.M1L0Step — one trip of deflate_stored's copy loop at level 0, between calls (pc-inflate,           )

    [dl_inv]: the loop's invariant.  The window and strstart are the loop entry's (the loop never touches them; only
    block_start moves), so the window is stated against the entry's stream [st0] (SwWin's [WinInv]); the bytes the
    loop has copied straight from the input since then are [copied], and they are all in blocks already.
    [dst_step_l0]: a trip either breaks with the state unchanged, or writes ONE stored block (its 5-byte header,
    then the window's pending bytes, then input bytes) and keeps [dl_inv], or (Z_FINISH, everything taken) writes
    the final block ([dl_fin]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require ZReproL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Trail M1Init M1L0Session M1L0Dec
  M1L0Frame.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Small facts *)

Lemma zmin_min : forall a b, zmin a b = Z.min a b.
Proof. intros a b. unfold zmin. destruct (Z.ltb_spec b a); lia. Qed.

Lemma zlen_nil0 : forall (l : list Z), zlen l = 0 -> l = [].
Proof. intros [|x l] H; [reflexivity|]. unfold zlen in H. cbn [length] in H. lia. Qed.

Lemma zlen_app0 : forall (a b : list Z), zlen (a ++ b) = zlen a + zlen b.
Proof. intros a b. unfold zlen. rewrite length_app. lia. Qed.

Lemma bwf0 : forall b, bw_valid b = 0 -> bw_flush b = b.
Proof. intros b H. unfold bw_flush. rewrite H. reflexivity. Qed.

(** A drain with room for the whole queue moves all of it. *)
Lemma fp_all : forall s, bw_valid (ts_bw (d_ts s)) = 0 ->
  zlen (bw_out (ts_bw (d_ts s))) <= zs_availout (d_strm s) ->
  zs_out (d_strm (flush_pending s)) = zs_out (d_strm s) ++ bw_out (ts_bw (d_ts s))
  /\ bw_out (ts_bw (d_ts (flush_pending s))) = []
  /\ zs_availout (d_strm (flush_pending s)) = zs_availout (d_strm s) - zlen (bw_out (ts_bw (d_ts s))).
Proof.
  intros s Hv Hle. unfold flush_pending, tr_flush_bits. cbv zeta.
  rewrite (bwf0 _ Hv). cbn [ts_bw set_bw].
  destruct (Z.ltb_spec (zs_availout (d_strm s)) (zlen (bw_out (ts_bw (d_ts s))))) as [Hlt|_]; [lia|].
  destruct (Z.eqb_spec (zlen (bw_out (ts_bw (d_ts s)))) 0) as [E0|E0].
  - pose proof (zlen_nil0 _ E0) as En.
    cbn [d_strm d_ts setD_ts set_bw ts_bw]. rewrite En, app_nil_r.
    split; [reflexivity|]. split; [reflexivity|]. change (zlen (@nil Z)) with 0. lia.
  - cbn [d_strm d_ts setD_ts setD_strm set_bw ts_bw bw_out zs_out zs_availout setZ_out setZ_availout setZ_totalout].
    assert (Hn : (Z.to_nat (zlen (bw_out (ts_bw (d_ts s)))) = length (bw_out (ts_bw (d_ts s))))%nat)
      by (unfold zlen; lia).
    rewrite Hn, firstn_all, skipn_all. split; [reflexivity|]. split; reflexivity.
Qed.

(** The window facts survive a move of block_start. *)
Lemma wininv_bs : forall g slid l st x, WinInv g slid l st -> WinInv g slid (setL_blockstart x l) st.
Proof. intros g slid l st x [A B C D E F G H I J]. constructor; assumption. Qed.

(** The 5-byte header of a dst_step block: tr_stored_block of nothing, then patch_len4 writes LEN / NLEN. *)
Lemma st_hdr5 : forall last s len0, bw_out (ts_bw s) = [] -> bw_valid (ts_bw s) = 0 -> bw_buf (ts_bw s) = 0 ->
  (last = 0 \/ last = 1) ->
  patch_len4 len0 (bw_out (ts_bw (tr_stored_block [] 0 last s))) = ZReproL0.zr_stored_hdr last len0
  /\ bw_valid (ts_bw (tr_stored_block [] 0 last s)) = 0 /\ bw_buf (ts_bw (tr_stored_block [] 0 last s)) = 0.
Proof.
  intros last s len0 Hq Hv Hb Hl.
  assert (Hok : st_blk_ok []) by (split; [change (zlen (@nil Z)) with 0; lia | constructor]).
  change 0 with (zlen (@nil Z)) at 1.
  destruct (tr_stored_emit [] last s Hv Hb Hl Hok) as (E & V & B).
  split; [|split; assumption].
  rewrite E, Hq. unfold st_enc, ZReproL0.zr_stored_hdr, patch_len4. cbn. reflexivity.
Qed.

(** ** 2. The loop's invariant *)

Record dl_inv (wbits : Z) (fed : list Z) (st0 : ZStrm) (hdr : list Z) (slid : Z) (blks : list (list Z))
               (t : DSt) : Prop := mkDl {
  dl_hdr : m1_hdr_ok wbits hdr;
  dl_st  : d_status t = BUSY_STATE;
  dl_wr  : d_wrap t = m1_wrap wbits;
  dl_cfg : m1_cfg0 (d_cfg t);
  dl_out : zs_out (d_strm t) = hdr ++ st_body blks;
  dl_q   : bw_out (ts_bw (d_ts t)) = [];
  dl_v   : bw_valid (ts_bw (d_ts t)) = 0;
  dl_b   : bw_buf (ts_bw (d_ts t)) = 0;
  dl_ok  : Forall st_blk_ok blks;
  dl_win : WinInv (d_cfg t) slid (d_ls t) st0;
  dl_cp  : exists copied, zs_done (d_strm t) = zs_done st0 ++ copied
             /\ concat blks = firstn (Z.to_nat (slid + ls_blockstart (d_ls t))) (zs_done st0) ++ copied
             /\ (copied = [] \/ ls_blockstart (d_ls t) = ls_strstart (d_ls t));
  dl_bs  : 0 <= ls_blockstart (d_ls t) <= ls_strstart (d_ls t);
  dl_la  : ls_lookahead (d_ls t) = 0;
  dl_tin : zs_totalin (d_strm t) = zlen (zs_done (d_strm t));
  dl_db  : Forall (fun b => 0 <= b < 256) (zs_done (d_strm t));
  dl_ib  : Forall (fun b => 0 <= b < 256) (zs_in (d_strm t));
  dl_ck  : CkInv (m1_wrap wbits) (d_strm t);
  dl_fed : zs_done (d_strm t) ++ zs_in (d_strm t) = fed;
  dl_ao  : 0 <= zs_availout (d_strm t)
}.

(** The final block is out: everything fed is in a block. *)
Record dl_fin (wbits : Z) (fed : list Z) (hdr : list Z) (blks : list (list Z)) (fin : list Z) (t : DSt)
  : Prop := mkDf {
  df_hdr : m1_hdr_ok wbits hdr;
  df_st  : d_status t = BUSY_STATE;
  df_wr  : d_wrap t = m1_wrap wbits;
  df_cfg : m1_cfg0 (d_cfg t);
  df_out : zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)) = hdr ++ st_body blks ++ st_enc 1 fin;
  df_v   : bw_valid (ts_bw (d_ts t)) = 0;
  df_b   : bw_buf (ts_bw (d_ts t)) = 0;
  df_ok  : Forall st_blk_ok (blks ++ [fin]);
  df_cat : concat blks ++ fin = fed;
  df_la  : ls_lookahead (d_ls t) = 0;
  df_in  : zs_in (d_strm t) = [];
  df_dn  : zs_done (d_strm t) = fed;
  df_tin : zs_totalin (d_strm t) = zlen fed;
  df_ck  : CkInv (m1_wrap wbits) (d_strm t)
}.

Lemma st_body_app1 : forall blks b, st_body (blks ++ [b]) = st_body blks ++ st_enc 0 b.
Proof. intros blks b. unfold st_body. rewrite map_app, concat_app. cbn [map concat]. rewrite app_nil_r. reflexivity. Qed.
