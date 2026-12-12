(*         (J2-M1,           ): the first call, M1Session r5. deflate_body in INIT_STATE (zlib) or GZIP_STATE (gzip)
   writes the header into the queue (2 bytes: CMF/FLG at level lv, window 15, no dictionary; or 10 bytes with XFL 0 / 2
   / 4), sets BUSY_STATE and drains; the state after the drain is open with no events and the header as the stream
   ([hdr_open]). The header bytes satisfy m1_hdr_ok at every level 1-9 (checked per level). *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees
  plain_halts.Spec.PngModel.StreamPos plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold plain_halts.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.DeclIface plain_halts.ZRepro plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwLm plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwDrain
  plain_halts.G3DynA plain_halts.G3DynB plain_halts.G3Event plain_halts.G5Body plain_halts.ZREmitShell plain_halts.ZREmitBody plain_halts.ZREmitBytes plain_halts.Gap7Strict plain_halts.ZRStrictSupply
  plain_halts.ZRTreeState plain_halts.ZREvSnap plain_halts.DfArm plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session ubsan_agrees.J2M1.M1Fold ubsan_agrees.J2M1.M1Frame ubsan_agrees.J2M1.M1Trail plain_halts.J2M1.M1Status.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. deflate_body before the header *)

Lemma body_init_z : forall flush s, d_status s = INIT_STATE -> d_wrap s = 1 ->
  deflate_body flush s =
  (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (zlib_header s)))))) 0)
   then DfRet Z_OK (setD_lastflush (-1) (flush_pending (zlib_header s)))
   else deflate_run flush (flush_pending (zlib_header s))).
Proof.
  intros flush s H Hw. unfold deflate_body. cbv zeta. rewrite H, Hw.
  change (Z.eqb INIT_STATE FINISH_STATE) with false. change (Z.eqb INIT_STATE INIT_STATE) with true.
  change (Z.eqb 1 0) with false. cbn [andb]. cbv iota. rewrite H.
  change (Z.eqb INIT_STATE INIT_STATE) with true. cbv iota. reflexivity.
Qed.

Lemma body_init_g : forall flush s, d_status s = GZIP_STATE -> d_wrap s = 2 ->
  deflate_body flush s =
  (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (gzip_header s)))))) 0)
   then DfRet Z_OK (setD_lastflush (-1) (flush_pending (gzip_header s)))
   else deflate_run flush (flush_pending (gzip_header s))).
Proof.
  intros flush s H Hw. unfold deflate_body. cbv zeta. rewrite H, Hw.
  change (Z.eqb GZIP_STATE FINISH_STATE) with false. change (Z.eqb GZIP_STATE INIT_STATE) with false.
  cbn [andb]. cbv iota. rewrite H.
  change (Z.eqb GZIP_STATE INIT_STATE) with false. change (Z.eqb GZIP_STATE GZIP_STATE) with true.
  cbv iota. reflexivity.
Qed.

(** D1 r7 (mmap-port,           ): raw (wrap 0) writes no header; INIT_STATE becomes BUSY_STATE and the run starts *)
Lemma body_init_r : forall flush s, d_status s = INIT_STATE -> d_wrap s = 0 ->
  deflate_body flush s = deflate_run flush (setD_status BUSY_STATE s).
Proof.
  intros flush s H Hw. unfold deflate_body. cbv zeta. rewrite H, Hw.
  change (Z.eqb INIT_STATE FINISH_STATE) with false. change (Z.eqb INIT_STATE INIT_STATE) with true.
  change (Z.eqb 0 0) with true. cbn [andb]. cbv iota.
  change (d_status (setD_status BUSY_STATE s)) with BUSY_STATE.
  change (Z.eqb BUSY_STATE INIT_STATE) with false. change (Z.eqb BUSY_STATE GZIP_STATE) with false.
  cbv iota. reflexivity.
Qed.

(** D1 r7: draining an empty, byte-aligned queue changes nothing *)
Lemma flush_pending_nop : forall s, ts_bw (d_ts s) = mkBW [] 0 0 -> 0 <= zs_availout (d_strm s) ->
  flush_pending s = s.
Proof.
  intros s H Ha. unfold flush_pending, tr_flush_bits. rewrite H.
  change (bw_flush (mkBW [] 0 0)) with (mkBW [] 0 0). cbv zeta.
  change (bw_out (ts_bw (set_bw (mkBW [] 0 0) (d_ts s)))) with (@nil Z). change (zlen (@nil Z)) with 0.
  destruct (Z.ltb_spec (zs_availout (d_strm s)) 0) as [C|_]; [lia|].
  change (Z.eqb 0 0) with true. cbv iota.
  destruct s as [cfg st lf wr ts ls strm]. cbn [d_ts] in H |- *.
  destruct ts. simpl in H. subst. reflexivity.
Qed.

(** ** 2. The open state after the header's drain *)

Lemma fp_bw0 : forall s, bw_valid (ts_bw (d_ts s)) = 0 ->
  bw_buf (ts_bw (d_ts (flush_pending s))) = bw_buf (ts_bw (d_ts s)).
Proof.
  intros s Hv. unfold flush_pending, tr_flush_bits. cbv zeta. rewrite (bw_flush_valid0 _ Hv).
  destruct (Z.eqb _ 0); reflexivity.
Qed.

Lemma hdr_open : forall wbits s1 hdr,
  m1_hdr_ok wbits hdr -> d_status s1 = BUSY_STATE -> d_wrap s1 = m1_wrap wbits ->
  zs_out (d_strm s1) = [] -> ts_bw (d_ts s1) = mkBW hdr 0 0 -> zs_done (d_strm s1) = [] ->
  DsInv (d_cfg s1) (m1_wrap wbits) 0 (fun _ => False) [] s1 -> m1_cfg_ok (d_cfg s1) -> m1_side (d_cfg s1) [] s1 ->
  dg_max_dist (d_cfg s1) <= 2 ^ m1_w wbits ->
  m1_open wbits (flush_pending s1) (zs_in (d_strm s1)).
Proof.
  intros wbits s1 hdr Hh Hst Hw Hout Hbw Hdn HI Hcfg Hside Hbnd.
  destruct (flush_pending_frame s1) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  assert (Hv1 : bw_valid (ts_bw (d_ts s1)) = 0) by (rewrite Hbw; reflexivity).
  destruct (flush_pending_cat s1 Hv1) as (Ecat & Hv2).
  pose proof (fp_bw0 s1 Hv1) as Hb2. rewrite Hbw in Hb2. cbn [bw_buf] in Hb2.
  rewrite Hbw, Hout in Ecat. cbn [bw_out app] in Ecat.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hss.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hla.
  pose proof (wi_done _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hd. rewrite Hdn in Hd. change (zlen (@nil Z)) with 0 in Hd.
  pose proof (di_bb0 _ _ _ _ _ _ HI) as Hbb0. pose proof (di_bble _ _ _ _ _ _ HI) as Hbble.
  pose proof (di_ma _ _ _ _ _ _ HI) as Hma.
  exists hdr, [], 0, (fun _ => False), [].
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg; exact (m1_evs_nil _ _ _ Hbnd)|]. split; [constructor|].
  split.
  { cbn [EvChainS]. split.
    - unfold bw_stream. rewrite Hv2. cbn [bw_valid bw_buf bw_out]. rewrite !zwrite_0, !app_nil_r.
      rewrite <- bytes_bits_app, Ecat. reflexivity.
    - split.
      + intros _. unfold bw_wf. rewrite Hv2, Hb2. change Buf_size with 16. change (2 ^ 0) with 1. lia.
      + intros Hb. rewrite Ecat. exact Hb. }
  split; [cbn [EvTile]; rewrite Els; destruct Hma as [E|E]; lia|].
  split; [rewrite Ecfg; exact (dsinv_flush_pending _ _ _ _ _ _ HI)|].
  split; [rewrite Edone, Ein, Hdn; reflexivity|].
  split; [rewrite Ecfg; exact Hcfg | rewrite Ecfg; exact (side_flush_pending _ _ _ Hside)].
Qed.
