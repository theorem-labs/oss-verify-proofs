(*         (J2-M1,           ): closing to fin, M1Session r4. A closing state's trailer call gives a fin state: the
   header, M1Fold's strictly decoding body, and the trailer (the zlib adler from CkInv, or the gzip crc from CkInv and
   isize from total_in); Z_STREAM_END comes with an empty queue, so that fin state is ended. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitFace.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1Trail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame D4bCb D4bSyms.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma land255_range : forall x, 0 <= Z.land x 255 < 256.
Proof. intros x. rewrite <- u8_land. apply u8_range. Qed.

Lemma be32_bytes : forall v, Forall (fun b => 0 <= b < 256) (be32 v).
Proof. intros v. unfold be32. repeat constructor; apply u8_range. Qed.

Lemma le32_bytes : forall v, Forall (fun b => 0 <= b < 256) (zr_le32 v).
Proof. intros v. unfold zr_le32. repeat constructor; apply land255_range. Qed.

Lemma m1_hdr_bytes : forall wbits hdr, m1_hdr_ok wbits hdr -> Forall (fun b => 0 <= b < 256) hdr.
Proof.
  intros wbits hdr [(_ & b0 & b1 & -> & _ & Hb0 & Hb1 & _) | [(_ & xfl & Hx & ->) | (_ & ->)]].
  - repeat constructor; lia.
  - destruct Hx as [-> | [-> | ->]]; repeat constructor; unfold OS_CODE; lia.
  - constructor.
Qed.

(** D1 r7 (mmap-port,           ): a drain that leaves room empties the queue (M2L0Keep's [fp_drained_any], copied
    down here for M1's tails).  Raw answers Z_STREAM_END right at FinishDone, where no trailer drains the queue, so its
    ended state reads the final flush's own drain ([evchain_fin_drained]). *)
Lemma fp_drained0 : forall s, 0 <= zs_availout (d_strm s) ->
  zs_availout (d_strm (flush_pending s)) <> 0 -> bw_out (ts_bw (d_ts (flush_pending s))) = [].
Proof.
  intros s Ha Hne. revert Hne. unfold flush_pending. cbv zeta.
  set (pd := bw_out (ts_bw (tr_flush_bits (d_ts s)))).
  destruct (Z.ltb_spec (zs_availout (d_strm s)) (zlen pd)) as [Hlt|Hge].
  - destruct (Z.eqb_spec (zs_availout (d_strm s)) 0) as [E0|E0].
    + intros Hne. exfalso. apply Hne. cbn [d_strm setD_ts]. exact E0.
    + cbn [d_strm d_ts setD_ts setD_strm zs_availout setZ_out setZ_availout setZ_totalout]. intros Hne. exfalso.
      apply Hne. lia.
  - destruct (Z.eqb_spec (zlen pd) 0) as [E0|E0].
    + intros _. cbn [d_ts setD_ts]. fold pd. unfold zlen in E0. destruct pd; [reflexivity | cbn [length] in E0; lia].
    + intros _. cbn [d_ts setD_ts setD_strm ts_bw set_bw bw_out]. apply skipn_all2. unfold zlen in *. lia.
Qed.

Lemma fbo_drained : forall l s, 0 <= zs_availout (d_strm s) ->
  zs_availout (d_strm (flush_block_only l s)) <> 0 -> bw_out (ts_bw (d_ts (flush_block_only l s))) = [].
Proof.
  intros l s Ha. unfold flush_block_only. cbv zeta.
  match goal with |- context [flush_pending ?X] => set (s2 := X) end.
  apply fp_drained0.
  unfold s2. cbn [d_cfg d_ts d_ls d_strm setD_ts setD_ls setD_strm setZ_datatype zs_availout]. exact Ha.
Qed.

Lemma evchain_fin_drained : forall evs0 evf bw out avo bw' out' avo',
  EvChain (evs0 ++ [evf]) bw out avo bw' out' avo' -> 0 <= avo -> 1 <= avo' -> bw_out bw' = [].
Proof.
  intros evs0 evf bw out avo bw' out' avo' HC Ha Hav.
  pose proof (evchain_snapshots_avo _ _ _ _ _ _ _ Ha HC) as HA.
  pose proof (proj1 (Forall_forall _ _) HA evf ltac:(apply in_or_app; right; left; reflexivity)) as Haf.
  destruct (evchain_snoc_last _ _ _ _ _ _ _ _ HC) as (Ebw & _ & Eav).
  rewrite Ebw. apply fbo_drained; [exact Haf | rewrite <- Eav; lia].
Qed.

(** D1b (mmap-port): every session event's tokens pass J1's symbol check at the stream's window: the event is
    within its configuration's distance (D2), which is the session's (dg_frame), which m1_evs_ok bounds. *)
Lemma dg_frame_maxd_m1 : forall g g', DeflateParams.dg_frame g g' -> dg_max_dist g' = dg_max_dist g.
Proof. intros g g' F. destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F15). exact F15. Qed.

Lemma m1_evs_toksw : forall wbits g done evs, m1_evs_ok wbits g done evs ->
  Forall (fun e => D4bSyms.ToksWin (2 ^ m1_w wbits) (fe_toks e)) evs.
Proof.
  intros wbits g done evs (Hb & H). eapply Forall_impl; [|exact H].
  intros ev (_ & F & _ & _ & _ & Hw).
  unfold D4bSyms.ToksWin.
  apply (D4bCb.syms_within_toks _ (dg_max_dist (d_cfg (fe_s ev)))); [| apply Z.pow_nonneg; lia | exact Hw].
  rewrite (dg_frame_maxd_m1 _ _ F). exact Hb.
Qed.

(** D1 r7: zlib at every window and gzip at every window ([0 <= wbits]; raw writes no trailer, [m1_closing_raw_fin]) *)
Theorem m1_trailer_fin : forall wbits t fed c t2,
  m1_wb_ok wbits -> 0 <= wbits -> m1_closing wbits t fed -> deflate_trailer t = DfRet c t2 ->
  m1_fin wbits t2 fed /\ (c = Z_STREAM_END -> m1_ended wbits t2 fed).
Proof.
  intros wbits t fed c t2 Hw Hnn Hc Htr.
  destruct Hc as (hdr & evs0 & evf & Hh & Hst & Hwr & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & Hl1 & HC & HT & Hv0
                  & Hfb).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (D4bSyms.m1_fold_blocks_ok_w (2 ^ m1_w wbits) (m1_wrap wbits) fed evs0 evf hdr (ts_bw (d_ts t))
              (zs_out (d_strm t)) (m1_evs_toksw _ _ _ _ Hev)
              (m1_evs_dec _ _ _ _ Hev) Hfb Hhb H0 Hl1 HC HT Hv0)
    as (body & Ebody & Hbb & Hstr & Hblk).
  destruct (Z_le_gt_dec wbits 15) as [Hz15 | Hg15].
  - assert (Ew : m1_wrap wbits = 1) by (apply m1_wrap_z; lia).
    rewrite Ew in Hwr, Hck.
    destruct (trailer_z t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(_ & b0 & b1 & -> & Hok & Hb0 & Hb1 & Hci) | [(E & _) | (E & _)]]; [| lia | lia].
    assert (Hfin : m1_fin wbits t2 fed).
    { split.
      { left. split; [lia|]. exists b0, b1, body, (zs_adler (d_strm t)).
        split; [unfold ZlibFramed; rewrite Ecat, app_assoc, Ebody, <- app_assoc; reflexivity|].
        split; [exact Hok|]. split; [exact Hstr|].
        split; [unfold TrailerMatchesPayload, adler_init; rewrite ((proj1 Hck) eq_refl), Hdn; reflexivity|].
        split; [exact Hci | exact Hblk]. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb | apply be32_bytes]. }
      split; [rewrite Hst2; exact Hst|]. split; [rewrite Ew; exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin | intros E; exact (conj Hfin (Hend E))].
  - assert (Ew : m1_wrap wbits = 2) by (apply m1_wrap_g; lia).
    rewrite Ew in Hwr, Hck.
    destruct (trailer_g t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(E & _) | [(_ & xfl & Hx & ->) | (E & _)]]; [lia | | lia].
    assert (Hfin : m1_fin wbits t2 fed).
    { split.
      { right; left. split; [lia|]. exists xfl, body.
        split; [exact Hx|]. split; [|split; [exact Hstr | exact Hblk]].
        rewrite Ecat, app_assoc, Ebody, <- !app_assoc.
        rewrite ((proj2 Hck) eq_refl), Hdn, Hti. reflexivity. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb|]. apply Forall_app. split; apply le32_bytes. }
      split; [rewrite Hst2; exact Hst|]. split; [rewrite Ew; exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin | intros E; exact (conj Hfin (Hend E))].
Qed.

(** D1 r7: raw writes no header and no trailer, so a closing state is already a fin state: its stream is the body *)
Theorem m1_closing_raw_fin : forall wbits t fed, wbits < 0 -> m1_closing wbits t fed -> m1_fin wbits t fed.
Proof.
  intros wbits t fed Hneg Hc.
  destruct Hc as (hdr & evs0 & evf & Hh & Hst & Hwr & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & Hl1 & HC & HT & Hv0
                  & Hfb).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (D4bSyms.m1_fold_blocks_ok_w (2 ^ m1_w wbits) (m1_wrap wbits) fed evs0 evf hdr (ts_bw (d_ts t))
              (zs_out (d_strm t)) (m1_evs_toksw _ _ _ _ Hev)
              (m1_evs_dec _ _ _ _ Hev) Hfb Hhb H0 Hl1 HC HT Hv0)
    as (body & Ebody & Hbb & Hstr & Hblk).
  destruct Hh as [(E & _) | [(E & _) | (_ & ->)]]; [lia | lia |].
  split; [right; right; split; [exact Hneg | rewrite Ebody; split; [exact Hstr | exact Hblk]]|].
  split; [exact Hfb|].
  split; [rewrite Ebody; exact Hbb|].
  split; [exact Hst|]. split; [rewrite Hwr, (m1_wrap_r wbits Hneg); reflexivity|].
  split; [exact Hla|]. split; [exact Hin|]. split; [exact Hdn | exact Hv0].
Qed.
