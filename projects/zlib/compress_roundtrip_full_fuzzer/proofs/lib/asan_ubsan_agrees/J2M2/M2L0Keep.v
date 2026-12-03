(** * J2M2.M2L0Keep — M2's keep, start and face at level 0 (pc-inflate,           , J2-M2 level 0)

    - [run_open2l0]: deflate_run from the open state with a drained queue, at every M2 flush: the stored walk
      ([M2L0Run.m2l0_stored]), then the arm deflate_run takes (            's [M2L0Marker] for BlockDone, a
      hypothesis of this file's section until it lands);
    - [k0_open] / [k0_init]: one deflate() call from the open / init state (the entry drain, the header);
    - the FINISH_STATE states (closing, fin, dead) through        's [M1Tail.keep_tail_ioc] at
      [C := m2_closing0] (its frames [c0_*], its trailer [M2L0Close.m2l0_trailer_fin]);
    - [m2_keep0 : M2L0Marker -> M2_keep0], [m2_start0 : M2_start0], [m2_face_l0 : M2L0Marker -> M2_face_L0]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Status M1Run M1Entry M1Init M1Hdr M1Keep M1Tail M1Start M1End
  M1ClsHR M1L0Session M1L0Frame M1L0Step M1L0Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M3 Require Import M3Gen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2L0Session M2L0View M2L0Hash M2L0Step M2L0Trip M2L0Loop M2L0Frame M2L0Run M2L0Close.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Flushes, drains *)

Lemma m2f_cases0 : forall f, m2_flush f -> f = Z_NO_FLUSH \/ f = Z_FINISH \/ m2_marker_flush f.
Proof.
  unfold m2_marker_flush. intros f [->|[->|[->|[->|[->| ->]]]]].
  - left. reflexivity.
  - right; right. left. reflexivity.
  - right; right. right; left. reflexivity.
  - right; right. right; right; left. reflexivity.
  - right; left. reflexivity.
  - right; right. right; right; right. reflexivity.
Qed.

(** A drain that leaves room drained the whole queue (any writer). *)
Lemma fp_drained_any : forall s, 0 <= zs_availout (d_strm s) ->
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

(** M2Keep's [deflate_entry_m2] (            ), restated on [m2_flush] (my copy; the text is the same). *)
Lemma deflate_entry_m20 : forall flush t c t1,
  m2_flush flush -> d_status t <> FINISH_STATE -> 0 < zs_availout (d_strm t) ->
  deflate flush t = DfRet c t1 ->
  (bw_out (ts_bw (d_ts t)) <> []
   /\ ((zs_availout (d_strm (flush_pending (setD_lastflush flush t))) = 0 /\ c = Z_OK
        /\ t1 = setD_lastflush (-1) (flush_pending (setD_lastflush flush t)))
       \/ (zs_availout (d_strm (flush_pending (setD_lastflush flush t))) <> 0
           /\ deflate_body flush (flush_pending (setD_lastflush flush t)) = DfRet c t1)))
  \/ (bw_out (ts_bw (d_ts t)) = []
      /\ ((zs_in (d_strm t) = [] /\ c = Z_BUF_ERROR /\ t1 = setD_lastflush flush t)
          \/ deflate_body flush (setD_lastflush flush t) = DfRet c t1)).
Proof.
  intros flush t c t1 Hfl Hst Havo H. unfold deflate in H. cbv zeta in H.
  replace (Z.ltb Z_BLOCK flush || Z.ltb flush 0) with false in H
    by (destruct Hfl as [->|[->|[->|[->|[->| ->]]]]]; reflexivity).
  replace (Z.eqb (d_status t) FINISH_STATE && negb (Z.eqb flush Z_FINISH)) with false in H
    by (destruct (Z.eqb_spec (d_status t) FINISH_STATE); [contradiction | reflexivity]).
  replace (Z.eqb (zs_availout (d_strm t)) 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  cbv iota in H.
  change (d_ts (setD_lastflush flush t)) with (d_ts t) in H.
  change (d_strm (setD_lastflush flush t)) with (d_strm t) in H.
  revert H. destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts t)))) 0) eqn:Ez; cbn [negb]; intros H; cbv iota in H.
  - right. split; [exact (zlen_nil _ Ez)|].
    revert H.
    destruct (Z.eqb (zlen (zs_in (d_strm t))) 0 && Z.leb (RANK flush) (RANK (d_lastflush t))
              && negb (Z.eqb flush Z_FINISH)) eqn:Eb; intros H.
    + left. apply andb_prop in Eb. destruct Eb as [Eb _]. apply andb_prop in Eb. destruct Eb as [Eb _].
      injection H as <- <-. split; [exact (zlen_nil _ Eb) | split; reflexivity].
    + right. exact H.
  - left. split; [exact (zlen_not_nil _ Ez)|].
    revert H. destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0) eqn:Ea; intros H.
    + left. apply Z.eqb_eq in Ea. injection H as <- <-. split; [exact Ea | split; reflexivity].
    + right. apply Z.eqb_neq in Ea. split; [exact Ea | exact H].
Qed.

(** ** 2. The closing state's frames *)

Lemma c0_shape : forall wbits t fed, m2_closing0 wbits t fed ->
  d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [].
Proof.
  intros wbits t fed (hdr & its & fin & b0 & o0 & Hh & Hst & Hwr & Hla & Hin & _).
  split; [exact Hst|]. split; [exact Hwr|]. split; [exact Hla | exact Hin].
Qed.

Lemma c0_ncr : forall wbits t fed ao, m2_closing0 wbits t fed ->
  m2_closing0 wbits (next_call_rt t (zs_in (d_strm t) ++ []) ao) fed.
Proof.
  intros wbits t fed ao (hdr & its & fin & b0 & o0 & Hh & Hst & Hwr & Hla & Hin & H).
  exists hdr, its, fin, b0, o0.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hwr|]. split; [exact Hla|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in]; rewrite Hin; reflexivity | exact H].
Qed.

Lemma c0_lf : forall wbits t fed f, m2_closing0 wbits t fed -> m2_closing0 wbits (setD_lastflush f t) fed.
Proof. intros wbits t fed f (hdr & its & fin & b0 & o0 & H). exists hdr, its, fin, b0, o0. exact H. Qed.

Lemma bwo_eq_fp0 : forall s, bw_valid (ts_bw (d_ts s)) = 0 ->
  bwo_eq (ts_bw (d_ts s)) (zs_out (d_strm s)) (ts_bw (d_ts (flush_pending s))) (zs_out (d_strm (flush_pending s))).
Proof.
  intros s Hv. destruct (flush_pending_cat s Hv) as (E & Hv'). pose proof (fp_bw0 s Hv) as Hb.
  split; [|split].
  - unfold bw_stream. rewrite Hv, Hv', !zwrite_0, !app_nil_r, <- !bytes_bits_app, E. reflexivity.
  - unfold bw_wf. rewrite Hv', Hb, Hv. intros W. exact W.
  - intros H. rewrite E. exact H.
Qed.

Lemma c0_fp : forall wbits t fed, m2_closing0 wbits t fed -> m2_closing0 wbits (flush_pending t) fed.
Proof.
  intros wbits t fed (hdr & its & fin & b0 & o0 & Hh & Hst & Hwr & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & HC & Hok
                      & Hbq & HT & Hv & Hfb).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & Ead & Etin & _).
  destruct (flush_pending_cat t Hv) as (_ & Hv').
  exists hdr, its, fin, b0, o0.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hwr|].
  split; [rewrite Els; exact Hla|]. split; [rewrite Ein; exact Hin|]. split; [rewrite Edone; exact Hdn|].
  split; [rewrite Etin; exact Hti|]. split; [exact (ckinv_strm _ _ _ Hck Ead Edone)|].
  split; [rewrite Ecfg; exact Hev|]. split; [exact H0|]. split; [exact HC|]. split; [exact Hok|].
  split; [exact (bwo_eq_trans _ _ _ _ _ _ Hbq (bwo_eq_fp0 t Hv))|].
  split; [exact HT|]. split; [exact Hv' | exact Hfb].
Qed.

Lemma open0_inv : forall wbits t fed, m1_wb_ok wbits -> m2_open0 wbits t fed -> m2_inv0 wbits t fed.
Proof. intros wbits t fed Hw Ho. split; [exact Hw | right; left; exact Ho]. Qed.

Section WithMarker.
Hypothesis HMk : M2L0Marker.

(** ** 3. deflate_run from the open state *)

Theorem run_open2l0 : forall wbits s fed flush c t1, m1_wb_ok wbits -> m2_open0 wbits s fed ->
  bw_out (ts_bw (d_ts s)) = [] -> m2_flush flush -> deflate_run flush s = DfRet c t1 ->
  m2_inv0 wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s fed flush c t1 Hw Ho Hq Hfl Hrun.
  pose proof Ho as (hdr0 & its0 & slid0 & Ins0 & _ & Hst & Hwr & _ & _ & _ & _ & _ & _ & _ & Hla & _ & Hcfg & _).
  pose proof Hcfg as (_ & Hlv & _ & _ & _).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite (dispatch_l0 flush s Hlv) in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun.
  cbn [negb] in Hrun. rewrite andb_true_r in Hrun.
  destruct (m2f_cases0 _ Hfl) as [Ef | [Ef | Hmk]].
  - subst flush. change (negb (Z.eqb Z_NO_FLUSH Z_NO_FLUSH)) with false in Hrun. rewrite orb_false_r in Hrun.
    revert Hrun.
    destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)) eqn:Ecnd;
      intros Hrun; cbv iota in Hrun.
    + destruct (deflate_stored Z_NO_FLUSH s) as [bs sa] eqn:Eds.
      pose proof (m2l0_stored wbits s fed Z_NO_FLUSH bs sa Hw Ho Hfl Hq Eds) as HS.
      destruct bs; cbn beta iota in HS.
      * injection Hrun as <- <-. split; [| intros E; exfalso; exact (ok_not_end E)].
        apply open0_inv; [exact Hw|]. destruct (Z.eqb (zs_availout (d_strm sa)) 0); [apply open0_lastflush|]; exact HS.
      * exfalso. destruct HS as (_ & Hmk & _).
        unfold m2_marker_flush, Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK in Hmk. lia.
      * exfalso. destruct HS as (E & _). discriminate E.
      * exfalso. destruct HS as (E & _). discriminate E.
    + change (negb (Z.eqb Z_NO_FLUSH Z_FINISH)) with true in Hrun. cbv iota in Hrun. injection Hrun as <- <-.
      split; [exact (open0_inv _ _ _ Hw Ho) | intros E; exfalso; exact (ok_not_end E)].
  - subst flush. change (negb (Z.eqb Z_FINISH Z_NO_FLUSH)) with true in Hrun. rewrite orb_true_r in Hrun.
    cbv iota in Hrun.
    destruct (deflate_stored Z_FINISH s) as [bs sa] eqn:Eds.
    pose proof (m2l0_stored wbits s fed Z_FINISH bs sa Hw Ho Hfl Hq Eds) as HS.
    destruct bs; cbn beta iota in HS.
    + injection Hrun as <- <-. split; [| intros E; exfalso; exact (ok_not_end E)].
      apply open0_inv; [exact Hw|]. destruct (Z.eqb (zs_availout (d_strm sa)) 0); [apply open0_lastflush|]; exact HS.
    + exfalso. destruct HS as (_ & Hmk & _).
      unfold m2_marker_flush, Z_FINISH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK in Hmk. lia.
    + exact (run_finstarted_ioc m2_init0 m2_open0 m2_closing0 c0_lf wbits sa fed c t1 Hw (proj2 HS) Hrun).
    + exact (run_findone_ioc m2_init0 m2_open0 m2_closing0 c0_shape m2l0_trailer_fin m2l0_closing_raw_fin wbits sa
               fed c t1 Hw (proj1 (proj2 HS)) (fun _ => proj2 (proj2 HS)) Hrun).
  - replace (negb (Z.eqb flush Z_NO_FLUSH)) with true in Hrun
      by (destruct Hmk as [->|[->|[->| ->]]]; reflexivity).
    rewrite orb_true_r in Hrun. cbv iota in Hrun.
    destruct (deflate_stored flush s) as [bs sa] eqn:Eds.
    pose proof (m2l0_stored wbits s fed flush bs sa Hw Ho Hfl Hq Eds) as HS.
    destruct bs; cbn beta iota in HS.
    + injection Hrun as <- <-. split; [| intros E; exfalso; exact (ok_not_end E)].
      apply open0_inv; [exact Hw|]. destruct (Z.eqb (zs_availout (d_strm sa)) 0); [apply open0_lastflush|]; exact HS.
    + destruct HS as (Ho' & Hmk' & Hin & Hss).
      cbv iota in Hrun.
      match type of Hrun with context [flush_pending ?X] => change X with (m2_marker_post flush sa) in Hrun end.
      pose proof (HMk wbits sa fed flush Hw Ho' Hmk Hin Hss) as Ho2.
      replace (negb (Z.eqb flush Z_FINISH)) with true in Hrun
        by (destruct Hmk as [->|[->|[->| ->]]]; reflexivity).
      destruct (Z.eqb (zs_availout (d_strm (flush_pending (m2_marker_post flush sa)))) 0);
        injection Hrun as <- <-.
      * split; [apply open0_inv; [exact Hw | apply open0_lastflush; exact Ho2] | intros E; exfalso; exact (ok_not_end E)].
      * split; [apply open0_inv; [exact Hw | exact Ho2] | intros E; exfalso; exact (ok_not_end E)].
    + exfalso. destruct HS as (E & _). subst flush.
      unfold m2_marker_flush, Z_FINISH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK in Hmk. lia.
    + exfalso. destruct HS as (E & _). subst flush.
      unfold m2_marker_flush, Z_FINISH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK in Hmk. lia.
Qed.

(** ** 4. One call from the open state *)

Lemma k0_open : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> m2_open0 wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv0 wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl H.
  pose proof (open0_ncr wbits t fed extra ao Ho Hex (Z.lt_le_incl _ _ Hao)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in Ho0, H.
  pose proof Ho0 as (hdr & its & slid & Ins & _ & Hst0 & _).
  assert (Hst0' : d_status t0 <> FINISH_STATE) by (rewrite Hst0; intros E; discriminate E).
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  destruct (deflate_entry_m20 flush t0 c t1 Hfl Hst0' Hav0 H)
    as [(Hne & [(Ea & -> & ->) | (Ea & Hb)]) | (Hbw & [(Hin & -> & ->) | Hb])].
  - split; [| intros E; exfalso; exact (ok_not_end E)]. apply open0_inv; [exact Hw|].
    exact (open0_lastflush _ _ _ _ (open0_fp _ _ _ (open0_lastflush _ _ _ _ Ho0))).
  - pose proof (open0_fp _ _ _ (open0_lastflush _ _ _ flush Ho0)) as Ho1.
    assert (Hst1 : d_status (flush_pending (setD_lastflush flush t0)) = BUSY_STATE)
      by (rewrite fp_status; exact Hst0).
    rewrite (body_busy flush _ Hst1) in Hb.
    assert (Hq1 : bw_out (ts_bw (d_ts (flush_pending (setD_lastflush flush t0)))) = [])
      by (apply fp_drained_any; [change (0 <= zs_availout (d_strm t0)); lia | exact Ea]).
    exact (run_open2l0 wbits _ (fed ++ extra) flush c t1 Hw Ho1 Hq1 Hfl Hb).
  - split; [| intros E; exfalso; exact (berr_not_end E)]. apply open0_inv; [exact Hw|].
    exact (open0_lastflush _ _ _ _ Ho0).
  - rewrite (body_busy flush (setD_lastflush flush t0) Hst0) in Hb.
    exact (run_open2l0 wbits _ (fed ++ extra) flush c t1 Hw (open0_lastflush _ _ _ flush Ho0) Hbw Hfl Hb).
Qed.

(** ** 5. The first call: the header, then the run *)

Lemma ts_same_psm : forall v ts, ts_same ts (putShortMSB v ts).
Proof. intros v ts. repeat split. Qed.

Lemma ts_same_gz : forall lv st ts, ts_same ts (gzts lv st ts).
Proof. intros lv st ts. repeat split. Qed.

Lemma hdr_open2l0 : forall wbits s1 hdr Ins,
  m1_hdr_ok wbits hdr -> d_status s1 = BUSY_STATE -> d_wrap s1 = m1_wrap wbits ->
  zs_out (d_strm s1) = [] -> ts_bw (d_ts s1) = mkBW hdr 0 0 -> zs_done (d_strm s1) = [] ->
  ls_blockstart (d_ls s1) = 0 -> ls_strstart (d_ls s1) = 0 -> ls_lookahead (d_ls s1) = 0 -> m1_cfg0 (d_cfg s1) ->
  DsInv (d_cfg s1) (m1_wrap wbits) 0 Ins [] (l0_view s1) -> pend_ok Ins s1 -> DfSnap (d_ts s1) ->
  0 <= zs_availout (d_strm s1) -> 0 <= ts_matches (d_ts s1) <= 2 ->
  dg_max_dist (d_cfg s1) <= 2 ^ m1_w wbits ->
  m2_open0 wbits (flush_pending s1) (zs_in (d_strm s1)).
Proof.
  intros wbits s1 hdr Ins Hh Hst Hw Hout Hbw Hdn Hbs Hss Hla Hcfg HD HP Hsnap Hao Hm Hbnd.
  apply open0_fp. exists hdr, [], 0, Ins.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact (m1_evs_nil _ _ _ Hbnd)|]. split; [constructor|].
  split; [cbn [EvChainI]; rewrite Hbw, Hout; apply bwo_eq_refl|].
  split; [cbn [ItTile]; rewrite Hbs; reflexivity|].
  split; [exact HD|]. split; [exact HP|]. split; [rewrite Hbs, Hss; lia|]. split; [exact Hla|].
  split; [rewrite Hdn; reflexivity|]. split; [exact Hcfg|]. split; [rewrite Hbw; apply bw_wf_hdr|].
  split; [exact Hsnap|]. split; [exact Hao|]. split; [exact Hm|].
  (* D3 (b) (g-residue): the header leaves the writer empty *)
  left. rewrite Hbw. cbn [bw_valid]. lia.
Qed.

Lemma k0_init : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> m2_init0 wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv0 wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl H.
  destruct Hi as (Hi0 & HD & HP & Hsnap & Hm0).
  pose proof Hi0 as (Hst & Hwr & Efed & Hin & Hdn & Hout & Hbw & Hwin & Hbs & Hla & Hck & Hcfg & Hwm).
  subst fed.
  pose proof Hcfg as ((hb0 & Hgeo) & Hlv & Hpbs & Hse & Hwb).
  pose proof (m1_win_geom wbits (d_cfg t) hb0 Hgeo Hwm) as Hbnd.
  pose proof (wi_done _ _ _ _ Hwin) as Hd. rewrite Hdn, Hla in Hd. change (zlen (@nil Z)) with 0 in Hd.
  assert (Hss : ls_strstart (d_ls t) = 0) by lia.
  destruct (dsv_parts _ _ _ _ _ Hlv HD) as (_ & _ & _ & _ & Hch & _).
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in H.
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  assert (Hst0' : d_status t0 <> FINISH_STATE).
  { change (d_status t <> FINISH_STATE). rewrite Hst. destruct (15 <? wbits); intros E; discriminate E. }
  assert (Hbw0 : bw_out (ts_bw (d_ts t0)) = []) by (change (bw_out (ts_bw (d_ts t)) = []); rewrite Hbw; reflexivity).
  assert (Ein0 : zs_in (d_strm t0) = [] ++ extra)
    by (change (zs_in (d_strm t) ++ extra = [] ++ extra); rewrite Hin; reflexivity).
  assert (Hwin0 : WinInv (d_cfg t0) 0 (d_ls t0) (d_strm t0)).
  { destruct Hwin as [A B C D E F G I J K]. constructor; try assumption.
    change (Forall (fun b => 0 <= b < 256) (zs_in (d_strm t) ++ extra)). rewrite Hin. exact Hex. }
  (* DsInv at the view, at any state with t's configuration, window state and tree state *)
  assert (HDv : forall s, d_cfg s = d_cfg t -> d_wrap s = d_wrap t -> d_ls s = d_ls t ->
            ts_same (d_ts t) (d_ts s) -> ts_matches (d_ts s) = ts_matches (d_ts t) ->
            WinInv (d_cfg t) 0 (d_ls s) (d_strm s) -> CkInv (m1_wrap wbits) (d_strm s) ->
            DsInv (d_cfg s) (m1_wrap wbits) 0 (fun _ => False) [] (l0_view s)).
  { intros s Ec Ew El Ets Em W C. rewrite Ec.
    apply (dsv_rebuild (d_cfg t) (m1_wrap wbits) 0 (fun _ => False) 0 (fun _ => False) t s Hlv HD Ec).
    - rewrite Ew. exact Hwr.
    - exact W.
    - exact C.
    - assert (Ls : dg_level (d_cfg s) = 0) by (rewrite Ec; exact Hlv).
      rewrite (l0v_ls s Ls), Ec, El, Em. rewrite (l0v_ls t Hlv) in Hch. exact Hch.
    - exact Ets.
    - rewrite El. reflexivity.
    - rewrite El. reflexivity.
    - rewrite El. reflexivity. }
  destruct (deflate_entry_m20 flush t0 c t1 Hfl Hst0' Hav0 H) as [(Hne & _) | (_ & [(Hin0 & -> & ->) | Hb])].
  - exfalso. exact (Hne Hbw0).
  - (* the Z_BUF_ERROR corner: no bytes yet *)
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. left.
    rewrite Ein0 in Hin0. cbn [app] in Hin0. subst extra.
    split.
    { split; [exact Hst|]. split; [exact Hwr|]. split; [reflexivity|].
      split; [change (zs_in (d_strm t) ++ [] = []); rewrite Hin; reflexivity|].
      split; [exact Hdn|]. split; [exact Hout|]. split; [exact Hbw|].
      split; [exact Hwin0|]. split; [exact Hbs|]. split; [exact Hla|].
      split; [exact Hck|]. split; [exact Hcfg | exact Hwm]. }
    split; [apply HDv; try reflexivity; [apply ts_same_refl | exact Hwin0 | exact Hck]|].
    split; [exact HP|]. split; [exact Hsnap | exact Hm0].
  - set (s0 := setD_lastflush flush t0) in Hb.
    assert (Hwin1 : WinInv (d_cfg s0) 0 (d_ls s0) (d_strm s0)) by exact Hwin0.
    assert (Hafter : forall s1, m2_open0 wbits (flush_pending s1) ([] ++ extra) ->
      (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
       then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
       else deflate_run flush (flush_pending s1)) = DfRet c t1 ->
      m2_inv0 wbits t1 ([] ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 ([] ++ extra))).
    { intros s1 Ho1 Hb1. revert Hb1.
      destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0) eqn:Ez; cbn [negb]; intros Hb1.
      - pose proof (zlen_nil0 _ (proj1 (Z.eqb_eq _ _) Ez)) as Hq1.
        exact (run_open2l0 wbits _ _ flush c t1 Hw Ho1 Hq1 Hfl Hb1).
      - injection Hb1 as <- <-.
        split; [| intros E; exfalso; exact (ok_not_end E)].
        apply open0_inv; [exact Hw|]. exact (open0_lastflush _ _ _ _ Ho1). }
    pose proof Hw as Hw3. destruct Hw3 as [Hz3 | [Hr3 | Hg3]].
    + (* zlib, every window (D1 r7) *)
      assert (Ew1 : m1_wrap wbits = 1) by (apply m1_wrap_z; lia).
      rewrite Ew1 in Hwr.
      replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
      rewrite (body_init_z flush s0 Hst Hwr) in Hb.
      assert (Eh : zlib_header s0
                   = setD_status BUSY_STATE (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s0))
                       (setD_ts (putShortMSB (zhw (dg_w_bits (d_cfg s0)) (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)))
                                  (d_ts s0)) s0)))
        by exact (zlib_header_eqw s0 Hss).
      assert (Ck1 : CkInv (m1_wrap wbits) (d_strm (zlib_header s0))).
      { rewrite Ew1, Eh. cbn [d_strm setD_status setD_strm setD_ts].
        split; intros E; [|discriminate E]. cbn [zs_adler zs_done setZ_adler].
        change (zs_done (d_strm s0)) with (zs_done (d_strm t)). rewrite Hdn. symmetry. exact adler_nil_fix. }
      assert (W1 : WinInv (d_cfg t) 0 (d_ls (zlib_header s0)) (d_strm (zlib_header s0))).
      { rewrite Eh. cbn [d_cfg d_ls d_strm setD_status setD_strm setD_ts].
        apply (wininv_strm _ _ _ (d_strm s0)); [exact Hwin1 | reflexivity | reflexivity | reflexivity]. }
      apply (Hafter (zlib_header s0)); [| exact Hb].
      rewrite <- Ein0. change (zs_in (d_strm t0)) with (zs_in (d_strm (zlib_header s0))).
      apply (hdr_open2l0 wbits (zlib_header s0) (hdrzw (dg_w_bits (d_cfg t)) 0 (dg_strategy (d_cfg t))) (fun _ => False)).
      * rewrite hdrzw_l0, Hwm. apply hdrzw_ok; [lia | exact Hw | lia].
      * rewrite Eh. reflexivity.
      * rewrite Eh, Ew1. exact Hwr.
      * rewrite Eh. exact Hout.
      * rewrite Eh. change (dg_level (d_cfg s0)) with (dg_level (d_cfg t)). rewrite Hlv. apply hdrzw_bw. exact Hbw.
      * rewrite Eh. exact Hdn.
      * rewrite Eh. exact Hbs.
      * rewrite Eh. exact Hss.
      * rewrite Eh. exact Hla.
      * rewrite Eh. exact Hcfg.
      * apply HDv; [rewrite Eh; reflexivity | rewrite Eh; reflexivity | rewrite Eh; reflexivity
                   | rewrite Eh; apply ts_same_psm | rewrite Eh; reflexivity | exact W1 | exact Ck1].
      * rewrite Eh. exact HP.
      * rewrite Eh. exact (dfsnap_same _ _ Hsnap (ts_same_psm _ _)).
      * rewrite Eh. exact (Z.lt_le_incl _ _ Hav0).
      * rewrite Eh. change (0 <= ts_matches (d_ts t) <= 2). rewrite Hm0. lia.
      * rewrite Eh. exact Hbnd.
    + (* raw (D1 r7): no header; INIT_STATE becomes BUSY_STATE *)
      assert (Ew1 : m1_wrap wbits = 0) by (apply m1_wrap_r; lia).
      assert (Hwr0 : d_wrap t = 0) by (rewrite Hwr; exact Ew1).
      replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
      rewrite (body_init_r flush s0 Hst Hwr0) in Hb.
      assert (Enop : flush_pending (setD_status BUSY_STATE s0) = setD_status BUSY_STATE s0)
        by (apply flush_pending_nop; [exact Hbw | exact (Z.lt_le_incl _ _ Hav0)]).
      apply (Hafter (setD_status BUSY_STATE s0)).
      * rewrite <- Ein0. change (zs_in (d_strm t0)) with (zs_in (d_strm (setD_status BUSY_STATE s0))).
        apply (hdr_open2l0 wbits (setD_status BUSY_STATE s0) [] (fun _ => False)).
        -- apply hdr_ok_raw. lia.
        -- reflexivity.
        -- exact Hwr.
        -- exact Hout.
        -- exact Hbw.
        -- exact Hdn.
        -- exact Hbs.
        -- exact Hss.
        -- exact Hla.
        -- exact Hcfg.
        -- apply HDv; [reflexivity | reflexivity | reflexivity | apply ts_same_refl | reflexivity | exact Hwin1 | exact Hck].
        -- exact HP.
        -- exact Hsnap.
        -- exact (Z.lt_le_incl _ _ Hav0).
        -- change (0 <= ts_matches (d_ts t) <= 2). rewrite Hm0. lia.
        -- exact Hbnd.
      * rewrite Enop. change (bw_out (ts_bw (d_ts (setD_status BUSY_STATE s0)))) with (bw_out (ts_bw (d_ts t))).
        rewrite Hbw. exact Hb.
    + (* gzip, every window (D1 r7) *)
      assert (Ew1 : m1_wrap wbits = 2) by (apply m1_wrap_g; lia).
      rewrite Ew1 in Hwr.
      replace (15 <? wbits) with true in Hst by (symmetry; apply Z.ltb_lt; lia). cbv iota in Hst.
      rewrite (body_init_g flush s0 Hst Hwr) in Hb.
      assert (Eh : gzip_header s0
                   = setD_status BUSY_STATE (setD_ts (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts s0))
                       (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s0)) s0)))
        by exact (gzip_header_eq s0).
      assert (Ck1 : CkInv (m1_wrap wbits) (d_strm (gzip_header s0))).
      { rewrite Ew1, Eh. cbn [d_strm setD_status setD_strm setD_ts].
        split; intros E; [discriminate E|]. cbn [zs_adler zs_done setZ_adler].
        change (zs_done (d_strm s0)) with (zs_done (d_strm t)). rewrite Hdn. symmetry. exact crc_nil_fix. }
      assert (W1 : WinInv (d_cfg t) 0 (d_ls (gzip_header s0)) (d_strm (gzip_header s0))).
      { rewrite Eh. cbn [d_cfg d_ls d_strm setD_status setD_strm setD_ts].
        apply (wininv_strm _ _ _ (d_strm s0)); [exact Hwin1 | reflexivity | reflexivity | reflexivity]. }
      apply (Hafter (gzip_header s0)); [| exact Hb].
      rewrite <- Ein0. change (zs_in (d_strm t0)) with (zs_in (d_strm (gzip_header s0))).
      apply (hdr_open2l0 wbits (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t))) (fun _ => False)).
      * apply hdrg_okw. lia.
      * rewrite Eh. reflexivity.
      * rewrite Eh, Ew1. exact Hwr.
      * rewrite Eh. exact Hout.
      * rewrite Eh. apply hdrg_bw. exact Hbw.
      * rewrite Eh. exact Hdn.
      * rewrite Eh. exact Hbs.
      * rewrite Eh. exact Hss.
      * rewrite Eh. exact Hla.
      * rewrite Eh. exact Hcfg.
      * apply HDv; [rewrite Eh; reflexivity | rewrite Eh; reflexivity | rewrite Eh; reflexivity
                   | rewrite Eh; apply ts_same_gz | rewrite Eh; reflexivity | exact W1 | exact Ck1].
      * rewrite Eh. exact HP.
      * rewrite Eh. exact (dfsnap_same _ _ Hsnap (ts_same_gz _ _ _)).
      * rewrite Eh. exact (Z.lt_le_incl _ _ Hav0).
      * rewrite Eh. change (0 <= ts_matches (d_ts t) <= 2). rewrite Hm0. lia.
      * rewrite Eh. exact Hbnd.
Qed.

(** ** 6. The keep *)

Theorem m2_keep0_m : M2_keep0.
Proof using HMk.
  intros wbits t fed o c t1 Hinv Hok Hstep.
  destruct o as [extra ao flush | lv st]; [| destruct Hok].
  destruct Hok as (Hex & Hao & Hfl). cbn [rt_op_step op_fed] in Hstep |- *.
  destruct Hinv as (Hw & [Hi | [Ho | Hs]]).
  - exact (k0_init wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl Hstep).
  - exact (k0_open wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl Hstep).
  - exact (keep_tail_ioc m2_init0 m2_open0 m2_closing0 c0_shape c0_ncr c0_lf c0_fp m2l0_trailer_fin m2l0_closing_raw_fin
             wbits t fed extra ao flush c t1 Hw Hs Hex Hao Hfl Hstep).
Qed.
End WithMarker.

Definition m2_keep0 : M2L0Marker -> M2_keep0 := m2_keep0_m.

(** ** 7. The start *)

Theorem m2_start0 : M2_start0.
Proof.
  intros level wbits strategy t0 Hcls Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (-> & Hlv & Hst).
  unfold m1_l0_b in Hcls. apply Z.eqb_eq in Hcls.
  set (g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy).
  assert (Wg : dg_wrap g = m1_wrap wbits) by reflexivity.
  assert (Lg : dg_level g = 0)
    by (unfold g; cbn [dg_level defl_geom_wrap]; rewrite m1_zdefl_idem; exact Hcls).
  assert (D : DsInv g (m1_wrap wbits) 0 (fun _ => False) [] (deflate_reset g (m1_wrap wbits))).
  { apply (dsinv_init g 15 15 (m1_wrap wbits) []); try reflexivity.
    - apply m1_geom2.
    - destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute; reflexivity.
    - constructor. }
  assert (Lg' : dg_level (d_cfg (deflate_reset g (m1_wrap wbits))) = 0) by exact Lg.
  split; [exact (m1_wb_ok_1531 _ Hw)|]. left. rewrite Wg.
  split.
  { unfold m1_init0.
    split; [destruct Hw as [-> | ->]; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact (di_win _ _ _ _ _ _ D)|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact (di_ck _ _ _ _ _ _ D)|].
    change (d_cfg (deflate_reset g (m1_wrap wbits))) with g.
    (* D3 (b) (g-residue): gzio's geometry is one of m1_cfg0's *)
    split; [|destruct Hw as [-> | ->]; reflexivity].
    apply m1_cfg0_gzio; [apply m1_geom2 | exact Lg | reflexivity | reflexivity | reflexivity]. }
  split.
  { rewrite (l0_view_eq _ Lg').
    apply (dsinv_init g 15 15 (m1_wrap wbits) []); try reflexivity.
    - apply m1_geom2.
    - destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute; reflexivity.
    - constructor. }
  split; [split; [cbn; lia | intros p F; destruct F]|].
  split; [exact (conj treeinv_init statzero_init) | reflexivity].
Qed.

(** ** 8. The face *)

Theorem m2_face_l0 : M2L0Marker -> M2_face_L0.
Proof. intros HMk. exact (m2_face_l0_of m2_start0 (m2_keep0 HMk) m1_end). Qed.
