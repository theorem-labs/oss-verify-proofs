(** * J2M2.M2Keep — M2's keep (J2-M2, RT side;             ,           )

    [m2_keep : M2TrailerFin -> KeepClosing2 -> M2_keep]: every call at a flush gzio passes (Z_NO_FLUSH,
    Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK), with new bytes and room, keeps [m2_inv], and a
    Z_STREAM_END answer ends in [m1_ended].  By state:
    - init: the header (       's M1Init / M1Keep3 steps, generalized to every flush by [deflate_entry_m2]), then
      [run_m2] from the open state after it;
    - open: the marker calls (M2Walk), the Z_NO_FLUSH call (M2NoFl), the Z_FINISH call (M2FinR);
    - closing:        's [keep_closing2] (asked       ), taken as the premise [KeepClosing2];
    - fin / dead:        's [keep_fin0] / [keep_deadlike] at Z_NO_FLUSH / Z_FINISH, restated over [m2_inv]; a
      marker flush at FINISH_STATE is Z_STREAM_ERROR with the state unchanged.
    The two premises are        's M2Close (m2_trailer_fin, keep_closing2), in progress.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1Status M1Run M1Run2 M1Entry M1Init M1Hdr M1Keep M1Keep2
  M1Keep3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Pend M2Inv M2Frame M2Open M2Small M2CallS M2RunS M2RunF M2Walk M2NoFl M2Fin M2FinR.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(**        's [keep_closing2], as a premise until it lands. *)
Definition KeepClosing2 : Prop :=
  forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> m2_closing wbits t fed ->
    rt_call_ok m2_flush (RtCall extra ao flush) ->
    deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
    m2_inv wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).

Lemma m2f_cases : forall f, m2_flush f -> f = Z_NO_FLUSH \/ f = Z_FINISH \/ mk_flush2 f.
Proof.
  intros f [->|[->|[->|[->|[->| ->]]]]].
  - left. reflexivity.
  - right; right. left. reflexivity.
  - right; right. right; left. reflexivity.
  - right; right. right; right; left. reflexivity.
  - right; left. reflexivity.
  - right; right. right; right; right. reflexivity.
Qed.

(** ** 1. deflate_run from an open state, at every flush *)

Theorem run_m2 : M2TrailerFin -> forall wbits s fed flush c t1,
  m1_wb_ok wbits -> m2_open wbits s fed -> m2_flush flush -> deflate_run flush s = DfRet c t1 ->
  m2_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros HTF wbits s fed flush c t1 Hwb Ho Hfl Hrun.
  destruct (m2f_cases _ Hfl) as [-> | [-> | Hm]].
  - destruct (run_nf wbits s fed c t1 Ho Hrun) as (Ho' & ->).
    split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
  - exact (run_fin HTF wbits s fed c t1 Hwb Ho Hrun).
  - pose proof Ho as (hdr & its & slid & Ins & toks & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcfg & _).
    destruct Hcfg as (Hg & Hlv & _ & _).
    destruct (cfg_func (dg_level (d_cfg s))) eqn:Ecf.
    + exfalso. exact (cfg_not_stored (dg_level (d_cfg s)) ltac:(lia) Ecf).
    + destruct (run_marker_fast fast_walk_ok wbits s fed flush c t1 Ho Hm Ecf Hrun) as (Ho' & ->).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
    + destruct (run_marker_slow slow_walk_ok wbits s fed flush c t1 Ho Hm Ecf Hrun) as (Ho' & ->).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
Qed.

(** ** 2. open *)

Lemma keep_open2 : M2TrailerFin -> forall wbits t fed extra ao flush c t1, m1_wb_ok wbits ->
  m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros HTF wbits t fed extra ao flush c t1 Hwb Ho Hex Hao Hfl Hd.
  destruct (m2f_cases _ Hfl) as [-> | [-> | Hm]].
  - destruct (m2_nf_call wbits t fed extra ao c t1 Ho Hex Hao Hd) as (Ho' & Hne).
    split; [split; [exact Hwb | right; left; exact Ho'] | intros E; exfalso; exact (Hne E)].
  - exact (m2_fin_call HTF wbits t fed extra ao c t1 Hwb Ho Hex Hao Hd).
  - pose proof Ho as (hdr & its & slid & Ins & toks & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcfg & _).
    destruct Hcfg as (Hg & Hlv & _ & _).
    destruct (cfg_func (dg_level (d_cfg t))) eqn:Ecf.
    + exfalso. exact (cfg_not_stored (dg_level (d_cfg t)) ltac:(lia) Ecf).
    + destruct (m2_marker_call_fast_ok wbits t fed extra ao flush c t1 Ho Hex Hao Hm Ecf Hd) as (Ho' & Hne).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; exfalso; exact (Hne E)].
    + destruct (m2_marker_call_slow_ok wbits t fed extra ao flush c t1 Ho Hex Hao Hm Ecf Hd) as (Ho' & Hne).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; exfalso; exact (Hne E)].
Qed.

(** ** 3. init *)

(** M1Entry's [deflate_entry_nf] at every flush gzio passes. *)
Lemma deflate_entry_m2 : forall flush t c t1,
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

Lemma after_header2 : M2TrailerFin -> forall wbits s1 extra flush c t1, m1_wb_ok wbits ->
  m1_open wbits (flush_pending s1) ([] ++ extra) -> 0 <= zs_availout (d_strm s1) -> m2_flush flush ->
  (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
   then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
   else deflate_run flush (flush_pending s1)) = DfRet c t1 ->
  m2_inv wbits t1 ([] ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 ([] ++ extra)).
Proof.
  intros HTF wbits s1 extra flush c t1 Hw Ho Hav Hfl Hb.
  pose proof (m2_open_of_m1 _ _ _ Ho (flush_pending_avo_nonneg s1 Hav)) as Ho2.
  revert Hb. destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)); intros Hb.
  - injection Hb as <- <-.
    split; [| intros E; discriminate E].
    split; [exact Hw|]. right; left. exact (m2_open_lastflush _ _ _ _ Ho2).
  - exact (run_m2 HTF wbits _ _ flush c t1 Hw Ho2 Hfl Hb).
Qed.

Lemma keep_init2 : M2TrailerFin -> forall wbits t fed extra ao flush c t1, m1_wb_ok wbits ->
  m1_init wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros HTF wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl H.
  destruct Hi as (Hst & Hwr & -> & Hin & Hdn & Hout & Hbw & HI & Hcfg & Hwb & Hside).
  pose proof Hcfg as (Hgeo & Hlv & _ & Hse).
  pose proof (m1_win_geom _ _ _ Hgeo Hwb) as Hbnd.
  pose proof (init_ss _ _ _ _ _ HI Hdn) as Hss.
  pose proof (dsinv_ncr _ _ _ _ _ t extra ao HI Hex) as HI0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in H, HI0.
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  assert (Hst0' : d_status t0 <> FINISH_STATE).
  { change (d_status t <> FINISH_STATE). rewrite Hst. destruct (15 <? wbits); intros E; discriminate E. }
  assert (Hbw0 : bw_out (ts_bw (d_ts t0)) = []) by (change (bw_out (ts_bw (d_ts t)) = []); rewrite Hbw; reflexivity).
  assert (Ein0 : zs_in (d_strm t0) = [] ++ extra)
    by (change (zs_in (d_strm t) ++ extra = [] ++ extra); rewrite Hin; reflexivity).
  pose proof (dsinv_lastflush _ _ _ _ _ _ flush HI0) as HI1.
  pose proof (side_lastflush _ _ _ flush (side_ncr _ _ _ (zs_in (d_strm t) ++ extra) ao Hside)) as Hside1.
  destruct (deflate_entry_m2 flush t0 c t1 Hfl Hst0' Hav0 H) as [(Hne & _) | (_ & [(Hin0 & -> & ->) | Hb])].
  - exfalso. exact (Hne Hbw0).
  - split; [| intros E; discriminate E].
    split; [exact Hw|]. left.
    rewrite Ein0 in Hin0. cbn [app] in Hin0. subst extra.
    split; [exact Hst|]. split; [exact Hwr|]. split; [reflexivity|].
    split; [change (zs_in (d_strm t) ++ [] = []); rewrite Hin; reflexivity|].
    split; [exact Hdn|]. split; [exact Hout|]. split; [exact Hbw|].
    split; [exact HI1|]. split; [exact Hcfg|]. split; [exact Hwb | exact Hside1].
  - pose proof Hw as Hw3. destruct Hw3 as [Hz3 | [Hr3 | Hg3]].
    + (* zlib *)
      assert (Ew1 : m1_wrap wbits = 1) by (apply m1_wrap_z; lia). rewrite Ew1 in Hwr, HI1.
      replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
      rewrite (body_init_z flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Eh : zlib_header s0
                   = setD_status BUSY_STATE (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s0))
                       (setD_ts (putShortMSB (zhw (dg_w_bits (d_cfg s0)) (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0))) (d_ts s0)) s0)))
        by exact (zlib_header_eqw s0 Hss).
      assert (Ecfg1 : d_cfg (zlib_header s0) = d_cfg t) by (rewrite Eh; reflexivity).
      assert (Ho1 : m1_open wbits (flush_pending (zlib_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (zlib_header s0))).
        apply (hdr_open wbits (zlib_header s0) (hdrzw (dg_w_bits (d_cfg t)) (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - rewrite Hwb. apply hdrzw_ok; [lia | exact Hw | exact Hlv].
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - rewrite Eh. apply hdrzw_bw. exact Hbw.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_zlib_headerw _ _ _ _ _ HI1 Hdn Hss).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_zlib_headerw _ _ _ Hside1 Hss).
        - rewrite Ecfg1. exact Hbnd. }
      exact (after_header2 HTF wbits (zlib_header s0) extra flush c t1 Hw Ho1
               (Z.lt_le_incl _ _ Hao) Hfl Hb).
    + (* raw (D1 r7): no header; INIT_STATE becomes BUSY_STATE *)
      assert (Ew1 : m1_wrap wbits = 0) by (apply m1_wrap_r; lia). rewrite Ew1 in Hwr, HI1.
      replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
      rewrite (body_init_r flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Enop : flush_pending (setD_status BUSY_STATE s0) = setD_status BUSY_STATE s0)
        by (apply flush_pending_nop; [exact Hbw | exact (Z.lt_le_incl _ _ Hav0)]).
      assert (Ho1 : m1_open wbits (flush_pending (setD_status BUSY_STATE s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (setD_status BUSY_STATE s0))).
        apply (hdr_open wbits (setD_status BUSY_STATE s0) []).
        - apply hdr_ok_raw. lia.
        - reflexivity.
        - rewrite Ew1. exact Hwr.
        - exact Hout.
        - exact Hbw.
        - exact Hdn.
        - rewrite Ew1. exact (dsinv_setstatus _ _ _ _ _ _ BUSY_STATE HI1).
        - exact Hcfg.
        - exact (side_setstatus _ _ _ BUSY_STATE Hside1).
        - exact Hbnd. }
      refine (after_header2 HTF wbits (setD_status BUSY_STATE s0) extra flush c t1 Hw Ho1
               (Z.lt_le_incl _ _ Hao) Hfl _).
      rewrite Enop. change (bw_out (ts_bw (d_ts (setD_status BUSY_STATE s0)))) with (bw_out (ts_bw (d_ts t))).
      rewrite Hbw. exact Hb.
    + (* gzip *)
      assert (Ew1 : m1_wrap wbits = 2) by (apply m1_wrap_g; lia). rewrite Ew1 in Hwr, HI1.
      replace (15 <? wbits) with true in Hst by (symmetry; apply Z.ltb_lt; lia). cbv iota in Hst.
      rewrite (body_init_g flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Eh : gzip_header s0
                   = setD_status BUSY_STATE (setD_ts (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts s0))
                       (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s0)) s0)))
        by exact (gzip_header_eq s0).
      assert (Ecfg1 : d_cfg (gzip_header s0) = d_cfg t) by (rewrite Eh; reflexivity).
      assert (Ho1 : m1_open wbits (flush_pending (gzip_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (gzip_header s0))).
        apply (hdr_open wbits (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - apply hdrg_okw. lia.
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - rewrite Eh. apply hdrg_bw. exact Hbw.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_gzip_header _ _ _ _ _ HI1 Hdn).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_gzip_header _ _ _ Hside1).
        - rewrite Ecfg1. exact Hbnd. }
      exact (after_header2 HTF wbits (gzip_header s0) extra flush c t1 Hw Ho1
               (Z.lt_le_incl _ _ Hao) Hfl Hb).
Qed.

(** ** 4. fin and dead *)

Lemma deflate_fs_marker : forall flush t c t1, d_status t = FINISH_STATE -> mk_flush2 flush ->
  deflate flush t = DfRet c t1 -> c = Z_STREAM_ERROR /\ t1 = t.
Proof.
  intros flush t c t1 Hst Hm H. unfold deflate in H.
  replace (Z.ltb Z_BLOCK flush || Z.ltb flush 0) with false in H by (destruct Hm as [->|[->|[->| ->]]]; reflexivity).
  rewrite Hst in H. change (Z.eqb FINISH_STATE FINISH_STATE) with true in H.
  replace (negb (Z.eqb flush Z_FINISH)) with true in H by (destruct Hm as [->|[->|[->| ->]]]; reflexivity).
  cbn [andb] in H. injection H as <- <-. split; reflexivity.
Qed.

Lemma keep_dead2 : forall wbits t0 fed flush c t1, m1_wb_ok wbits ->
  d_status t0 = FINISH_STATE -> zs_in (d_strm t0) <> [] -> 0 < zs_availout (d_strm t0) ->
  m2_flush flush -> deflate flush t0 = DfRet c t1 ->
  m2_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hst Hin Hav Hfl0 H.
  assert (Hfl2 : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ mk_flush2 flush)
    by (destruct (m2f_cases _ Hfl0) as [E | [E | E]]; [left | right; left | right; right]; exact E).
  destruct Hfl2 as [Hnf | [Hfi | Hm]].
  3: { destruct (deflate_fs_marker flush t0 c t1 Hst Hm H) as (-> & ->).
       split; [split; [exact Hw | right; right; right; right; split; assumption] | intros E; discriminate E]. }
  all: assert (Hfl : flush = Z_NO_FLUSH \/ flush = Z_FINISH) by (first [left; exact Hnf | right; exact Hfi]).
  all: clear Hnf || clear Hfi.
  all: destruct (deflate_entry_fin flush t0 c t1 Hfl Hst Hav H)
         as [(_ & -> & ->) | (_ & [(_ & _ & -> & ->) | [(_ & _ & Hb) | (_ & Hb)]])].
  - split; [split; [exact Hw | right; right; right; right; split; assumption]
           | intros E; exfalso; exact (serr_not_end E)].
  - destruct (flush_pending_frame (setD_lastflush Z_FINISH t0)) as (_ & _ & _ & Estat & Ein & _).
    split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; right; right; right.
    change (d_status (flush_pending (setD_lastflush Z_FINISH t0)) = FINISH_STATE
            /\ zs_in (d_strm (flush_pending (setD_lastflush Z_FINISH t0))) <> []).
    rewrite Estat, Ein. split; [exact Hst | exact Hin].
  - destruct (flush_pending_frame (setD_lastflush Z_FINISH t0)) as (_ & _ & _ & Estat & Ein & _).
    rewrite (body_fin_in Z_FINISH (flush_pending (setD_lastflush Z_FINISH t0))
               ltac:(rewrite Estat; exact Hst) ltac:(rewrite Ein; exact Hin)) in Hb.
    injection Hb as <- <-.
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; right; right; right.
    unfold m1_dead. rewrite Estat, Ein. split; [exact Hst | exact Hin].
  - rewrite (body_fin_in Z_FINISH (setD_lastflush Z_FINISH t0) Hst Hin) in Hb. injection Hb as <- <-.
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; right; right; right. split; [exact Hst | exact Hin].
  - split; [split; [exact Hw | right; right; right; right; split; assumption]
           | intros E; exfalso; exact (serr_not_end E)].
  - destruct (flush_pending_frame (setD_lastflush Z_FINISH t0)) as (_ & _ & _ & Estat & Ein & _).
    split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; right; right; right.
    change (d_status (flush_pending (setD_lastflush Z_FINISH t0)) = FINISH_STATE
            /\ zs_in (d_strm (flush_pending (setD_lastflush Z_FINISH t0))) <> []).
    rewrite Estat, Ein. split; [exact Hst | exact Hin].
  - destruct (flush_pending_frame (setD_lastflush Z_FINISH t0)) as (_ & _ & _ & Estat & Ein & _).
    rewrite (body_fin_in Z_FINISH (flush_pending (setD_lastflush Z_FINISH t0))
               ltac:(rewrite Estat; exact Hst) ltac:(rewrite Ein; exact Hin)) in Hb.
    injection Hb as <- <-.
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; right; right; right.
    unfold m1_dead. rewrite Estat, Ein. split; [exact Hst | exact Hin].
  - rewrite (body_fin_in Z_FINISH (setD_lastflush Z_FINISH t0) Hst Hin) in Hb. injection Hb as <- <-.
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; right; right; right. split; [exact Hst | exact Hin].
Qed.

(** keep_fin0's four branches (       , M1Keep), over [m2_inv]. *)
Ltac fin_b1 Hw Hf :=
  split; [split; [exact Hw | right; right; right; left; exact Hf] | intros E; exfalso; exact (serr_not_end E)].
Ltac fin_b2 Hw Hf :=
  split; [| intros E; exfalso; exact (ok_not_end E)];
  split; [exact Hw|]; right; right; right; left;
  exact (m1_fin_lastflush _ _ _ _ (m1_fin_fp _ _ _ (m1_fin_lastflush _ _ _ _ Hf))).
Ltac fin_b3 Hw Hf Hv Hav Hne Hb t0 :=
  let Hf' := fresh "Hf'" in let Hst' := fresh "Hst'" in let Hwr' := fresh "Hwr'" in let Hla' := fresh "Hla'" in
  let Hin' := fresh "Hin'" in let Hv' := fresh "Hv'" in let Hwn' := fresh "Hwn'" in
  pose proof (m1_fin_fp _ _ _ (m1_fin_lastflush _ _ _ Z_FINISH Hf)) as Hf';
  pose proof Hf' as (_ & _ & _ & Hst' & Hwr' & Hla' & Hin' & _ & Hv');
  rewrite (M1Entry.body_fin _ Hst' Hin' Hla') in Hb;
  assert (Hwn' : Z.leb (d_wrap (flush_pending (setD_lastflush Z_FINISH t0))) 0 = true)
    by (rewrite Hwr'; apply Z.leb_le; match goal with |- - m1_wrap ?w <= 0 => pose proof (m1_wrap_nonneg w) end; lia);
  rewrite Hwn' in Hb; cbv iota in Hb; injection Hb as <- <-;
  split; [split; [exact Hw | right; right; right; left; exact Hf'] |];
  intros _; split; [exact Hf'|];
  apply fp_drained; [exact Hv | exact (Z.lt_le_incl _ _ Hav) | exact Hne].
Ltac fin_b4 Hw Hf Hst Hin Hla Hwneg Hbw Hb t0 :=
  let Hf' := fresh "Hf'" in
  pose proof (m1_fin_lastflush _ _ _ Z_FINISH Hf) as Hf';
  rewrite (M1Entry.body_fin (setD_lastflush Z_FINISH t0) Hst Hin Hla) in Hb;
  cbn [d_wrap setD_lastflush] in Hb;
  rewrite Hwneg in Hb; cbv iota in Hb; injection Hb as <- <-;
  split; [split; [exact Hw | right; right; right; left; exact Hf'] |];
  intros _; split; [exact Hf' | exact Hbw].

Lemma keep_fin2 : forall wbits t0 fed flush c t1, m1_wb_ok wbits -> m1_fin wbits t0 fed ->
  0 < zs_availout (d_strm t0) -> m2_flush flush -> deflate flush t0 = DfRet c t1 ->
  m2_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hf Hav Hfl0 H.
  pose proof Hf as (_ & _ & _ & Hst & Hwr & Hla & Hin & _ & Hv).
  assert (Hwneg : Z.leb (d_wrap t0) 0 = true) by (rewrite Hwr; apply Z.leb_le; pose proof (m1_wrap_nonneg wbits); lia).
  destruct (m2f_cases _ Hfl0) as [Hnf | [Hfi | Hm]].
  3: { destruct (deflate_fs_marker flush t0 c t1 Hst Hm H) as (-> & ->).
       split; [split; [exact Hw | right; right; right; left; exact Hf] | intros E; discriminate E]. }
  all: assert (Hfl : flush = Z_NO_FLUSH \/ flush = Z_FINISH) by (first [left; exact Hnf | right; exact Hfi]).
  all: destruct (deflate_entry_fin flush t0 c t1 Hfl Hst Hav H)
         as [(_ & -> & ->) | (_ & [(_ & _ & -> & ->) | [(_ & Hne & Hb) | (Hbw & Hb)]])].
  - fin_b1 Hw Hf.
  - fin_b2 Hw Hf.
  - fin_b3 Hw Hf Hv Hav Hne Hb t0.
  - fin_b4 Hw Hf Hst Hin Hla Hwneg Hbw Hb t0.
  - fin_b1 Hw Hf.
  - fin_b2 Hw Hf.
  - fin_b3 Hw Hf Hv Hav Hne Hb t0.
  - fin_b4 Hw Hf Hst Hin Hla Hwneg Hbw Hb t0.
Qed.

(** ** 5. M2_keep *)

Theorem m2_keep : M2TrailerFin -> KeepClosing2 -> M2_keep.
Proof.
  intros HTF HKC wbits t fed o c t1 Hinv Hok Hstep.
  destruct o as [extra ao flush | lv st]; [| destruct Hok].
  pose proof Hok as Hok'. destruct Hok as (Hex & Hao & Hfl). cbn [rt_op_step op_fed] in Hstep |- *.
  destruct Hinv as (Hw & [Hi | [Ho | [Hc | [Hf | Hd]]]]).
  - exact (keep_init2 HTF wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl Hstep).
  - exact (keep_open2 HTF wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl Hstep).
  - exact (HKC wbits t fed extra ao flush c t1 Hw Hc Hok' Hstep).
  - pose proof Hf as (_ & _ & _ & Hst & _).
    destruct extra as [|x ex].
    + rewrite app_nil_r.
      exact (keep_fin2 wbits _ fed flush c t1 Hw (m1_fin_ncr wbits t fed ao Hf) Hao Hfl Hstep).
    + exact (keep_dead2 wbits (next_call_rt t (zs_in (d_strm t) ++ x :: ex) ao) _ flush c t1 Hw Hst
               (app_not_nil (zs_in (d_strm t)) (x :: ex) ltac:(discriminate)) Hao Hfl Hstep).
  - destruct Hd as (Hst & Hin).
    exact (keep_dead2 wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) _ flush c t1 Hw Hst
             (app_not_nil_l (zs_in (d_strm t)) extra Hin) Hao Hfl Hstep).
Qed.
