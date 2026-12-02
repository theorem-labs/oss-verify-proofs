(** * ZL2.DhInitS —        DH, class SF0: the stream's first call at a partial / sync / full flush, from deflateInit2's
      state, as D4c's marker calls from the open state.

    OWNER: mmap-port (          ; DH's 1.3.1 composition). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    D4c gives the flush point for marker calls from M2's open state.  The harness's first step may be a marker step,
    and its first call starts at deflateInit2's state ([m1_init]): it writes the header, and then runs deflate_run
    from M2's open state (            's M2Keep.keep_init2 shows the same path for the keep).
    - [init_split2]: that call, split at the header (keep_init2's proof, stopped before its last step);
    - [fp_of_markbreak]: D4cCall's [MarkBreak] is a [J1FlushPoint2] (g-residue's D4cJ1.point_j1e2, on
      m2_marker_point_tail's marker clause);
    - [init_mark_s]: the first call leaves last_flush at -1 when it fills the room, and else ends on the flush point. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec EmitSym Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1Status M1Run M1Run2 M1Entry M1Init M1Hdr M1Keep M1Keep2
  M1Keep3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Pend M2Inv M2Frame M2Open M2Small M2CallS M2RunS M2RunF M2Walk M2NoFl M2Fin M2FinR M2Keep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D4cFold D4cMark D4cCall D4cJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame J1FrameE2.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The first call, split at the header *)

Lemma init_split2 : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits ->
  m1_init wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush -> extra <> [] ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  exists s1, m1_open wbits (flush_pending s1) ([] ++ extra) /\ 0 <= zs_availout (d_strm s1)
    /\ bw_wf (ts_bw (d_ts s1))
    /\ (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
        then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
        else deflate_run flush (flush_pending s1)) = DfRet c t1.
Proof.
  intros wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl Hne H.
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
  assert (Hwf0 : forall hdr, bw_wf (mkBW hdr 0 0))
    by (intros hdr; unfold bw_wf; cbn [bw_valid bw_buf]; rewrite Z.pow_0_r; unfold Buf_size; lia).
  destruct (deflate_entry_m2 flush t0 c t1 Hfl Hst0' Hav0 H) as [(Hne' & _) | (_ & [(Hin0 & -> & ->) | Hb])].
  - exfalso. exact (Hne' Hbw0).
  - exfalso. rewrite Ein0 in Hin0. exact (Hne Hin0).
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
      assert (Hbw1 : ts_bw (d_ts (zlib_header s0)) = mkBW (hdrzw (dg_w_bits (d_cfg t)) (dg_level (d_cfg t)) (dg_strategy (d_cfg t))) 0 0)
        by (rewrite Eh; apply hdrzw_bw; exact Hbw).
      assert (Ho1 : m1_open wbits (flush_pending (zlib_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (zlib_header s0))).
        apply (hdr_open wbits (zlib_header s0) (hdrzw (dg_w_bits (d_cfg t)) (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - rewrite Hwb. apply hdrzw_ok; [lia | exact Hw | exact Hlv].
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - exact Hbw1.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_zlib_headerw _ _ _ _ _ HI1 Hdn Hss).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_zlib_headerw _ _ _ Hside1 Hss).
        - rewrite Ecfg1. exact Hbnd. }
      exists (zlib_header s0). split; [exact Ho1|]. split; [exact (Z.lt_le_incl _ _ Hao)|].
      split; [rewrite Hbw1; apply Hwf0 | exact Hb].
    + (* raw: no header; INIT_STATE becomes BUSY_STATE *)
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
      exists (setD_status BUSY_STATE s0). split; [exact Ho1|]. split; [exact (Z.lt_le_incl _ _ Hao)|].
      split; [change (bw_wf (ts_bw (d_ts t))); rewrite Hbw; apply Hwf0|].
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
      assert (Hbw1 : ts_bw (d_ts (gzip_header s0)) = mkBW (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t))) 0 0)
        by (rewrite Eh; apply hdrg_bw; exact Hbw).
      assert (Ho1 : m1_open wbits (flush_pending (gzip_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (gzip_header s0))).
        apply (hdr_open wbits (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - apply hdrg_okw. lia.
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - exact Hbw1.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_gzip_header _ _ _ _ _ HI1 Hdn).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_gzip_header _ _ _ Hside1).
        - rewrite Ecfg1. exact Hbnd. }
      exists (gzip_header s0). split; [exact Ho1|]. split; [exact (Z.lt_le_incl _ _ Hao)|].
      split; [rewrite Hbw1; apply Hwf0 | exact Hb].
Qed.

(** ** 2. D4c's marker break is J1's flush point *)

Lemma fp_of_markbreak : forall wbits t1 fed hdr f, m1_hdr_ok wbits hdr -> MarkBreak wbits t1 fed hdr f ->
  J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) fed.
Proof.
  intros wbits t1 fed hdr f Hh (its0 & m & slid' & Ins' & Hw & Hpa & Hsy & Hout & Hv & Hin & Hla & Hbs).
  assert (Hm : m = SAlign \/ m = SStored0).
  { destruct (Z.eq_dec f Z_PARTIAL_FLUSH) as [E|N]; [left; exact (Hpa E) | right; exact (Hsy N)]. }
  destruct (m2_marker_point_tail wbits t1 fed hdr its0 m slid' Ins' [] Hw Hm Hout Hv Hin Hla Hbs)
    as (body & B & T & n & Eo & Eb & Hdn & _ & _ & Hj).
  exact (point_j1e2 wbits hdr (zs_out (d_strm t1)) fed body B T n Hh Eo Eb Hdn Hj).
Qed.

(** ** 3. The first call at a marker *)

Theorem init_mark_s : forall wbits t fed extra ao f c t1, m1_wb_ok wbits -> m1_init wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f -> extra <> [] ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  (zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1)
  /\ (zs_availout (d_strm t1) <> 0 ->
      J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) (fed ++ extra)).
Proof.
  intros wbits t fed extra ao f c t1 Hw Hi Hex Hao Hf Hne Hd.
  assert (Ef : fed = []) by (destruct Hi as (_ & _ & E & _); exact E). subst fed.
  assert (Hfl : m2_flush f) by (destruct Hf as [-> | [-> | ->]]; unfold m2_flush; tauto).
  destruct (init_split2 wbits t [] extra ao f c t1 Hw Hi Hex Hao Hfl Hne Hd) as (s1 & Ho & Hav & Hwf & Hb).
  revert Hb. destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)) eqn:Ep; intros Hb.
  - injection Hb as _ <-. split; [intros _; reflexivity|].
    intros A. exfalso.
    change (zs_availout (d_strm (flush_pending s1)) <> 0) in A.
    destruct (fp_drained s1 Hwf A) as (E & _). rewrite E in Ep. discriminate Ep.
  - pose proof (m2_open_of_m1 _ _ _ Ho (flush_pending_avo_nonneg s1 Hav)) as Ho2.
    destruct (m2_open_w_of _ _ _ Ho2) as (hdr & its & slid & Ins & toks & Hw2).
    split.
    + intros A. exact (run_full wbits (flush_pending s1) ([] ++ extra) hdr its slid Ins toks f c t1 Hw2 Hf Hb A).
    + intros A. pose proof Hw2 as (Hh & _).
      exact (fp_of_markbreak wbits t1 ([] ++ extra) hdr f Hh
               (run_break wbits (flush_pending s1) ([] ++ extra) hdr its slid Ins toks f c t1 Hw2 Hf Hb A)).
Qed.
