(** * ZL2.DhInitX —        DH, classes H and R (       's class kit): the stream's first call at a partial / sync /
      full flush, from deflateInit2's state.

    OWNER: mmap-port (          ; DH's 1.3.1 composition). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    DhInitS's argument over M2KitHRK's kit (a class state [CSt], a loop [lp], the frame hypotheses), stated in a
    section with the kit's own hypotheses (as g-residue's D4cHR is):
    - [init_split_x]: the first call from [m1_init_k], split at the header (M2KitHRK.keep_init_x's proof, stopped
      before its last step);
    - [init_mark_x]: at a marker, it leaves last_flush at -1 when it fills the room, and else ends on J1's flush
      point (D4cHR.run_full_x / run_break_x from the open state after the header).
    [init_mark_h] / [init_mark_r] instantiate it with M2FaceHR's arguments. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTailS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1Status M1Calls M1Run M1Entry M1Init M1Hdr M1Keep M1Keep3
  M1Start M1ClsHR M1Kit M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Small M2CallS M2Keep M2Close
  M2HRFill M2HRTail M2HRRun M2HRWalkH M2HRWalkR M2KitHR M2KitHRK M2FaceHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require M2HRCallH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D4cFold D4cMark D4cCall D4cJ1 D4cChain D4cHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame J1FrameE2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** feed a kit lemma the section's hypotheses, in its own order *)
Ltac kit_spec H :=
  repeat match type of H with
         | ?A -> ?B => match type of A with Prop => specialize (H ltac:(assumption)) end
         end.

Section KitI.
Variable CSt : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Variable lp : nat -> Z -> DSt -> option BlockState * DSt.

Hypothesis H_disp : forall flush s, m1_cfg_x X (d_cfg s) ->
  dispatch flush s = match lp (ds_fuel s) flush s with
                     | (Some bs, s') => (bs, s')
                     | (None, s') => ds_tail flush false false s'
                     end.
Hypothesis H_loop : forall g wrap slid Ins toks s f, GeomOk2 g (dg_w_bits g) (dg_hash_bits g) -> 0 < dg_level g ->
  CSt g wrap slid Ins toks s ->
  f <> Z_NO_FLUSH ->
  exists ob s' evs slid' Ins' toks',
    lp (ds_fuel s) f s = (ob, s')
    /\ CSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s
    /\ ((ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
         /\ ls_strstart (d_ls s') < 2 * dg_w_size g)
        \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0)).
Hypothesis H_facts : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s ->
  d_cfg s = g /\ d_wrap s = wrap /\ WinInv g slid (d_ls s) (d_strm s) /\ DfSide (d_ls s) /\ BsFloor g s
  /\ 0 <= zs_availout (d_strm s).
Hypothesis H_brk : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 ->
  DsInv g wrap slid Ins toks (ins_view s).
Hypothesis H_mk : forall g wrap slid Ins s, DsInvP g wrap slid Ins [] s -> ls_insert (d_ls s) = 0 ->
  BsFloor g s -> DfSide (d_ls s) -> 0 <= zs_availout (d_strm s) -> Forall (WinOkTok (dg_max_dist g)) [] ->
  CSt g wrap slid Ins [] s.
Hypothesis H_ncr : forall g wrap slid Ins toks t extra ao, CSt g wrap slid Ins toks t ->
  Forall (fun b => 0 <= b < 256) extra -> 0 <= ao ->
  CSt g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Hypothesis H_lf : forall g wrap slid Ins toks t f, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (setD_lastflush f t).
Hypothesis H_fp : forall g wrap slid Ins toks t, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (flush_pending t).
Hypothesis H_bw : forall g wrap slid Ins toks t b, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (setD_ts (set_bw b (d_ts t)) t).
Hypothesis H_win : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s ->
  Forall (WinOkTok (dg_max_dist g)) toks.

Local Notation opn := (m2_open_x CSt X).

Lemma init_split_x : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> m1_init_k X wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush -> extra <> [] ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  exists s1, opn wbits (flush_pending s1) ([] ++ extra) /\ bw_wf (ts_bw (d_ts s1))
    /\ (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
        then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
        else deflate_run flush (flush_pending s1)) = DfRet c t1.
Proof.
  intros wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl Hne H.
  pose proof (hdr_open_x CSt X) as HOX. kit_spec HOX.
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
  pose proof (side_x_lastflush _ _ flush (side_x_ncr _ _ (zs_in (d_strm t) ++ extra) ao Hside)) as Hside1.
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
      assert (Ho1 : opn wbits (flush_pending (zlib_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (zlib_header s0))).
        apply (HOX wbits (zlib_header s0) (hdrzw (dg_w_bits (d_cfg t)) (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - rewrite Hwb. apply hdrzw_ok; [lia | exact Hw | exact Hlv].
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - exact Hbw1.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_zlib_headerw _ _ _ _ _ HI1 Hdn Hss).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_x_zlib_headerw _ _ Hside1 Hss).
        - rewrite Eh. exact (Z.lt_le_incl _ _ Hao).
        - rewrite Ecfg1. exact Hbnd. }
      exists (zlib_header s0). split; [exact Ho1|]. split; [rewrite Hbw1; apply Hwf0 | exact Hb].
    + (* raw: no header; INIT_STATE becomes BUSY_STATE *)
      assert (Ew1 : m1_wrap wbits = 0) by (apply m1_wrap_r; lia). rewrite Ew1 in Hwr, HI1.
      replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
      rewrite (body_init_r flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Enop : flush_pending (setD_status BUSY_STATE s0) = setD_status BUSY_STATE s0)
        by (apply flush_pending_nop; [exact Hbw | exact (Z.lt_le_incl _ _ Hav0)]).
      assert (Ho1 : opn wbits (flush_pending (setD_status BUSY_STATE s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (setD_status BUSY_STATE s0))).
        apply (HOX wbits (setD_status BUSY_STATE s0) []).
        - apply hdr_ok_raw. lia.
        - reflexivity.
        - rewrite Ew1. exact Hwr.
        - exact Hout.
        - exact Hbw.
        - exact Hdn.
        - rewrite Ew1. exact (dsinv_setstatus _ _ _ _ _ _ BUSY_STATE HI1).
        - exact Hcfg.
        - exact (side_x_setstatus _ _ BUSY_STATE Hside1).
        - exact (Z.lt_le_incl _ _ Hao).
        - exact Hbnd. }
      exists (setD_status BUSY_STATE s0). split; [exact Ho1|].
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
      assert (Ho1 : opn wbits (flush_pending (gzip_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (gzip_header s0))).
        apply (HOX wbits (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - apply hdrg_okw. lia.
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - exact Hbw1.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_gzip_header _ _ _ _ _ HI1 Hdn).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_x_gzip_header _ _ Hside1).
        - rewrite Eh. exact (Z.lt_le_incl _ _ Hao).
        - rewrite Ecfg1. exact Hbnd. }
      exists (gzip_header s0). split; [exact Ho1|]. split; [rewrite Hbw1; apply Hwf0 | exact Hb].
Qed.

Theorem init_mark_x : forall wbits t fed extra ao f c t1, m1_wb_ok wbits -> m1_init_k X wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f -> extra <> [] ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  (zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1)
  /\ (zs_availout (d_strm t1) <> 0 ->
      J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) (fed ++ extra)).
Proof using CSt X lp H_disp H_loop H_facts H_brk H_mk H_fp H_bw H_win.
  intros wbits t fed extra ao f c t1 Hw Hi Hex Hao Hf Hne Hd.
  assert (Ef : fed = []) by (destruct Hi as (_ & _ & E & _); exact E). subst fed.
  assert (Hfl : m2_flush f) by (destruct Hf as [-> | [-> | ->]]; unfold m2_flush; tauto).
  destruct (init_split_x wbits t [] extra ao f c t1 Hw Hi Hex Hao Hfl Hne Hd) as (s1 & Ho & Hwf & Hb).
  revert Hb. destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)) eqn:Ep; intros Hb.
  - injection Hb as _ <-. split; [intros _; reflexivity|].
    intros A. exfalso.
    change (zs_availout (d_strm (flush_pending s1)) <> 0) in A.
    destruct (fp_drained s1 Hwf A) as (E & _). rewrite E in Ep. discriminate Ep.
  - destruct (w_of_opn CSt X _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw2).
    pose proof (run_full_x CSt X lp) as RF. kit_spec RF.
    pose proof (run_break_x CSt X lp) as RB. kit_spec RB.
    split.
    + intros A. exact (RF wbits (flush_pending s1) ([] ++ extra) hdr its slid Ins toks f c t1 Hw2 Hf Hb A).
    + intros A. exact (proj1 (proj2 (RB wbits (flush_pending s1) ([] ++ extra) hdr its slid Ins toks f c t1 Hw2 Hf Hb A))).
Qed.

End KitI.

(** ** The two instances (M2FaceHR's arguments) *)

Theorem init_mark_h : forall wbits t fed extra ao f c t1, m1_wb_ok wbits -> m1_init_k Z_HUFFMAN_ONLY wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f -> extra <> [] ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  (zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1)
  /\ (zs_availout (d_strm t1) <> 0 ->
      J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) (fed ++ extra)).
Proof.
  apply (init_mark_x HSt Z_HUFFMAN_ONLY dh_loop);
    first [ exact dispatch_h | exact hst_facts | exact hst_brk | exact hst_mk | exact hst_ncr | exact hst_lf
          | exact hst_fp | exact hst_bw | exact M2HRWalkH.hst_win
          | exact (fun g wrap slid Ins toks s f Hg Hlv HS Hf =>
                     M2HRCallH.huff_loop_p g (dg_w_bits g) (dg_hash_bits g) wrap slid Ins toks s f Hg HS Hf) ].
Qed.

Theorem init_mark_r : forall wbits t fed extra ao f c t1, m1_wb_ok wbits -> m1_init_k Z_RLE wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f -> extra <> [] ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  (zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1)
  /\ (zs_availout (d_strm t1) <> 0 ->
      J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) (fed ++ extra)).
Proof.
  apply (init_mark_x RSt Z_RLE dr_loop);
    first [ exact dispatch_r | exact rst_facts | exact rst_brk | exact rst_mk | exact rst_ncr | exact rst_lf
          | exact rst_fp | exact rst_bw | exact M2HRWalkR.rst_win
          | exact (fun g wrap slid Ins toks s f Hg Hlv HS Hf =>
                     rle_loop_p g (dg_w_bits g) (dg_hash_bits g) wrap slid Ins toks s f Hg Hlv HS Hf) ].
Qed.
