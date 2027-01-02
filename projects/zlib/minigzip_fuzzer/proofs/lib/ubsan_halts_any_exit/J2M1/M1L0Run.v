(** * J2M1.M1L0Run — M1's keep and face at level 0 (pc-inflate, 2026-11-03)

    - [deflate_stored_l0]: the copy loop, the window update and the tail, from level 0's open state.
    - [run_open0]: deflate_run from an open state.
    - [keep_open0] / [keep_init0] / [keep_closing0l]: the three level-0 states through one call; the FINISH_STATE
      states' keeps are        's M1Tail lemmas (r2; M1Kit r1's Tail section, moved), at [I := m1_init0],
      [O := m1_opc0], [C := m1_closing].
    - [m1_keep0 : M1_keep0], and [m1_face_l0 : M1ClsHR.M1_face_L0]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwTally SwInv SwEv SwStep RtSession.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import M1Session M1Trail M1Init M1Hdr M1Entry M1Run M1Status M1Keep M1Close M1End
  M1Tail M1ClsHR M1L0Session M1L0Dec M1L0Frame M1L0Step M1L0Trip M1L0Loop M1L0Win M1L0Tail M1L0Close M1L0Start.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. deflate_stored *)

Theorem deflate_stored_l0 : forall wbits fed flush t bst t',
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  m1_open0 wbits t fed -> bw_out (ts_bw (d_ts t)) = [] -> 0 <= zs_availout (d_strm t) ->
  deflate_stored flush t = (bst, t') ->
  (bst = NeedMore /\ m1_open0 wbits t' fed)
  \/ ((bst = FinishStarted \/ bst = FinishDone) /\ flush = Z_FINISH
      /\ exists hdr blks fin, dl_fin wbits fed hdr blks fin t').
Proof.
  intros wbits fed flush t bst t' Hfl Ho Hq Hao E.
  pose proof Ho as (hdr0 & blks0 & slid0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfed0 & Hcfg).
  pose proof (g2_ws _ _ _ (proj1 Hcfg)) as Hws. change (2 ^ 15) with 32768 in Hws.
  pose proof Hcfg as (_ & _ & Hpbs & _ & _).
  unfold deflate_stored in E. cbv zeta in E. rewrite Hpbs, Hws in E.
  change (zmin (65536 - 5) 32768) with 32768 in E.
  destruct (dl_of_open0 _ _ _ Ho Hq Hao) as (hdr & slid & blks & Hi).
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm t) / 5) + 3) flush 32768 t) as [last0 s1] eqn:El.
  cbn [fst snd] in E.
  destruct (dst_loop_l0 _ _ _ _ _ _ _ _ _ _ _ Hfl Hi El) as [(-> & blks1 & Hi1) | (-> & Ef & blks1 & fin & Hf1)].
  - change (negb (0 =? 0)) with false in E. cbv iota in E.
    destruct (win_update_l0 wbits fed (d_strm t) hdr slid blks1 s1 (d_cfg t)
                (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) Hi1 Hcfg Hfed0 eq_refl) as (Ho3 & Hq3 & _).
    destruct (dst_tail_l0 wbits fed flush (d_cfg t) _ bst t' Hfl Hcfg Ho3 Hq3 E)
      as [(-> & Ho') | (-> & Ef & H)].
    + left. split; [reflexivity | exact Ho'].
    + right. split; [left; reflexivity|]. split; [exact Ef | exact H].
  - change (negb (1 =? 0)) with true in E. cbv iota in E. injection E as <- <-.
    right. split; [right; reflexivity|]. split; [exact Ef|].
    exists hdr, blks1, fin. apply dl_fin_after. exact Hf1.
Qed.

(** ** 2. The final block's state, at FINISH_STATE, is level 0's closing state *)

Lemma closing0_of_fin : forall wbits fed hdr blks fin t, dl_fin wbits fed hdr blks fin t ->
  m1_closing0 wbits (setD_status FINISH_STATE t) fed.
Proof.
  intros wbits fed hdr blks fin t [A B C D E F G H I J K L M N].
  exists hdr, blks, fin. cbn [d_status d_wrap d_strm d_ts d_cfg d_ls setD_status].
  split; [exact A|]. split; [reflexivity|]. repeat (split; [eassumption|]). exact D.
Qed.

Lemma dispatch_l0 : forall flush s, dg_level (d_cfg s) = 0 -> dispatch flush s = deflate_stored flush s.
Proof. intros flush s H. unfold dispatch. rewrite H. reflexivity. Qed.

(** ** 3. deflate_run from an open state *)

Theorem run_open0 : forall wbits s fed flush c t1,
  (wbits = 15 \/ wbits = 31) -> m1_open0 wbits s fed -> bw_out (ts_bw (d_ts s)) = [] ->
  0 <= zs_availout (d_strm s) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> deflate_run flush s = DfRet c t1 ->
  m1_inv0 wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s fed flush c t1 Hw Ho Hq Hao Hfl Hrun.
  pose proof Ho as (hdr0 & blks0 & slid0 & _ & Hst & Hwr & _ & _ & _ & _ & _ & _ & _ & Hla & _ & _ & Hcfg).
  pose proof Hcfg as (_ & Hlv & _ & _ & _).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite (dispatch_l0 flush s Hlv) in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun.
  assert (Hwp : Z.leb (m1_wrap wbits) 0 = false) by (destruct Hw as [-> | ->]; reflexivity).
  destruct Hfl as [Ef | Ef]; subst flush.
  - change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true in Hrun. cbn [negb andb] in Hrun.
    rewrite orb_false_r in Hrun. revert Hrun.
    destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)) eqn:Ecnd;
      intros Hrun; cbv iota in Hrun.
    + destruct (deflate_stored Z_NO_FLUSH s) as [bs sa] eqn:Eds.
      destruct (deflate_stored_l0 wbits fed Z_NO_FLUSH s bs sa (or_introl eq_refl) Ho Hq Hao Eds)
        as [(-> & Ho') | (_ & Ef & _)]; [|discriminate Ef].
      injection Hrun as <- <-.
      split; [| intros E; exfalso; exact (ok_not_end E)].
      split; [exact Hw|]. right; left. left.
      destruct (Z.eqb (zs_availout (d_strm sa)) 0); [apply open0_lastflush|]; exact Ho'.
    + change (negb (Z.eqb Z_NO_FLUSH Z_FINISH)) with true in Hrun. cbv iota in Hrun. injection Hrun as <- <-.
      split; [split; [exact Hw | right; left; left; exact Ho] | intros E; exfalso; exact (ok_not_end E)].
  - change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Hrun. cbn [negb andb] in Hrun.
    rewrite orb_true_r in Hrun. cbv iota in Hrun.
    destruct (deflate_stored Z_FINISH s) as [bs sa] eqn:Eds.
    destruct (deflate_stored_l0 wbits fed Z_FINISH s bs sa (or_intror eq_refl) Ho Hq Hao Eds)
      as [(-> & Ho') | ([-> | ->] & _ & hdr & blks & fin & Hf)].
    + injection Hrun as <- <-.
      split; [| intros E; exfalso; exact (ok_not_end E)].
      split; [exact Hw|]. right; left. left.
      destruct (Z.eqb (zs_availout (d_strm sa)) 0); [apply open0_lastflush|]; exact Ho'.
    + injection Hrun as <- <-.
      pose proof (closing0_of_fin _ _ _ _ _ _ Hf) as Hc.
      split; [| intros E; exfalso; exact (ok_not_end E)].
      split; [exact Hw|]. right; left. right.
      match goal with |- context [if ?b then _ else _] => destruct b end;
        [apply closing0_lastflush|]; exact Hc.
    + pose proof (closing0_of_fin _ _ _ _ _ _ Hf) as Hc.
      change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in Hrun. cbv iota in Hrun.
      pose proof Hf as [_ _ Hwr' _ _ _ _ _ _ _ _ _ _ _].
      change (d_wrap (setD_status FINISH_STATE sa)) with (d_wrap sa) in Hrun. rewrite Hwr', Hwp in Hrun.
      cbv iota in Hrun.
      destruct (m1_trailer_fin0 wbits _ fed c t1 Hw Hc Hrun) as (Hfn & He).
      split; [split; [exact Hw | right; right; right; left; exact Hfn] | exact He].
Qed.

(** ** 4. One call from each level-0 state *)

Lemma keep_open0 : forall wbits t fed extra ao flush c t1, (wbits = 15 \/ wbits = 31) -> m1_open0 wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m1_inv0 wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl H.
  pose proof (open0_ncr wbits t fed extra ao Ho Hex) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in Ho0, H.
  pose proof Ho0 as (hdr & blks & slid & _ & Hst0 & _ & _ & Hv0 & _).
  assert (Hst0' : d_status t0 <> FINISH_STATE) by (rewrite Hst0; intros E; discriminate E).
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  destruct (deflate_entry_nf flush t0 c t1 Hfl Hst0' Hav0 H)
    as [(Hne & [(Ea & -> & ->) | (Ea & Hb)]) | (Hbw & [(Hin & -> & ->) | Hb])].
  - split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; left; left.
    exact (open0_lastflush _ _ _ _ (open0_fp _ _ _ (open0_lastflush _ _ _ _ Ho0))).
  - pose proof (open0_fp _ _ _ (open0_lastflush _ _ _ flush Ho0)) as Ho1.
    assert (Hst1 : d_status (flush_pending (setD_lastflush flush t0)) = BUSY_STATE)
      by (rewrite fp_status; exact Hst0).
    rewrite (body_busy flush _ Hst1) in Hb.
    assert (Hq1 : bw_out (ts_bw (d_ts (flush_pending (setD_lastflush flush t0)))) = [])
      by (apply fp_drained; [exact Hv0 | change (0 <= zs_availout (d_strm t0)); lia | exact Ea]).
    exact (run_open0 wbits _ (fed ++ extra) flush c t1 Hw Ho1 Hq1
             (flush_pending_avo_nonneg (setD_lastflush flush t0) (Z.lt_le_incl _ _ Hav0)) Hfl Hb).
  - split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; left; left. exact (open0_lastflush _ _ _ _ Ho0).
  - rewrite (body_busy flush (setD_lastflush flush t0) Hst0) in Hb.
    exact (run_open0 wbits _ (fed ++ extra) flush c t1 Hw (open0_lastflush _ _ _ flush Ho0) Hbw
             (Z.lt_le_incl _ _ Hav0) Hfl Hb).
Qed.

Lemma keep_closing0l : forall wbits t0 fed flush c t1, (wbits = 15 \/ wbits = 31) -> m1_closing0 wbits t0 fed ->
  0 < zs_availout (d_strm t0) -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> deflate flush t0 = DfRet c t1 ->
  m1_inv0 wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hc Hav Hfl H.
  pose proof Hc as (hdr & blks & fin & _ & Hst & Hwr & _ & _ & _ & _ & _ & Hla & Hin & _).
  assert (Hwpos : forall t, d_wrap t = m1_wrap wbits -> Z.leb (d_wrap t) 0 = false)
    by (intros t Et; rewrite Et; destruct Hw as [-> | ->]; reflexivity).
  destruct (deflate_entry_fin flush t0 c t1 Hfl Hst Hav H)
    as [(_ & -> & ->) | (_ & [(_ & _ & -> & ->) | [(_ & Hne & Hb) | (Hbw & Hb)]])].
  - split; [split; [exact Hw | right; left; right; exact Hc] | intros E; exfalso; exact (serr_not_end E)].
  - split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; left; right.
    exact (closing0_lastflush _ _ _ _ (closing0_fp _ _ _ (closing0_lastflush _ _ _ _ Hc))).
  - pose proof (closing0_fp _ _ _ (closing0_lastflush _ _ _ Z_FINISH Hc)) as Hc'.
    pose proof Hc' as (hdr' & blks' & fin' & _ & Hst' & Hwr' & _ & _ & _ & _ & _ & Hla' & Hin' & _).
    rewrite (body_fin _ Hst' Hin' Hla'), (Hwpos _ Hwr') in Hb. cbv iota in Hb.
    destruct (m1_trailer_fin0 wbits _ fed c t1 Hw Hc' Hb) as (Hf & He).
    split; [split; [exact Hw | right; right; right; left; exact Hf] | exact He].
  - pose proof (closing0_lastflush _ _ _ Z_FINISH Hc) as Hc'.
    rewrite (body_fin (setD_lastflush Z_FINISH t0) Hst Hin Hla) in Hb.
    change (d_wrap (setD_lastflush Z_FINISH t0)) with (d_wrap t0) in Hb.
    rewrite (Hwpos _ Hwr) in Hb. cbv iota in Hb.
    destruct (m1_trailer_fin0 wbits _ fed c t1 Hw Hc' Hb) as (Hf & He).
    split; [split; [exact Hw | right; right; right; left; exact Hf] | exact He].
Qed.

(** ** 5. The first call: the header, then the run *)

Lemma hdrz_l0 : forall st, hdrz 0 st = hdrz 1 st.
Proof.
  intros st. unfold hdrz, zh. cbv zeta. change (0 <? 2) with true. change (1 <? 2) with true.
  rewrite !orb_true_r. reflexivity.
Qed.

Lemma hdr_open0 : forall wbits s1 hdr,
  m1_hdr_ok wbits hdr -> d_status s1 = BUSY_STATE -> d_wrap s1 = m1_wrap wbits ->
  zs_out (d_strm s1) = [] -> ts_bw (d_ts s1) = mkBW hdr 0 0 -> zs_done (d_strm s1) = [] ->
  WinInv (d_cfg s1) 0 (d_ls s1) (d_strm s1) -> ls_blockstart (d_ls s1) = 0 -> ls_lookahead (d_ls s1) = 0 ->
  CkInv (m1_wrap wbits) (d_strm s1) -> m1_cfg0 (d_cfg s1) ->
  m1_open0 wbits (flush_pending s1) (zs_in (d_strm s1)).
Proof.
  intros wbits s1 hdr Hh Hst Hw Hout Hbw Hdn Hwin Hbs Hla Hck Hcfg.
  apply open0_fp. exists hdr, [], 0.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|].
  split; [rewrite Hout, Hbw; cbn [bw_out app]; rewrite app_nil_r; reflexivity|].
  split; [rewrite Hbw; reflexivity|]. split; [rewrite Hbw; reflexivity|]. split; [constructor|].
  split; [rewrite Hbs; reflexivity|]. split; [exact Hwin|].
  split; [rewrite Hbs; pose proof (wi_ss _ _ _ _ Hwin); lia|]. split; [exact Hla|].
  split; [exact Hck|]. split; [rewrite Hdn; reflexivity | exact Hcfg].
Qed.

Lemma keep_init0 : forall wbits t fed extra ao flush c t1, (wbits = 15 \/ wbits = 31) -> m1_init0 wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m1_inv0 wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl H.
  destruct Hi as (Hst & Hwr & -> & Hin & Hdn & Hout & Hbw & Hwin & Hbs & Hla & Hck & Hcfg).
  pose proof Hcfg as (Hgeo & Hlv & Hpbs & Hse & Hwb).
  pose proof (wi_done _ _ _ _ Hwin) as Hd. rewrite Hdn, Hla in Hd. change (zlen (@nil Z)) with 0 in Hd.
  assert (Hss : ls_strstart (d_ls t) = 0) by lia.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in H.
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  assert (Hst0' : d_status t0 <> FINISH_STATE).
  { change (d_status t <> FINISH_STATE). rewrite Hst. destruct (Z.eqb wbits 31); intros E; discriminate E. }
  assert (Hbw0 : bw_out (ts_bw (d_ts t0)) = []) by (change (bw_out (ts_bw (d_ts t)) = []); rewrite Hbw; reflexivity).
  assert (Ein0 : zs_in (d_strm t0) = [] ++ extra)
    by (change (zs_in (d_strm t) ++ extra = [] ++ extra); rewrite Hin; reflexivity).
  assert (Hwin0 : WinInv (d_cfg t0) 0 (d_ls t0) (d_strm t0)).
  { destruct Hwin as [A B C D E F G I J K]. constructor; try assumption.
    change (Forall (fun b => 0 <= b < 256) (zs_in (d_strm t) ++ extra)). rewrite Hin. exact Hex. }
  destruct (deflate_entry_nf flush t0 c t1 Hfl Hst0' Hav0 H) as [(Hne & _) | (_ & [(Hin0 & -> & ->) | Hb])].
  - exfalso. exact (Hne Hbw0).
  - (* the Z_BUF_ERROR corner: no bytes yet *)
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. left.
    rewrite Ein0 in Hin0. cbn [app] in Hin0. subst extra.
    split; [exact Hst|]. split; [exact Hwr|]. split; [reflexivity|].
    split; [change (zs_in (d_strm t) ++ [] = []); rewrite Hin; reflexivity|].
    split; [exact Hdn|]. split; [exact Hout|]. split; [exact Hbw|].
    split; [exact Hwin0|]. split; [exact Hbs|]. split; [exact Hla|].
    split; [exact Hck | exact Hcfg].
  - set (s0 := setD_lastflush flush t0) in Hb.
    assert (Hwin1 : WinInv (d_cfg s0) 0 (d_ls s0) (d_strm s0)) by exact Hwin0.
    assert (Hafter : forall s1, d_strm (flush_pending s1) = d_strm (flush_pending s1) ->
      m1_open0 wbits (flush_pending s1) ([] ++ extra) ->
      (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
       then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
       else deflate_run flush (flush_pending s1)) = DfRet c t1 ->
      0 <= zs_availout (d_strm s1) ->
      m1_inv0 wbits t1 ([] ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 ([] ++ extra))).
    { intros s1 _ Ho1 Hb1 Hav1. revert Hb1.
      destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0) eqn:Ez; cbn [negb]; intros Hb1.
      - pose proof (zlen_nil0 _ (proj1 (Z.eqb_eq _ _) Ez)) as Hq1.
        exact (run_open0 wbits _ _ flush c t1 Hw Ho1 Hq1 (flush_pending_avo_nonneg s1 Hav1) Hfl Hb1).
      - injection Hb1 as <- <-.
        split; [| intros E; exfalso; exact (ok_not_end E)].
        split; [exact Hw|]. right; left; left. exact (open0_lastflush _ _ _ _ Ho1). }
    destruct Hw as [Ew | Ew]; subst wbits.
    + (* zlib *)
      change (m1_wrap 15) with 1 in Hwr, Hck. change (Z.eqb 15 31) with false in Hst. cbv iota in Hst.
      rewrite (body_init_z flush s0 Hst Hwr) in Hb.
      assert (Eh : zlib_header s0
                   = setD_status BUSY_STATE (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s0))
                       (setD_ts (putShortMSB (zh (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0))) (d_ts s0)) s0)))
        by exact (zlib_header_eq s0 Hwb Hss).
      apply (Hafter (zlib_header s0) eq_refl); [| exact Hb | rewrite Eh; exact (Z.lt_le_incl _ _ Hav0)].
      rewrite <- Ein0. change (zs_in (d_strm t0)) with (zs_in (d_strm (zlib_header s0))).
      apply (hdr_open0 15 (zlib_header s0) (hdrz 0 (dg_strategy (d_cfg t)))).
      * rewrite hdrz_l0. apply hdrz_ok. lia.
      * rewrite Eh. reflexivity.
      * rewrite Eh. exact Hwr.
      * rewrite Eh. exact Hout.
      * rewrite Eh. change (dg_level (d_cfg s0)) with (dg_level (d_cfg t)). rewrite Hlv. apply hdrz_bw. exact Hbw.
      * rewrite Eh. exact Hdn.
      * rewrite Eh. cbn [d_cfg d_ls d_strm setD_status setD_strm setD_ts].
        apply (wininv_strm _ _ _ (d_strm s0)); [exact Hwin1 | reflexivity | reflexivity | reflexivity].
      * rewrite Eh. exact Hbs.
      * rewrite Eh. exact Hla.
      * rewrite Eh. cbn [d_strm setD_status setD_strm setD_ts]. change (m1_wrap 15) with 1.
        split; intros E; [|discriminate E]. cbn [zs_adler zs_done setZ_adler].
        change (zs_done (d_strm s0)) with (zs_done (d_strm t)). rewrite Hdn. symmetry. exact adler_nil_fix.
      * rewrite Eh. exact Hcfg.
    + (* gzip *)
      change (m1_wrap 31) with 2 in Hwr, Hck. change (Z.eqb 31 31) with true in Hst. cbv iota in Hst.
      rewrite (body_init_g flush s0 Hst Hwr) in Hb.
      assert (Eh : gzip_header s0
                   = setD_status BUSY_STATE (setD_ts (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts s0))
                       (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s0)) s0)))
        by exact (gzip_header_eq s0).
      apply (Hafter (gzip_header s0) eq_refl); [| exact Hb | rewrite Eh; exact (Z.lt_le_incl _ _ Hav0)].
      rewrite <- Ein0. change (zs_in (d_strm t0)) with (zs_in (d_strm (gzip_header s0))).
      apply (hdr_open0 31 (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
      * apply hdrg_ok.
      * rewrite Eh. reflexivity.
      * rewrite Eh. exact Hwr.
      * rewrite Eh. exact Hout.
      * rewrite Eh. apply hdrg_bw. exact Hbw.
      * rewrite Eh. exact Hdn.
      * rewrite Eh. cbn [d_cfg d_ls d_strm setD_status setD_strm setD_ts].
        apply (wininv_strm _ _ _ (d_strm s0)); [exact Hwin1 | reflexivity | reflexivity | reflexivity].
      * rewrite Eh. exact Hbs.
      * rewrite Eh. exact Hla.
      * rewrite Eh. cbn [d_strm setD_status setD_strm setD_ts]. change (m1_wrap 31) with 2.
        split; intros E; [discriminate E|]. cbn [zs_adler zs_done setZ_adler].
        change (zs_done (d_strm s0)) with (zs_done (d_strm t)). rewrite Hdn. symmetry. exact crc_nil_fix.
      * rewrite Eh. exact Hcfg.
Qed.

(** ** 6. The keep, and the face *)

Theorem m1_keep0 : M1_keep0.
Proof.
  intros wbits t fed o c t1 Hinv Hok Hstep.
  destruct o as [extra ao flush | lv st]; [| destruct Hok].
  destruct Hok as (Hex & Hao & Hfl). cbn [rt_op_step op_fed] in Hstep |- *.
  destruct Hinv as (Hw & [Hi | [[Ho | Hc] | Hs]]).
  - exact (keep_init0 wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl Hstep).
  - exact (keep_open0 wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl Hstep).
  - pose proof Hc as (hdr & blks & fin & _ & Hst & _).
    destruct extra as [|x ex].
    + rewrite app_nil_r.
      exact (keep_closing0l wbits _ fed flush c t1 Hw (closing0_ncr wbits t fed ao Hc) Hao Hfl Hstep).
    + exact (keep_deadlike_ioc m1_init0 m1_opc0 m1_closing wbits (next_call_rt t (zs_in (d_strm t) ++ x :: ex) ao) _
               flush c t1 Hw Hst (app_not_nil (zs_in (d_strm t)) (x :: ex) ltac:(discriminate)) Hao
               (m1_flush_m2 _ Hfl) Hstep).
  - (* M1Session's closing, fin, dead:        's M1Tail at C := m1_closing (r2, 2026-11-03 08:3xZ) *)
    exact (keep_tail_ioc m1_init0 m1_opc0 m1_closing m1c_shape m1_closing_ncr m1_closing_lastflush m1_closing_fp
             m1_trailer_fin wbits t fed extra ao flush c t1 Hw Hs Hex Hao (m1_flush_m2 _ Hfl) Hstep).
Qed.

Theorem m1_face_l0 : M1_face_L0.
Proof. exact (m1_face_l0_of m1_start0 m1_keep0 m1_end). Qed.
