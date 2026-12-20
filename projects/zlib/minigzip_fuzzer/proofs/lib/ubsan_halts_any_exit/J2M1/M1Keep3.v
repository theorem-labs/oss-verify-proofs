(*         (J2-M1, 2026-11-03): M1_keep, the first call (init) and the theorem. See M1Keep for the plan. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwStep SwDrain
  G3DynA G3DynB G3Event G5Body ZREmitShell ZREmitBody ZREmitBytes Gap7Strict ZRStrictSupply
  ZRTreeState ZREvSnap DfArm RtSession.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1Status M1Run M1Run2 M1Entry M1Init M1Hdr M1Keep M1Keep2.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** After the header: Z_OK with the header still queued, or the run. *)
Lemma after_header : forall wbits s1 extra flush c t1, (wbits = 15 \/ wbits = 31) ->
  m1_open wbits (flush_pending s1) ([] ++ extra) -> 0 <= zs_availout (d_strm s1) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
   then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
   else deflate_run flush (flush_pending s1)) = DfRet c t1 ->
  m1_inv wbits t1 ([] ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 ([] ++ extra)).
Proof.
  intros wbits s1 extra flush c t1 Hw Ho Hav Hfl Hb.
  revert Hb. destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)); intros Hb.
  - injection Hb as <- <-.
    split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; left. exact (m1_open_lastflush _ _ _ _ Ho).
  - exact (m1_run_open wbits _ _ flush c t1 Hw Ho (flush_pending_avo_nonneg s1 Hav) Hfl Hb).
Qed.

Lemma init_ss : forall g wrap Ins toks s, DsInv g wrap 0 Ins toks s -> zs_done (d_strm s) = [] ->
  ls_strstart (d_ls s) = 0.
Proof.
  intros g wrap Ins toks s HI Hdn.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hss.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hla.
  pose proof (wi_done _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hd. rewrite Hdn in Hd. change (zlen (@nil Z)) with 0 in Hd.
  lia.
Qed.

(** ** 1. init *)

Lemma keep_init : forall wbits t fed extra ao flush c t1, (wbits = 15 \/ wbits = 31) -> m1_init wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m1_inv wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl H.
  destruct Hi as (Hst & Hwr & -> & Hin & Hdn & Hout & Hbw & HI & Hcfg & Hwb & Hside).
  pose proof Hcfg as (Hgeo & Hlv & _ & Hse).
  pose proof (init_ss _ _ _ _ _ HI Hdn) as Hss.
  pose proof (dsinv_ncr _ _ _ _ _ t extra ao HI Hex) as HI0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in H, HI0.
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  assert (Hst0' : d_status t0 <> FINISH_STATE).
  { change (d_status t <> FINISH_STATE). rewrite Hst. destruct (Z.eqb wbits 31); intros E; discriminate E. }
  assert (Hbw0 : bw_out (ts_bw (d_ts t0)) = []) by (change (bw_out (ts_bw (d_ts t)) = []); rewrite Hbw; reflexivity).
  assert (Ein0 : zs_in (d_strm t0) = [] ++ extra)
    by (change (zs_in (d_strm t) ++ extra = [] ++ extra); rewrite Hin; reflexivity).
  pose proof (dsinv_lastflush _ _ _ _ _ _ flush HI0) as HI1.
  pose proof (side_lastflush _ _ _ flush (side_ncr _ _ _ (zs_in (d_strm t) ++ extra) ao Hside)) as Hside1.
  destruct (deflate_entry_nf flush t0 c t1 Hfl Hst0' Hav0 H) as [(Hne & _) | (_ & [(Hin0 & -> & ->) | Hb])].
  - exfalso. exact (Hne Hbw0).
  - (* the Z_BUF_ERROR corner: no bytes yet *)
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. left.
    rewrite Ein0 in Hin0. cbn [app] in Hin0. subst extra.
    split; [exact Hst|]. split; [exact Hwr|]. split; [reflexivity|].
    split; [change (zs_in (d_strm t) ++ [] = []); rewrite Hin; reflexivity|].
    split; [exact Hdn|]. split; [exact Hout|]. split; [exact Hbw|].
    split; [exact HI1|]. split; [exact Hcfg|]. split; [exact Hwb | exact Hside1].
  - destruct Hw as [Ew | Ew]; subst wbits.
    + (* zlib *)
      change (m1_wrap 15) with 1 in Hwr, HI1. change (Z.eqb 15 31) with false in Hst. cbv iota in Hst.
      rewrite (body_init_z flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Eh : zlib_header s0
                   = setD_status BUSY_STATE (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s0))
                       (setD_ts (putShortMSB (zh (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0))) (d_ts s0)) s0)))
        by exact (zlib_header_eq s0 Hwb Hss).
      assert (Ecfg1 : d_cfg (zlib_header s0) = d_cfg t) by (rewrite Eh; reflexivity).
      assert (Ho1 : m1_open 15 (flush_pending (zlib_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (zlib_header s0))).
        apply (hdr_open 15 (zlib_header s0) (hdrz (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - apply hdrz_ok. exact Hlv.
        - rewrite Eh. reflexivity.
        - rewrite Eh. exact Hwr.
        - rewrite Eh. exact Hout.
        - rewrite Eh. apply hdrz_bw. exact Hbw.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1. exact (dsinv_zlib_header _ _ _ _ _ HI1 Hdn Hwb Hss).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_zlib_header _ _ _ Hside1 Hwb Hss). }
      exact (after_header 15 (zlib_header s0) extra flush c t1 (or_introl eq_refl) Ho1
               (Z.lt_le_incl _ _ Hao) Hfl Hb).
    + (* gzip *)
      change (m1_wrap 31) with 2 in Hwr, HI1. change (Z.eqb 31 31) with true in Hst. cbv iota in Hst.
      rewrite (body_init_g flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Eh : gzip_header s0
                   = setD_status BUSY_STATE (setD_ts (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts s0))
                       (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s0)) s0)))
        by exact (gzip_header_eq s0).
      assert (Ecfg1 : d_cfg (gzip_header s0) = d_cfg t) by (rewrite Eh; reflexivity).
      assert (Ho1 : m1_open 31 (flush_pending (gzip_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (gzip_header s0))).
        apply (hdr_open 31 (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - apply hdrg_ok.
        - rewrite Eh. reflexivity.
        - rewrite Eh. exact Hwr.
        - rewrite Eh. exact Hout.
        - rewrite Eh. apply hdrg_bw. exact Hbw.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1. exact (dsinv_gzip_header _ _ _ _ _ HI1 Hdn).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_gzip_header _ _ _ Hside1). }
      exact (after_header 31 (gzip_header s0) extra flush c t1 (or_intror eq_refl) Ho1
               (Z.lt_le_incl _ _ Hao) Hfl Hb).
Qed.

(** ** 2. M1_keep *)

Theorem m1_keep : M1_keep.
Proof.
  intros wbits t fed o c t1 Hinv Hok Hstep.
  destruct o as [extra ao flush | lv st]; [| destruct Hok].
  destruct Hok as (Hex & Hao & Hfl). cbn [rt_op_step op_fed] in Hstep |- *.
  destruct Hinv as (Hw & [Hi | [Ho | [Hc | [Hf | Hd]]]]).
  - exact (keep_init wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl Hstep).
  - exact (keep_open wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl Hstep).
  - pose proof Hc as (hdr & evs0 & evf & _ & Hst & _).
    destruct extra as [|x ex].
    + rewrite app_nil_r.
      exact (keep_closing0 wbits _ fed flush c t1 Hw (m1_closing_ncr wbits t fed ao Hc) Hao Hfl Hstep).
    + exact (keep_deadlike wbits (next_call_rt t (zs_in (d_strm t) ++ x :: ex) ao) _ flush c t1 Hw Hst
               (app_not_nil (zs_in (d_strm t)) (x :: ex) ltac:(discriminate)) Hao Hfl Hstep).
  - pose proof Hf as (_ & _ & _ & Hst & _).
    destruct extra as [|x ex].
    + rewrite app_nil_r.
      exact (keep_fin0 wbits _ fed flush c t1 Hw (m1_fin_ncr wbits t fed ao Hf) Hao Hfl Hstep).
    + exact (keep_deadlike wbits (next_call_rt t (zs_in (d_strm t) ++ x :: ex) ao) _ flush c t1 Hw Hst
               (app_not_nil (zs_in (d_strm t)) (x :: ex) ltac:(discriminate)) Hao Hfl Hstep).
  - destruct Hd as (Hst & Hin).
    exact (keep_deadlike wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) _ flush c t1 Hw Hst
             (app_not_nil_l (zs_in (d_strm t)) extra Hin) Hao Hfl Hstep).
Qed.
