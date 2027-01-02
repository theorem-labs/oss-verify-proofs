(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_stoG.v md5                                 ; wrap-2 edits merged from live W5G/P/Zg_sto.v md5                                  (base W5R/P/Zg_sto.v md5                                 ); module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_stoG — deflate_stored at every deflateInit2 geometry: Z_defl_ifaceG's [deflate_stored_stmtG]
      (mmap-port,           ; geometry pin, the stored family by hand; beside Zg_sto, which is unchanged)

    Zg_sto's body and top over the G walks of the stored family.  The prologue (        ..        ) computes
    [min_block = MIN (pending_buf_size - 5) w_size] with ONE branch (       ); at the old sizes only its fall-through
    arm ran, at every geometry both arms run, and both spill [mbG WS LB].  The pending buffer is [4 * LB]
    (RefDeflSafeS [se_pbs]); [sto_s2] / [sto_cond] / [sto_s4] / [sto_tail] and the tail lemmas are Zg_sto's.  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_sto.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_sto.v md5                                  (base W5R/P/Zg_sto.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_sto.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_sto_ole.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_used.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_read2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_loopG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_usedG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_read2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_finG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8
  ubsan_halts.Z.RefDeflStored9 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (
  applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation OL s := (length (cs_out_rev (ds_strm s))).

(** deflate_stored's first min_block at the state's sizes is [mbG]. *)
Lemma mb_mbG : forall X WS LB, st_entry X -> ds_w_size X = WS -> ds_lit_bufsize X = LB ->
  wrap32 (MIN (ds_pending_buf_size X - 5) (ds_w_size X)) = mbG WS LB.
Proof. intros X WS LB SE WSX LBX. rewrite (se_pbs _ SE), LBX, WSX. reflexivity. Qed.

Lemma deflate_stored_tailG : forall X flush WS LB, st_entry X -> ds_w_size X = WS -> ds_lit_bufsize X = LB -> WS <= 32768 ->
  deflate_stored X flush
  = sto_tail flush (cs_avail_in (ds_strm X))
      (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB)))
      (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))).
Proof.
  intros X flush WS LB SE WSX LBX HWS. pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni.
  rewrite deflate_stored_eq. cbv zeta.
  rewrite (mb_mbG X WS LB SE WSX LBX).
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB) SE ltac:(lia) ltac:(lia)) as [_ R]. cbv zeta in R.
  revert R.
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL).
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL]. pose proof SL as (W1 & W2 & W3 & W4 & _). dsred in W4.
  replace (wrap32 (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) with (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; lia).
  unfold sto_tail, sto_s2, sto_cond, sto_s4.
  destruct (wupd_so_inv sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite W4; lia) ltac:(lia)) as (HV1 & B1 & ST1 & WS1).
  destruct (hw_st_so_inv (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, W4; lia))
    as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  revert HV2 WS2. generalize (hw_st (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)))). intros s2 HV2 WS2.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2.
  replace (wrap32 (ds_window_size s2 - ds_strstart s2)) with (ds_window_size s2 - ds_strstart s2)
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; rewrite Vwsz2; rewrite WS2, WS1, W4 in *; lia).
  reflexivity.
Qed.

Section BODYG.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HTSB : tr_stored_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HADL : adler32_stmt.
Hypothesis HGEO : 512 <= WS <= 32768 /\ 128 <= LB <= 32768.

Lemma sto_bodyG : forall (X : deflate_state),
  st_entry X -> ds_w_size X = WS -> ds_lit_bufsize X = LB ->
  din_tie inp X -> cs_avail_in (ds_strm X) < 2^31 -> cs_avail_out (ds_strm X) < 2^31 -> ai0 = cs_avail_in (ds_strm X) ->
  Box (length (cs_out_rev (ds_strm (fst (deflate_stored X flush)))) <= length rest0)%nat ->
  TKG L WS HS LB flush ai0 1 rest0 lo r F fc me
     (slow_post_genG r F fc L WS HS LB (fst (deflate_stored X flush)) (bs_code (snd (deflate_stored X flush))) inp rest0 lo me) Z_STO_HEAD X.
Proof using L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL HTSB HTFB HADL HGEO.
  intros X SE WSX LBX [INP TIEB] AI AO Eai RM.
  rewrite (deflate_stored_tailG X flush WS LB SE WSX LBX ltac:(lia)) in RM |- *. rewrite <- Eai in RM |- *.
  pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni.
  assert (TSX : TSG WS LB inp X) by (constructor; [exact SE| exact WSX| exact LBX| exact INP| exact AI| exact AO]).
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB) SE ltac:(lia) ltac:(lia)) as [_ R]. cbv zeta in R.
  (* 1.4: the loop breaks at         or at        ; both continue as sto_used / sto_used2 into one LASTT fact (KT) *)
  assert (KBOTH : forall pc0, pc0 = Z_STO_BREAK \/ pc0 = Z_STO_BREAK2 ->
    TK10G L WS HS LB flush ai0 (1 - snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) rest0 lo r F fc me
      (slow_post_genG r F fc L WS HS LB
         (fst (sto_tail flush ai0 (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB)))
                                  (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB)))))
         (bs_code (snd (sto_tail flush ai0 (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB)))
                                           (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))))))
         inp rest0 lo me)
      pc0 (dl_S L) (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB)))).
  2:{ refine (sto_loopG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL HTSB HTFB HADL TIEB HGEO (Z.to_nat (cs_avail_out (ds_strm X) + 1)) _ X TSX ltac:(lia) _
                (KBOTH _ (or_introl eq_refl)) (KBOTH _ (or_intror eq_refl))).
      constructor. eapply Nat.le_trans; [apply ole_tail| exact (unbox _ RM)]. }
  intros pc0 HPC.
  revert R RM.
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL) RM.
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL].
  pose proof SL as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred in W2. dsred in W3. dsred in W4. dsred in W11.
  pose proof (vi_ai _ HVL) as VaiL.
  assert (WSL : ds_w_size sL = WS) by (rewrite W4; exact WSX).
  assert (INPL : cs_input (ds_strm sL) = arr_of_list inp) by (rewrite INL; exact INP).
  assert (RAI0 : 0 <= ai0 < 2^31) by (rewrite Eai; clear - Vai AI; lia).
  assert (RAIL : 0 <= cs_avail_in (ds_strm sL) <= ai0) by (rewrite Eai; exact AIL).
  assert (RUNI : ai0 - cs_avail_in (ds_strm sL) <= cs_next_in (ds_strm sL)) by (rewrite Eai; clear - ANL Vni; lia).
  match goal with |- TK10G _ _ _ _ _ _ _ _ _ _ _ _ _ ?QQ _ _ _ =>
    assert (KT : TK11G L WS HS LB flush ai0 (1 - last) rest0 lo r F fc me QQ Z_STO_LASTT (hw_st (st_wupd sL (ai0 - cs_avail_in (ds_strm sL))))) end.
  2:{ destruct HPC as [-> | ->].
      - exact (sto_usedG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX _ (1 - last) sL HVL WSL INPL RAI0 RAIL RUNI KT).
      - exact (sto_used2G L WS HS LB flush ai0 inp rest0 lo r F fc me CTX _ (1 - last) sL HVL WSL INPL RAI0 RAIL RUNI KT). }

  destruct (wupd_so_inv sL (ai0 - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite WSL; lia) ltac:(clear - RAIL RUNI; lia)) as (HV1 & B1 & ST1 & WS1).
  pose proof (wrap_st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) as WR1.
  destruct (hw_st_so_inv (st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, WSL; lia)) as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  pose proof (wrap_hw_st (st_wupd sL (ai0 - cs_avail_in (ds_strm sL)))) as WR2.
  assert (HX2 : exists s2, s2 = sto_s2 ai0 sL) by (eexists; reflexivity). destruct HX2 as [s2 E2]. unfold sto_s2 in E2.
  rewrite <- E2 in HV2, B2, ST2, STR2, BS2, WSZ2, WS2, WR2 |- *.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2. pose proof (vi_ai _ HV2) as Vai2.
  assert (WS2' : ds_w_size s2 = WS) by (rewrite WS2, WS1; exact WSL).
  assert (ST2' : ds_strm s2 = ds_strm sL) by (rewrite ST2; exact ST1).
  assert (RAI2 : 0 <= cs_avail_in (ds_strm s2) < 2^31) by (rewrite ST2'; clear - RAIL RAI0; lia).
  refine (sto_lasttG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL _ (1 - last) last s2 eq_refl Hlast
            ltac:(clear - Vstr2 Vbs2 WS2' HGEO; lia) RAI2 ltac:(clear - Vstr2 Vbs2 WS2' HGEO; lia) _ _ _).
  -
    intros Hl1. rewrite (tail_fd flush ai0 sL last Hl1). rewrite fst_pr, snd_pr. unfold sto_s2. rewrite <- E2.
    change (bs_code finish_done) with 3. exact (sto_epi_buG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX (1 - last) s2 3).
  -
    intros Hl0 NF1 NF2 HAI HSB. rewrite (tail_bd flush ai0 sL last s2 E2 Hl0 NF1 NF2 HAI HSB). rewrite fst_pr, snd_pr.
    change (bs_code block_done) with 1. exact (sto_epiG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX (1 - last) s2 1).
  -
    intros Hl0 HC. change ((negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm s2) =? 0) && (ds_strstart s2 =? ds_block_start s2)) = false)
      with (sto_cond flush s2 = false) in HC.
    rewrite (tail_fill flush ai0 sL last s2 E2 Hl0 HC) in RM |- *.
    refine (sto_slide2G L WS HS LB flush ai0 inp rest0 lo r F fc me CTX _ s2 HV2 WS2' RAI2 _).

    destruct (slide3_so_inv s2 (ds_window_size s2 - ds_strstart s2) HV2 ltac:(rewrite WS2'; lia) ltac:(rewrite Vwsz2; reflexivity)) as (HV3 & B3 & ST3 & WS3 & Eh3 & Hh3).
    pose proof (wrap_st_slide3 s2 (ds_window_size s2 - ds_strstart s2)) as WR3.
    assert (HX3 : exists s3, s3 = fst (st_slide3 s2 (ds_window_size s2 - ds_strstart s2))) by (eexists; reflexivity). destruct HX3 as [s3 E3].
    assert (HXh : exists hv, hv = snd (st_slide3 s2 (ds_window_size s2 - ds_strstart s2))) by (eexists; reflexivity). destruct HXh as [hv Eh].
    unfold sto_s4 in RM |- *.
    rewrite <- E3 in HV3, B3, ST3, WS3, Eh3, WR3, RM |- *. rewrite <- Eh in Eh3, Hh3, RM |- *.
    pose proof (vi_ai _ HV3) as Vai3.
    assert (WS3' : ds_w_size s3 = WS) by (rewrite WS3; exact WS2').
    assert (TIE3 : din_tie inp s3) by (split; [rewrite ST3, ST2'; exact INPL| exact TIEB]).
    assert (RAI3 : cs_avail_in (ds_strm s3) < 2^31) by (rewrite ST3; clear - RAI2; lia).
    assert (RHV3 : 0 <= hv /\ ds_strstart s3 + hv <= 2 * WS) by (clear - Eh3 Hh3 WS3'; lia).
    refine (sto_read2G L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HADL _ s3 hv HV3 TIE3 WS3' RAI3 RHV3 _).

    assert (Hfm : 0 <= fmin hv (cs_avail_in (ds_strm s3)) <= hv /\ fmin hv (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3)).
    { unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) hv); clear - Hh3 Vai3 H; lia. }
    destruct (fillw_so_inv s3 (fmin hv (cs_avail_in (ds_strm s3))) HV3 ltac:(rewrite WS3'; lia) ltac:(clear - Hfm; lia) ltac:(clear - Hfm Eh3 WS3; lia)) as (HV4 & B4 & WS4).
    destruct (hw_st_so_inv (st_fillw s3 (fmin hv (cs_avail_in (ds_strm s3)))) HV4 ltac:(rewrite WS4, WS3'; lia)) as (HV5 & B5 & ST5 & _).
    assert (HX5 : exists s5, s5 = hw_st (st_fillw s3 (fmin hv (cs_avail_in (ds_strm s3))))) by (eexists; reflexivity). destruct HX5 as [s5 E5].
    rewrite <- E5 in HV5, B5, ST5, RM |- *.
    destruct B1 as (P1 & PO1 & BV1 & BB1 & LB1 & PBS1 & _ & AO1 & _).
    destruct B2 as (P2 & PO2 & BV2 & BB2 & LB2 & PBS2 & _ & AO2 & _).
    destruct B3 as (P3 & PO3 & BV3 & BB3 & LB3 & PBS3 & _ & AO3 & _).
    destruct B4 as (P4 & PO4 & BV4 & BB4 & LB4 & PBS4 & _ & AO4 & _).
    destruct B5 as (P5 & PO5 & BV5 & BB5 & LB5 & PB5 & WZ5 & AO5 & _).
    assert (LBS5 : ds_lit_bufsize s5 = LB) by (rewrite LB5, LB4, LB3, LB2, LB1, W2; exact LBX).
    assert (PBS5 : ds_pending_buf_size s5 = LB * 4) by (rewrite PB5, PBS4, PBS3, PBS2, PBS1, W3, Hpbs, LBX; reflexivity).
    assert (WS5 : ds_w_size s5 = WS) by (rewrite WZ5, WS4; exact WS3').
    assert (AO5' : cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm sL)) by (rewrite AO5, AO4, AO3, AO2, AO1; reflexivity).
    assert (RAO5 : 0 <= cs_avail_out (ds_strm s5) < 2^31) by (rewrite AO5'; clear - AOL AO HaoL; lia).
    assert (RAI5 : cs_avail_in (ds_strm s5) < 2^31) by (rewrite E5; pose proof (ai_hw_fillw s3 (fmin hv (cs_avail_in (ds_strm s3))) ltac:(clear - Hfm; lia)); clear - RAI3 H; lia).
    assert (FOK5 : so_final_ok s5 flush).
    { apply final_ok_intro; [exact HV5| rewrite LBS5; lia| | | | |].
      - rewrite P5, P4, P3, P2, P1. exact HpL.
      - rewrite PO5, PO4, PO3, PO2, PO1. exact HpoL.
      - rewrite BB5, BB4, BB3, BB2, BB1. exact HbbL.
      - rewrite PBS5, LBS5. reflexivity.
      - clear - RAO5; lia. }
    exact (sto_finalG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL HTSB HTFB s5 HV5 WS5 PBS5 LBS5 RAI5 RAO5 FOK5 RM).
Qed.
End BODYG.

Theorem deflate_stored_specG : tr_stored_block_stmtG -> tr_flush_bits_stmtG -> adler32_stmt -> deflate_stored_stmtG.
Proof.
  intros HTSB HTFB HADL. unfold deflate_stored_stmtG.
  intros until m. intros DR SZ DIN TIE DOUT MI STK LO SP16 BEL IO SE HFL PBS AIN RAO ROOM -> ->.
  unfold Z_DEFLATE_STORED.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof SZ as (SZw & SZh & SZl).
  pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw & Rgh & Rgl).
  assert (LAY : dlay_okG L WS HS LB) by (rewrite <- SZw, <- SZh, <- SZl; exact (stg_lay _ _ _ _ (proj2 DR))).
  assert (HGEO : 512 <= WS <= 32768 /\ 128 <= LB <= 32768) by lia.
  assert (CTX : sto_ctxG L WS HS LB inp rest0 lo r m) by (constructor; assumption).
  pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai.

  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. pose proof ROOM as R0. rewrite (deflate_stored_tailG d flush WS LB SE SZw SZl ltac:(lia)) in R0.
    eapply Nat.le_trans; [| exact R0]. eapply Nat.le_trans. 2: apply ole_tail. apply ole_loop. }

  lay_openG LAY. pose proof BEL as BEL0. below_openG BEL0. pose proof IO as I0. io_openG I0. unfold Z_STORED_STACK in LO.
  pose proof (munch_refl (slow_WG L WS HS LB rest0 lo r) m) as MU. unfold slow_WG in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof DR as [ZS ST]. open_DSTG ST. clear LAY0. open_A GA. open_zs ZS.
  carve_frame 160%nat STK.
  (* 1.4 (G): 13 saves; have = min(pending_buf_size - 5, w_size) in s10: the bltu is taken when LB * 4 - 5 < WS and
     skips the mv (18 steps to the j), else 19 (1.4 image        ..       ); then the frame flags (sp+8 avail_in, +16 1,
     +24 flush, +32 flush != 0, +40 have, +48 flush == 4; sp+0 unwritten), s7 = s10 = As + 5928, s8 = 0xffff,
     s9 = 0xfffe; j to the loop head *)
  do 14 zs. do 6 zs. zstep. br_cases KP; [do 18 zs| do 19 zs]; zstep; name_mem mP;
    (* 1.4: snez leaves flush != 0 as Z.b2z (0 <? flush), with no mod *)
    replace (Z.b2z (0 <? flush)) with (if flush =? 0 then 0 else 1) in FR
      by (destruct (Z.eqb_spec flush 0) as [E0|E0]; [subst flush; reflexivity| destruct (Z.ltb_spec 0 flush); [reflexivity| lia]]);
    rewrite (sto_c48 flush HFL) in FR;
    lazymatch type of FR with rw_cells _ _ _ (_ :: _ :: _ :: _ :: _ :: C8 (wz ?e) :: _) =>
      replace (wz e) with (wz (mbG WS LB)) in FR
        by (f_equal; unfold mbG, MIN; rewrite ?bv_swrap32_id by lia; rewrite wrap32_mod;
            destruct (Z.ltb_spec WS (LB * 4 - 5)); rewrite Z.mod_small by lia; lia)
    end.
  all: assert (SI : STOINVG L WS HS LB flush (cs_avail_in (ds_strm d)) 1 rest0 lo r m d mP)
    by (split;
        [ apply (DREPG_agree m mP L d DR);
          [ eapply ag_blocksG_munch; [exact (stg_lay _ _ _ _ (proj2 DR))| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia
          | apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia] ]
        | split; [exact SZ|];
          split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|];
          split; [exact RMd|]; split; [eexists; exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| eassumption] ]).
  all: pose proof (sto_bodyG L WS HS LB flush (cs_avail_in (ds_strm d)) inp rest0 lo r F fc m CTX HFL HTSB HTFB HADL HGEO d SE SZw SZl TIE AIN (proj2 RAO) eq_refl
                ltac:(constructor; exact ROOM)) as BODY.
  all: unfold TKG in BODY.
  all: eapply evt_mono; [eapply BODY; exact SI|].
  all: intros ms' P; exact P.
Qed.
