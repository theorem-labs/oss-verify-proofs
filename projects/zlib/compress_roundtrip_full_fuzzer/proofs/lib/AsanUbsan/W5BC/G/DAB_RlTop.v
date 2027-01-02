(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_RlTop.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_RlTop.v from live:BOBGzDAB/DAB_RlTop.v, source md5                                  *)
(** * GzDAB.DAB_RlTop: deflate_rle (       ) on gzio's both (ASan + UBSan) image (gzio 2b, B rle arm)

    [deflate_rle_proofB] proves port-design-2's [DAB_Iface.deflate_rle_cpsB] from B's fill_window, _tr_flush_block
    (the fb_entry form) and flush_pending statements, as [GzDAA.DAA_RlTop.deflate_rle_proofA] does on A: the prologue
    ([DAB_RlPro.rleB_pro]), then the loop by induction on the fuel ([rleB_loop] over [GzDAA.DAA_RlModel.rle_res]), each
    trip by [rleB_trip] (fill, the run scan, the literal or the distance-1 match, the loop's FLUSH_BLOCK site), the tail
    by [rleB_tailall], and the epilogue [DAB_RlEpi.rleB_epig].  The budget is A's W ledger on B ([DAB_RlLedger]); the
    UBSan conditions thread as B's deflate_fast threads its own ([B.Zg_fastA]): block_start's range at each trip's
    fill ([DAB_Fe.rbs_ok]) and fb_entry at each flush site ([DAB_Fe.rle_fe]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep ubsan_halts.W5U.U.Z_slow_frame Core.P.Zg_slow_frame Core.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflSafeW ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast2 ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_kit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_ledger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model
  Asan.GzDAA.DAA_HfModel Asan.GzDAA.DAA_RlModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.DAB_Fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.DAB_Cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlLedger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlPro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlFill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlScan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlMatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlFbA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlTail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlFbC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlFbD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlEpi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation Box := P.Z_slow_kit.Box.
Local Notation unbox := P.Z_slow_kit.unbox.

(*         1.4 (B): the loop body keeps s->wrap.  The tail's 1.4 FLUSH_BLOCK(s, 1) reads wrap ([DAB_RlFbC.rleB_fbC]
   takes its range), so the contract's range premise is threaded through [rleB_loop] to [rleB_tailall], as the ASan
   1.4 DAA_RlTop. *)
Lemma WR_rl_fill : forall X fl, ds_wrap (fst (rl_fill X fl)) = ds_wrap X.
Proof.
  intros X fl. unfold rl_fill.
  destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [|reflexivity]. cbv zeta.
  assert (EW : ds_wrap (fill_window X) = ds_wrap X) by (pose proof (fw_rest_fill_window X) as R; unfold fw_rest in R; congruence).
  destruct (_ && _); [|destruct (_ =? 0)]; exact EW.
Qed.

Lemma WR_rbody : forall X fl, ds_wrap (fst (deflate_rle_body X fl)) = ds_wrap X.
Proof.
  intros X fl. pose proof (WR_rl_fill X fl) as E1. rewrite rle_body_eq.
  destruct (snd (rl_fill X fl)) as [o|]; cbn [fst]; [exact E1|].
  set (X1 := fst (rl_fill X fl)) in *. clearbody X1.
  pose proof (SF_rl_scan X1) as E2. pose proof (SF_rl_tally (rl_scan X1)) as E7. unfold SF in E2, E7.
  rewrite st_bflush_fst. destruct (snd (rl_tally (rl_scan X1))).
  - destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeLF.PF_fields _ _
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_slow_frame.PF_fbo (fst
                  (rl_tally (rl_scan X1))) 0))
      as (_ & (_ & _ & _ & _ & _ & _ & _ & EW) & _).
    rewrite EW. congruence.
  - congruence.
Qed.

Section RLEG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem) (BUD BW FO : Z).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZB_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis CR0 : BUD <= rt_credit RT Σ0.
Hypothesis CB : BW + (3 * (lbG - 1)) * FO <= (lbG - 1) * BUD.
Hypothesis FO0 : 0 <= FO.
(*        the credit within the budget, from CB (nonlinear in lbG) *)
Lemma CBW : BW <= (lbG - 1) * BUD.
Proof. clear - CB FO0 GR. destruct GR. nia. Qed.

Local Notation RKA' := (RKA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation RKAret' := (RKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation RKB' := (RKB RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation RKS' := (RKS RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation RKM' := (RKM RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation RKT' := (RKT RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation RKU' := (RKU RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation RKUD' := (RKUD RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation ROOM s := (Box (le (OUT s) (length rest0))).

Local Ltac rinvb_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUTd & ROOMd & DIN);
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV; pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW;
  pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me SPH ONO _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me _ _ _ _ _ _ _ _ SINV) as W0.

Local Notation ROW W SINV :=
  (RINVB_of_WINVR RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO
     _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W) (only parsing).

Lemma room_OUTr : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma RKA_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKA' T Σc k pc X) -> RKA' T Σc k pc X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k pc X H. unfold RKA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma RKB_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKB' T Σc k pc X) -> RKB' T Σc k pc X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k pc X H. unfold RKB. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma RKU_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKU' T Σc k pc X) -> RKU' T Σc k pc X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k pc X H. unfold RKU. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma RKUD_za : forall T Σc k X, (za_same RT Σ0 Σc k -> RKUD' T Σc k X) -> RKUD' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold RKUD. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flushB : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerB lbG BW k X -> (lbG - 1) <= zb_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> zb_W Y + (lbG - 1) <= zb_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerB lbG BW (k + ZA_TRFB_COST) Y.
Proof.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (zb_credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerB_credit BW BUD k X LED); [exact CBW| exact WX].
  - exact (ledgerB_flush BW k X Y LED WX AY MY EY).
Qed.

(** ** the stages: each walk piece closed at the continuation of each of its exits *)

Lemma stage_litB : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> 1 <= ds_lookahead Y -> ds_w_size Y = wsG -> ds_lit_bufsize Y = lbG ->
  (ds_sym_next Y + 3 <> ds_sym_end Y -> RKA' T Σc k RB_HEAD (tlit1 Y)) ->
  (ds_sym_next Y + 3 = ds_sym_end Y -> RKB' T Σc k RB_FBA (tlit1 Y)) ->
  RKB' T Σc k RB_LIT Y.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k Y SV LA1 WS LBS KH KA.
  unfold RKB. intros until c. intros SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZB_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQB_close RT AF PMc MST T Σc _ c _ Hc).
  apply (rleB_lit RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQB RT PMc T Σc) m Y x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 SV LA1 WS LBS).
  - intros NE. unfold ERA. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KH NE y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros EQ. unfold ERB. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KA EQ y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

Lemma stage_matchB : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> 3 <= ds_match_length Y -> ds_match_length Y <= ds_lookahead Y -> ds_strstart Y + ds_match_length Y <= 2 * wsG ->
  ds_w_size Y = wsG -> ds_lit_bufsize Y = lbG ->
  (ds_sym_next Y + 3 <> ds_sym_end Y -> RKA' T Σc k RB_HEAD (rdist2 (rdist1 Y))) ->
  (ds_sym_next Y + 3 = ds_sym_end Y -> RKB' T Σc k RB_FBA (rdist2 (rdist1 Y))) ->
  RKM' T Σc k Y.
Proof using AF AL BEL GR IO LAY LO LOS MST ONO SPH. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k Y SV ML3 MLLA SSML WS LBS KH KA.
  unfold RKM. intros until c. intros SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZB_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in Rsl. rewrite LBS in Rsn.
  refine (KQB_close RT AF PMc MST T Σc _ c _ Hc).
  apply (rleB_dist1 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQB RT PMc T Σc) m Y x1 x5 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 SV ML3 WS LBS).
  unfold KD1. intros y1 y5 y10 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
  assert (EML : ds_match_length (rdist1 Y) = ds_match_length Y) by reflexivity.
  assert (ELA : ds_lookahead (rdist1 Y) = ds_lookahead Y) by reflexivity.
  assert (ESS : ds_strstart (rdist1 Y) = ds_strstart Y) by reflexivity.
  assert (ESN : ds_sym_next (rdist1 Y) = ds_sym_next Y + 3) by reflexivity.
  assert (ESE : ds_sym_end (rdist1 Y) = ds_sym_end Y) by reflexivity.
  assert (EDT : ds_dyn_dtree_fc (rdist1 Y) = ds_dyn_dtree_fc Y) by reflexivity.
  apply (rleB_dist2 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQB RT PMc T Σc) m (rdist1 Y) y1 y5 y10 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv AM W1).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - rewrite EDT. exact Rdfc.
  - intros NE. unfold ERA. intros u1 u5 u10 u11 u12 u13 u14 u15 u16 u17 u25 u26 u29 u30 u31 F2 fc2 m2 zr1 zr2 zr3 zrv W2.
    apply evt_done. intros c2 Hc2.
    exact (KH ltac:(lia) u1 u5 u10 u11 u12 u13 u14 u15 u16 u17 u25 u26 u29 u30 u31 F2 fc2 m2 zr1 zr2 zr3 zrv c2 (ROW W2 SINV) Hc2).
  - intros EQ. unfold ERB. intros u1 u5 u10 u11 u12 u13 u14 u15 u16 u17 u26 u29 u30 u31 F2 fc2 m2 zr1 zr2 zr3 zrv W2.
    apply evt_done. intros c2 Hc2.
    exact (KA ltac:(lia) u1 u5 u10 u11 u12 u13 u14 u15 u16 u17 u26 u29 u30 u31 F2 fc2 m2 zr1 zr2 zr3 zrv c2 (ROW W2 SINV) Hc2).
Qed.

Lemma stage_scanB : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> ds_w_size Y = wsG -> 3 <= ds_lookahead Y <= 65536 -> (0 < ds_strstart Y -> ds_strstart Y + 258 < 2 * wsG) ->
  (ds_match_length (rl_scan Y) < 3 -> RKB' T Σc k RB_LIT (rl_scan Y)) ->
  (3 <= ds_match_length (rl_scan Y) -> RKM' T Σc k (rl_scan Y)) ->
  RKS' T Σc k (set_match_length Y 0).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k Y TI WS LA SSB KL KM.
  unfold RKS. intros until c. intros SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZB_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQB_close RT AF PMc MST T Σc _ c _ Hc).
  apply (rleB_scan RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQB RT PMc T Σc) m Y x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 TI WS LA SSB).
  - intros ML. unfold ERB. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KL ML y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros ML. unfold ERM. intros y1 y5 y11 y12 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KM ML y1 y5 y11 y12 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

Lemma stage_tailB : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  0 <= ds_sym_next X1 < 2^31 ->
  (flush = 4 -> RKU' T Σc k RB_FBC (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 = 0 -> RKAret' T Σc k 1 (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> RKUD' T Σc k (set_insert X1 0)) ->
  RKT' T Σc k X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X1 RSN KC KR KD.
  unfold RKT. intros until c. intros SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZB_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQB_close RT AF PMc MST T Σc _ c _ Hc).
  apply (rleB_tail (ALLOC := ALLOC) RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQB RT PMc T Σc) m X1 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 RSN ltac:(lia)).
  - intros F4. unfold ERU. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KC F4 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros F4 S0. unfold ERE.
    intros y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KR F4 S0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1
             (ROW W1 SINV) Hc1).
  - intros F4 S1. unfold ERUD. intros y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KD F4 S1 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

(** ** the loop *)

Lemma rleB_siteA : forall (T : TSet) (Σc : rts RT) (k : Z) (X7 : deflate_state),
  SCFGgG inp wsG hsG lbG X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) -> ds_sym_next X7 = (lbG - 1) * 3 -> 0 <= ds_lookahead X7 ->
  ledgerB lbG BW k X7 ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> retB lbG BW FO k' (flush_block_only X7 0) -> RKAret' T Σ' k' 0 (flush_block_only X7 0)) ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> ledgerB lbG BW k' (flush_block_only X7 0) ->
                 ds_sym_end (flush_block_only X7 0) = ds_sym_end X7 -> RKA' T Σ' k' RB_HEAD (flush_block_only X7 0)) ->
  RKB' T Σc k RB_FBA X7.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X7 C FOK FE RM SN LA LED K0 K1.
  assert (S3 : ds_sym_next X7 / 3 = lbG - 1) by (rewrite SN; apply Z.div_mul; lia).
  assert (WX : (lbG - 1) <= zb_W X7) by (pose proof (ledgerB_low _ _ _ LED); lia).
  assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only X7 0))) by (rewrite AI_fboB; exact (ledgerB_ai _ _ _ LED)).
  assert (MY : 0 <= ds_match_available (flush_block_only X7 0)) by (rewrite (proj2 (LA_fboB X7 0)); exact (ledgerB_ma _ _ _ LED)).
  assert (EY : zb_W (flush_block_only X7 0) + (lbG - 1) <= zb_W X7) by (rewrite W_fboB, S3; lia).
  apply RKB_za. intros SAME. destruct (cred_flushB Σc k X7 _ SAME LED WX AY MY EY) as (CRED & LED').
  apply (rleB_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
           T Σc k X7 FOK FE (gg_lbs _ _ _ _ _ C) (gg_ws _ _ _ _ _ C) (gg_aout _ _ _ _ _ C) (room_OUTr _ RM) CRED).
  - intros Σ' A0. exact (K0 Σ' _ A0 (ledgerB_ret _ _ _ _ LED' FO0)).
  - intros Σ' A0. apply (K1 Σ' _ A0); [exact LED'| apply SE_flush_block_only].
Qed.

(** after the tally (literal or match) of state Z2 into T7: back to the head, or the flush site *)
Lemma rle_after_tallyB : forall (T : TSet) (Σ' : rts RT) (k : Z) (Z2 T7 : deflate_state),
  SCFGgG inp wsG hsG lbG T7 -> ds_sym_next T7 = ds_sym_next Z2 + 3 -> ds_sym_end T7 = ds_sym_end Z2 -> ds_sym_end Z2 = (lbG - 1) * 3 ->
  0 <= ds_lookahead T7 -> ledgerB lbG BW k T7 ->
  (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> flush_ok T7 0) ->
  (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> fb_entry T7 0) ->
  ROOM (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
  (forall Σ'' k', snd (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LCont ->
     ledgerB lbG BW k' (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
     ds_sym_end (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) = (lbG - 1) * 3 ->
     RKA' T Σ'' k' RB_HEAD (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (forall Σ'' k' bs, snd (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LRet bs ->
     retB lbG BW FO k' (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
     RKAret' T Σ'' k' (bs_code bs) (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (ds_sym_next Z2 + 3 <> ds_sym_end Z2 -> RKA' T Σ' k RB_HEAD T7) /\ (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> RKB' T Σ' k RB_FBA T7).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σ' k Z2 T7 C7 SN7 SE7 SYE LA7 LED FOK FE RM KC KR. split.
  - intros NE. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    rewrite st_bflush_false, hf_fst, hf_snd in KC.
    apply (KC Σ' k eq_refl); [exact LED| rewrite SE7; exact SYE].
  - intros EQ. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with true in RM, KC, KR by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK EQ). specialize (FE EQ). rewrite hf_bflush_true in RM, KC, KR. rewrite hf_fst in RM, KC, KR. rewrite hf_snd in KC, KR.
    apply (rleB_siteA T Σ' k T7 C7 FOK FE RM); [lia| exact LA7| exact LED| |].
    + intros Σ'' k' A0 LK. rewrite A0 in KR. exact (KR Σ'' k' need_more eq_refl LK).
    + intros Σ'' k' A0 LED' SE'. replace (cs_avail_out (ds_strm (flush_block_only T7 0)) =? 0) with false in KC
        by (symmetry; apply Z.eqb_neq; exact A0).
      apply (KC Σ'' k' eq_refl LED'). rewrite SE', SE7. exact SYE.
Qed.

Lemma rleB_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGgG inp wsG hsG lbG X -> ds_sym_end X = (lbG - 1) * 3 -> rle_trip_ok wsG hsG X flush -> bs_rng X -> rtrip_fe X flush ->
  ROOM (fst (deflate_rle_body X flush)) -> ledgerB lbG BW k X ->
  (forall Σ' k', snd (deflate_rle_body X flush) = LCont -> ledgerB lbG BW k' (fst (deflate_rle_body X flush)) ->
                 ds_sym_end (fst (deflate_rle_body X flush)) = (lbG - 1) * 3 -> RKA' T Σ' k' RB_HEAD (fst (deflate_rle_body X flush))) ->
  (forall Σ' k', snd (deflate_rle_body X flush) = LBreak -> ledgerB lbG BW k' (fst (deflate_rle_body X flush)) ->
                 ds_sym_end (fst (deflate_rle_body X flush)) = (lbG - 1) * 3 -> RKT' T Σ' k' (fst (deflate_rle_body X flush))) ->
  (forall Σ' k' bs, snd (deflate_rle_body X flush) = LRet bs -> retB lbG BW FO k' (fst (deflate_rle_body X flush)) ->
                    RKAret' T Σ' k' (bs_code bs) (fst (deflate_rle_body X flush))) ->
  RKA' T Σc k RB_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X C SYE TOK RBS TFE RM LED KC KB KR. pose proof TOK as (RLA & FW & RLA1 & HOK).
  unfold bs_rng in RBS. unfold rtrip_fe in TFE.
  destruct (rl_fill_framegG inp wsG hsG lbG X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_rl_fill X flush) as [F1 F2].
  assert (LED1 : ledgerB lbG BW k (fst (rl_fill X flush))).
  { destruct (W_rl_fill X flush) as [WF MF]. apply (ledgerB_step _ _ _ _ LED).
    - exact (AI_rl_fill (lbG := lbG) X flush FW (ledgerB_ai _ _ _ LED)).
    - rewrite MF. exact (ledgerB_ma _ _ _ LED).
    - rewrite WF. lia. }
  apply RKA_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerB_kle BW BUD k X LED CBW). pose proof (ledgerB_k _ _ _ LED). pose proof (zb_same_credit RT Σ0 Σc k SAME). lia. }
  apply (rleB_fill (ALLOC := ALLOC) RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL
           T Σc k X ltac:(clear - RLA GR; destruct GR; lia) FW ltac:(clear - RLA1 GR; destruct GR; lia) Cain Ctie RBS CRc).
  - (* need_more *)
    intros Σ' X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LRet need_more)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KR. rewrite hf_fst, hf_snd in KR. rewrite EF, hf_fst in LED1.
    exact (KR Σ' k need_more eq_refl (ledgerB_ret _ _ _ _ LED1 FO0)).
  - (* the break *)
    intros Σ' X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LBreak)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KB. rewrite hf_fst, hf_snd in KB. rewrite EF in F1, F2, LED1. rewrite hf_fst in F1, F2, LED1.
    apply (KB Σ' k eq_refl); [exact LED1| rewrite F2; exact SYE].
  - (* lookahead under 3: the literal, no scan *)
    intros Σ' X1 EF LA3.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. cbn [fst snd] in HOK, CF1, F1, F2, LED1, TFE. specialize (HOK eq_refl). cbv zeta in HOK.
    specialize (TFE eq_refl).
    destruct HOK as (TI1 & RLA1' & _ & TI2 & _ & FOK).
    assert (RS : rl_scan X1 = set_match_length X1 0) by (apply rl_scan_short; left; unfold MIN_MATCH; lia).
    rewrite RS in ES, TI2, FOK, TFE.
    rewrite (rl_tally_lit (set_match_length X1 0) ltac:(unfold MIN_MATCH; cbn; lia)) in ES, FOK, TFE. cbn [fst snd] in FOK, TFE.
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 _) (SCFGgG_set_ml inp wsG hsG lbG X1 0 CF1)) as C7.
    assert (LED7 : ledgerB lbG BW k (tlit1 (set_match_length X1 0))).
    { apply (ledgerB_step _ _ _ _ LED1).
      - rewrite AI_tlit1R. exact (ledgerB_ai _ _ _ LED1).
      - rewrite MA_tlit1R. exact (ledgerB_ma _ _ _ LED1).
      - rewrite W_tlit1R, W_set_ml. lia. }
    destruct (rle_after_tallyB T Σ' k (set_match_length X1 0) (tlit1 (set_match_length X1 0)) C7 eq_refl eq_refl
                ltac:(cbn [ds_sym_end set_match_length]; rewrite F2; exact SYE)
                ltac:(rewrite LA_tlit1R; cbn [ds_lookahead set_match_length]; lia) LED7
                (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun _ => TFE) RM KC KR) as [A1 A2].
    exact (stage_litB T Σ' k (set_match_length X1 0) TI2 ltac:(cbn [ds_lookahead set_match_length]; lia)
             (gg_ws _ _ _ _ _ (SCFGgG_set_ml inp wsG hsG lbG X1 0 CF1)) (gg_lbs _ _ _ _ _ (SCFGgG_set_ml inp wsG hsG lbG X1 0 CF1)) A1 A2).
  - (* the scan *)
    intros Σ' X1 EF LA3.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. cbn [fst snd] in HOK, CF1, F1, F2, LED1, TFE. specialize (HOK eq_refl). cbv zeta in HOK.
    specialize (TFE eq_refl).
    destruct HOK as (TI1 & RLA1' & SSB & TI2 & MLB & FOK).
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_rl_scan X1) CF1) as C2.
    assert (SE2 : ds_sym_end (rl_scan X1) = ds_sym_end X1) by (rewrite (rl_scan_ml X1) at 1; reflexivity).
    assert (LED2 : ledgerB lbG BW k (rl_scan X1)).
    { apply (ledgerB_step _ _ _ _ LED1).
      - rewrite AI_rl_scan. exact (ledgerB_ai _ _ _ LED1).
      - rewrite MA_rl_scan. exact (ledgerB_ma _ _ _ LED1).
      - rewrite W_rl_scan. lia. }
    apply (stage_scanB T Σ' k X1 TI1 (gg_ws _ _ _ _ _ CF1) ltac:(unfold MIN_MATCH in *; lia) ltac:(intros SS0; specialize (SSB ltac:(unfold MIN_MATCH; lia) SS0); unfold MAX_MATCH in SSB; lia)).
    + (* run under 3: the literal *)
      intros SHORT.
      rewrite (rl_tally_lit (rl_scan X1) SHORT) in RM, KC, KR, FOK, TFE. cbn [fst snd] in FOK, TFE.
      pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 _) C2) as C7.
      assert (LED7 : ledgerB lbG BW k (tlit1 (rl_scan X1))).
      { apply (ledgerB_step _ _ _ _ LED2).
        - rewrite AI_tlit1R. exact (ledgerB_ai _ _ _ LED2).
        - rewrite MA_tlit1R. exact (ledgerB_ma _ _ _ LED2).
        - rewrite W_tlit1R. lia. }
      destruct (rle_after_tallyB T Σ' k (rl_scan X1) (tlit1 (rl_scan X1)) C7 eq_refl eq_refl
                  ltac:(rewrite SE2, F2; exact SYE) ltac:(rewrite LA_tlit1R, rl_scan_la; lia) LED7
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun _ => TFE) RM KC KR) as [A1 A2].
      exact (stage_litB T Σ' k (rl_scan X1) TI2 ltac:(rewrite rl_scan_la; lia) (gg_ws _ _ _ _ _ C2) (gg_lbs _ _ _ _ _ C2) A1 A2).
    + (* a run: the match at distance 1 *)
      intros LONG.
      destruct (rl_tally_dist_eq (rl_scan X1) LONG) as [E1 E2].
      specialize (MLB LONG). rewrite rl_scan_la, rl_scan_ss in MLB.
      assert (CT : SCFGgG inp wsG hsG lbG (rdist2 (rdist1 (rl_scan X1)))) by (rewrite <- E1; exact (SCFGgG_SF _ _ _ _ _ _ (SF_rl_tally _) C2)).
      rewrite E1, E2 in RM, KC, KR. rewrite E1, E2 in FOK. rewrite E1 in TFE.
      assert (LED7 : ledgerB lbG BW k (rdist2 (rdist1 (rl_scan X1)))).
      { apply (ledgerB_step _ _ _ _ LED2).
        - rewrite AI_rd. exact (ledgerB_ai _ _ _ LED2).
        - rewrite MA_rd. exact (ledgerB_ma _ _ _ LED2).
        - rewrite W_rd. unfold MIN_MATCH in LONG. lia. }
      destruct (rle_after_tallyB T Σ' k (rl_scan X1) (rdist2 (rdist1 (rl_scan X1))) CT eq_refl eq_refl
                  ltac:(rewrite SE2, F2; exact SYE) ltac:(rewrite LA_rd, rl_scan_la; lia) LED7
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun _ => TFE) RM KC KR) as [A1 A2].
      exact (stage_matchB T Σ' k (rl_scan X1) TI2 ltac:(unfold MIN_MATCH in LONG; lia) ltac:(rewrite rl_scan_la; lia) ltac:(rewrite rl_scan_ss; lia)
               (gg_ws _ _ _ _ _ C2) (gg_lbs _ _ _ _ _ C2) A1 A2).
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma rleB_tailall : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  - 2 <= ds_wrap X1 <= 2 ->
  SCFGgG inp wsG hsG lbG X1 -> ds_sym_end X1 = (lbG - 1) * 3 -> hr_tail_ok wsG X1 flush -> rtail_fe1 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  ledgerB lbG BW k X1 -> zb_tail_forced (set_insert X1 0) flush <= FO ->
  (forall Σ' k', retB lbG BW FO k' (fst (huff_tailres X1 flush)) -> RKAret' T Σ' k' (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush))) ->
  RKT' T Σc k X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X1 WRP C SYE (RSS & RSN & FOK & FOKD) [FEC FED] RM LED TF KR.
  pose proof (SCFGgG_set_insert inp wsG hsG lbG X1 0 C) as CT.
  assert (WI : zb_W (set_insert X1 0) = zb_W X1) by (apply zb_W_same; reflexivity).
  assert (WT : forall last, zb_W (flush_block_only (set_insert X1 0) last) <= zb_W X1).
  { intros last. rewrite W_fboB, WI. change (ds_sym_next (set_insert X1 0)) with (ds_sym_next X1).
    pose proof (Z.div_pos (ds_sym_next X1) 3 ltac:(lia) ltac:(lia)). lia. }
  unfold huff_tailres in RM, KR.
  apply (stage_tailB T Σc k X1 RSN).
  -
    intros HF. specialize (FOK HF). specialize (FEC HF).
    rewrite (zb_tail_forced_one (set_insert X1 0) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite hf_tail_finish_eq in RM, KR. rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerB_tail BW FO BUD k X1 _ LED CB TF (WT 1)) as (KB & RT1).
    apply RKU_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (zb_credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (rleB_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOK FEC (gg_lbs _ _ _ _ _ CT) (gg_ws _ _ _ _ _ CT) (gg_aout _ _ _ _ _ CT) WRP (room_OUTr _ RM) CRED).
    (*         1.4 (B): rleB_fbC's KRET is stated in hf_tail_finish_eq's form, so KR applies as is *)
    intros Σ'. apply KR. exact RT1.
  -
    intros NF S0.
    rewrite (deflate_tail_nf_eq (set_insert X1 0) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (set_insert X1 0) =? 0) with true in RM, KR by (symmetry; apply Z.eqb_eq; cbn [ds_sym_next set_insert]; exact S0). cbn [negb] in RM, KR.
    rewrite hf_fst in RM, KR. rewrite hf_snd in KR. cbn [bs_code] in KR.
    apply KR. apply ledgerB_ret; [| exact FO0].
    apply (ledgerB_step _ _ _ _ LED); [exact (ledgerB_ai _ _ _ LED)| exact (ledgerB_ma _ _ _ LED)| rewrite WI; lia].
  -
    intros NF S1. specialize (FOKD NF S1). specialize (FED NF S1).
    rewrite (zb_tail_forced_one (set_insert X1 0) flush (or_intror ltac:(cbn [ds_sym_next set_insert]; exact S1))) in TF.
    rewrite (deflate_tail_nf_eq (set_insert X1 0) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; cbn [ds_sym_next set_insert]; exact S1). cbn [negb] in RM, KR.
    rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerB_tail BW FO BUD k X1 _ LED CB TF (WT 0)) as (KB & RT1).
    apply RKUD_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (zb_credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (rleB_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOKD FED (gg_lbs _ _ _ _ _ CT) (gg_ws _ _ _ _ _ CT) (gg_aout _ _ _ _ _ CT) (room_OUTr _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma rleB_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  - 2 <= ds_wrap X <= 2 ->
  SCFGgG inp wsG hsG lbG X -> ds_sym_end X = (lbG - 1) * 3 -> rle_loop_ok wsG hsG f X flush -> rtail_safeG wsG flush f X -> rbs_ok f X flush -> rfe_ok f X flush ->
  ROOM (fst (rle_res flush f X)) ->
  ledgerB lbG BW k X -> zb_loop_forced (deflate_rle_loop f X flush) (fun s => set_insert s 0) flush <= FO ->
  (forall Σ' k', retB lbG BW FO k' (fst (rle_res flush f X)) -> RKAret' T Σ' k' (bs_code (snd (rle_res flush f X))) (fst (rle_res flush f X))) ->
  RKA' T Σc k RB_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction f as [|f IH]; intros T Σc k X WRP C SYE LOK TS RBS LFE RM LED TF HRET; [destruct LOK|].
  assert (WRP' : - 2 <= ds_wrap (fst (deflate_rle_body X flush)) <= 2) by (rewrite WR_rbody; exact WRP).
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rtail_safe_SG in TS.
  cbn [rbs_ok] in RBS. destruct RBS as (RBS0 & _ & RBS). cbn [rfe_ok] in LFE. destruct LFE as [TFE LFE].
  destruct (rbody_framegG inp wsG hsG lbG X flush C TOK) as [C' O'].
  rewrite rle_res_S in RM, HRET. rewrite rl_loop_step in TF.
  remember (snd (deflate_rle_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (rleB_trip T Σc k X C SYE TOK RBS0 TFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_rresG inp wsG hsG lbG flush f _ C' LOK)| exact RM].
    + intros Σ' k' _ LED' SYE'. exact (IH T Σ' k' _ WRP' C' SYE' LOK TS RBS LFE RM LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    apply (rleB_trip T Σc k X C SYE TOK RBS0 TFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' _ LED' SYE'. exact (rleB_tailall T Σ' k' _ WRP' C' SYE' TS LFE RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fst, hf_snd in HRET. rewrite hf_fst in RM.
    apply (rleB_trip T Σc k X C SYE TOK RBS0 TFE RM LED).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End RLEG.

Section THM.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_rle_proofB : deflate_rle_cpsB RT.
Proof.
  unfold deflate_rle_cpsB.
  (*         1.4 (B): WRP is        's wrap premise (DAB_Iface,           s3), the last one before cps *)
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE RBS0 FE0 HFL WS HS LBS SYE SN0 MA0 AIN RAO ROOM WRP.
  intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZB_HR_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh &
    Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openAG BEL'.

  destruct (rle_safe_openG wsG hsG d flush SAFE WS HS) as (DW & LOK & TSAFE).
  assert (C0 : SCFGgG inp wsG hsG lbG d) by (constructor; [assumption| assumption| assumption| exact (proj2 AIN)| assumption| assumption]).
  rewrite deflate_rle_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_rresG inp wsG hsG lbG flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (rleB_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1)
    as (ms1 & (m1 & j0 & y1 & y5 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y25 & y26 & y29 & y30 & y31 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1').
  clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  assert (SINV : RINVB RT Σ L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m Σ 0 d m1 zp1 zp2 zp3 zresv).
  { split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - apply (zsh_munch bosegs _ m m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [exact FR1|]. split.
    { apply (DSTAGs_agree haG bosegs m m1 L d ST). eapply (ag_blocksAGs_munch haG); [exact LAY| exact MU1| ..]; cbn
      [disjoint_from]; lia. }
    split.
    { pose proof (rw_cells_bound bosegs m _ _ ZS) as ZB. apply (rw_cells_agree bosegs m m1 _ _ ZS). revert ZB.
      unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
      eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    split; [| split; [exact RMd|]].
    { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    unfold din in *. apply (bytes_at_agree bosegs m m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
    destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
    pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
    destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia]. }

  assert (LA0 : 0 <= ds_lookahead d).
  { revert LOK. destruct (lz_fuel d) as [|f0]; [intros []|]. intros LOK. rewrite rle_loop_ok_S in LOK. destruct LOK as [(LA & _) _]. lia. }
  assert (LED0 : ledgerB lbG (3 * zb_W d) 0 d)
    by (apply ledgerB_init; [pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia| exact (proj1 AIN)| exact MA0| apply zb_W_nonneg; [exact SN0| exact LA0| exact (proj1 AIN)| exact MA0]]).
  pose proof (zb_wpre_budget lbG d (zb_rle_forced d flush) LBS ltac:(pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia)) as CB0.
  pose proof (zb_loop_forced_range (deflate_rle_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush) as FOR.
  refine (rleB_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m
            (ZB_RLE_COSTG d flush) (3 * zb_W d) (zb_rle_forced d flush) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED CB0 (proj1 FOR)
            (lz_fuel d) T Σ 0 d WRP C0 SYE LOK TSAFE RBS0 FE0 (P.Z_slow_kit.box _ ROOM) LED0 (Z.le_refl _) _
            y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F fc m1 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK.
    apply (rleB_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m MST DEPTH G_LOS G_SPH T Σ'
             (Z.min (zb_wpost d (fst (rle_res flush (lz_fuel d) d)) (zb_rle_forced d flush)) (ZB_RLE_COSTG d flush)) k' _ _ (zb_ret_cost _ _ _ _ LK LBS)).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold rleRA. unfold RB_HEAD, rleRA in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.
End THM.
