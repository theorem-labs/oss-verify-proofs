(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_HfTop.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_HfTop.v from live:BOBGzDAB/DAB_HfTop.v, source md5                                  *)
(** * GzDAB.DAB_HfTop — deflate_huff (       ) on gzio's combined image B (port-design-2,           )

    [deflate_huff_proofB] proves [DAB_Iface.deflate_huff_cpsB] from B's fill_window, _tr_flush_block (the fb_entry
    form) and flush_pending statements, as [GzDAA.DAA_HfTop.deflate_huff_proofA] does on A and [DAB_RlTop] does for
    deflate_rle on B: the prologue ([DAB_HfPro.hufB_pro]), then the loop by induction on the fuel ([huffB_loop] over
    [GzDAA.DAA_HfModel.huff_res]), each trip by [huffB_trip] (fill, literal, the loop's FLUSH_BLOCK site), the tail
    by [huffB_tailall], and the epilogue [DAB_HfEpi.hufB_epig].  The budget is A's W ledger on B ([DAB_RlLedger]'s
    ledgerB / retB over [DAB_Cost.zb_W]); the UBSan conditions thread as in [DAB_RlTop]: block_start's range at each
    trip's fill ([DAB_Fe.hbs_ok]) and fb_entry at each flush site ([DAB_Fe.huff_fe]). *)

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
  Asan.GzDAA.DAA_HfModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.DAB_Fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.DAB_Cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlLedger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfKit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfPro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfFill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfFbA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfTail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfFbC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfFbD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfEpi.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation Box := P.Z_slow_kit.Box.
Local Notation unbox := P.Z_slow_kit.unbox.

(** the W of the huff walk's fill (A's [DAA_HfTop.W_hu_fill] / [AI_hu_fill] over zb_W) *)
Lemma W_hu_fillB : forall X fl, zb_W (fst (hu_fill X fl)) = zb_W X /\ ds_match_available (fst (hu_fill X fl)) = ds_match_available X.
Proof.
  intros X fl. unfold hu_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ =? 0); [| split; reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & K8 & _ & _ & _ & _ & _ & K14 & _ & _ & _ & _ & _ & _ & K21).
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; (split; [unfold zb_W; rewrite K8, K14; lia| exact K14]).
Qed.

Lemma AI_hu_fillB : forall {wsG hsG lbG : Z} X fl, (ds_lookahead X = 0 -> fw_wf wsG hsG X) -> 0 <= cs_avail_in (ds_strm X) ->
  0 <= cs_avail_in (ds_strm (fst (hu_fill X fl))).
Proof.
  intros wsG hsG lbG X fl FW A0. unfold hu_fill. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hl|Hl]; [| exact A0].
  pose proof (fill_window_facts wsG hsG X (FW Hl) ltac:(rewrite Hl; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as F.
  cbv zeta in F. destruct F as (HW' & _). pose proof (wf_ai _ _ _ HW') as AI.
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; lia.
Qed.

(*         1.4 (combined B row,           ): the loop body keeps s->wrap.  The tail's 1.4 FLUSH_BLOCK(s, 1) reads
   wrap ([DAB_HfFbC.hufB_fbC] takes its range), so the contract's range premise is threaded through [huffB_loop] to
   [huffB_tailall]; the same lemmas as the ASan GzDAA.DAA_HfTop (hf-r1). *)
Lemma WR_hu_fill : forall X fl, ds_wrap (fst (hu_fill X fl)) = ds_wrap X.
Proof.
  intros X fl. unfold hu_fill.
  destruct (_ =? 0); [| reflexivity].
  assert (EW : ds_wrap (fill_window X) = ds_wrap X) by (pose proof (fw_rest_fill_window X) as R; unfold fw_rest in R; congruence).
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; exact EW.
Qed.

Lemma WR_hbody : forall X fl, ds_wrap (fst (deflate_huff_body X fl)) = ds_wrap X.
Proof.
  intros X fl. pose proof (WR_hu_fill X fl) as E1. rewrite huff_body_eq.
  destruct (snd (hu_fill X fl)) as [o|]; cbn [fst]; [exact E1|].
  set (X1 := fst (hu_fill X fl)) in *. clearbody X1.
  pose proof (SF_st_lit (set_match_length X1 0)) as E7. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_slow_frame.SF in E7.
  assert (EM : ds_wrap (set_match_length X1 0) = ds_wrap X1) by reflexivity.
  rewrite st_bflush_fst. destruct (snd (st_lit (set_match_length X1 0))).
  - destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeLF.PF_fields _ _
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_slow_frame.PF_fbo (fst
                  (st_lit (set_match_length X1 0))) 0))
      as (_ & (_ & _ & _ & _ & _ & _ & _ & EW) & _).
    rewrite EW. congruence.
  - congruence.
Qed.

Section HUFG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (BUD BW FO : Z).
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

Local Notation HKB' := (HKB RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKBret' := (HKBret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKBa' := (HKBa RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKT' := (HKT RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKUD' := (HKUD RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation ROOM s := (Box (le (OUT s) (length rest0))).

Local Ltac hinvb_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUTd & ROOMd & DIN);
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV; pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW;
  pose proof (HINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVHB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ SINV) as W0.

Local Notation HOW W SINV :=
  (HINVB_of_WINVHB RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO
     _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W) (only parsing).

Lemma room_OUTh : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma HKB_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> HKB' T Σc k pc X) -> HKB' T Σc k pc X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k pc X H. unfold HKB. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma HKBa_za : forall T Σc k X, (za_same RT Σ0 Σc k -> HKBa' T Σc k X) -> HKBa' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold HKBa. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma HKUD_za : forall T Σc k X, (za_same RT Σ0 Σc k -> HKUD' T Σc k X) -> HKUD' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold HKUD. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flushHB : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerB lbG BW k X -> (lbG - 1) <= zb_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> zb_W Y + (lbG - 1) <= zb_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerB lbG BW (k + ZA_TRFB_COST) Y.
Proof.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (zb_credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerB_credit BW BUD k X LED); [exact CBW| exact WX].
  - exact (ledgerB_flush BW k X Y LED WX AY MY EY).
Qed.

(** ** the stages: each walk piece closed at the continuation of each of its exits *)

Lemma stage_litHB : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  trip_inv (set_match_length X 0) -> 1 <= ds_lookahead X -> ds_w_size X = wsG -> ds_lit_bufsize X = lbG ->
  (ds_sym_next X + 3 <> ds_sym_end X -> HKB' T Σc k HB_HEAD (tlit1 (set_match_length X 0))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> HKBa' T Σc k (tlit1 (set_match_length X 0))) ->
  HKB' T Σc k HB_LIT X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X SV LA1 WS LBS KH KA.
  unfold HKB. intros until c. intros SINV Hc. hinvb_open SINV.
  pose proof LO as LO'. unfold ZB_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQHB_close RT AF PMc MST T Σc _ c _ Hc).
  apply (hufB_lit RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
           (KQHB RT PMc T Σc) m X x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 SV LA1 WS LBS).
  - intros NE. unfold EHB. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KH NE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (HOW W1 SINV) Hc1).
  - intros EQ. unfold EHBa. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KA EQ y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (HOW W1 SINV) Hc1).
Qed.

Lemma stage_tailHB : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  0 <= ds_sym_next X1 < 2^31 ->
  (flush = 4 -> HKB' T Σc k HB_FBC (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 = 0 -> HKBret' T Σc k 1 (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> HKUD' T Σc k (set_insert X1 0)) ->
  HKT' T Σc k X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X1 RSN KC KR KD.
  unfold HKT. intros until c. intros SINV Hc. hinvb_open SINV.
  pose proof LO as LO'. unfold ZB_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQHB_close RT AF PMc MST T Σc _ c _ Hc).
  apply (hufB_tail (ALLOC := ALLOC) RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 G_LO LOS SPH LAY BEL IO LV LOW
           (KQHB RT PMc T Σc) m X1 x1 x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 RSN ltac:(lia)).
  - intros F4. unfold EHB. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KC F4 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (HOW W1 SINV) Hc1).
  - intros F4 S0. unfold EHE.
    intros y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KR F4 S0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1
             (HOW W1 SINV) Hc1).
  - intros F4 S1. unfold EHUD. intros y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KD F4 S1 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (HOW W1 SINV) Hc1).
Qed.

(** ** the loop *)

Lemma huffB_siteA : forall (T : TSet) (Σc : rts RT) (k : Z) (X7 : deflate_state),
  SCFGgG inp wsG hsG lbG X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) -> ds_sym_next X7 = (lbG - 1) * 3 -> 0 <= ds_lookahead X7 ->
  ledgerB lbG BW k X7 ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> retB lbG BW FO k' (flush_block_only X7 0) -> HKBret' T Σ' k' 0 (flush_block_only X7 0)) ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> ledgerB lbG BW k' (flush_block_only X7 0) ->
                 ds_sym_end (flush_block_only X7 0) = ds_sym_end X7 -> HKB' T Σ' k' HB_HEAD (flush_block_only X7 0)) ->
  HKBa' T Σc k X7.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X7 C FOK FE RM SN LA LED K0 K1.
  assert (S3 : ds_sym_next X7 / 3 = lbG - 1) by (rewrite SN; apply Z.div_mul; lia).
  assert (WX : (lbG - 1) <= zb_W X7) by (pose proof (ledgerB_low _ _ _ LED); lia).
  assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only X7 0))) by (rewrite AI_fboB; exact (ledgerB_ai _ _ _ LED)).
  assert (MY : 0 <= ds_match_available (flush_block_only X7 0)) by (rewrite (proj2 (LA_fboB X7 0)); exact (ledgerB_ma _ _ _ LED)).
  assert (EY : zb_W (flush_block_only X7 0) + (lbG - 1) <= zb_W X7) by (rewrite W_fboB, S3; lia).
  apply HKBa_za. intros SAME. destruct (cred_flushHB Σc k X7 _ SAME LED WX AY MY EY) as (CRED & LED').
  apply (hufB_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
           T Σc k X7 FOK FE (gg_lbs _ _ _ _ _ C) (gg_ws _ _ _ _ _ C) (gg_aout _ _ _ _ _ C) (room_OUTh _ RM) CRED).
  - intros Σ' A0. exact (K0 Σ' _ A0 (ledgerB_ret _ _ _ _ LED' FO0)).
  - intros Σ' A0. apply (K1 Σ' _ A0); [exact LED'| apply SE_flush_block_only].
Qed.

Lemma huffB_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGgG inp wsG hsG lbG X -> ds_sym_end X = (lbG - 1) * 3 -> huff_trip_ok wsG hsG X flush -> bs_rng X -> htrip_fe X flush ->
  ROOM (fst (deflate_huff_body X flush)) -> ledgerB lbG BW k X ->
  (forall Σ' k', snd (deflate_huff_body X flush) = LCont -> ledgerB lbG BW k' (fst (deflate_huff_body X flush)) ->
                 ds_sym_end (fst (deflate_huff_body X flush)) = (lbG - 1) * 3 -> HKB' T Σ' k' HB_HEAD (fst (deflate_huff_body X flush))) ->
  (forall Σ' k', snd (deflate_huff_body X flush) = LBreak -> ledgerB lbG BW k' (fst (deflate_huff_body X flush)) ->
                 ds_sym_end (fst (deflate_huff_body X flush)) = (lbG - 1) * 3 -> HKT' T Σ' k' (fst (deflate_huff_body X flush))) ->
  (forall Σ' k' bs, snd (deflate_huff_body X flush) = LRet bs -> retB lbG BW FO k' (fst (deflate_huff_body X flush)) ->
                    HKBret' T Σ' k' (bs_code bs) (fst (deflate_huff_body X flush))) ->
  HKB' T Σc k HB_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X C SYE TOK RBS TFE RM LED KC KB KR. pose proof TOK as (RLA & FW & RLA1 & HOK).
  unfold bs_rng in RBS. unfold htrip_fe in TFE.
  destruct (hu_fill_framegG inp wsG hsG lbG X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_hu_fill X flush) as [F1 F2].
  assert (LED1 : ledgerB lbG BW k (fst (hu_fill X flush))).
  { destruct (W_hu_fillB X flush) as [WF MF]. apply (ledgerB_step _ _ _ _ LED).
    - exact (AI_hu_fillB (lbG := lbG) X flush FW (ledgerB_ai _ _ _ LED)).
    - rewrite MF. exact (ledgerB_ma _ _ _ LED).
    - rewrite WF. lia. }
  apply HKB_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerB_kle BW BUD k X LED CBW). pose proof (ledgerB_k _ _ _ LED). pose proof (zb_same_credit RT Σ0 Σc k SAME). lia. }
  apply (hufB_fill (ALLOC := ALLOC) RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL
           T Σc k X ltac:(clear - RLA GR; destruct GR; lia) FW ltac:(clear - RLA1 GR; destruct GR; lia) Cain Ctie RBS CRc).
  - (* need_more *)
    intros Σ' X1 EF.
    assert (ES : deflate_huff_body X flush = (X1, LRet need_more)) by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in KR. rewrite hf_fst, hf_snd in KR. rewrite EF, hf_fst in LED1.
    exact (KR Σ' k need_more eq_refl (ledgerB_ret _ _ _ _ LED1 FO0)).
  - (* the break *)
    intros Σ' X1 EF.
    assert (ES : deflate_huff_body X flush = (X1, LBreak)) by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in KB. rewrite hf_fst, hf_snd in KB. rewrite EF in F1, F2, LED1. rewrite hf_fst in F1, F2, LED1.
    apply (KB Σ' k eq_refl); [exact LED1| rewrite F2; exact SYE].
  - (* the literal *)
    intros Σ' X1 EF.
    assert (ES : deflate_huff_body X flush = st_bflush (fst (st_lit (set_match_length X1 0))) (snd (st_lit (set_match_length X1 0))))
      by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. cbn [fst snd] in HOK, CF1, F1, F2, LED1, TFE. specialize (HOK eq_refl). cbv zeta in HOK.
    specialize (TFE eq_refl). cbv zeta in TFE.
    destruct HOK as (SV1 & RLA1' & FOK).
    change (ds_lookahead (set_match_length X1 0)) with (ds_lookahead X1) in RLA1'.
    pose proof SV1 as [_ _ _ _ _ _ _ _ _ _ Rsn _ _ _ _ _ _].
    change (ds_sym_next (set_match_length X1 0)) with (ds_sym_next X1) in Rsn.
    change (ds_lit_bufsize (set_match_length X1 0)) with (ds_lit_bufsize X1) in Rsn. rewrite (gg_lbs _ _ _ _ _ CF1) in Rsn.
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 _) (SCFGgG_set_ml inp wsG hsG lbG X1 0 CF1)) as C7.
    (* the literal's state stays a variable Y7 (= tlit1 (set_match_length X1 0)) from here on *)
    pose proof (tally_lit_eq (set_match_length X1 0)) as EL.
    remember (st_lit (set_match_length X1 0)) as P7 eqn:EP. destruct P7 as [Y7 b7]. injection EL as E7 Eb. subst b7. clear EP.
    cbn [fst snd] in RM, KC, KR, FOK, TFE. rewrite <- E7 in C7.
    assert (SN7 : ds_sym_next Y7 = ds_sym_next X1 + 3) by (rewrite E7; reflexivity).
    assert (SE7 : ds_sym_end Y7 = ds_sym_end X1) by (rewrite E7; reflexivity).
    assert (LA7 : ds_lookahead Y7 = ds_lookahead X1 - 1) by (rewrite E7; reflexivity).
    assert (LED7 : ledgerB lbG BW k Y7).
    { apply (ledgerB_step _ _ _ _ LED1).
      - rewrite E7. exact (ledgerB_ai _ _ _ LED1).
      - rewrite E7. exact (ledgerB_ma _ _ _ LED1).
      - rewrite E7, W_tlit1R. apply Z.eq_le_incl. apply zb_W_same; reflexivity. }
    change (ds_sym_next (set_match_length X1 0)) with (ds_sym_next X1) in RM, KC, KR, FOK, TFE.
    change (ds_sym_end (set_match_length X1 0)) with (ds_sym_end X1) in RM, KC, KR, FOK, TFE.
    apply (stage_litHB T Σ' k X1 SV1 ltac:(lia) (gg_ws _ _ _ _ _ CF1) (gg_lbs _ _ _ _ _ CF1)).
    + intros NE. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
      rewrite st_bflush_false, hf_fst, hf_snd in KC.
      apply (KC Σ' k eq_refl).
      * exact LED7.
      * rewrite SE7, F2. exact SYE.
    + intros EQ. rewrite <- E7.
      replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with true in RM, KC, KR, FOK, TFE by (symmetry; apply Z.eqb_eq; exact EQ).
      specialize (FOK eq_refl). specialize (TFE eq_refl).
      rewrite hf_bflush_true in RM, KC, KR. rewrite hf_fst in RM, KC, KR. rewrite hf_snd in KC, KR.
      apply (huffB_siteA T Σ' k Y7 C7 FOK TFE RM); [lia| lia| exact LED7| |].
      * intros Σ'' k' A0 LK. rewrite A0 in KR. exact (KR Σ'' k' need_more eq_refl LK).
      * intros Σ'' k' A0 LED' SE'. replace (cs_avail_out (ds_strm (flush_block_only Y7 0)) =? 0) with false in KC
          by (symmetry; apply Z.eqb_neq; exact A0).
        apply (KC Σ'' k' eq_refl LED'). rewrite SE', SE7, F2. exact SYE.
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma huffB_tailall : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  - 2 <= ds_wrap X1 <= 2 ->
  SCFGgG inp wsG hsG lbG X1 -> ds_sym_end X1 = (lbG - 1) * 3 -> hr_tail_ok wsG X1 flush -> htail_fe1 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  ledgerB lbG BW k X1 -> zb_tail_forced (set_insert X1 0) flush <= FO ->
  (forall Σ' k', retB lbG BW FO k' (fst (huff_tailres X1 flush)) -> HKBret' T Σ' k' (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush))) ->
  HKT' T Σc k X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X1 WRP C SYE (RSS & RSN & FOK & FOKD) [FEC FED] RM LED TF KR.
  pose proof (SCFGgG_set_insert inp wsG hsG lbG X1 0 C) as CT.
  assert (WI : zb_W (set_insert X1 0) = zb_W X1) by (apply zb_W_same; reflexivity).
  assert (WT : forall last, zb_W (flush_block_only (set_insert X1 0) last) <= zb_W X1).
  { intros last. rewrite W_fboB, WI. change (ds_sym_next (set_insert X1 0)) with (ds_sym_next X1).
    pose proof (Z.div_pos (ds_sym_next X1) 3 ltac:(lia) ltac:(lia)). lia. }
  unfold huff_tailres in RM, KR.
  apply (stage_tailHB T Σc k X1 RSN).
  -
    intros HF. specialize (FOK HF). specialize (FEC HF).
    rewrite (zb_tail_forced_one (set_insert X1 0) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite hf_tail_finish_eq in RM, KR. rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerB_tail BW FO BUD k X1 _ LED CB TF (WT 1)) as (KB & RT1).
    apply HKB_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (zb_credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (hufB_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOK FEC (gg_lbs _ _ _ _ _ CT) (gg_ws _ _ _ _ _ CT) (gg_aout _ _ _ _ _ CT) WRP (room_OUTh _ RM) CRED).
    (*         1.4: hufB_fbC's KRET is the 1.4 three-way code (avail_out, then pending / wrap) *)
    intros Σ'. revert KR.
    destruct (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0), (ds_pending (flush_block_only (set_insert X1 0) 1) =? 0),
      (ds_wrap (flush_block_only (set_insert X1 0) 1) =? 0); cbn [bs_code negb orb]; intros KR; apply KR; exact RT1.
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
    apply HKUD_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (zb_credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (hufB_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOKD FED (gg_lbs _ _ _ _ _ CT) (gg_ws _ _ _ _ _ CT) (gg_aout _ _ _ _ _ CT) (room_OUTh _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma huffB_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  - 2 <= ds_wrap X <= 2 ->
  SCFGgG inp wsG hsG lbG X -> ds_sym_end X = (lbG - 1) * 3 -> huff_loop_ok wsG hsG f X flush -> htail_safeG wsG flush f X -> hbs_ok f X flush ->
  hloop_fe f X flush -> htail_fe flush f X -> ROOM (fst (huff_res flush f X)) ->
  ledgerB lbG BW k X -> zb_loop_forced (deflate_huff_loop f X flush) (fun s => set_insert s 0) flush <= FO ->
  (forall Σ' k', retB lbG BW FO k' (fst (huff_res flush f X)) -> HKBret' T Σ' k' (bs_code (snd (huff_res flush f X))) (fst (huff_res flush f X))) ->
  HKB' T Σc k HB_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction f as [|f IH]; intros T Σc k X WRP C SYE LOK TS HBS LFE TFE RM LED TF HRET; [destruct LOK|].
  assert (WRP' : - 2 <= ds_wrap (fst (deflate_huff_body X flush)) <= 2) by (rewrite WR_hbody; exact WRP).
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite htail_safe_SG in TS.
  cbn [hbs_ok] in HBS. destruct HBS as (HBS0 & _ & HBS).
  rewrite hloop_fe_S in LFE. destruct LFE as [TFE1 LFE]. rewrite htail_fe_S in TFE.
  destruct (hbody_framegG inp wsG hsG lbG X flush C TOK) as [C' O'].
  rewrite huff_res_S in RM, HRET. rewrite hf_loop_step in TF.
  remember (snd (deflate_huff_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (huffB_trip T Σc k X C SYE TOK HBS0 TFE1); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_hresG inp wsG hsG lbG flush f _ C' LOK)| exact RM].
    + intros Σ' k' _ LED' SYE'. exact (IH T Σ' k' _ WRP' C' SYE' LOK TS HBS LFE TFE RM LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    apply (huffB_trip T Σc k X C SYE TOK HBS0 TFE1); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' _ LED' SYE'. exact (huffB_tailall T Σ' k' _ WRP' C' SYE' TS TFE RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fst, hf_snd in HRET. rewrite hf_fst in RM.
    apply (huffB_trip T Σc k X C SYE TOK HBS0 TFE1 RM LED).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End HUFG.

Section THM.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_huff_proofB : deflate_huff_cpsB RT.
Proof.
  unfold deflate_huff_cpsB.
  (* 1.4: WRP = the wrap range, the LAST premise before cps (          s3; as the ASan DAA_Iface) *)
  intros until lo. intros FDO MST -> -> -> DR DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE HBS0 FE0 HFL WS HS LBS SYE SN0 MA0 AIN RAO ROOM WRP.
  intros T c Hc Hk.
  pose proof DR as [ZS ST].
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZB_HR_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh &
    Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openAG BEL'.

  destruct (huff_safe_openG wsG hsG d flush SAFE WS HS) as (DW & LOK & TSAFE).
  destruct FE0 as [LFE0 TFE0].
  assert (C0 : SCFGgG inp wsG hsG lbG d) by (constructor; [assumption| assumption| assumption| exact (proj2 AIN)| assumption| assumption]).
  rewrite deflate_huff_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_hresG inp wsG hsG lbG flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (hufB_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1)
    as (ms1 & (m1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1').
  clear Hc1.
  destruct (HINVB_entry RT AF Σ L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m DEPTH G_LOS G_SPH LAY BEL IO AL d m1
              ENV DR DIN DOUT RMd MU1 WM1 MI1 STK1 FR1) as (zp1 & zp2 & zp3 & zresv & SINV).

  assert (LA0 : 0 <= ds_lookahead d).
  { revert LOK. destruct (lz_fuel d) as [|f0]; [intros []|]. intros LOK. rewrite huff_loop_ok_S in LOK. destruct LOK as [(LA & _) _]. lia. }
  assert (LED0 : ledgerB lbG (3 * zb_W d) 0 d)
    by (apply ledgerB_init; [pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia| exact (proj1 AIN)| exact MA0| apply zb_W_nonneg; [exact SN0| exact LA0| exact (proj1 AIN)| exact MA0]]).
  pose proof (zb_wpre_budget lbG d (zb_huff_forced d flush) LBS ltac:(pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia)) as CB0.
  pose proof (zb_loop_forced_range (deflate_huff_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush) as FOR.
  refine (huffB_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
            (ZB_HUFF_COSTG d flush) (3 * zb_W d) (zb_huff_forced d flush) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED CB0 (proj1 FOR)
            (lz_fuel d) T Σ 0 d WRP C0 SYE LOK TSAFE HBS0 LFE0 TFE0 (P.Z_slow_kit.box _ ROOM) LED0 (Z.le_refl _) _
            y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 s10 y28 y29 y30 y31 F fc m1 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK.
    apply (hufB_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTH G_LOS G_SPH T Σ'
             (Z.min (zb_wpost d (fst (huff_res flush (lz_fuel d) d)) (zb_huff_forced d flush)) (ZB_HUFF_COSTG d flush)) k' _ _ (zb_ret_cost _ _ _ _ LK LBS)).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold hufRB. unfold HB_HEAD, hufRB in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.
End THM.
