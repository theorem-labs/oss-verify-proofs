(* W5BD clone (                         ,                       ): W5BR/G/Zg_stoA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_stoA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_stoA.v from live:BOBb/Zg_stoA.v, source md5                                  *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_path.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_fw_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_fw_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_head.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_ole.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_used.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored8.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_readbufA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_pro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_loop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_fill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_read2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_fin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_lastt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_used.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_usedg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_flushpendA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_rdo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)



















































(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.

Lemma strstart_hw_st : forall s, ds_strstart (hw_st s) = ds_strstart s.
Proof. intros s. destruct (hw_st_facts s) as (E & _). exact E. Qed.

Lemma fin_len_facts : forall {wsG hsG lbG : Z} {GR : geoR wsG hsG lbG} X5, so_inv X5 -> ds_w_size X5 = wsG -> ds_pending_buf_size X5 = 4 * lbG ->
  0 <= fin_len X5 <= ds_strstart X5 - ds_block_start X5 /\ fin_len X5 <= t_have X5 /\ 0 <= t_have X5 <= 65535
  /\ wrap32 (ds_strstart X5 - ds_block_start X5) = ds_strstart X5 - ds_block_start X5.
Proof.
  intros wsG hsG lbG GR X5 HV WS PBS. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr. rewrite WS in Vstr.
  assert (EL : wrap32 (ds_strstart X5 - ds_block_start X5) = ds_strstart X5 - ds_block_start X5) by (rewrite wrap32_mod; apply Z.mod_small; lia).
  destruct (t_have_eq X5 Vbv ltac:(rewrite PBS; lia)) as (_ & RTH & _).
  unfold fin_len, MIN. rewrite EL. destruct (Z.ltb_spec (t_have X5) (ds_strstart X5 - ds_block_start X5)); lia.
Qed.

Section ASM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis RBO : read_buf_out_cpsB RT.
Hypothesis RBW : read_buf_win_cpsB RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : sto_ctxB RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Hypothesis TIE : Forall (fun b => 0 <= b < 256) inp.
Variable POST : config -> Prop.
Let DI := SINV RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -240)).
Local Notation CKs := (CK RT PMc POST).

Lemma HFL : 0 <= flush <= 5. Proof. exact (sc_fl _ _ _ _ _ _ _ _ _ _ _ _ CTX). Qed.
Lemma CK_evtA : forall Σ ms, evt bosegs (CKs Σ) ms -> CKs Σ ms. Proof. exact (CK_evt RT AF PMc MST POST). Qed.
Lemma CR0 : 0 <= rt_credit RT Σ0. Proof. exact (sc_credit _ _ _ _ _ _ _ _ _ _ _ _ CTX). Qed.

Variable R : deflate_state * block_state.
(* 1.4: the exits are KEPI2 (s2 free at EPI: the bi_used = 8 arms store through s2); kit kepi_of_kepi2 gives KEPI *)
Hypothesis EXIT : forall Σ X b, R = (X, b) -> KEPI2 RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ 0 (CKs Σ) (wz (bs_code b)) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma asm_fin : forall Σ X5,
  so_inv X5 -> ds_w_size X5 = wsG -> ds_pending_buf_size X5 = 4 * lbG -> ds_lit_bufsize X5 = lbG ->
  cs_avail_in (ds_strm X5) < 2^31 -> 0 <= cs_avail_out (ds_strm X5) < 2^31 -> so_final_ok X5 flush ->
  R = st_final X5 flush ->
  KFIN RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ 0 (CKs Σ) X5 X5.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR. pose proof GR as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  intros Σ X5 HV5 WS5 PBS5 LBS5 RAI5 RAO5 FOK5 ER. pose proof HFL as HFL'. pose proof CR0 as CR.
  pose proof (vi_bv _ HV5) as Vbv5. pose proof (vi_bs _ HV5) as Vbs5. pose proof (vi_str _ HV5) as Vstr5. pose proof (vi_ai _ HV5) as Vai5. rewrite WS5 in Vstr5.
  pose proof (fin_len_facts X5 HV5 WS5 PBS5) as (RLEN & RLT & RTH & ELEFT). pose proof (fin_last_range X5 flush) as RL5.
  rewrite st_final_eq in ER.
  apply (stoB_fin RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) X5 Vbv5 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai5 RAI5 GRw0 GRl0; lia) Vbs5 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vstr5 GRw0 GRl0; lia) PBS5 WS5).
  -   intros FC. rewrite FC in ER. apply kepi_of_kepi2. exact (EXIT Σ X5 need_more ER).
  -
    intros FC. rewrite FC in ER.
    destruct (FOK5 FC) as (BI0 & RP1 & FPOK). rewrite LBS5 in BI0, RP1, FPOK. try rewrite (Z.mul_comm lbG 4) in BI0. try rewrite (Z.mul_comm lbG 4) in RP1. try rewrite (Z.mul_comm lbG 4) in FPOK.
    pose proof (sb_keep X5 (Some (ds_block_start X5)) (fin_len X5) (fin_last X5 flush)) as KK. cbv zeta in KK. destruct KK as (K1s & _ & _ & _ & K1lbs & K1bs & K1str).
    assert (ROOM1 : (length (cs_out_rev (ds_strm (st_femit X5 flush))) <= length rest0)%nat) by (rewrite ER, P.Zg_sto_ole.fst_pr in ROOMR; exact ROOMR).
    unfold KTSB2, KG. intros x21 x22 x25 x26 x27 F fc. intros until m'. intros DI0. apply evt_done.
    apply (call_tsbB RT AF TSB Σ0 PMc L flush ai0 j0 inp rest0 lo r me FDO MST CTX POST Σ 0 X5 STB_TSB2_RA _ _ _ _ _ _ _ F fc _ _ _ _ _ _ _ _ _ _ _ m'
             (Some (ds_block_start X5)) (fin_len X5) (fin_last X5 flush) ltac:(unfold STB_TSB2_RA; lia) eq_refl BI0 RP1 ltac:(intros _ C; discriminate C)
             ltac:(cbn [fb_buf_okG]; clear - GRw GRh GRl GRwa GRha GRla Vbs5 Vstr5 RLEN GRw0 GRl0; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla RLEN RTH RLT GRw0 GRl0; lia) RL5 DI0).
    intros Σ1 F1 fc1 u0 u1 u2 v0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1 DI1. apply CK_evtA.
    assert (HX1 : exists X1, X1 = tr_stored_block X5 (Some (ds_block_start X5)) (fin_len X5) (fin_last X5 flush)) by (eexists; reflexivity). destruct HX1 as [X1 EX1].
    rewrite <- EX1 in DI1, RP1, FPOK, K1s, K1lbs, K1bs, K1str.
    apply (stoB_finb RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ1 0 (CKs Σ1) X5 Vbv5 Vbs5 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vstr5 GRw0 GRl0; lia) PBS5 X1 EX1); [| exact DI1].

    assert (HX2 : exists X2, X2 = set_block_start X1 (ds_block_start X1 + fin_len X5)) by (eexists; reflexivity). destruct HX2 as [X2 EX2]. rewrite <- EX2 in FPOK.
    assert (EF : st_femit X5 flush = flush_pending X2) by (unfold st_femit; rewrite <- EX1, <- EX2; reflexivity).
    assert (FP2 : fp_ok X2) by (apply (@fp_ok_of_so wsG hsG lbG); [rewrite EX2; cbn [ds_lit_bufsize set_block_start]; rewrite K1lbs; exact LBS5| exact FPOK]).
    unfold KFP2, KG. intros x11 x12 x13 y21 y22 y25 y26 y27 F2 fc2 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 m2 DI2. rewrite <- ?EX2 in DI2. apply evt_done.
    apply (call_fpB RT AF HFP Σ0 PMc L flush ai0 j0 inp rest0 lo r me FDO MST CTX POST Σ1 0 X2 STB_FP2_RA _ _ _ _ _ _ _ F2 fc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ m2
             ltac:(unfold STB_FP2_RA; lia) eq_refl FP2 ltac:(rewrite EX2; cbn [ds_lit_bufsize set_block_start]; rewrite K1lbs; exact LBS5)
             ltac:(rewrite EX2; cbn [ds_strm set_block_start]; rewrite K1s; exact RAO5) ltac:(rewrite <- EF; exact ROOM1) CR DI2).
    intros Σ3 F3 fc3 w0 w1 w2 v3 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 m3 DI3. apply CK_evtA. rewrite <- EF in DI3.

    apply (stoB_retl RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ3 0 (CKs Σ3) X5 (st_femit X5 flush) (fin_last X5 flush) RL5); [| exact DI3].
    assert (ECODE : 2 * fin_last X5 flush = bs_code (if negb (fin_last X5 flush =? 0) then finish_started else need_more)).
    { destruct (Z.eq_dec (fin_last X5 flush) 0) as [E|E]; [rewrite E; reflexivity|]. replace (fin_last X5 flush) with 1 by (clear - GRw GRh GRl GRwa GRha GRla RL5 E GRw0 GRl0; lia). reflexivity. }
    rewrite ECODE. apply (EXIT Σ3). exact ER.
Qed.

Lemma asm_hw2 : forall Σ X4,
  so_inv X4 -> ds_w_size X4 = wsG -> ds_pending_buf_size X4 = 4 * lbG -> ds_lit_bufsize X4 = lbG ->
  cs_avail_in (ds_strm X4) < 2^31 -> 0 <= cs_avail_out (ds_strm X4) < 2^31 -> so_final_ok (hw_st X4) flush ->
  R = st_final (hw_st X4) flush ->
  KHW2 RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ 0 (CKs Σ) X4.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR. pose proof GR as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  intros Σ X4 HV4 WS4 PBS4 LBS4 RAI4 RAO4 FOK5 ER.
  pose proof (vi_bs _ HV4) as Vbs4. pose proof (vi_str _ HV4) as Vstr4. pose proof (vi_hw _ HV4) as Vhw4. rewrite WS4 in Vstr4.
  destruct (hw_st_so_inv X4 HV4 ltac:(rewrite WS4; lia)) as (HV5 & B5 & SST5 & STR5 & BS5 & WSZ5 & WS5).
  destruct B5 as (P5 & PO5 & BV5 & BB5 & LB5 & PB5 & WZ5 & AO5 & _).
  pose proof (asm_fin Σ (hw_st X4) HV5 ltac:(rewrite WZ5; exact WS4) ltac:(rewrite PB5; exact PBS4) ltac:(rewrite LB5; exact LBS4)
                ltac:(rewrite SST5; exact RAI4) ltac:(rewrite SST5; exact RAO4) FOK5 ER) as KF.
  unfold KFIN in KF. rewrite strstart_hw_st in KF.
  exact (stoB_hw2 RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) X4 Vbs4 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vstr4 GRw0 GRl0; lia) Vhw4 KF).
Qed.

Lemma asm_rd2 : forall Σ X3 hv,
  so_inv X3 -> ds_w_size X3 = wsG -> ds_pending_buf_size X3 = 4 * lbG -> ds_lit_bufsize X3 = lbG ->
  cs_input (ds_strm X3) = arr_of_list inp -> cs_avail_in (ds_strm X3) < 2^31 -> 0 <= cs_avail_out (ds_strm X3) < 2^31 ->
  0 <= hv -> ds_strstart X3 + hv <= 2 * wsG ->
  (let X4 := st_fillw X3 (fmin hv (cs_avail_in (ds_strm X3))) in
   so_inv X4 /\ ds_w_size X4 = wsG /\ ds_pending_buf_size X4 = 4 * lbG /\ ds_lit_bufsize X4 = lbG /\ cs_avail_in (ds_strm X4) < 2^31
   /\ 0 <= cs_avail_out (ds_strm X4) < 2^31 /\ so_final_ok (hw_st X4) flush /\ R = st_final (hw_st X4) flush) ->
  KRD2 RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ 0 (CKs Σ) X3 hv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR. pose proof GR as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  intros Σ X3 hv HV3 WS3 PBS3 LBS3 INP3 RAI3 RAO3 RHV RSH (HV4 & WS4 & PBS4 & LBS4 & RAI4 & RAO4 & FOK5 & ER).
  pose proof (vi_ai _ HV3) as Vai3. pose proof (vi_ni _ HV3) as Vni3. pose proof (vi_inlen _ HV3) as Vinl3. pose proof (vi_wrap _ HV3) as Vwr3. pose proof (vi_ad _ HV3) as Vad3.
  pose proof (vi_ti _ HV3) as Vti3. pose proof (vi_str _ HV3) as Vstr3. pose proof (vi_bs _ HV3) as Vbs3. rewrite WS3 in Vstr3.
  rewrite INP3, arr_len_of_list in Vinl3.
  pose proof (Zg_stoA_read2.n_range X3 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai3 RAI3 GRw0 GRl0; lia) hv RHV) as (Rn1 & Rn2 & Rn3).
  assert (En : fmin hv (cs_avail_in (ds_strm X3)) = P.Z_fw_model.rb_len X3 hv).
  { unfold fmin, P.Z_fw_model.rb_len. destruct (Z.ltb_spec (cs_avail_in (ds_strm X3)) hv), (Z.ltb_spec hv (cs_avail_in (ds_strm X3))); lia. }
  rewrite En in HV4, WS4, PBS4, LBS4, RAI4, RAO4, FOK5, ER.
  unfold KRD2. refine (stoB_rd2 RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) X3 HV3 WS3 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai3 RAI3 GRw0 GRl0; lia) hv RHV RSH _ _).
  -   intros E0. rewrite E0, st_fillw_0 in HV4, WS4, PBS4, LBS4, RAI4, RAO4, FOK5, ER. exact (asm_hw2 Σ X3 HV3 WS3 PBS3 LBS3 RAI3 RAO3 FOK5 ER).
  -
    intros NZ.
    unfold KRB2, KG. intros x13 x20 x22 x26 x27 F fc. intros until m'. intros DI0. apply evt_done.
    apply (call_rbwB RT AF RBW Σ0 PMc L flush ai0 j0 inp rest0 lo r me FDO MST CTX TIE POST Σ 0 X3 STB_RB2_RA _ _ _ _ _ _ _ F fc _ _ _ _ _ _ _ _ _ _ _ _ m' (ds_strstart X3) (P.Z_fw_model.rb_len X3 hv)
             ltac:(unfold STB_RB2_RA; lia) eq_refl ltac:(clear - GRw GRh GRl GRwa GRha GRla Vbs3 GRw0 GRl0; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla Rn1 Rn2 RAI3 GRw0 GRl0; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla Rn1 RSH GRw0 GRl0; lia) Vwr3 ltac:(intros W2'; apply Vad3; lia) ltac:(intros W1; apply Vad3; lia)
             Vni3 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai3 RAI3 GRw0 GRl0; lia) ltac:(unfold zlength; exact Vinl3) Vti3 INP3 DI0).
    intros Σ5 F5 fc5 p0 p1 p2 v5 e1 e2 e3 e4 e5 e6 e7 p3 p4 p5 p6 m5 DI5. apply CK_evtA.
    refine (stoB_rd2b RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ5 0 (CKs Σ5) X3 HV3 WS3 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai3 RAI3 GRw0 GRl0; lia) hv RHV RSH _ _ _ _ _ _ _ _ _ _ NZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DI5).
    intros _. exact (asm_hw2 Σ5 _ HV4 WS4 PBS4 LBS4 RAI4 RAO4 FOK5 ER).
Qed.

Lemma asm_fill : forall Σ lz X2,
  so_inv X2 -> ds_w_size X2 = wsG -> ds_pending_buf_size X2 = 4 * lbG -> ds_lit_bufsize X2 = lbG ->
  cs_input (ds_strm X2) = arr_of_list inp -> cs_avail_in (ds_strm X2) < 2^31 -> 0 <= cs_avail_out (ds_strm X2) < 2^31 ->
  (let X3 := fst (st_slide3 X2 (ds_window_size X2 - ds_strstart X2)) in let hv := snd (st_slide3 X2 (ds_window_size X2 - ds_strstart X2)) in
   let X4 := st_fillw X3 (fmin hv (cs_avail_in (ds_strm X3))) in
   so_inv X4 /\ ds_w_size X4 = wsG /\ ds_pending_buf_size X4 = 4 * lbG /\ ds_lit_bufsize X4 = lbG /\ cs_avail_in (ds_strm X4) < 2^31
   /\ 0 <= cs_avail_out (ds_strm X4) < 2^31 /\ so_final_ok (hw_st X4) flush /\ R = st_final (hw_st X4) flush) ->
  KFILL RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ 0 (CKs Σ) lz X2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR. pose proof GR as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  intros Σ lz X2 HV2 WS2 PBS2 LBS2 INP2 RAI2 RAO2 T4.
  pose proof (vi_ai _ HV2) as Vai2. pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2. rewrite WS2 in Vstr2, Vwsz2.
  destruct (slide3_so_inv X2 (ds_window_size X2 - ds_strstart X2) HV2 ltac:(rewrite WS2; lia) ltac:(rewrite Vwsz2, WS2; reflexivity)) as (HV3 & B3 & SST3 & WS3 & Eh3 & Hh3).
  destruct B3 as (P3 & PO3 & BV3 & BB3 & LB3 & PB3 & _ & AO3 & _). pose proof (P.Zg_sto.wrap_st_slide3 X2 (ds_window_size X2 - ds_strstart X2)) as WR3.
  rewrite WS2 in WS3. rewrite WS3 in Eh3.
  revert T4 HV3 SST3 WS3 Eh3 Hh3 P3 PO3 BV3 BB3 LB3 PB3 AO3 WR3.
  destruct (Bool.bool_dec ((ds_window_size X2 - ds_strstart X2 <? cs_avail_in (ds_strm X2)) && (ds_w_size X2 <=? ds_block_start X2)) true) as [EC|EC].
  -
    rewrite (st_slide3_true X2 _ EC). cbv zeta. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr, WS2. rewrite (wrap32_mod (_ + wsG)), (Z.mod_small (_ + wsG)) by (clear - GRw GRh GRl GRwa GRha GRla Vwsz2 Vstr2 Vbs2 GRw0 GRl0; lia).
    intros (HV4 & WS4 & PBS4 & LBS4 & RAI4 & RAO4 & FOK5 & ER) HV3 SST3 WS3 Eh3 Hh3 P3 PO3 BV3 BB3 LB3 PB3 AO3 WR3.
    pose proof EC as EC'. apply Bool.andb_true_iff in EC'. destruct EC' as [_ EC2]. apply Z.leb_le in EC2. rewrite WS2 in EC2.
    unfold KFILL. intros x1 x10 x12 x13 x22 x25 x26 x27. refine (stoB_fill RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) X2 HV2 WS2 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai2 RAI2 GRw0 GRl0; lia) _ _ x1 x10 x12 x13 (wz lz) x22 x25 x26 x27); [intros C; exfalso; rewrite C in EC; discriminate EC|].
    intros _. unfold KMC2, KG. intros g13 g20 g22 g26 g27 F fc. intros until m'. intros DI0. apply evt_done.
    apply (call_mcwwB RT AF MCPY Σ0 PMc L flush ai0 j0 inp rest0 lo r me FDO MST CTX POST Σ 0 _ STB_MC2_RA _ _ _ _ _ _ _ F fc _ _ _ _ _ _ _ _ _ _ _ _ m' (ds_strstart X2 - wsG)
             ltac:(unfold STB_MC2_RA; lia) eq_refl ltac:(clear - GRw GRh GRl GRwa GRha GRla Vstr2 Vbs2 EC2 GRw0 GRl0; lia) DI0).
    intros F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m2 DI2. apply CK_evtA.
    refine (stoB_slide2b RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) X2 HV2 WS2 _ ltac:(clear - GRw GRh GRl GRwa GRha GRla Vbs2 EC2 GRw0 GRl0; lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DI2).
    apply (asm_rd2 Σ _ _ HV3 WS3 ltac:(rewrite PB3; exact PBS2) ltac:(rewrite LB3; exact LBS2) ltac:(rewrite SST3; exact INP2)
                          ltac:(rewrite SST3; exact RAI2) ltac:(rewrite SST3; exact RAO2) Hh3 ltac:(clear - GRw GRh GRl GRwa GRha GRla Eh3 Hh3 GRw0 GRl0; lia)).
    cbv zeta. refine (conj HV4 (conj WS4 (conj PBS4 (conj LBS4 (conj RAI4 (conj RAO4 (conj FOK5 ER))))))).
  -
    apply Bool.not_true_is_false in EC.
    rewrite (st_slide3_false X2 _ EC). rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr.
    intros (HV4 & WS4 & PBS4 & LBS4 & RAI4 & RAO4 & FOK5 & ER) HV3 SST3 WS3 Eh3 Hh3 P3 PO3 BV3 BB3 LB3 PB3 AO3 WR3.
    unfold KFILL. intros x1 x10 x12 x13 x22 x25 x26 x27. refine (stoB_fill RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) X2 HV2 WS2 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai2 RAI2 GRw0 GRl0; lia) _ _ x1 x10 x12 x13 (wz lz) x22 x25 x26 x27); [| intros C; exfalso; rewrite C in EC; discriminate EC].
    intros _. apply (asm_rd2 Σ X2 (ds_window_size X2 - ds_strstart X2) HV2 WS2 PBS2 LBS2 INP2 RAI2 RAO2 ltac:(clear - GRw GRh GRl GRwa GRha GRla Vwsz2 Vstr2 GRw0 GRl0; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla Vwsz2 GRw0 GRl0; lia)).
    cbv zeta. refine (conj HV4 (conj WS4 (conj PBS4 (conj LBS4 (conj RAI4 (conj RAO4 (conj FOK5 ER))))))).
Qed.

Lemma asm_lastt : forall Σ last X1,
  0 <= last <= 1 ->
  so_inv X1 -> ds_w_size X1 = wsG -> ds_pending_buf_size X1 = 4 * lbG -> ds_lit_bufsize X1 = lbG ->
  cs_input (ds_strm X1) = arr_of_list inp -> cs_avail_in (ds_strm X1) < 2^31 -> 0 <= cs_avail_out (ds_strm X1) < 2^31 ->
  (last = 1 -> R = (hw_st X1, finish_done)) ->
  (last = 0 -> P.Zg_sto.sto_cond flush (hw_st X1) = true -> R = (hw_st X1, block_done)) ->
  (last = 0 -> P.Zg_sto.sto_cond flush (hw_st X1) = false ->
   let X2 := hw_st X1 in
   let X3 := fst (st_slide3 X2 (ds_window_size X2 - ds_strstart X2)) in let hv := snd (st_slide3 X2 (ds_window_size X2 - ds_strstart X2)) in
   let X4 := st_fillw X3 (fmin hv (cs_avail_in (ds_strm X3))) in
   so_inv X4 /\ ds_w_size X4 = wsG /\ ds_pending_buf_size X4 = 4 * lbG /\ ds_lit_bufsize X4 = lbG /\ cs_avail_in (ds_strm X4) < 2^31
   /\ 0 <= cs_avail_out (ds_strm X4) < 2^31 /\ so_final_ok (hw_st X4) flush /\ R = st_final (hw_st X4) flush) ->
  forall x1 x10 x11 x12 x13 x18 x22 x25 x26 x27, KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_LASTT Σ 0 (CKs Σ) x1 x10 x11 x12 x13 x18 (wz (1 - last)) x27 x22 x25 x26 (wz (dl_As L + 5928)) X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR. pose proof GR as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  intros Σ last X1 RL HV1 WS1 PBS1 LBS1 INP1 RAI1 RAO1 TFD TBD TFILL. pose proof HFL as HFL'.
  pose proof (vi_ai _ HV1) as Vai1. pose proof (vi_str _ HV1) as Vstr1. pose proof (vi_bs _ HV1) as Vbs1. pose proof (vi_hw _ HV1) as Vhw1. rewrite WS1 in Vstr1.
  destruct (hw_st_so_inv X1 HV1 ltac:(rewrite WS1; lia)) as (HV2 & B2 & SST2 & STR2 & BS2 & WSZ2 & WS2).
  destruct B2 as (P2 & PO2 & BV2 & BB2 & LB2 & PB2 & _ & AO2 & _). pose proof (P.Zg_sto.wrap_hw_st X1) as WR2.
  refine (stoB_lastt RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) X1 (1 - last) last eq_refl RL ltac:(clear - GRw GRh GRl GRwa GRha GRla Vstr1 Vbs1 GRw0 GRl0; lia) Vhw1
                          ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai1 RAI1 GRw0 GRl0; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla Vstr1 Vbs1 GRw0 GRl0; lia) _ _ _).
  - intros Hl1. exact (EXIT Σ (hw_st X1) finish_done (TFD Hl1)).
  - intros Hl0 NF1 NF2 HAI HSB. apply kepi_of_kepi2. apply (EXIT Σ (hw_st X1) block_done). apply (TBD Hl0). unfold P.Zg_sto.sto_cond. rewrite HAI, HSB, Z.eqb_refl, Z.eqb_refl.
    replace (flush =? Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact NF1). replace (flush =? Z_FINISH) with false by (symmetry; apply Z.eqb_neq; exact NF2). reflexivity.
  - intros Hl0 HC. replace (1 - last) with 1 by lia.
    apply (asm_fill Σ 1 (hw_st X1) HV2 ltac:(rewrite WS2; exact WS1) ltac:(rewrite PB2; exact PBS1) ltac:(rewrite LB2; exact LBS1)
             ltac:(rewrite SST2; exact INP1) ltac:(rewrite SST2; exact RAI1) ltac:(rewrite SST2; exact RAO1)).
    exact (TFILL Hl0 HC).
Qed.

Hypothesis AUSED : forall Σ (lz : Z) (XL : deflate_state),
  so_inv XL -> ds_w_size XL = wsG -> cs_input (ds_strm XL) = arr_of_list inp -> 0 <= ai0 < 2^31 -> 0 <= cs_avail_in (ds_strm XL) <= ai0 ->
  ai0 - cs_avail_in (ds_strm XL) <= cs_next_in (ds_strm XL) -> cs_next_in (ds_strm XL) <= zlength inp -> 0 <= lz <= 1 ->
  (forall x1 x10 x11 x12 x13 x18 x22 x25 x26 x27,
     KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_LASTT Σ 0 (CKs Σ) x1 x10 x11 x12 x13 x18 (wz lz) x27 x22 x25 x26 (wz (dl_As L + 5928)) (st_wupd XL (ai0 - cs_avail_in (ds_strm XL)))) ->
  forall x1 x10 x11 x12 x13 x18 x21 x22 x25 x26 x27,
    KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_BREAK Σ 0 (CKs Σ) x1 x10 x11 x12 x13 x18 (wz lz) x21 x22 x25 x26 x27 XL.

Lemma asm_tail : forall Σ (d sL : deflate_state) (last : Z),
  st_entry d -> ds_w_size d = wsG -> ds_lit_bufsize d = lbG -> ds_pending_buf_size d = 4 * lbG ->
  cs_input (ds_strm d) = arr_of_list inp -> cs_avail_in (ds_strm d) < 2^31 -> cs_avail_out (ds_strm d) < 2^31 -> ai0 = cs_avail_in (ds_strm d) ->
  st_entry sL -> lz_same d (set_block_start sL (ds_block_start d)) ->
  cs_input (ds_strm sL) = cs_input (ds_strm d) ->
  cs_avail_in (ds_strm sL) + cs_next_in (ds_strm sL) = cs_avail_in (ds_strm d) + cs_next_in (ds_strm d) ->
  0 <= cs_avail_in (ds_strm sL) <= cs_avail_in (ds_strm d) -> 0 <= cs_avail_out (ds_strm sL) <= cs_avail_out (ds_strm d) -> 0 <= last <= 1 ->
  R = P.Zg_sto.sto_tail flush ai0 sL last ->
  KBRK RT Σ0 PMc L wsG hsG lbG flush ai0 j0 rest0 lo r me POST Σ 0 (1 - last) sL.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR. pose proof GR as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  intros Σ d sL last SE WS LBS PBS INP AI AO Eai HTL SL INL ANL AIL AOL Hlast ER. pose proof HFL as HFL'.
  pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni. pose proof (vi_inlen _ HV) as Vinl.
  rewrite INP, arr_len_of_list in Vinl.
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL].
  pose proof SL as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred_in W2. dsred_in W3. dsred_in W4. dsred_in W11.
  pose proof (vi_ai _ HVL) as VaiL. pose proof (vi_ni _ HVL) as VniL.
  assert (WSL : ds_w_size sL = wsG) by (rewrite W4; exact WS).
  assert (INPL : cs_input (ds_strm sL) = arr_of_list inp) by (rewrite INL; exact INP).
  assert (RAI0 : 0 <= ai0 < 2^31) by (rewrite Eai; clear - GRw GRh GRl GRwa GRha GRla Vai AI GRw0 GRl0; lia).
  assert (RAIL : 0 <= cs_avail_in (ds_strm sL) <= ai0) by (rewrite Eai; exact AIL).
  assert (RUNI : ai0 - cs_avail_in (ds_strm sL) <= cs_next_in (ds_strm sL)) by (rewrite Eai; clear - GRw GRh GRl GRwa GRha GRla ANL Vni GRw0 GRl0; lia).
  assert (RNIL : cs_next_in (ds_strm sL) <= zlength inp) by (clear - GRw GRh GRl GRwa GRha GRla ANL Vinl AIL; unfold zlength in *; lia).
  unfold KBRK. apply (AUSED Σ (1 - last) sL HVL WSL INPL RAI0 RAIL RUNI RNIL ltac:(clear - GRw GRh GRl GRwa GRha GRla Hlast GRw0 GRl0; lia)).

  destruct (wupd_so_inv sL (ai0 - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite WSL; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla RAIL RUNI GRw0 GRl0; lia)) as (HV1 & B1 & SST1 & WS1).
  pose proof (P.Zg_sto.wrap_st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) as WR1.
  assert (HX1 : exists X1, X1 = st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) by (eexists; reflexivity). destruct HX1 as [X1 EX1].
  assert (ES2 : P.Zg_sto.sto_s2 ai0 sL = hw_st X1) by (unfold P.Zg_sto.sto_s2; rewrite EX1; reflexivity).
  rewrite <- EX1 in HV1, B1, SST1, WS1, WR1 |- *.
  destruct B1 as (P1 & PO1 & BV1 & BB1 & LB1 & PBS1 & _ & AO1 & _).
  assert (WS1' : ds_w_size X1 = wsG) by (rewrite WS1; exact WSL).
  apply (asm_lastt Σ last X1 Hlast HV1 WS1' ltac:(rewrite PBS1, W3; exact PBS) ltac:(rewrite LB1, W2; exact LBS)
           ltac:(rewrite SST1; exact INPL) ltac:(rewrite SST1; clear - GRw GRh GRl GRwa GRha GRla RAIL RAI0 GRw0 GRl0; lia) ltac:(rewrite SST1; clear - GRw GRh GRl GRwa GRha GRla AOL AO HaoL GRw0 GRl0; lia)).
  -   intros Hl1. rewrite ER, (P.Zg_sto.tail_fd flush ai0 sL last Hl1), ES2. reflexivity.
  -   intros Hl0 HC. rewrite ER. unfold P.Zg_sto.sto_tail. rewrite Hl0. change (negb (0 =? 0)) with false. cbv iota. rewrite ES2, HC. reflexivity.
  -
    intros Hl0 HC. rewrite (P.Zg_sto.tail_fill flush ai0 sL last (hw_st X1) (eq_sym ES2) Hl0 HC) in ER. cbv zeta.

    destruct (hw_st_so_inv X1 HV1 ltac:(rewrite WS1'; lia)) as (HV2 & B2 & SST2 & STR2 & BS2 & WSZ2 & WS2).
    pose proof (P.Zg_sto.wrap_hw_st X1) as WR2.
    assert (HX2 : exists X2, X2 = hw_st X1) by (eexists; reflexivity). destruct HX2 as [X2 EX2].
    unfold P.Zg_sto.sto_s4 in ER |- *.
    rewrite <- EX2 in HV2, B2, SST2, STR2, BS2, WSZ2, WS2, WR2, ER |- *.
    pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2. pose proof (vi_ai _ HV2) as Vai2.
    assert (WS2' : ds_w_size X2 = wsG) by (rewrite WS2; exact WS1').
    destruct (slide3_so_inv X2 (ds_window_size X2 - ds_strstart X2) HV2 ltac:(rewrite WS2'; lia) ltac:(rewrite Vwsz2; reflexivity)) as (HV3 & B3 & SST3 & WS3 & Eh3 & Hh3).
    pose proof (P.Zg_sto.wrap_st_slide3 X2 (ds_window_size X2 - ds_strstart X2)) as WR3.
    assert (HX3 : exists X3, X3 = fst (st_slide3 X2 (ds_window_size X2 - ds_strstart X2))) by (eexists; reflexivity). destruct HX3 as [X3 EX3].
    assert (HXh : exists hv, hv = snd (st_slide3 X2 (ds_window_size X2 - ds_strstart X2))) by (eexists; reflexivity). destruct HXh as [hv EXh].
    rewrite <- EX3 in HV3, B3, SST3, WS3, Eh3, WR3, ER |- *. rewrite <- EXh in Eh3, Hh3, ER |- *.
    pose proof (vi_ai _ HV3) as Vai3.
    assert (WS3' : ds_w_size X3 = wsG) by (rewrite WS3; exact WS2').
    assert (Hfm : 0 <= fmin hv (cs_avail_in (ds_strm X3)) <= hv /\ fmin hv (cs_avail_in (ds_strm X3)) <= cs_avail_in (ds_strm X3)).
    { unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm X3)) hv); clear - GRw GRh GRl GRwa GRha GRla Hh3 Vai3 H GRw0 GRl0; lia. }
    destruct (fillw_so_inv X3 (fmin hv (cs_avail_in (ds_strm X3))) HV3 ltac:(rewrite WS3'; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla Hfm GRw0 GRl0; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla Hfm Eh3 WS3 GRw0 GRl0; lia)) as (HV4 & B4 & WS4).
    pose proof (P.Zg_sto.ai_hw_fillw X3 (fmin hv (cs_avail_in (ds_strm X3))) ltac:(clear - GRw GRh GRl GRwa GRha GRla Hfm GRw0 GRl0; lia)) as AI45.
    assert (HX4 : exists X4, X4 = st_fillw X3 (fmin hv (cs_avail_in (ds_strm X3)))) by (eexists; reflexivity). destruct HX4 as [X4 EX4].
    rewrite <- EX4 in HV4, B4, WS4, AI45, ER |- *.
    destruct (hw_st_so_inv X4 HV4 ltac:(rewrite WS4, WS3'; lia)) as (HV5 & B5 & SST5 & _).
    destruct B2 as (P2 & PO2 & BV2 & BB2 & LB2 & PB2 & _ & AO2 & _).
    destruct B3 as (P3 & PO3 & BV3 & BB3 & LB3 & PB3 & _ & AO3 & _).
    destruct B4 as (P4 & PO4 & BV4 & BB4 & LB4 & PB4 & _ & AO4 & _).
    destruct B5 as (P5 & PO5 & BV5 & BB5 & LB5 & PB5 & WZ5 & AO5 & _).
    assert (LBS4 : ds_lit_bufsize X4 = lbG) by (rewrite LB4, LB3, LB2, LB1, W2; exact LBS).
    assert (PBS4 : ds_pending_buf_size X4 = 4 * lbG) by (rewrite PB4, PB3, PB2, PBS1, W3; exact PBS).
    assert (WS4' : ds_w_size X4 = wsG) by (rewrite WS4; exact WS3').
    assert (RAO4 : 0 <= cs_avail_out (ds_strm X4) < 2^31) by (rewrite AO4, AO3, AO2, AO1; clear - GRw GRh GRl GRwa GRha GRla AOL AO HaoL GRw0 GRl0; lia).
    assert (RAI3 : cs_avail_in (ds_strm X3) < 2^31) by (rewrite SST3, SST2, SST1; clear - GRw GRh GRl GRwa GRha GRla RAIL RAI0 GRw0 GRl0; lia).
    assert (RAI4 : cs_avail_in (ds_strm X4) < 2^31).
    { destruct (hw_st_facts X4) as (_ & _ & E & _). rewrite <- E. clear - GRw GRh GRl GRwa GRha GRla RAI3 AI45. lia. }
    assert (FOK5 : so_final_ok (hw_st X4) flush).
    { apply final_ok_intro; [exact HV5| rewrite LB5, LBS4; lia| | | | |].
      - rewrite P5, P4, P3, P2, P1. exact HpL.
      - rewrite PO5, PO4, PO3, PO2, PO1. exact HpoL.
      - rewrite BB5, BB4, BB3, BB2, BB1. exact HbbL.
      - rewrite PB5, PBS4, LB5, LBS4. lia.
      - rewrite AO5. clear - GRw GRh GRl GRwa GRha GRla RAO4 GRw0 GRl0; lia. }
    exact (conj HV4 (conj WS4' (conj PBS4 (conj LBS4 (conj RAI4 (conj RAO4 (conj FOK5 ER))))))).
Qed.
End ASM.

(* r59 (mmap-port): P.Zg_sto.deflate_stored_tail at the given sizes.  P's lemma pins w_size 32768 and the pending
   buffer 65536, so its min_block is 32768; at every geometry min_block is mbG wsG lbG (ZAr_modelG, the value the
   stored family's loop already takes).  The proof is P's, with the pins read off the size facts. *)
Lemma deflate_stored_tailG : forall X flush (WSg LBg : Z), st_entry X -> ds_w_size X = WSg -> ds_pending_buf_size X = 4 * LBg ->
  512 <= WSg <= 32768 -> 128 <= LBg <= 32768 ->
  deflate_stored X flush
  = P.Zg_sto.sto_tail flush (cs_avail_in (ds_strm X))
      (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg)))
      (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg))).
Proof.
  intros X flush WSg LBg SE WS PBS RW RL. pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni.
  pose proof (mbG_range WSg LBg RW RL) as MBR.
  rewrite deflate_stored_eq. cbv zeta.
  replace (wrap32 (MIN (ds_pending_buf_size X - 5) (ds_w_size X))) with (mbG WSg LBg)
    by (unfold mbG; rewrite PBS, WS; replace (4 * LBg - 5) with (LBg * 4 - 5) by lia; reflexivity).
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg) SE ltac:(rewrite WS; lia) ltac:(lia)) as [_ R]. cbv zeta in R.
  revert R.
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL).
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL]. pose proof SL as (W1 & W2 & W3 & W4 & _). dsred_in W4.
  replace (wrap32 (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) with (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; lia).
  unfold P.Zg_sto.sto_tail, P.Zg_sto.sto_s2, P.Zg_sto.sto_cond, P.Zg_sto.sto_s4.
  destruct (wupd_so_inv sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite W4; lia) ltac:(lia)) as (HV1 & B1 & ST1 & WS1).
  destruct (hw_st_so_inv (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, W4; lia))
    as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  revert HV2 WS2. generalize (hw_st (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)))). intros s2 HV2 WS2.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2.
  replace (wrap32 (ds_window_size s2 - ds_strstart s2)) with (ds_window_size s2 - ds_strstart s2)
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; rewrite Vwsz2; rewrite WS2, WS1, W4, WS in *; lia).
  reflexivity.
Qed.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis RBO : read_buf_out_cpsB RT.
Hypothesis RBW : read_buf_win_cpsB RT.
Theorem deflate_stored_proofB : deflate_stored_cpsA RT.
Proof.
  unfold deflate_stored_cpsA.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG d flush inp rest0 lo.
  intros FDO MST -> -> TP DR DIN TIE DOUT ENV DEPTH CRED BEL IO INC OUC SE HFL WS LBS PBS AIN RAO ROOM.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & _).
  assert (CTX : sto_ctxB RT Σ L wsG hsG lbG flush inp rest0 lo r m).
  { pose proof ENV as [HA MI ST LOW TOP AL SP0 LV FRM ZSH FRS LB]. unfold ZA_STO_COST in CRED.
    constructor; [exact DEPTH| exact AL| exact TOP| exact G_LOS| exact (stg_lay _ _ _ _ _ _ _ _ _ (proj2 DR))| exact BEL| exact IO| exact DIN| exact LOW| exact SP0
                | exact LV| exact FRM| exact FRS| exact INC| exact OUC| exact HFL| exact CRED| exact TP]. }
  pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof TIE as [INP TIEB].
  pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ (proj2 DR)) as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  rewrite (deflate_stored_tailG d flush wsG lbG SE WS PBS ltac:(clear - GRw0; lia) ltac:(clear - GRl0; lia)) in ROOM |- *.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [| exact ROOM]. eapply Nat.le_trans. 2: apply P.Zg_sto.ole_tail. apply P.Zg_sto_ole.ole_loop. }
  assert (RM : Box (length (cs_out_rev (ds_strm (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG))))) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply P.Zg_sto.ole_tail| exact ROOM]. }
  assert (TSX : TS inp d) by (constructor; [exact SE| exact WS| exact LBS| exact INP| exact AIN| clear - RAO GRw0 GRl0; lia]).
  remember (P.Zg_sto.sto_tail flush (cs_avail_in (ds_strm d)) (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG)))
              (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG)))) as R eqn:ER.
  intros T c Hc Hk.
  set (POST := dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp)) ZA_STO_COST m
                  (fun v m' => v = wz (bs_code (snd R)) /\ DREPAGs haI bosegs m' L (fst R) wsG hsG lbG /\ dout bosegs m' L rest0 (ds_strm (fst R)))) in Hk.
  (* 1.4: the frame's sp+0 slot (j0, never stored) is generalized: stoB_pro needs the body for every j0 *)
  assert (EXIT : forall j0 Σ' X b, R = (X, b) -> KEPI2 RT Σ L wsG hsG lbG flush (cs_avail_in (ds_strm d)) j0 rest0 lo r m Σ' 0 (CK RT PMc POST Σ') (wz (bs_code b)) X).
  { intros j0 Σ' X b ERb. unfold KEPI2. intros x1 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 w18 F0 fc0. intros until m'. intros DI.
    eapply evt_mono; [exact (sto_epiB2 RT Σ L flush _ j0 inp rest0 lo r m AF CTX Σ' 0 X (wz (bs_code b)) x1 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27 w18 F0 fc0 _ _ _ _ _ _ _ _ _ _ _ m' DI)|].
    intros ms' RET. unfold CK. intros T' c2 Hc2 Hk2. apply Hk2. unfold POST, dpostA. exists Σ'.
    destruct RET as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F' & fc' & m'' & -> & RA & PR & ZS & DR' & DIN' & DOUT').
    split.
    - eapply ASTA_conseq; [exact Hc2|]. intros ms <-. exists (wz (bs_code b)), m''. split; [unfold ret_stF; exn_16; reflexivity|].
      split; [exact RA|]. split; [exact PR|]. rewrite ERb. cbn [fst snd]. split; [reflexivity| split; [exact DR'| exact DOUT']].
    - unfold ZA_STO_COST. exact ZS. }
  assert (KB : forall j0 Σ', KBRK RT Σ PMc L wsG hsG lbG flush (cs_avail_in (ds_strm d)) j0 rest0 lo r m POST Σ' 0
                             (1 - snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG)))
                             (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG)))).
  { intros j0 Σ'.
    pose proof (loop_TI (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG) SE ltac:(rewrite WS; lia) ltac:(clear - Hao GRw0 GRl0; lia)) as [_ RR]. cbv zeta in RR.
    revert RR ER.
    generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG))) as last.
    generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG))) as sL.
    intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL) ER.
    exact (asm_tail RT AF TSB HFP MCPY RBW Σ PMc L flush (cs_avail_in (ds_strm d)) j0 inp rest0 lo r m FDO MST CTX TIEB POST R (EXIT j0) ROOM
             (asm_used RT AF MCPY Σ PMc L flush (cs_avail_in (ds_strm d)) j0 inp rest0 lo r m FDO MST CTX POST)
             Σ' d sL last SE WS LBS PBS INP AIN (proj2 RAO) eq_refl HTL SL INL ANL AIL AOL Hlast ER). }
  assert (KBODY0 : forall j0, KBODY RT Σ L wsG hsG lbG flush rest0 lo r m (cs_avail_in (ds_strm d)) j0 Σ 0 (CK RT PMc POST Σ) d).
  { intros j0.
    exact (stoB_loop RT AF TSB HFP MCPY RBO Σ PMc L flush (cs_avail_in (ds_strm d)) j0 inp rest0 lo r m FDO MST CTX TIEB POST
                (Z.to_nat (cs_avail_out (ds_strm d) + 1)) Σ 0 d TSX (sc_credit _ _ _ _ _ _ _ _ _ _ _ _ CTX) ltac:(clear - Hao GRw0 GRl0; lia) RM (KB j0)). }
  pose proof (stoB_pro RT AF Σ L flush inp rest0 lo r m CTX (CK RT PMc POST Σ) d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc DR DOUT RMd ENV
                ltac:(clear - Vai AIN GRw0 GRl0; lia) WS PBS KBODY0) as W.
  exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c Hc Hk).
Qed.
End THM.
