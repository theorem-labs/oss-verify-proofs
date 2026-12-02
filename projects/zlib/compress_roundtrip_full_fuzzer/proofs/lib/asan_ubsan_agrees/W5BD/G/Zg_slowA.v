(* W5BD clone (                         ,                       ): W5BR/G/Zg_slowA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_slowA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_slowA.v from live:BOBb/Zg_slowA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_slow_frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeFB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kitR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_hash.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_lm.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_fill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_stages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_tail1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_ledger.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_fbA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_fbB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_fbC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_epi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_ledger.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_epi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_fill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_kitD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_fbD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_tail.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_wrapB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Zg_fast_model.  (* [14]          for SF_st_hash in wrapS_sbody (used qualified) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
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
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(* The walk keeps the W ledger (Zg_slowA_ledger): BUD is the credit at the call's entry, BW = 3 * W d and FO the
   call's forced flag (slow_forced), with BW + (3 * (lbG - 1)) * FO <= (lbG - 1) * BUD. *)
(* [14] wrap's range (        B port of           's ASan        ,           s6 /        s2): the slow loop keeps
   ds_wrap. The frame SF holds ds_wrap; fill_window keeps it (fw_rest), flush_block_only keeps it (PF). *)
Lemma wrapS_SF : forall a b, SF b = SF a -> ds_wrap b = ds_wrap a.
Proof. intros a b E. unfold SF in E. congruence. Qed.

Lemma wrapS_fbo : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof.
  intros X last.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeLF.PF_fields _ _ (PF_fbo X last)) as (_ & (_ & _ & _ & _ & _ & _ & _ & E) & _).
  exact E.
Qed.

Lemma wrapS_fill : forall s, ds_wrap (fill_window s) = ds_wrap s.
Proof. intros s. pose proof (fw_rest_fill_window s) as R. unfold fw_rest in R. congruence. Qed.

Lemma wrapS_fillst : forall s flush, ds_wrap (fst (st_fill s flush)) = ds_wrap s.
Proof.
  intros s flush. unfold st_fill. destruct (Z.ltb (ds_lookahead s) MIN_LOOKAHEAD); [|reflexivity]. cbv zeta.
  destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; apply wrapS_fill.
Qed.

Lemma wrapS_decide : forall X4, ds_wrap (fst (st_decide X4)) = ds_wrap X4.
Proof.
  intros X4. unfold st_decide. destruct (dist_cond X4).
  - rewrite st_bflush_fst. destruct (snd (st_sdist X4)); [rewrite wrapS_fbo|]; apply wrapS_SF; apply SF_st_sdist'.
  - destruct (negb (ds_match_available X4 =? 0)).
    + rewrite st_slit_eq. cbv zeta. cbn [fst]. rewrite (wrapS_SF _ _ (SF_ltail_st _)).
      destruct (Z.eqb (ds_sym_next X4 + 3) (ds_sym_end X4)); [rewrite wrapS_fbo|]; apply wrapS_SF; apply SF_slit1.
    + rewrite st_avail_eq. cbn [fst]. apply wrapS_SF; apply SF_avail0_st.
Qed.

Lemma wrapS_sbody : forall X flush, ds_wrap (fst (st_sbody X flush)) = ds_wrap X.
Proof.
  intros X flush. unfold st_sbody. rewrite <- (wrapS_fillst X flush).
  destruct (snd (st_fill X flush)); cbn [fst]; [reflexivity|].
  unfold st_srest. rewrite wrapS_decide, (wrapS_SF _ _ (SF_st_lm _ _)), (wrapS_SF _ _ (SF_prev_st _)), (wrapS_SF _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_fast_model.SF_st_hash _)).
  reflexivity.
Qed.

Section SLOWG.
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
Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis CR0 : BUD <= rt_credit RT Σ0.
Hypothesis CB : BW + (3 * (lbG - 1)) * FO <= (lbG - 1) * BUD.
Hypothesis FO0 : 0 <= FO.
(* r54: the credit within the budget, from CB (nonlinear in lbG) *)
Lemma CBW : BW <= (lbG - 1) * BUD.
Proof. clear - CB FO0 GR. destruct GR. nia. Qed.

Local Notation KHQ' := (KHQ RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KD2' := (KD2 RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KLQ' := (KLQ RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KDI' := (KDI RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KLT' := (KLT RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KTL' := (KTL RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKA' := (SKA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKAret' := (SKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KSA' := (KSA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KSB' := (KSB RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KSC' := (KSC RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Local Notation stage_hash' := (stage_hash RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_dec2' := (stage_dec2 RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_dist' := (stage_dist RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_ltail' := (stage_ltail RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_tail1' := (stage_tail1 RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_litq' := (stage_litq RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO AL ONO).
Local Notation slowA_fillg' := (slowA_fillg RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL).
Local Notation slowA_fbA' := (slowA_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation slowA_fbB' := (slowA_fbB RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation slowA_fbC' := (slowA_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation slowA_fbD' := (slowA_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation stage_tailg' := (stage_tailg RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation KSD' := (KSD RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Lemma room_OUT : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma KSA_za : forall T Σc k X, (za_same RT Σ0 Σc k -> KSA' T Σc k X) -> KSA' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold KSA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma KSB_za : forall T Σc k X, (za_same RT Σ0 Σc k -> KSB' T Σc k X) -> KSB' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold KSB. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma KSC_za : forall T Σc k X, (za_same RT Σ0 Σc k -> KSC' T Σc k X) -> KSC' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold KSC. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flush : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerW lbG BW k X -> (lbG - 1) <= za_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> za_W Y + (lbG - 1) <= za_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerW lbG BW (k + ZA_TRFB_COST) Y.
Proof.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerW_credit BW BUD k X LED); [exact CBW| exact WX].
  - exact (ledgerW_flush BW k X Y LED WX AY MY EY).
Qed.

Lemma lit_avail : forall (T : TSet) (Σc : rts RT) (k : Z) (X4 : deflate_state),
  SCFGgG inp wsG hsG lbG X4 -> ds_sym_end X4 = (lbG - 1) * 3 -> strip_inv X4 -> ledgerW lbG BW k X4 -> ds_match_available X4 = 0 ->
  (forall Σ' k', ledgerW lbG BW k' (avail0_st X4) -> ds_sym_end (avail0_st X4) = (lbG - 1) * 3 -> SKA' T Σ' k' SL_HEAD (avail0_st X4)) ->
  SKA' T Σc k SL_HEAD (avail0_st X4).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X4 C SYE SV LED MA KC. destruct (SNE_avail0 X4) as [E1 E2].
  apply KC; [| rewrite E2; exact SYE].
  apply (ledgerW_step _ _ _ _ LED); [exact (ledgerW_ai _ _ _ LED)| exact Z.le_0_1| rewrite W_avail0 by exact MA; lia].
Qed.

(* the held literal's step: its ledger is given at ltail_st Y, the state the next iteration starts from *)
Lemma lit_tail : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  SCFGgG inp wsG hsG lbG Y -> ds_sym_end Y = (lbG - 1) * 3 -> 0 <= ds_strstart Y -> 1 <= ds_lookahead Y -> ds_strstart Y + ds_lookahead Y <= 2 * wsG ->
  0 <= ds_sym_next Y -> ledgerW lbG BW k (ltail_st Y) ->
  (forall Σ' k', (if cs_avail_out (ds_strm (ltail_st Y)) =? 0 then LRet need_more else LCont) = LCont ->
                 ledgerW lbG BW k' (ltail_st Y) -> ds_sym_end (ltail_st Y) = (lbG - 1) * 3 -> SKA' T Σ' k' SL_HEAD (ltail_st Y)) ->
  (forall Σ' k' bs, (if cs_avail_out (ds_strm (ltail_st Y)) =? 0 then LRet need_more else LCont) = LRet bs -> retW lbG BW FO k' (ltail_st Y) ->
                 SKAret' T Σ' k' (bs_code bs) (ltail_st Y)) ->
  KLT' T Σc k Y.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k Y CY SYE Y1 Y2 Y3 Y4 LED KC KR. destruct (SNE_ltail Y) as [E3 E4].
  apply (stage_ltail' T Σc k Y); [lia| lia| exact (gg_aout _ _ _ _ _ CY)| |].
  - intros A0. replace (cs_avail_out (ds_strm (ltail_st Y))) with (cs_avail_out (ds_strm Y)) in KR by reflexivity.
    rewrite A0 in KR. apply (KR Σc k need_more eq_refl). exact (ledgerW_ret _ _ _ _ LED FO0).
  - intros A0. replace (cs_avail_out (ds_strm (ltail_st Y))) with (cs_avail_out (ds_strm Y)) in KC by reflexivity.
    replace (cs_avail_out (ds_strm Y) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
    apply (KC Σc k eq_refl); [exact LED| rewrite E4; exact SYE].
Qed.

Lemma slowA_litpath : forall (T : TSet) (Σc : rts RT) (k : Z) (X4 : deflate_state),
  SCFGgG inp wsG hsG lbG X4 -> ds_sym_end X4 = (lbG - 1) * 3 -> sdec_ok wsG X4 -> sdec_fe X4 -> dist_cond X4 = false ->
  ROOM (fst (st_decide X4)) -> ledgerW lbG BW k X4 ->
  (forall Σ' k', snd (st_decide X4) = LCont -> ledgerW lbG BW k' (fst (st_decide X4)) -> ds_sym_end (fst (st_decide X4)) = (lbG - 1) * 3 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_decide X4))) ->
  (forall Σ' k' bs, snd (st_decide X4) = LRet bs -> retW lbG BW FO k' (fst (st_decide X4)) -> SKAret' T Σ' k' (bs_code bs) (fst (st_decide X4))) ->
  KLQ' T Σc k X4.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X4 C SYE (SV & RLA & D) [FED FEL] DC RM LED KC KR.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie]. rewrite Cws in Rsl.
  rewrite DC in D. unfold st_decide in RM, KC, KR. rewrite DC in RM, KC, KR.
  apply (stage_litq' T Σc k X4 SV Cws Clbs).
  - intros MA. replace (negb (ds_match_available X4 =? 0)) with true in D by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA). exact (proj1 D).
  - intros MA. lia.
  -
    intros MA. replace (negb (ds_match_available X4 =? 0)) with false in RM, KC, KR by (symmetry; apply negb_false_iff; apply Z.eqb_eq; exact MA).
    rewrite st_avail_eq in KC. apply (lit_avail T Σc k X4 C SYE SV LED MA). intros Σ' k' L1 L2. exact (KC Σ' k' eq_refl L1 L2).
  -
    intros MA NB. replace (negb (ds_match_available X4 =? 0)) with true in D, RM, KC, KR by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA).
    destruct D as (SS1 & FOK & S2).

    rewrite st_slit_eq in RM, KC, KR. cbv zeta in S2, RM, KC, KR. cbn [fst snd] in RM, KC, KR.
    assert (B : (ds_sym_next X4 + 3 =? ds_sym_end X4) = false) by (apply Z.eqb_neq; exact NB). rewrite B in S2, RM, KC, KR.
    destruct S2 as (Y1 & Y2 & Y3). destruct (SNE_slit1 X4) as [E1 E2].
    apply (lit_tail T Σc k _ (SCFGgG_SF _ _ _ _ _ _ (SF_slit1 X4) C)); [rewrite E2; exact SYE| exact Y1| exact Y2| exact Y3| rewrite E1; lia| | exact KC| exact KR].
    apply (ledgerW_step _ _ _ _ LED); [exact (ledgerW_ai _ _ _ LED)| exact (ledgerW_ma _ _ _ LED)| rewrite W_ltail, W_slit1; lia].
  -
    intros MA BF. replace (negb (ds_match_available X4 =? 0)) with true in D, RM, KC, KR by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact MA).
    destruct D as (SS1 & FOK & S2).
    rewrite st_slit_eq in RM, KC, KR. cbv zeta in S2, RM, KC, KR. cbn [fst snd] in RM, KC, KR.
    assert (B : (ds_sym_next X4 + 3 =? ds_sym_end X4) = true) by (apply Z.eqb_eq; exact BF). pose proof (FEL DC MA B) as FE. rewrite B in S2, FOK, RM, KC, KR.
    specialize (FOK eq_refl). destruct S2 as (Y1 & Y2 & Y3).
    destruct (SNE_slit1 X4) as [E1 E2].
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_slit1 X4) C) as C1. pose proof (SCFGgG_fbo _ _ _ _ _ _ C1 FOK) as CF.
    pose proof (SN_flush_block_only (slit1 X4) 0) as ESN. pose proof (SE_flush_block_only (slit1 X4) 0) as ESE. rewrite E2, SYE in ESE.
    pose proof (ledgerW_ai _ _ _ LED) as A4.
    assert (S3 : ds_sym_next X4 / 3 = (lbG - 2)) by (replace (ds_sym_next X4) with ((lbG - 2) * 3) by lia; apply Z.div_mul; lia).
    assert (S3' : ds_sym_next (slit1 X4) / 3 = lbG - 1) by (rewrite E1; replace (ds_sym_next X4 + 3) with ((lbG - 1) * 3) by lia; apply Z.div_mul; lia).
    assert (WX : (lbG - 1) <= za_W X4) by (unfold za_W; rewrite S3; lia).
    assert (AY : 0 <= cs_avail_in (ds_strm (ltail_st (flush_block_only (slit1 X4) 0))))
      by (rewrite (proj1 (proj2 (F_ltail _))), AI_fbo; exact A4).
    assert (MY : 0 <= ds_match_available (ltail_st (flush_block_only (slit1 X4) 0)))
      by (rewrite (proj2 (proj2 (F_ltail _))), (proj2 (LA_fbo (slit1 X4) 0)); exact (ledgerW_ma _ _ _ LED)).
    assert (EY : za_W (ltail_st (flush_block_only (slit1 X4) 0)) + (lbG - 1) <= za_W X4) by (rewrite W_ltail, W_fbo, W_slit1, S3'; lia).
    apply KSB_za. intros SAME.
    destruct (cred_flush Σc k X4 _ SAME LED WX AY MY EY) as (CRED & LED').
    apply (slowA_fbB' T Σc k (slit1 X4) FOK FE (gg_lbs _ _ _ _ _ C1) (gg_ws _ _ _ _ _ C1) (gg_aout _ _ _ _ _ C1)).
    + apply room_OUT. destruct RM as [RM]. constructor. rewrite (OUT_SF _ _ (SF_ltail_st _)) in RM. exact RM.
    + exact CRED.
    + intros Σ'. apply (lit_tail T Σ' (k + ZA_TRFB_COST) _ CF ESE Y1 Y2 Y3 ltac:(rewrite ESN; lia)); [exact LED'| exact KC| exact KR].
Qed.

Lemma slowA_distpath : forall (T : TSet) (Σc : rts RT) (k : Z) (X4 : deflate_state),
  SCFGgG inp wsG hsG lbG X4 -> ds_sym_end X4 = (lbG - 1) * 3 -> sdec_ok wsG X4 -> sdec_fe X4 -> dist_cond X4 = true ->
  ROOM (fst (st_decide X4)) -> ledgerW lbG BW k X4 ->
  (forall Σ' k', snd (st_decide X4) = LCont -> ledgerW lbG BW k' (fst (st_decide X4)) -> ds_sym_end (fst (st_decide X4)) = (lbG - 1) * 3 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_decide X4))) ->
  (forall Σ' k' bs, snd (st_decide X4) = LRet bs -> retW lbG BW FO k' (fst (st_decide X4)) -> SKAret' T Σ' k' (bs_code bs) (fst (st_decide X4))) ->
  KDI' T Σc k X4.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X4 C SYE (SV & RLA & D) [FED FEL] DC RM LED KC KR.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie]. rewrite Cws in Rsl.
  rewrite DC in D. pose proof D as (PLLA & SL3 & DD & RLA' & FOK).
  pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_st_sdist' X4) C) as C'.
  assert (ED : st_decide X4 = st_bflush (fst (st_sdist X4)) (snd (st_sdist X4))) by (unfold st_decide; rewrite DC; reflexivity).
  rewrite ED in RM, KC, KR. clear ED.
  destruct (SNE_st_sdist X4) as (E1 & E2 & E3).
  assert (PL3 : 3 <= ds_prev_length X4) by (unfold dist_cond in DC; apply andb_prop in DC; destruct DC as [D1 _]; apply Z.leb_le in D1; exact D1).
  pose proof (ledgerW_ai _ _ _ LED) as A4.
  assert (LEDs : ledgerW lbG BW k (fst (st_sdist X4))).
  { apply (ledgerW_step _ _ _ _ LED); [rewrite AI_sdist; exact A4| rewrite (proj2 (LAMA_st_sdist X4)); lia| rewrite W_sdist by lia; lia]. }
  apply (stage_dist' T Σc k X4 SV DC D ltac:(lia) Cws Chs Clbs).
  - intros B. rewrite B in KC. rewrite P.Z_slow.st_bflush_false in KC. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in KC.
    apply (KC Σc k eq_refl); [exact LEDs| rewrite E2; exact SYE].
  - intros B. specialize (FOK B). pose proof (FED DC B) as FE. rewrite B in RM, KC, KR. rewrite P.Z_slow.st_bflush_true in RM, KC, KR. rewrite ?P.Z_slow.fst_pr, ?P.Z_slow.snd_pr in RM, KC, KR.
    pose proof (SCFGgG_fbo _ _ _ _ _ _ C' FOK) as CF.
    assert (BF : ds_sym_next X4 + 3 = (lbG - 1) * 3) by (rewrite E3 in B; apply Z.eqb_eq in B; lia).
    assert (S3 : ds_sym_next (fst (st_sdist X4)) / 3 = (lbG - 1)) by (rewrite E1, BF; apply Z.div_mul; lia).
    assert (WX : (lbG - 1) <= za_W (fst (st_sdist X4))).
    { destruct (LAMA_st_sdist X4) as [L1 L2]. unfold za_W. rewrite S3, L1, L2, AI_sdist. rewrite wrap32_id by lia. lia. }
    assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only (fst (st_sdist X4)) 0))) by (rewrite AI_fbo, AI_sdist; exact A4).
    assert (MY : 0 <= ds_match_available (flush_block_only (fst (st_sdist X4)) 0)) by (rewrite (proj2 (LA_fbo _ 0)), (proj2 (LAMA_st_sdist X4)); lia).
    assert (EY : za_W (flush_block_only (fst (st_sdist X4)) 0) + (lbG - 1) <= za_W (fst (st_sdist X4))) by (rewrite W_fbo, S3; lia).
    apply KSA_za. intros SAME.
    destruct (cred_flush Σc k (fst (st_sdist X4)) _ SAME LEDs WX AY MY EY) as (CRED & LED').
    apply (slowA_fbA' T Σc k (fst (st_sdist X4)) FOK FE (gg_lbs _ _ _ _ _ C') (gg_ws _ _ _ _ _ C') (gg_aout _ _ _ _ _ C') (room_OUT _ RM) CRED).
    + intros Σ' A0. rewrite A0 in KR. apply (KR Σ' _ need_more eq_refl). exact (ledgerW_ret _ _ _ _ LED' FO0).
    + intros Σ' A0. replace (cs_avail_out (ds_strm (flush_block_only (fst (st_sdist X4)) 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
      apply (KC Σ' _ eq_refl); [exact LED'| rewrite SE_flush_block_only, E2; exact SYE].
Qed.

Lemma slowA_dec2 : forall (T : TSet) (Σc : rts RT) (k : Z) (X4 : deflate_state),
  SCFGgG inp wsG hsG lbG X4 -> ds_sym_end X4 = (lbG - 1) * 3 -> sdec_ok wsG X4 -> sdec_fe X4 -> 3 <= ds_prev_length X4 ->
  ROOM (fst (st_decide X4)) -> ledgerW lbG BW k X4 ->
  (forall Σ' k', snd (st_decide X4) = LCont -> ledgerW lbG BW k' (fst (st_decide X4)) -> ds_sym_end (fst (st_decide X4)) = (lbG - 1) * 3 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_decide X4))) ->
  (forall Σ' k' bs, snd (st_decide X4) = LRet bs -> retW lbG BW FO k' (fst (st_decide X4)) -> SKAret' T Σ' k' (bs_code bs) (fst (st_decide X4))) ->
  KD2' T Σc k X4.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X4 C SYE DOK DFE PL3 RM LED KC KR. pose proof DOK as (SV & _ & _).
  apply (stage_dec2' T Σc k X4 ltac:(pose proof (si_pl _ SV); lia) (si_ml _ SV)).
  - intros DC. exact (slowA_distpath T Σc k X4 C SYE DOK DFE DC RM LED KC KR).
  - intros DC. exact (slowA_litpath T Σc k X4 C SYE DOK DFE DC RM LED KC KR).
Qed.

Lemma slowA_decL : forall (T : TSet) (Σc : rts RT) (k : Z) (X4 : deflate_state),
  SCFGgG inp wsG hsG lbG X4 -> ds_sym_end X4 = (lbG - 1) * 3 -> sdec_ok wsG X4 -> sdec_fe X4 -> ds_prev_length X4 < 3 ->
  ROOM (fst (st_decide X4)) -> ledgerW lbG BW k X4 ->
  (forall Σ' k', snd (st_decide X4) = LCont -> ledgerW lbG BW k' (fst (st_decide X4)) -> ds_sym_end (fst (st_decide X4)) = (lbG - 1) * 3 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_decide X4))) ->
  (forall Σ' k' bs, snd (st_decide X4) = LRet bs -> retW lbG BW FO k' (fst (st_decide X4)) -> SKAret' T Σ' k' (bs_code bs) (fst (st_decide X4))) ->
  KLQ' T Σc k X4.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X4 C SYE DOK DFE PL RM LED KC KR.
  apply (slowA_litpath T Σc k X4 C SYE DOK DFE); [| exact RM| exact LED| exact KC| exact KR].
  unfold dist_cond. replace (3 <=? ds_prev_length X4) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma SKA_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> SKA' T Σc k pc X) -> SKA' T Σc k pc X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k pc X H. unfold SKA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.

Lemma slowA_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGgG inp wsG hsG lbG X -> ds_sym_end X = (lbG - 1) * 3 -> strip_ok wsG hsG X flush -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> strip_fe X flush ->
  ROOM (fst (st_sbody X flush)) -> ledgerW lbG BW k X ->
  (forall Σ' k', snd (st_sbody X flush) = LCont -> ledgerW lbG BW k' (fst (st_sbody X flush)) -> ds_sym_end (fst (st_sbody X flush)) = (lbG - 1) * 3 ->
                 SKA' T Σ' k' SL_HEAD (fst (st_sbody X flush))) ->
  (forall Σ' k', snd (st_sbody X flush) = LBreak -> ledgerW lbG BW k' (fst (st_sbody X flush)) -> ds_sym_end (fst (st_sbody X flush)) = (lbG - 1) * 3 ->
                 KTL' T Σ' k' (fst (st_sbody X flush))) ->
  (forall Σ' k' bs, snd (st_sbody X flush) = LRet bs -> retW lbG BW FO k' (fst (st_sbody X flush)) -> SKAret' T Σ' k' (bs_code bs) (fst (st_sbody X flush))) ->
  SKA' T Σc k SL_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X C SYE TOK RBS SFE RM LED KC KB KR. pose proof TOK as (_ & FW & _ & HOK). unfold strip_fe in SFE.
  destruct (fill_framegG inp wsG hsG lbG X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_fill X flush) as (F1 & F2 & _).
  assert (LED1 : ledgerW lbG BW k (fst (st_fill X flush))).
  { apply (ledgerW_step _ _ _ _ LED); [exact (AI_fill (lbG := lbG) X flush FW (ledgerW_ai _ _ _ LED))| rewrite MA_fill; exact (ledgerW_ma _ _ _ LED)| rewrite W_fill; lia]. }
  apply SKA_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerW_kle BW BUD k X LED CBW). pose proof (ledgerW_k _ _ _ LED). pose proof (za_same_credit RT Σ0 Σc k SAME). lia. }
  apply (slowA_fillg' T Σc k X TOK Cain Ctie RBS CRc).
  -
    intros Σ' X1 EF.
    assert (ES : st_sbody X flush = (X1, LRet need_more)) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite ES in KR. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in KR. rewrite EF, P.Z_slow.fst_pr in LED1.
    exact (KR Σ' k need_more eq_refl (ledgerW_ret _ _ _ _ LED1 FO0)).
  -
    intros Σ' X1 EF.
    assert (ES : st_sbody X flush = (X1, LBreak)) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite ES in KB. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in KB. rewrite EF in F1, F2, LED1. rewrite P.Z_slow.fst_pr in F1, F2, LED1.
    apply (KB Σ' k eq_refl); [exact LED1| rewrite F2; exact SYE].
  -
    intros Σ' X1 EF LA3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_hi X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, SFE, LED1. rewrite P.Z_slow.fst_pr in CF1, F1, F2, LED1. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in HOK, SFE.
    destruct (shash_ok_hi _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & LMOK & DOK). pose proof (shash_fe_hi _ (SFE eq_refl) LA3) as DFE.
    pose proof SV1 as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_hash_st X1) CF1) as CH.
    assert (E4 : SF (st_lm (hash_st X1) (hash_hh X1)) = SF X1) by (rewrite SF_st_lm; apply SF_hash_st).
    destruct (SNE_hash_st X1) as [G1 G2]. destruct (SNE_st_lm (hash_st X1) (hash_hh X1)) as [G3 G4].
    assert (SYE4 : ds_sym_end (st_lm (hash_st X1) (hash_hh X1)) = (lbG - 1) * 3) by (rewrite G4, G2, F2; exact SYE).
    assert (LED4 : ledgerW lbG BW k (st_lm (hash_st X1) (hash_hh X1))).
    { apply (ledgerW_step _ _ _ _ LED1); [rewrite (AI_SF _ _ E4); exact (ledgerW_ai _ _ _ LED1)| rewrite MA_st_lm; exact (ledgerW_ma _ _ _ LED1)
                                       | rewrite W_st_lm, W_hash_st; lia]. }
    apply (stage_hash' T Σ' k X1 SV1 LA3 (gg_ws _ _ _ _ _ CF1) (gg_hs _ _ _ _ _ CF1)).
    + split; [exact Rml|]. split; [exact Rlazy|]. split; [exact (gg_ws _ _ _ _ _ CH)|].
      split; [rewrite (gg_ws _ _ _ _ _ CF1) in Rsl; unfold hash_st, RefDeflSlow2.ins_str; dsred; lia|].
      split; [reflexivity|].
      split; [unfold hash_hh; rewrite (gg_hs _ _ _ _ _ CF1) in Rhb, Rhm;
              pose proof (update_hash_range X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2)) ltac:(lia)) as RH;
              pose proof (Rhb (update_hash X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2))) ltac:(lia)) as RHH; lia|].
      split; [exact Rstrat|]. split; [exact LMOK| exact (proj1 DOK)].
    + intros PL3. exact (slowA_dec2 T Σ' k _ (SCFGgG_SF _ _ _ _ _ _ E4 CF1) SYE4 DOK DFE PL3 RM LED4 KC KR).
    + intros PL3. exact (slowA_decL T Σ' k _ (SCFGgG_SF _ _ _ _ _ _ E4 CF1) SYE4 DOK DFE PL3 RM LED4 KC KR).
  -
    intros Σ' X1 EF LA3 ML3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_lo X1 LA3) in ES. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, SFE, LED1. rewrite P.Z_slow.fst_pr in CF1, F1, F2, LED1. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in HOK, SFE.
    destruct (shash_ok_lo _ _ (HOK eq_refl) LA3) as (_ & _ & _ & DOK). rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DOK.
    pose proof (shash_fe_lo _ (SFE eq_refl) LA3) as DFE. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DFE.
    destruct (SNE_prev_st X1) as [G1 G2].
    assert (LEDp : ledgerW lbG BW k (prev_st X1))
      by (apply (ledgerW_step _ _ _ _ LED1); [exact (ledgerW_ai _ _ _ LED1)| exact (ledgerW_ma _ _ _ LED1)| rewrite W_prev_st; lia]).
    apply (slowA_dec2 T Σ' k _ (SCFGgG_SF _ _ _ _ _ _ (SF_prev_st X1) CF1)); [rewrite G2, F2; exact SYE| exact DOK| exact DFE| unfold prev_st; dsred; lia| exact RM| exact LEDp| exact KC| exact KR].
  -
    intros Σ' X1 EF LA3 ML3.
    assert (ES : st_sbody X flush = st_srest X1) by (unfold st_sbody; rewrite EF; reflexivity).
    rewrite (st_srest_lo X1 LA3) in ES. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, SFE, LED1. rewrite P.Z_slow.fst_pr in CF1, F1, F2, LED1. rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in HOK, SFE.
    destruct (shash_ok_lo _ _ (HOK eq_refl) LA3) as (_ & _ & _ & DOK). rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DOK.
    pose proof (shash_fe_lo _ (SFE eq_refl) LA3) as DFE. rewrite (st_lm_false _ 0 (sl_lm_cond_0 _)) in DFE.
    destruct (SNE_prev_st X1) as [G1 G2].
    assert (LEDp : ledgerW lbG BW k (prev_st X1))
      by (apply (ledgerW_step _ _ _ _ LED1); [exact (ledgerW_ai _ _ _ LED1)| exact (ledgerW_ma _ _ _ LED1)| rewrite W_prev_st; lia]).
    apply (slowA_decL T Σ' k _ (SCFGgG_SF _ _ _ _ _ _ (SF_prev_st X1) CF1)); [rewrite G2, F2; exact SYE| exact DOK| exact DFE| unfold prev_st; dsred; lia| exact RM| exact LEDp| exact KC| exact KR].
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma slowA_tailallg : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  SCFGgG inp wsG hsG lbG X1 -> ds_sym_end X1 = (lbG - 1) * 3 -> - 2 <= ds_wrap X1 <= 2 -> stail_ok wsG X1 flush -> stail_fe X1 -> flush <> Z_NO_FLUSH -> ROOM (fst (slow_tailres X1 flush)) ->
  ledgerW lbG BW k X1 -> tail_forced (slow_pre X1) flush <= FO ->
  (forall Σ' k', retW lbG BW FO k' (fst (slow_tailres X1 flush)) -> SKAret' T Σ' k' (bs_code (snd (slow_tailres X1 flush))) (fst (slow_tailres X1 flush))) ->
  KTL' T Σc k X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X1 C SYE WRX (SV & RSS & MA1 & S2) TFE HNF RM LED TF KR. unfold stail_fe in TFE.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  assert (ETL : slow_tailres X1 flush = deflate_tail (tail_st (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1)) flush) by reflexivity.
  rewrite ETL in RM, KR. clear ETL. unfold slow_pre in TF.
  assert (WB : za_W (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) = za_W X1).
  { destruct (Z.eqb_spec (ds_match_available X1) 0) as [E|E]; cbn [negb]; [reflexivity| rewrite W_break1; lia]. }
  assert (AB : cs_avail_in (ds_strm (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1)) = cs_avail_in (ds_strm X1))
    by (destruct (negb _); reflexivity).
  assert (MB : 0 <= ds_match_available (if negb (ds_match_available X1 =? 0) then break1_st X1 else X1)).
  { destruct (negb _); [change (ds_match_available (break1_st X1)) with 0; lia| exact (ledgerW_ma _ _ _ LED)]. }
  cbv zeta in S2. destruct S2 as (RS2 & RSN & FOK & FOKD). unfold Z_FINISH in FOK, FOKD. unfold Z_NO_FLUSH in HNF.
  apply (stage_tailg' T Σc k X1 SV HFL MA1 ltac:(lia) Cws Clbs ltac:(lia) FOK FOKD).
  -
    intros HF. specialize (FOK HF). pose proof (TFE 1 ltac:(lia)) as FE.
    set (sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) in *.
    assert (C2 : SCFGgG inp wsG hsG lbG sB) by (subst sB; destruct (negb _); [apply (SCFGgG_SF _ _ _ _ _ _ (SF_break1_st X1) C)| exact C]).
    assert (WRB : - 2 <= ds_wrap (tail_st sB) <= 2).
    { change (ds_wrap (tail_st sB)) with (ds_wrap sB). subst sB.
      destruct (negb _); [rewrite (wrapS_SF _ _ (SF_break1_st X1))|]; exact WRX. }
    clearbody sB.
    rewrite (tail_forced_one (tail_st sB) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (tail_st sB) flush) with (deflate_tail (tail_st sB) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite P.Z_slow.deflate_tail_finish_eq in RM, KR. rewrite P.Z_slow.fst_pr in RM, KR. rewrite P.Z_slow.snd_pr in KR.
    assert (CT : ds_lit_bufsize (tail_st sB) = lbG /\ ds_w_size (tail_st sB) = wsG /\ 0 <= cs_avail_out (ds_strm (tail_st sB)) < 2^31)
      by (unfold tail_st; dsred; split; [exact (gg_lbs _ _ _ _ _ C2)| split; [exact (gg_ws _ _ _ _ _ C2)| exact (gg_aout _ _ _ _ _ C2)]]).
    destruct CT as (CT1 & CT2 & CT3).
    assert (WT : za_W (flush_block_only (tail_st sB) 1) <= za_W X1).
    { rewrite W_fbo, W_tail_st, WB. change (ds_sym_next (tail_st sB)) with (ds_sym_next sB).
      pose proof (Z.div_pos (ds_sym_next sB) 3 ltac:(lia) ltac:(lia)). lia. }
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF WT) as (KB & RT1).
    apply KSC_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (slowA_fbC' T Σc k (tail_st sB) FOK FE CT1 CT2 CT3 WRB (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (tail_st sB) 1)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
  -
    intros NF S0.
    set (sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) in *. clearbody sB.
    rewrite (deflate_tail_nf_eq (tail_st sB) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (tail_st sB) =? 0) with true in RM, KR by (symmetry; apply Z.eqb_eq; cbn [ds_sym_next tail_st set_insert]; exact S0). cbn [negb] in RM, KR.
    rewrite P.Z_slow.fst_pr in RM, KR. rewrite P.Z_slow.snd_pr in KR. cbn [bs_code] in KR.
    apply KR. apply ledgerW_ret; [| exact FO0]. apply (ledgerW_step _ _ _ _ LED).
    + change (cs_avail_in (ds_strm (tail_st sB))) with (cs_avail_in (ds_strm sB)). rewrite AB. exact (ledgerW_ai _ _ _ LED).
    + change (ds_match_available (tail_st sB)) with (ds_match_available sB). exact MB.
    + rewrite W_tail_st, WB. lia.
  -
    intros NF S1. specialize (FOKD NF S1). pose proof (TFE 0 ltac:(lia)) as FE.
    set (sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1) in *.
    assert (C2 : SCFGgG inp wsG hsG lbG sB) by (subst sB; destruct (negb _); [apply (SCFGgG_SF _ _ _ _ _ _ (SF_break1_st X1) C)| exact C]).
    clearbody sB.
    rewrite (tail_forced_one (tail_st sB) flush (or_intror ltac:(cbn [ds_sym_next tail_st set_insert]; exact S1))) in TF.
    rewrite (deflate_tail_nf_eq (tail_st sB) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (tail_st sB) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; cbn [ds_sym_next tail_st set_insert]; exact S1). cbn [negb] in RM, KR.
    rewrite P.Z_slow.fst_pr in RM, KR. rewrite P.Z_slow.snd_pr in KR.
    assert (CT : ds_lit_bufsize (tail_st sB) = lbG /\ ds_w_size (tail_st sB) = wsG /\ 0 <= cs_avail_out (ds_strm (tail_st sB)) < 2^31)
      by (unfold tail_st; dsred; split; [exact (gg_lbs _ _ _ _ _ C2)| split; [exact (gg_ws _ _ _ _ _ C2)| exact (gg_aout _ _ _ _ _ C2)]]).
    destruct CT as (CT1 & CT2 & CT3).
    assert (WT : za_W (flush_block_only (tail_st sB) 0) <= za_W X1).
    { rewrite W_fbo, W_tail_st, WB. change (ds_sym_next (tail_st sB)) with (ds_sym_next sB).
      pose proof (Z.div_pos (ds_sym_next sB) 3 ltac:(lia) ltac:(lia)). lia. }
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF WT) as (KB & RT1).
    assert (KSD_za : forall X, (za_same RT Σ0 Σc k -> KSD' T Σc k X) -> KSD' T Σc k X).
    { intros X H. unfold KSD. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. }
    apply KSD_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (slowA_fbD' T Σc k (tail_st sB) FOKD FE CT1 CT2 CT3 (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (tail_st sB) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma slowA_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGgG inp wsG hsG lbG X -> ds_sym_end X = (lbG - 1) * 3 -> - 2 <= ds_wrap X <= 2 -> sloop_ok wsG hsG f X flush -> tail_safeG wsG flush f X -> ROOM (fst (slow_res flush f X)) ->
  sbs_ok f X flush -> sloop_fe f X flush -> tail_fe flush f X ->
  ledgerW lbG BW k X -> loop_forced (deflate_slow_loop f X flush) slow_pre flush <= FO ->
  (forall Σ' k', retW lbG BW FO k' (fst (slow_res flush f X)) -> SKAret' T Σ' k' (bs_code (snd (slow_res flush f X))) (fst (slow_res flush f X))) ->
  SKA' T Σc k SL_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction f as [|f IH]; intros T Σc k X C SYE WRX LOK TS RM SBS LFE TFE LED TF HRET; [destruct LOK|].
  assert (WR' : - 2 <= ds_wrap (fst (st_sbody X flush)) <= 2) by (rewrite wrapS_sbody; exact WRX).
  rewrite sloop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite tail_safe_SG in TS. rewrite sbs_ok_S in SBS. destruct SBS as [RBS SBS].
  rewrite sloop_fe_S in LFE. destruct LFE as [SFE LFE]. rewrite tail_fe_S in TFE.
  destruct (sbody_framegG inp wsG hsG lbG X flush C TOK) as [C' O'].
  rewrite slow_res_S in RM, HRET. rewrite sloop_step' in TF.
  remember (snd (st_sbody X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (slowA_trip T Σc k X C SYE TOK RBS SFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_resgG inp wsG hsG lbG flush f _ C' LOK)| exact RM].
    + intros Σ' k' E' LED' SYE'. exact (IH T Σ' k' _ C' SYE' WR' LOK TS RM SBS LFE TFE LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    pose proof (sbody_break_flush X flush ES) as HNF.
    apply (slowA_trip T Σc k X C SYE TOK RBS SFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_tailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E' LED' SYE'. exact (slowA_tailallg T Σ' k' _ C' SYE' WR' TS TFE HNF RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite P.Z_slow.fst_pr, P.Z_slow.snd_pr in HRET. rewrite P.Z_slow.fst_pr in RM.
    apply (slowA_trip T Σc k X C SYE TOK RBS SFE RM LED).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End SLOWG.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_slow_proofG : deflate_slow_cpsG RT.
Proof.
  unfold deflate_slow_cpsG.
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE HFL WS HS LBS SYE SN0 MA0 AIN RAO ROOM SBS [LFE TFE] WRP.
  intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_SLOW_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openAG BEL'.

  pose proof SAFE as (DW & LOK & TSAFE). rewrite WS, HS in LOK. rewrite WS in TSAFE. fold (tail_safeG wsG flush (lz_fuel d) d) in TSAFE.
  assert (C0 : SCFGgG inp wsG hsG lbG d) by (constructor; [assumption| assumption| assumption| exact (proj2 AIN)| assumption| assumption]).
  rewrite deflate_slow_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_resgG inp wsG hsG lbG flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (slowA_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j144 & j152 & j160 & j192 & j216 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y19 & y20 & y21 & y22 & y23 & y24 & y26 & y27 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1'). clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  assert (SINV : SINVA RT Σ L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m Σ 0 d m1 j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv).
  { split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - apply (zsh_munch bosegs _ m m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [exact FR1|]. split.
    { apply (DSTAGs_agree haI bosegs m m1 L d ST). eapply (ag_blocksAGs_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
    split.
    { pose proof (rw_cells_bound bosegs m _ _ ZS) as ZB.
      assert (EZ : Z.of_nat (cells_size (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv)) = 112).
      { unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. }
      apply (rw_cells_agree bosegs m m1 _ _ ZS). rewrite EZ in ZB |- *.
      eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    split; [| split; [exact RMd|]].
    { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    unfold din in *. apply (bytes_at_agree bosegs m m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
    destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
    pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
    destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia]. }

  assert (LA0 : 0 <= ds_lookahead d).
  { revert LOK. destruct (lz_fuel d) as [|f0]; [intros []|]. intros LOK. rewrite sloop_ok_S in LOK. destruct LOK as [(LA & _) _]. lia. }
  assert (LED0 : ledgerW lbG (3 * za_W d) 0 d)
    by (apply ledgerW_init; [pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia| exact (proj1 AIN)| exact MA0| apply za_W_nonneg; [exact SN0| exact LA0| exact (proj1 AIN)| exact MA0]]).
  pose proof (wpre_budget lbG d (slow_forced d flush) LBS ltac:(pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia)) as CB0.
  pose proof (loop_forced_range (deflate_slow_loop (lz_fuel d) d flush) slow_pre flush) as FOR.
  refine (slowA_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
            (ZA_SLOW_COSTG d flush) (3 * za_W d) (slow_forced d flush) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED CB0 (proj1 FOR)
            (lz_fuel d) T Σ 0 d C0 SYE WRP LOK TSAFE (P.Z_slow_kit.box _ ROOM) SBS LFE TFE LED0 (Z.le_refl _) _
            y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y26 y27 F fc m1 j144 j152 j160 j192 j216 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK.
    apply (slowA_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTH G_LOS G_SPH T Σ'
             (Z.min (za_wpost d (fst (slow_res flush (lz_fuel d) d)) (slow_forced d flush)) (ZA_SLOW_COSTG d flush)) k' _ _ (ret_cost _ _ _ _ LK LBS)).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold slowRA. unfold SL_HEAD in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.

End THM.
