(* W5BD clone (                         ,                       ): W5BR/G/Zg_stoA_loop.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_stoA_loop.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_stoA_loop.v from live:BOBb/Zg_stoA_loop.v, source md5                                  *)
(* [comment removed for export] *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_fw_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_fw_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_head.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_ole.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_rdo.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_flushpendA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)













































Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.

Lemma fp_ok_of_so : forall {wsG hsG lbG : Z} s, ds_lit_bufsize s = lbG -> so_fp_ok (4 * lbG) s -> fp_ok s.
Proof.
  intros wsG hsG lbG s LBS [BI H]. cbv zeta in H. unfold fp_ok. rewrite LBS. rewrite ?(Z.mul_comm lbG 4). split; [exact BI|]. cbv zeta. lia.
Qed.

Lemma st_copy_z : forall s left len, left = 0 -> st_copy s left len = (s, len).
Proof. intros s left len ->. reflexivity. Qed.
Lemma st_copy_nz : forall s left len, left <> 0 -> st_copy s left len = (st_lcopy s (lc_len left len), len - lc_len left len).
Proof. intros s left len H. unfold st_copy. replace (negb (left =? 0)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact H). reflexivity. Qed.

Section LOOP.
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
Let DIo := SINVo RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let DIr := SINVr RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -240)).

Definition CK (Σ : rts RT) : machine_state -> Prop := fun ms => cps bosegs (ASTA RT Σ PMc (eq ms)) POST.

Lemma CK_evt : forall Σ ms, evt bosegs (CK Σ) ms -> CK Σ ms.
Proof. intros Σ ms W. unfold CK. exact (cps_of_evtB RT AF Σ PMc POST ms MST W). Qed.

Lemma HFL : 0 <= flush <= 5. Proof. exact (sc_fl _ _ _ _ _ _ _ _ _ _ _ _ CTX). Qed.

Lemma pres_cells : forall Σ (m m' : mem) spc Wc a cs,
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) spc Wc m m' -> rw_cells bosegs m a cs ->
  0 <= a -> a + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall x, a <= x < a + Z.of_nat (cells_size cs) -> aclient (rt_live RT Σ) (rt_frames RT Σ) spc x /\ outside Wc x) ->
  rw_cells bosegs m' a cs.
Proof.
  intros Σ m m' spc Wc a cs PRES CS A0 A1 HW. apply (rw_cells_agree bosegs m m' _ _ CS).
  apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) spc x /\ outside Wc x) m m'); [intros b [H1 H2]; exact (PRES b H1 H2)| exact A0| exact A1| exact HW].
Qed.
Lemma pres_u8arr : forall Σ (m m' : mem) spc Wc a bs,
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) spc Wc m m' -> u8arr bosegs m a bs ->
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> aclient (rt_live RT Σ) (rt_frames RT Σ) spc x /\ outside Wc x) ->
  u8arr bosegs m' a bs.
Proof.
  intros Σ m m' spc Wc a bs PRES U A0 A1 HW. apply (u8arr_agree bosegs m m' _ _ U).
  apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) spc x /\ outside Wc x) m m'); [intros b [H1 H2]; exact (PRES b H1 H2)| exact A0| exact A1| exact HW].
Qed.

Lemma call_tsbB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (buf : option Z) (len last : Z),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  BINV (4 * lbG) X -> ds_pending (tr_stored_block X buf len last) <= 4 * lbG -> (len <> 0 -> buf <> None) -> fb_buf_okG wsG buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  DI Σ c X m ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ' c (tr_stored_block X buf len last) m' ->
     cps bosegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) v b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
                                         (wz (dl_As L)) (wz (match buf with Some off => dl_Aw L + off | None => 0 end)) (wz len) (wz last) a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom bosegs)))) POST.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until last. intros RA0 RA2 BI RP NB FB RL RLV DI0 K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC _ CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as ([ZS ST] & DOUT & ROOMX & FR & ENV & PR & WM0 & ZSM). pose proof ZSM as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  apply (TSB Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
             (wz (dl_As L)) (wz (match buf with Some off => dl_Aw L + off | None => 0 end)) (wz len) (wz last) a4 a5 a6 a7
             (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6 F fc m L wsG hsG lbG X buf len last lo FDO MST TP eq_refl eq_refl eq_refl eq_refl).
  - exact ST.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TSB_STACK_G, RT_STACK. lia.
  - exact BI.
  - exact RP.
  - exact NB.
  - exact FB.
  - exact RL.
  - exact RLV.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & ST1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even ra) in Hc1' by lia.
    apply (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1); [| exact Hc1'| exact Hk].
    pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'. unfold zlength in *.
    pose proof (sb_keep X buf len last) as KK. cbv zeta in KK. destruct KK as (K1s & _).
    pose proof (dlayAG_ranges haI L _ _ _ LAY) as (_ & _ & _ & _ & _ & (RS0 & _ & RS1 & _)).
    pose proof FRM as HOME.
    pose proof (sinv_call RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ Σ' c 0 X m m1 (tr_stored_block X buf len last) _ DI0 RA ZS' PRES) as DI1.
    rewrite Z.add_0_r in DI1. apply DI1.
    + intros x Hx. unfold deflA_W, slow_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _).
      refine (conj _ (conj H3 (conj H7 I))). clear - GRw GRh GRl GRwa GRha GRla H1. lia.
    + intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs Bb. repeat split; lia.
    + split; [| exact ST1]. rewrite K1s. destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS). exists zp1, zp2, zp3, zresv.
      apply (pres_cells Σ m m1 _ _ _ _ PRES ZS); [lia| unfold zs_call_cells, zs_priv_cells; cbn [cells_size csize Nat.add app length]; lia|].
      intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
      pose proof (lag_Ss _ _ _ _ _ LAY) as Q1. pose proof (lag_Sb _ _ _ _ _ LAY) as Q2. unfold apart in Q1, Q2.
      split; [home_ac| cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx Q1 Q2 BS; lia].
    + rewrite K1s. pose proof (unbox _ ROOMX) as RM. pose proof (outv_length rest0 (ds_strm X) RM) as OL.
      unfold dout in DOUT |- *. destruct OUC as [E|(p & pk & INp & P1 & P2)].
      { apply (u8arr_agree bosegs m m1 _ _ DOUT). rewrite OL, E. intros a Ha. cbn in Ha. lia. }
      apply (pres_u8arr Σ m m1 _ _ _ _ PRES DOUT); [lia| rewrite OL; lia|].
      intros x Hx. rewrite OL in Hx. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as Q1. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as Q2. unfold apart in Q1, Q2.
      split; [right; right; left; exists p, pk; rewrite LVe; split; [exact INp| lia]| cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx Q1 Q2 IOo; lia].
    + rewrite K1s. exact ROOMX.
Qed.

Lemma call_fpB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= rt_credit RT Σ0 ->
  DI Σ c X m ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ' c (flush_pending X) m' ->
     cps bosegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) v b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom bosegs)))) POST.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until m. intros RA0 RA2 FPOK LBS RAO ROOM HC DI0 K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL' CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZSM). pose proof ZSM as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  apply (HFP Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
             (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6 F fc m L wsG hsG lbG X rest0 (zlength inp) lo FDO MST eq_refl TP).
  - exact DR.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
  - unfold ZA_FP_COST. lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - first [exact IO| eapply dio_sepAG_lower; [| exact IO]; first [rewrite EU; lia| lia]].
  - rewrite LVe. exact OUC.
  - exact FPOK.
  - rewrite LBS. lia.
  - exact RAO.
  - exact ROOM.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even ra) in Hc1' by lia.
    apply (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1); [| exact Hc1'| exact Hk].
    pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
    pose proof (sinv_call RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ Σ' c 0 X m m1 (flush_pending X) _ DI0 RA ltac:(unfold ZA_FP_COST in ZS'; exact ZS') PRES) as DI1.
    rewrite Z.add_0_r in DI1. apply DI1.
    + intros x Hx. unfold deflA_W, slow_W in Hx. unfold fp_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _).
      refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))). clear - GRw GRh GRl GRwa GRha GRla H1. lia.
    + intros x Hx. unfold fp_W. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs Bb BS IOo. repeat split; lia.
    + exact DR1.
    + exact DOUT1.
    + apply box. exact ROOM.
Qed.

Lemma call_mcoB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (off n : Z),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  0 < n -> 0 <= off -> off + n <= (2 * wsG) ->
  (length (cs_out_rev (ds_strm X)) + Z.to_nat n <= length rest0)%nat ->
  DI Σ c X m ->
  (forall (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DIo Σ c X (arr_slice (ds_window X) off n) m' ->
     cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) v b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
                                         (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))) (wz (dl_Aw L + off)) (wz n) a3 a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz e_asan_memcpy) fc None m (seg_rom bosegs)))) POST.
Proof.
  intros until n. intros RA0 RA2 NP OFF OFN KL DI0 K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL' CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as ([ZS ST] & DOUT & ROOMX & FR & ENV & PR & WM0 & ZSM). pose proof ZSM as (LVe & FRe & SPe & CRe).
  pose proof ENV as [HA MI STK LOWf TOPf ALf SP0f LVf HOME ZSH FRSf LB].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'. unfold zlength in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0 & _ & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  set (kk := length (cs_out_rev (ds_strm X))) in *. set (l := arr_slice (ds_window X) off n) in *.
  assert (Ll : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
  assert (OL0 : (kk <= length rest0)%nat) by lia. pose proof (outv_length rest0 (ds_strm X) OL0) as OL.
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ)) by (apply LVf; do 3 right; left; reflexivity).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).

  pose proof (stg_win _ _ _ _ _ _ _ _ _ ST) as Gwin. unfold dwinGs in Gwin. pose proof (lnag_win _ (stg_lens _ _ _ _ _ _ _ _ _ ST)) as LW.
  pose proof (u8arr_sub_bytes bosegs m (dl_Aw L) _ (Z.to_nat off) (Z.to_nat n) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia. fold l in SRC. fold (zb8 l) in SRC.
  unfold dout in DOUT.
  destruct (u8arr_split3 bosegs m (dl_NO L) _ kk (Z.to_nat n) DOUT ltac:(rewrite OL; exact KL)) as (O1 & _ & O3).
  pose proof (proj2 DOUT) as WR1. rewrite OL in WR1.
  assert (NEo : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
  destruct OUC as [E|(p & pk & INp & Q1 & Q2)]; [exact (False_ind _ (NEo E))|]. rewrite <- LVe in INp.
  set (dst := dl_NO L + Z.of_nat kk) in *.
  apply (MCPY Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152)) (wz dst) (wz (dl_Aw L + off)) (wz n) a3 a4 a5 a6 a7
             (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6 F fc m dst (dl_Aw L + off) (zb8 l) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - subst dst. first [lia| geo_facts; lia].
  - first [lia| geo_facts; lia].
  - rewrite LBZ. first [lia| geo_facts; lia].
  - exact SRC.
  - rewrite LBZ. exact (checked_src_live RT AF Σ m fbw lo (dl_Aw L) (2 * wsG) (dl_Aw L + off) n HA INw ltac:(lia) ltac:(lia) LOWf).
  - rewrite LBZ. exact (checked_dst_live RT AF Σ m fbw p pk dst n HA INp ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite LBZ. subst dst. pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as S2. unfold apart in S2. clear - S2 KL OL OFF OFN NP. lia.
  - exact HA.
  - exact MI.
  - unfold call_ok. rewrite EU. split; [exact STK|]. split; [exact LOWf|]. clear - LO TOPf ALf. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia| exact ALf].
  - exact Hc.
  - intros c2 Hc2. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & STK2) & PRES2 & BS2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU in STK2, PRES2. rewrite LBZ in PRES2. rewrite (ret_pc_even ra) in Hc2' by lia.
    apply (K F2 fc u0 u1 u2 (wz dst) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m2); [| exact Hc2'| exact Hk].

    assert (PRESW : rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) [(dst, dst + n)] m m2).
    { intros a Ha Ho. apply (PRES2 a Ha). cbn [outside] in Ho. clear - Ho. lia. }
    assert (ZSS : za_same RT Σ Σ 0) by (unfold za_same; repeat split; first [lia | exact (fun _ h => h)]).
    destruct (sinv_call_rt RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ Σ c 0 X m m2 [(dst, dst + n)] DI0 (conj ART2 (conj MI2 (conj WM2 STK2))) ZSS PRESW) as (FR2 & ENV2 & PR2 & WMt & ZS2).
    { intros x Hx. unfold deflA_W, slow_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & _ & _ & _ & _ & _ & H8 & _). subst dst. clear - H8 KL OL. split; [lia| exact I]. }
    { intros x Hx. cbn [outside]. subst dst. clear - Hx IOo KL OL LO. split; [lia| exact I]. }
    rewrite Z.add_0_r in ZS2.
    assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) x /\ ~ (dst <= x < dst + n)) (bv_unsigned a) -> m2 a = m a)
      by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
    split; [| split; [| split; [| split; [exact FR2| split; [exact ENV2| split; [exact PR2| split; [exact WMt| exact ZS2]]]]]]].
    + split.
      * destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS). exists zp1, zp2, zp3, zresv.
        pose proof (lag_Ss _ _ _ _ _ LAY) as S1. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as S2. unfold apart in S1, S2.
        clear - ZS PW HOME S1 S2 KL OL RS0 RS1 IOo.
        apply (rw_cells_agree bosegs m m2 _ _ ZS). apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| unfold zs_call_cells, zs_priv_cells; cbn [cells_size csize Nat.add app]; lia|].
        intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
        split; [home_ac| subst dst; lia].
      * clear - ST LAY PW LVf KL OL IO. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_op _ _ _ _ _ _ _ _ _ IO) as S3.
        pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as S4. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as S5. unfold apart in S1, S2, S3, S4, S5.
        apply (DSTAGs_agree haI bosegs m m2 L X ST). apply (ag_blocksAGs_of_pw haI _ m m2 L LAY PW).
        intros x Hx. destruct (in_dchunksAG L wsG hsG lbG x Hx) as (q & qn & INq & Rq). split.
        -- right; right; left. exists q, qn. split; [apply LVf; exact INq| exact Rq].
        -- unfold in_dblocksAG in Hx. subst dst. lia.
    + unfold dout. rewrite outv_emit by (fold kk; rewrite Ll; exact KL).
      assert (O1' : u8arr bosegs m2 (dl_NO L) (firstn kk (outv rest0 (ds_strm X)))).
      { clear - O1 PW INp Q1 Q2 KL OL IOo LO TOP. apply (u8arr_agree bosegs m m2 _ _ O1). rewrite length_firstn, OL, Nat.min_l by lia.
        apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| subst dst; lia]. }
      assert (O3' : u8arr bosegs m2 (dst + n) (skipn (kk + Z.to_nat n) (outv rest0 (ds_strm X)))).
      { clear - O3 PW INp Q1 Q2 KL OL IOo LO TOP NP. replace (dst + n) with (dl_NO L + Z.of_nat kk + Z.of_nat (Z.to_nat n)) by lia.
        apply (u8arr_agree bosegs m m2 _ _ O3). rewrite length_skipn, OL.
        apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| subst dst; lia]. }
      assert (NEW : u8arr bosegs m2 dst (zb8 l)).
      { split; [exact BS2|]. rewrite LBZ. apply (wr_at_transport bosegs m m2); [| exact WM2].
        clear - WR1 KL OL NP. apply (wr_at_sub m (dl_NO L) (Z.of_nat (length rest0))); [exact WR1| lia| lia| lia]. }
      apply u8arr_app. split; [exact O1'|]. rewrite length_firstn, OL, Nat.min_l by lia.
      apply u8arr_app. split; [exact NEW|]. rewrite LBZ. fold kk. rewrite Ll. exact O3'.
    + apply box. rewrite Ll. exact KL.
Qed.

Lemma call_rboB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (n : Z),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  0 < n <= cs_avail_in (ds_strm X) -> cs_avail_in (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm X)) + Z.to_nat n <= length rest0)%nat ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 2 -> 0 <= cs_adler (ds_strm X) < 2^64) -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp -> 0 <= cs_total_in (ds_strm X) < 2^64 ->
  cs_input (ds_strm X) = arr_of_list inp ->
  DI Σ c X m ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DIr Σ' c X (rb_bytes X n) n m' ->
     cps bosegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) (wz n) b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
                                         (wz (dl_S L)) (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))) (wz n) a3 a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz ZB_READ_BUF) fc None m (seg_rom bosegs)))) POST.
Proof.
  intros until n. intros RA0 RA2 RN RAI KL RWR W2 RAD RNI INL RTI TIE1 DI0 K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL' CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZSM). pose proof ZSM as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  assert (Erb : P.Z_fw_model.rb_len X n = n) by (unfold P.Z_fw_model.rb_len; apply rb_len_eq; exact RN).
  apply (RBO Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (dl_S L)) (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))) (wz n) a3 a4 a5 a6 a7
             (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6 F fc m L wsG hsG lbG X inp rest0 lo n FDO MST eq_refl eq_refl eq_refl TP).
  - exact DR.
  - exact (sto_dinB RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - split; [exact TIE1| exact TIE].
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZB_RB_STACK, RT_STACK. lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - first [exact IO| eapply dio_sepAG_lower; [| exact IO]; first [rewrite EU; lia| lia]].
  - destruct INC as [E|[INc|INk]]; [left; exact E| right; left; rewrite LVe; exact INc|].
    right; right. apply (in_stk_lower RT Σ (bv_unsigned (r_sp r))); [rewrite EU; lia| exact (in_stk_same RT Σ0 Σ c _ _ _ ZSM INk)].
  - rewrite LVe. exact OUC.
  - first [lia| geo_facts; lia].
  - first [lia| geo_facts; lia].
  - exact RWR.
  - exact W2.
  - exact RAD.
  - exact RNI.
  - first [lia| geo_facts; lia].
  - exact INL.
  - exact RTI.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & POSTK) & Hc1'). clear Hc1.
    cbv zeta in POSTK. rewrite Erb in POSTK. replace (n =? 0) with false in POSTK by (symmetry; apply Z.eqb_neq; lia).
    destruct POSTK as (-> & ZS1 & ST1 & _ & DOUT1).
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even ra) in Hc1' by lia.
    apply (K Σ' F1 fc1 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1); [| exact Hc1'| exact Hk].
    destruct (sinv_call_rt RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ Σ' c 0 X m m1 (rbo_W L rest0 lo (bv_unsigned (r_sp r) + -240)) DI0 RA ZS' PRES) as (FR2 & ENV2 & PR2 & WMt & ZS2).
    { intros x Hx. unfold deflA_W, slow_W in Hx. unfold rbo_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _ & _ & _ & _ & _ & H8 & _).
      refine (conj _ (conj H2 (conj H8 I))). clear - H1. lia. }
    { intros x Hx. unfold rbo_W. cbn [outside]. clear - Hx LO BS IOo. repeat split; lia. }
    rewrite Z.add_0_r in ZS2.
    split; [exact ZS1|]. split; [exact ST1|]. split; [exact DOUT1|]. split; [| split; [exact FR2| split; [exact ENV2| split; [exact PR2| split; [exact WMt| exact ZS2]]]]].
    apply box. unfold rb_bytes. rewrite P.Z_dkit.arr_slice_length'. exact KL.
Qed.

Record TS (X : deflate_state) : Prop := mkTS {
  ts_ti : st_entry X;
  ts_ws : ds_w_size X = wsG;
  ts_lbs : ds_lit_bufsize X = lbG;
  ts_inp : cs_input (ds_strm X) = arr_of_list inp;
  ts_ai : cs_avail_in (ds_strm X) < 2^31;
  ts_ao : cs_avail_out (ds_strm X) < 2^31 }.

Definition KBRK (Σ : rts RT) (c lz : Z) (X : deflate_state) : Prop := forall x1 x10 x11 x12 x13 x18 x21 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_BREAK Σ c (CK Σ) x1 x10 x11 x12 x13 x18 (wz lz) x21 x22 x25 x26 x27 X.

Lemma stoB_latch : forall Σ c (last : Z) (X6 : deflate_state),
  0 <= last <= 1 ->
  (last = 0 -> KBODY RT Σ0 L wsG hsG lbG flush rest0 lo r me ai0 j0 Σ c (CK Σ) X6) ->
  (last = 1 -> KBRK Σ c 0 X6) ->
  KLATCH RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ c (CK Σ) last X6.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ c last X6 RL KH KB. unfold KLATCH, KG. intros until m'. intros DI0.
  pose proof CTX as [LO _ TOP LOS _ _ _ _ _ _ _ _ _ _ _ _ _ _]. unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  unfold STB_LATCH.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    zstep. unfold KBRK, KG in KB. replace last with 1 in * by lia. eapply (KB eq_refl). exact DI0.
  - unfold KBODY, KG in KH. replace last with 0 in * by lia. eapply (KH eq_refl). exact DI0.
Qed.

Lemma len_pos : forall X, so_inv X -> ds_w_size X <= 32768 -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  sb_broke X flush (mbG wsG lbG) = false -> ds_strstart X - ds_block_start X <> 0 -> sb_hdr X <= cs_avail_out (ds_strm X) -> 0 < sb_len X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros X HV WS RAI NB NZ HH. pose proof (sb_len_range X ltac:(lia) HH) as (R1 & _). pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr.
  destruct (Z.eq_dec (sb_len X) 0) as [E0|]; [| lia]. exfalso.
  rewrite sb_broke_eq in NB. apply Bool.orb_false_elim in NB. destruct NB as [_ NB]. unfold sb_brk in NB. rewrite E0 in NB.
  replace (0 <? mbG wsG lbG) with true in NB by (symmetry; apply Z.ltb_lt; lia). change (0 =? 0) with true in NB. cbn [andb] in NB.
  rewrite (sb_left_eq X HV WS) in NB. rewrite wrap32_mod, Z.mod_small in NB by lia.
  apply Bool.orb_false_elim in NB. destruct NB as [NB12 NB3].
  apply Bool.negb_false_iff in NB3. apply Z.eqb_eq in NB3. lia.
Qed.

Lemma stoB_loop : forall (f : nat) Σ c (X : deflate_state),
  TS X -> c <= rt_credit RT Σ0 -> cs_avail_out (ds_strm X) + 1 <= Z.of_nat f ->
  Box (length (cs_out_rev (ds_strm (fst (deflate_stored_loop f X flush (mbG wsG lbG))))) <= length rest0)%nat ->
  (forall Σ', KBRK Σ' c (1 - snd (deflate_stored_loop f X flush (mbG wsG lbG))) (fst (deflate_stored_loop f X flush (mbG wsG lbG)))) ->
  KBODY RT Σ0 L wsG hsG lbG flush rest0 lo r me ai0 j0 Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  induction f as [|f IH]; intros Σ c X TSX HC FUEL RM KB.
  { exfalso. pose proof (se_ao _ (ts_ti _ TSX)). lia. }
  pose proof TSX as [TI WS LBS INP AI AO]. pose proof HFL as HFL'.
  pose proof TI as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr.
  rewrite WS in Vstr.
  rewrite sloop_S' in RM, KB.
  assert (RAO : 0 <= cs_avail_out (ds_strm X) < 2^31) by (clear - GRw GRh GRl GRwa GRha GRla Hao AO; lia).
  assert (RAI : 0 <= cs_avail_in (ds_strm X) < 2^31) by (clear - GRw GRh GRl GRwa GRha GRla Vai AI; lia).
  assert (RSTR : ds_strstart X <= 2 * wsG) by (clear - GRw GRh GRl GRwa GRha GRla Vstr; lia).
  unfold KBODY. apply (stoB_head RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ c (CK Σ) X Vbv RAO RAI Vbs ltac:(clear - GRw GRh GRl GRwa GRha GRla RSTR; lia)).
  {   intros Hbr. rewrite Hbr in KB. cbv iota in KB. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in KB. exact (KB Σ). }
  intros Hbr. rewrite Hbr in RM, KB.
  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)).
  { unfold sb_broke in Hbr. apply Bool.orb_false_elim in Hbr. destruct Hbr as [Hbr' _]. apply Z.ltb_ge in Hbr'. exact Hbr'. }
  destruct (so_trip_ok_TI X flush (mbG wsG lbG) TI ltac:(lia)) as [_ HT]. destruct (HT Hbr) as (EOK & COK & ROK & HVT). clear HT.
  pose proof (sb_left_eq X HV ltac:(lia)) as Eleft.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  pose proof (sb_lastv_range X flush) as Rlv.

  pose proof (emit1_facts X flush TI HH) as E4. cbv zeta in E4. destruct E4 as (S4 & I4 & P4 & PO4 & BV4 & BB4 & AO4 & TO4 & OL4 & Hhr).
  pose proof S4 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12). pose proof I4 as (B1 & B2 & B3 & B4 & B5).
  assert (HV4 : so_inv (st_emit1 X flush)) by (apply (so_inv_transport X _ HV S4 I4 TO4); rewrite BV4; lia).

  unfold so_copy_ok in COK. cbv zeta in COK. rewrite Eleft in COK.
  unfold so_rdo_ok in ROK. cbv zeta in ROK. rewrite Eleft in ROK. destruct ROK as [_ ROK].
  pose proof (copy_facts (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X) HV4 ltac:(lia) ltac:(rewrite A5, A6; reflexivity) ltac:(lia)) as C5. cbv zeta in C5.
  destruct C5 as (HV5 & I5 & P5 & PO5 & BV5 & BB5 & AO5 & OL5 & Hn2 & Hz & Hnz & Hbs5 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
  pose proof I5 as (D1 & D2 & D3 & D4 & D5).
  assert (ETRIP : st_trip X flush = st_rdo (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X)))
                                          (snd (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X)))).
  { unfold st_trip. rewrite Eleft. reflexivity. }

  assert (OLR : (length (cs_out_rev (ds_strm (st_trip X flush))) <= length rest0)%nat).
  { pose proof (unbox _ RM) as R. destruct (sb_lastv X flush =? 0); [| cbv iota in R; rewrite P.Zg_sto_ole.fst_pr in R; exact R].
    cbv iota in R. eapply Nat.le_trans; [apply P.Zg_sto_ole.ole_loop| exact R]. }
  rewrite ETRIP in OLR.
  assert (OLc : (length (cs_out_rev (ds_strm (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))))) <= length rest0)%nat)
    by (eapply Nat.le_trans; [apply P.Zg_sto_ole.ole_rdo| exact OLR]).
  assert (OLe : (length (cs_out_rev (ds_strm (st_emit1 X flush))) <= length rest0)%nat)
    by (eapply Nat.le_trans; [apply P.Zg_sto_ole.ole_copy| exact OLc]).

  destruct EOK as (BI0 & RP1 & FPOK). rewrite LBS in BI0, RP1, FPOK. try rewrite (Z.mul_comm lbG 4) in BI0. try rewrite (Z.mul_comm lbG 4) in RP1. try rewrite (Z.mul_comm lbG 4) in FPOK.
  unfold KTSB1, KG. intros F fc. intros until m'. intros DI0. apply evt_done.
  apply (call_tsbB Σ c X STB_TSB1_RA _ _ _ _ _ _ _ F fc _ _ _ _ _ _ _ _ _ _ _ m' None 0 (sb_lastv X flush) ltac:(unfold STB_TSB1_RA; lia) eq_refl BI0 (proj2 RP1)
           ltac:(intros C; exfalso; apply C; reflexivity) I ltac:(lia) Rlv DI0).
  intros Σ1 F1 fc1 u0 u1 u2 v0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1 DI1. apply CK_evt.
  assert (HX1 : exists X1, X1 = tr_stored_block X None 0 (sb_lastv X flush)) by (eexists; reflexivity). destruct HX1 as [X1 EX1].
  rewrite <- EX1 in DI1, RP1, FPOK.
  (* 1.4: stoB_emit no longer uses RBS / RSTR (the 1.3.1 `sext.w s4,s6` rewrite needed them) *)
  apply (stoB_emit RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ1 c (CK Σ1) X X1 RAI HH EX1 RP1); [| exact DI1].

  assert (HX2 : exists X2, X2 = sb_patch X1 (sb_len X)) by (eexists; reflexivity). destruct HX2 as [X2 EX2]. rewrite <- EX2 in FPOK.
  pose proof (sb_keep X None 0 (sb_lastv X flush)) as KK. cbv zeta in KK. rewrite <- EX1 in KK. destruct KK as (K1s & K1w & K1ws & K1hs & K1lbs & K1bs & K1str).
  pose proof (sb_patch_keep X1 (sb_len X)) as KK. cbv zeta in KK. rewrite <- EX2 in KK. destruct KK as (K2s & K2w & K2ws & K2hs & K2lbs & K2bs & K2str & K2p & K2wr & K2bv).
  assert (EF : st_emit1 X flush = flush_pending X2) by (unfold st_emit1; rewrite <- EX1, <- EX2; reflexivity).
  assert (FP2 : fp_ok X2) by (apply (@fp_ok_of_so wsG hsG lbG); [rewrite K2lbs, K1lbs; exact LBS| exact FPOK]).
  unfold KFP1, KG. intros x11 x12 x13 F2 fc2 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 m2 DI2. rewrite <- ?EX2, <- ?EX1 in DI2. apply evt_done.
  apply (call_fpB Σ1 c X2 STB_FP1_RA _ _ _ _ _ _ _ F2 fc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ m2 ltac:(unfold STB_FP1_RA; lia) eq_refl FP2
           ltac:(rewrite K2lbs, K1lbs; exact LBS) ltac:(rewrite K2s, K1s; exact RAO) ltac:(rewrite <- EF; exact OLe) HC DI2).
  intros Σ3 F3 fc3 w0 w1 w2 v3 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 m3 DI3. apply CK_evt. rewrite <- EF in DI3.

  assert (RAO4 : 0 <= cs_avail_out (ds_strm (st_emit1 X flush)) < 2^31) by (rewrite AO4; clear - GRw GRh GRl GRwa GRha GRla RAO HH Hhr; lia).
  assert (RN1 : ds_strstart X - ds_block_start X <> 0 -> lc_len (ds_strstart X - ds_block_start X) (sb_len X) <= cs_avail_out (ds_strm (st_emit1 X flush))).
  { intros NL. destruct (COK NL) as (_ & _ & Hn1 & _). exact Hn1. }

  pose proof (trip_facts X flush TI ltac:(lia) HH) as T. cbv zeta in T. destruct T as (TI' & S' & BS' & IN' & AN' & AI' & AO' & OLAO' & BV').
  pose proof S' as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred in W4. dsred in W2. dsred in W11.
  assert (KLT : forall Σ4, KLATCH RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ4 c (CK Σ4) (sb_lastv X flush) (st_trip X flush)).
  { intros Σ4. apply (stoB_latch Σ4 c (sb_lastv X flush) (st_trip X flush) Rlv).
    -
      intros Hl0. rewrite Hl0 in RM, KB. change (0 =? 0) with true in RM, KB. cbv iota in RM, KB.
      assert (TS' : TS (st_trip X flush)).
      { constructor; [exact TI'| rewrite W4; exact WS| rewrite W2; exact LBS| rewrite IN'; exact INP| clear - GRw GRh GRl GRwa GRha GRla AI AI'; lia| clear - GRw GRh GRl GRwa GRha GRla AO AO'; lia]. }
      exact (IH Σ4 c (st_trip X flush) TS' HC ltac:(clear - GRw GRh GRl GRwa GRha GRla FUEL AO'; lia) RM KB).
    -
      intros Hl1. rewrite Hl1 in KB. change (1 =? 0) with false in KB. cbv iota in KB. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in KB. change (1 - 1) with 0 in KB. exact (KB Σ4). }
  rewrite ETRIP in KLT.

  assert (KRD : forall Σ4, KRDOQ RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ4 c (CK Σ4) (sb_lastv X flush)
                                 (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X)))
                                 (snd (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X)))).
  { revert HV5 I5 P5 PO5 BV5 BB5 AO5 OL5 Hn2 Hz Hnz Hbs5 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 D1 D2 D3 D4 D5 ROK OLR OLc KLT.
    generalize (snd (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))) as n2.
    generalize (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))) as X5.
    intros X5 n2 HV5 I5 P5 PO5 BV5 BB5 AO5 OL5 Hn2 Hz Hnz Hbs5 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 D1 D2 D3 D4 D5 ROK OLR OLc KLT Σ4.
    pose proof (vi_wrap _ HV5) as Vwr5. pose proof (vi_ad _ HV5) as Vad5. pose proof (vi_ni _ HV5) as Vni5. pose proof (vi_inlen _ HV5) as Vinl5.
    pose proof (vi_ti _ HV5) as Vti5. pose proof (vi_ai _ HV5) as Vai5. pose proof (vi_to _ HV5) as Vto5.
    rewrite D3, B3, INP, arr_len_of_list in Vinl5.
    assert (INP5 : cs_input (ds_strm X5) = arr_of_list inp) by (rewrite D3, B3; exact INP).
    assert (RAI5 : 0 <= cs_avail_in (ds_strm X5) < 2^31) by (rewrite D1, B1; clear - GRw GRh GRl GRwa GRha GRla RAI; lia).
    assert (RAO5 : 0 <= cs_avail_out (ds_strm X5) < 2^31).
    { rewrite AO5. destruct (Z.eq_dec (ds_strstart X - ds_block_start X) 0) as [E0|E0].
      - rewrite (Hz E0). clear - GRw GRh GRl GRwa GRha GRla RAO4. lia.
      - destruct (Hnz E0) as [En2 _]. pose proof (RN1 E0) as Hn1. clear - GRw GRh GRl GRwa GRha GRla RAO4 En2 Hn1 Hn2 RL1. lia. }
    unfold KRDOQ. apply (stoB_rdoq RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ4 c (CK Σ4) X5 n2 (sb_lastv X flush) ltac:(clear - GRw GRh GRl GRwa GRha GRla Hn2 RL1 RL2; lia)).
    -   intros En. rewrite En, st_rdo_0 in KLT. exact (KLT Σ4).
    -
      intros NZ. pose proof (ROK NZ) as (RNa & RNb).
      assert (KL6 : (length (cs_out_rev (ds_strm X5)) + Z.to_nat n2 <= length rest0)%nat).
      { clear - GRw GRh GRl GRwa GRha GRla OLR RNa. rewrite (st_rdo_setB X5 n2) in OLR by exact RNa. dsred in OLR. rewrite rdoB_out, rev_append_rev, length_app, length_rev in OLR.
        unfold rb_bytes in OLR. rewrite P.Z_dkit.arr_slice_length' in OLR. lia. }
      unfold KRB1, KG. intros g13 g20 g22 F4 fc4 q5 q6 q7 q14 q15 q16 q17 q28 q29 q30 q31 m4 DI4. apply evt_done.
      apply (call_rboB Σ4 c X5 STB_RB1_RA _ _ _ _ _ _ _ F4 fc4 _ _ _ _ _ _ _ _ _ _ _ _ m4 n2 ltac:(unfold STB_RB1_RA; lia) eq_refl RNa (proj2 RAI5) KL6
               Vwr5 ltac:(intros W2'; apply Vad5; lia) ltac:(intros W1'; apply Vad5; lia) Vni5 ltac:(unfold zlength; exact Vinl5) Vti5 INP5 DI4).
      intros Σ5 F5 fc5 p0 p1 p2 e1 e2 e3 e4 e5 e6 e7 p3 p4 p5 p6 m5 DI5. apply CK_evt.
      apply (stoB_cnt2 RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ5 c (CK Σ5) X5 n2 (sb_lastv X flush) ltac:(clear - GRw GRh GRl GRwa GRha GRla Hn2 RL1 RL2; lia) RAO5
               ltac:(intros _; exact (KLT Σ5)) ltac:(intros _; clear - GRw GRh GRl GRwa GRha GRla RNa RNb; lia) _ _ _ _ _ _ _ NZ). exact DI5. }
  apply (stoB_disp RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ3 c (CK Σ3) (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X) (sb_lastv X flush)
           ltac:(rewrite A5, A6; exact Vbs) ltac:(rewrite A5; exact RSTR) ltac:(rewrite A5, A6; reflexivity) ltac:(lia) RN1); [| | exact DI3].
  -
    intros L0. rewrite (st_copy_z _ _ _ L0) in KRD. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in KRD. exact (KRD Σ3).
  -
    intros NZ. destruct (COK NZ) as (Hbs0 & Hbsn & Hn1 & Hto4).
    pose proof (len_pos X HV ltac:(lia) RAI Hbr NZ HH) as LP.
    assert (NP : 0 < lc_len (ds_strstart X - ds_block_start X) (sb_len X)) by (unfold lc_len; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia).
    rewrite (st_copy_nz _ _ _ NZ) in KRD. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in KRD.
    assert (KLn : (length (cs_out_rev (ds_strm (st_emit1 X flush))) + Z.to_nat (lc_len (ds_strstart X - ds_block_start X) (sb_len X)) <= length rest0)%nat).
    { clear - GRw GRh GRl GRwa GRha GRla OL5 OLc Hnz NZ NP Hn2. destruct (Hnz NZ) as [En2 _]. lia. }
    unfold KMC1, KG. intros g13 F4 fc4 q5 q6 q7 q14 q15 q16 q17 q28 q29 q30 q31 m4 DI4. apply evt_done.
    rewrite A4, WS in Hbsn.
    apply (call_mcoB Σ3 c (st_emit1 X flush) STB_MC1_RA _ _ _ _ _ _ _ F4 fc4 _ _ _ _ _ _ _ _ _ _ _ _ m4 (ds_block_start (st_emit1 X flush)) (lc_len (ds_strstart X - ds_block_start X) (sb_len X))
             ltac:(unfold STB_MC1_RA; lia) eq_refl NP Hbs0 ltac:(clear - GRw GRh GRl GRwa GRha GRla Hbsn; lia) KLn DI4).
    intros F5 fc5 p0 p1 p2 v5 e1 e2 e3 e4 e5 e6 e7 p3 p4 p5 p6 m5 DI5. apply CK_evt.
    apply (stoB_cnt1 RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ3 c (CK Σ3) (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X) (sb_lastv X flush)
             ltac:(rewrite A5, A6; exact Vbs) ltac:(rewrite A5; exact RSTR) ltac:(rewrite A5, A6; reflexivity) ltac:(lia) RAO4 RN1 ltac:(intros _; exact (KRD Σ3)) _ _ _ _ _ NZ). exact DI5.
Qed.

Lemma sinv_icpt_win : forall Σ c X m m2 (src : arr) (doff soff n : Z),
  DI Σ c X m -> 0 <= doff -> 0 <= n -> doff + n <= (2 * wsG) ->
  rt_after RT Σ (bv_unsigned (r_sp r) + -240) lo m m2 ->
  rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) (dl_Aw L + doff) n m m2 ->
  bytes_at bosegs m2 (dl_Aw L + doff) (zb8 (arr_slice src soff n)) ->
  DI Σ c (set_window X (arr_upd (ds_window X) doff (arr_slice src soff n))) m2.
Proof.
  intros Σ c X m m2 src doff soff n DI0 D0 N0 DN (ART2 & MI2 & WM2 & STK2) PRES2 BS2.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL' CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as ([ZS ST] & DOUT & ROOMX & FR & ENV & PR & WM0 & ZSM). pose proof ZSM as (LVe & FRe & SPe & CRe).
  pose proof ENV as [HA MI STK LOWf TOPf ALf SP0f LVf HOME ZSH FRSf LB].
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'. unfold zlength in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0 & _ & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ)) by (apply LVf; do 3 right; left; reflexivity).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (LBZ : Z.of_nat (length (zb8 (arr_slice src soff n))) = n) by (rewrite zb8_length, P.Z_dkit.arr_slice_length'; lia).
  assert (PRESW : rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) [(dl_Aw L + doff, dl_Aw L + doff + n)] m m2).
  { intros a Ha Ho. apply (PRES2 a Ha). cbn [outside] in Ho. clear - Ho. lia. }
  assert (ZSS : za_same RT Σ Σ 0) by (unfold za_same; repeat split; first [lia | exact (fun _ h => h)]).
  destruct (sinv_call_rt RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ Σ c 0 X m m2 [(dl_Aw L + doff, dl_Aw L + doff + n)] DI0 (conj ART2 (conj MI2 (conj WM2 STK2))) ZSS PRESW) as (FR2 & ENV2 & PR2 & WMt & ZS2).
  { intros x Hx. unfold deflA_W, slow_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & _ & H4 & _). clear - H4 D0 DN. split; [lia| exact I]. }
  { intros x Hx. cbn [outside]. clear - Hx Bw D0 DN N0 LO. split; [lia| exact I]. }
  rewrite Z.add_0_r in ZS2.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) x /\ ~ (dl_Aw L + doff <= x < dl_Aw L + doff + n)) (bv_unsigned a) -> m2 a = m a)
    by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
  split; [| split; [| split; [| split; [exact FR2| split; [exact ENV2| split; [exact PR2| split; [exact WMt| exact ZS2]]]]]]].
  - split.
    + destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS). exists zp1, zp2, zp3, zresv. dsred.
      pose proof (lag_Sw _ _ _ _ _ LAY) as S1. unfold apart in S1. clear - ZS PW HOME S1 D0 DN N0 RS0 RS1.
      apply (rw_cells_agree bosegs m m2 _ _ ZS). apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| unfold zs_call_cells, zs_priv_cells; cbn [cells_size csize Nat.add app]; lia|].
      intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
      split; [home_ac| lia].
    + pose proof (stg_win _ _ _ _ _ _ _ _ _ ST) as Gwin. unfold dwinGs in Gwin. pose proof (lnag_win _ (stg_lens _ _ _ _ _ _ _ _ _ ST)) as LW.
      assert (AGs : agree_iv (dl_As L) (dl_As L + 5968) m m2).
      { pose proof (lag_sw _ _ _ _ _ LAY) as S1. unfold apart in S1. clear - PW INs S1 D0 DN N0 Rs0 Rs1. apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia|]. intros x Hx.
        split; [right; right; left; exists (dl_As L), 5968; split; [exact INs| lia]| lia]. }
      assert (AGp : agree_iv (dl_Ap L) (dl_Ap L + 2 * wsG) m m2).
      { pose proof (lag_wp _ _ _ _ _ LAY) as S1. unfold apart in S1. clear - PW LVf S1 D0 DN N0 Rp0 Rp1. apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia|]. intros x Hx.
        split; [right; right; left; exists (dl_Ap L), (2 * wsG); split; [apply LVf; do 2 right; left; reflexivity| lia]| lia]. }
      assert (AGh : agree_iv (dl_Ah L) (dl_Ah L + 2 * hsG) m m2).
      { pose proof (lag_wh _ _ _ _ _ LAY) as S1. unfold apart in S1. clear - PW LVf S1 D0 DN N0 Rh0 Rh1. apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia|]. intros x Hx.
        split; [right; right; left; exists (dl_Ah L), (2 * hsG); split; [apply LVf; right; left; reflexivity| lia]| lia]. }
      assert (AGb : agree_iv (dl_Ab L) (dl_Ab L + 4 * lbG) m m2).
      { pose proof (lag_wb _ _ _ _ _ LAY) as S1. unfold apart in S1. clear - PW LVf S1 D0 DN N0 Rb0 Rb1. apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia|]. intros x Hx.
        split; [right; right; left; exists (dl_Ab L), (4 * lbG); split; [apply LVf; left; reflexivity| lia]| lia]. }
      pose proof (Z_fwA.win_splice RT Σ m m2 L (av8 (ds_window X) (2 * wsG)) (bv_unsigned (r_sp r) + -240) doff n (zb8 (arr_slice src soff n)) Gwin (av8_zlength (ds_window X) (2 * wsG) ltac:(lia))
                    D0 N0 DN Rw0 Rw1 PRES2 INw BS2 LBZ WM2) as WIN2.
      unfold zb8 in WIN2. rewrite (P.Z_tr_kit.av8_blit' (ds_window X) src (2 * wsG) doff soff n) in WIN2 by (first [lia| geo_facts; lia]). rewrite RefDeflStored1.arr_blit_upd in WIN2.
      exact (Z_fwA.DST_rewindow m m2 L X _ ST AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_upd; reflexivity)).
  - dsred. pose proof (unbox _ ROOMX) as RM. pose proof (outv_length rest0 (ds_strm X) RM) as OL.
    unfold dout in DOUT |- *. destruct OUC as [E|(p & pk & INp & P1 & P2)].
    { apply (u8arr_agree bosegs m m2 _ _ DOUT). rewrite OL, E. intros a Ha. cbn in Ha. lia. }
    apply (pres_u8arr Σ m m2 _ _ _ _ PRESW DOUT); [lia| rewrite OL; lia|].
    intros x Hx. rewrite OL in Hx. pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as Q1. unfold apart in Q1.
    split; [right; right; left; exists p, pk; rewrite LVe; split; [exact INp| lia]| cbn [outside]; clear - Hx Q1 IOo D0 DN N0; lia].
  - dsred. exact ROOMX.
Qed.

(* gzio (the deflate input widening): the copy into the window from any checked source, a live chunk or the client's
   stack at or above sp (the stack input case) *)
Lemma call_mcwcB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (src : arr) (s doff soff n : Z),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  0 <= doff -> 0 <= n -> doff + n <= (2 * wsG) ->
  0 <= s <= 2^47 -> checked_src RT Σ m fbw lo s n ->
  (dl_Aw L + doff + n <= s \/ s + n <= dl_Aw L + doff) ->
  DI Σ c X m ->
  bytes_at bosegs m s (zb8 (arr_slice src soff n)) ->
  (forall (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ c (set_window X (arr_upd (ds_window X) doff (arr_slice src soff n))) m' ->
     cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) v b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
                                         (wz (dl_Aw L + doff)) (wz s) (wz n) a3 a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz e_asan_memcpy) fc None m (seg_rom bosegs)))) POST.
Proof.
  intros until n. intros RA0 RA2 D0 N0 DN Rs CHK DISJ DI0 SRC K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL' CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as ([ZS ST] & DOUT & ROOMX & FR & ENV & PR & WM0 & ZSM). pose proof ZSM as (LVe & FRe & SPe & CRe).
  pose proof ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof BEL as BEL'. below_openAG BEL'. unfold zlength in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (_ & (Rw0 & _ & Rw1) & _).
  assert (LBZ : Z.of_nat (length (zb8 (arr_slice src soff n))) = n) by (rewrite zb8_length, P.Z_dkit.arr_slice_length'; lia).
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ)) by (apply LVf; do 3 right; left; reflexivity).
  apply (MCPY Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (dl_Aw L + doff)) (wz s) (wz n) a3 a4 a5 a6 a7
             (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6 F fc m (dl_Aw L + doff) s (zb8 (arr_slice src soff n)) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - clear - Rw0 D0 DN N0 Bw LO TOP. lia.
  - exact Rs.
  - rewrite LBZ. first [lia| geo_facts; lia].
  - exact SRC.
  - rewrite LBZ. exact CHK.
  - rewrite LBZ. exact (checked_dst_live RT AF Σ m fbw (dl_Aw L) (2 * wsG) (dl_Aw L + doff) n HA INw ltac:(lia) ltac:(lia) N0).
  - rewrite LBZ. exact DISJ.
  - exact HA.
  - exact MI.
  - unfold call_ok. rewrite EU. split; [exact STK|]. split; [exact LOWf|]. clear - LO TOPf ALf. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia| exact ALf].
  - exact Hc.
  - intros c2 Hc2. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & RA2' & PRES2 & BS2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU in RA2', PRES2. rewrite LBZ in PRES2. rewrite (ret_pc_even ra) in Hc2' by lia.
    apply (K F2 fc u0 u1 u2 (wz (dl_Aw L + doff)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m2); [| exact Hc2'| exact Hk].
    exact (sinv_icpt_win Σ c X m m2 src doff soff n DI0 D0 N0 DN RA2' PRES2 BS2).
Qed.

Lemma call_mcwB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (src : arr) (s p pk doff soff n : Z),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  0 <= doff -> 0 <= n -> doff + n <= (2 * wsG) ->
  In (p, pk) (rt_live RT Σ) -> p <= s -> s + n <= p + pk ->
  (dl_Aw L + doff + n <= s \/ s + n <= dl_Aw L + doff) ->
  DI Σ c X m ->
  bytes_at bosegs m s (zb8 (arr_slice src soff n)) ->
  (forall (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ c (set_window X (arr_upd (ds_window X) doff (arr_slice src soff n))) m' ->
     cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) v b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
                                         (wz (dl_Aw L + doff)) (wz s) (wz n) a3 a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz e_asan_memcpy) fc None m (seg_rom bosegs)))) POST.
Proof.
  intros until n. intros RA0 RA2 D0 N0 DN INp Ps Sn DISJ DI0 SRC K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL' CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as ([ZS ST] & DOUT & ROOMX & FR & ENV & PR & WM0 & ZSM). pose proof ZSM as (LVe & FRe & SPe & CRe).
  pose proof ENV as [HA MI STK LOWf TOPf ALf SP0f LVf HOME ZSH FRSf LB].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof BEL as BEL'. below_openAG BEL'. unfold zlength in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (_ & (Rw0 & _ & Rw1) & _).
  assert (LBZ : Z.of_nat (length (zb8 (arr_slice src soff n))) = n) by (rewrite zb8_length, P.Z_dkit.arr_slice_length'; lia).
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ)) by (apply LVf; do 3 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m p pk HA INp) as (Rp1 & Rp2 & Rp3).
  apply (MCPY Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (dl_Aw L + doff)) (wz s) (wz n) a3 a4 a5 a6 a7
             (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6 F fc m (dl_Aw L + doff) s (zb8 (arr_slice src soff n)) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - clear - Rw0 D0 DN N0 Bw LO TOP. lia.
  - clear - Rp1 Rp2 Ps Sn N0 LOWf LO TOP. lia.
  - rewrite LBZ. first [lia| geo_facts; lia].
  - exact SRC.
  - rewrite LBZ. exact (checked_src_live RT AF Σ m fbw lo p pk s n HA INp Ps Sn LOWf).
  - rewrite LBZ. exact (checked_dst_live RT AF Σ m fbw (dl_Aw L) (2 * wsG) (dl_Aw L + doff) n HA INw ltac:(lia) ltac:(lia) N0).
  - rewrite LBZ. exact DISJ.
  - exact HA.
  - exact MI.
  - unfold call_ok. rewrite EU. split; [exact STK|]. split; [exact LOWf|]. clear - LO TOPf ALf. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia| exact ALf].
  - exact Hc.
  - intros c2 Hc2. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & RA2' & PRES2 & BS2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU in RA2', PRES2. rewrite LBZ in PRES2. rewrite (ret_pc_even ra) in Hc2' by lia.
    apply (K F2 fc u0 u1 u2 (wz (dl_Aw L + doff)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m2); [| exact Hc2'| exact Hk].
    exact (sinv_icpt_win Σ c X m m2 src doff soff n DI0 D0 N0 DN RA2' PRES2 BS2).
Qed.

Lemma out_rev_read_buf_win : forall X off more, cs_out_rev (ds_strm (fst (read_buf X (RB_window off) more))) = cs_out_rev (ds_strm X).
Proof.
  intros X off more. unfold read_buf. destruct (_ =? 0); [reflexivity|]. dsred.
  destruct (ds_wrap X =? 1); [| destruct (ds_wrap X =? 2)]; dsred; reflexivity.
Qed.

Lemma call_rbwB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (off more : Z),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  0 <= off -> 0 <= more < 2^31 -> off + more <= (2 * wsG) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 2 -> 0 <= cs_adler (ds_strm X) < 2^64) -> (ds_wrap X = 1 -> 0 <= cs_adler (ds_strm X) < 2^64) ->
  0 <= cs_next_in (ds_strm X) -> 0 <= cs_avail_in (ds_strm X) < 2^31 -> cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp -> 0 <= cs_total_in (ds_strm X) < 2^64 ->
  cs_input (ds_strm X) = arr_of_list inp ->
  DI Σ c X m ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ' c (fst (read_buf X (RB_window off) more)) m' ->
     cps bosegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) v b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
                                         (wz (dl_S L)) (wz (dl_Aw L + off)) (wz more) a3 a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz ZB_READ_BUF) fc None m (seg_rom bosegs)))) POST.
Proof.
  intros until more. intros RA0 RA2 OFF RM OM RWR W2 RAD RNI RAI INL RTI TIE1 DI0 K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL' CR TP].
  unfold ZA_STO_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZSM). pose proof ZSM as (LVe & FRe & SPe & CRe).
  pose proof ENV as [HA MI STK LOWf TOPf ALf SP0f LVf HOME ZSH FRSf LB].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (_ & (Rw0 & _ & Rw1) & _).
  apply (RBW Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (dl_S L)) (wz (dl_Aw L + off)) (wz more) a3 a4 a5 a6 a7
             (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6 F fc m L wsG hsG lbG X inp (Z.of_nat (length rest0)) lo off more
             FDO MST eq_refl eq_refl eq_refl TP).
  - exact DR.
  - exact (sto_dinB RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - split; [exact TIE1| exact TIE].
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZB_RB_STACK, RT_STACK. lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - first [exact IO| eapply dio_sepAG_lower; [| exact IO]; first [rewrite EU; lia| lia]].
  - destruct INC as [E|[INc|INk]]; [left; exact E| right; left; rewrite LVe; exact INc|].
    right; right. apply (in_stk_lower RT Σ (bv_unsigned (r_sp r))); [rewrite EU; lia| exact (in_stk_same RT Σ0 Σ c _ _ _ ZSM INk)].
  - exact OFF.
  - exact RM.
  - exact OM.
  - exact RWR.
  - exact W2.
  - exact RAD.
  - exact RNI.
  - exact RAI.
  - exact INL.
  - exact RTI.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & POSTK) & Hc1'). clear Hc1.
    destruct POSTK as (-> & DR1 & DIN1).
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even ra) in Hc1' by lia.
    apply (K Σ' F1 fc1 u0 u1 u2 (wz (snd (read_buf X (RB_window off) more))) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1); [| exact Hc1'| exact Hk].
    assert (HWo : forall x, outside (deflA_W L wsG hsG lbG rest0 lo r) x -> outside (rbw_W L wsG hsG lbG lo (bv_unsigned (r_sp r) + -240)) x).
    { intros x Hx. unfold deflA_W, slow_W in Hx. unfold rbw_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _ & H4 & _).
      refine (conj _ (conj H2 (conj H4 I))). clear - H1. lia. }
    assert (HWf : forall x, bv_unsigned (r_sp r) + -240 <= x < bv_unsigned (r_sp r) -> outside (rbw_W L wsG hsG lbG lo (bv_unsigned (r_sp r) + -240)) x).
    { intros x Hx. unfold rbw_W. cbn [outside]. clear - Hx LO BS Bw. repeat split; lia. }
    replace c with (c + 0) by lia.
    apply (sinv_call RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ Σ' c 0 X m m1 _ (rbw_W L wsG hsG lbG lo (bv_unsigned (r_sp r) + -240)) DI0 RA ZS' PRES HWo HWf DR1).
    + assert (EO : outv rest0 (ds_strm (fst (read_buf X (RB_window off) more))) = outv rest0 (ds_strm X)) by (unfold outv; rewrite out_rev_read_buf_win; reflexivity).
      unfold dout in DOUT |- *. rewrite EO.
      pose proof (unbox _ ROOMX) as RMX. pose proof (outv_length rest0 (ds_strm X) RMX) as OL.
      assert (PRESW : rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -240) (rbw_W L wsG hsG lbG lo (bv_unsigned (r_sp r) + -240)) m m1) by exact PRES.
      destruct OUC as [E|(p & pk & INp & P1 & P2)].
      { apply (u8arr_agree bosegs m m1 _ _ DOUT). rewrite OL, E. intros a Ha. cbn in Ha. lia. }
      apply (pres_u8arr Σ m m1 _ _ _ _ PRESW DOUT); [lia| rewrite OL; lia|].
      intros x Hx. rewrite OL in Hx. pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as Q1. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as Q2. unfold apart in Q1, Q2.
      split; [right; right; left; exists p, pk; rewrite LVe; split; [exact INp| lia]| unfold rbw_W; cbn [outside]; clear - Hx Q1 Q2 IOo LO TOP; lia].
    + apply box. rewrite out_rev_read_buf_win. exact (unbox _ ROOMX).
Qed.

Lemma call_mcwwB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (n : Z),
  0 <= ra < 2^64 -> ra mod 2 = 0 -> 0 <= n <= wsG ->
  DI Σ c X m ->
  (forall (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ c (set_window X (arr_upd (ds_window X) 0 (arr_slice (ds_window X) wsG n))) m' ->
     cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) v b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
                                         (wz (dl_Aw L)) (wz (dl_Aw L + wsG)) (wz n) a3 a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz e_asan_memcpy) fc None m (seg_rom bosegs)))) POST.
Proof.
  intros until n. intros RA0 RA2 RN DI0 K.
  pose proof DI0 as ([ZS ST] & _ & _ & _ & ENV & _). pose proof ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ)) by (apply LVf; do 3 right; left; reflexivity).
  pose proof (stg_win _ _ _ _ _ _ _ _ _ ST) as Gwin. unfold dwinGs in Gwin.
  pose proof (u8arr_sub_bytes bosegs m (dl_Aw L) _ (Z.to_nat wsG) (Z.to_nat n) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia. fold (zb8 (arr_slice (ds_window X) wsG n)) in SRC.
  replace (wz (dl_Aw L)) with (wz (dl_Aw L + 0)) by (f_equal; lia).
  apply (call_mcwB Σ c X ra x18 x20 x21 x22 x25 x26 x27 F fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m
           (ds_window X) (dl_Aw L + wsG) (dl_Aw L) (2 * wsG) 0 wsG n RA0 RA2 ltac:(lia) ltac:(lia) ltac:(lia) INw ltac:(lia) ltac:(lia) ltac:(lia) DI0 SRC).
  intros F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI'. exact (K F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI').
Qed.

Lemma call_mcwiB : forall Σ c X (ra : Z) (x18 x20 x21 x22 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (doff i n : Z),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  0 <= doff -> 0 < n -> doff + n <= (2 * wsG) -> 0 <= i -> i + n <= zlength inp ->
  DI Σ c X m ->
  (forall (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ c (set_window X (arr_upd (ds_window X) doff (arr_slice (arr_of_list inp) i n))) m' ->
     cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L)) (wz (dl_As L + 152)) v b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21
                                            x22 (wz SHB) x25 x26 x20 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L + 152))
                                         (wz (dl_Aw L + doff)) (wz (dl_NI L + i)) (wz n) a3 a4 a5 a6 a7
                                         (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x27 x21 x22 (wz SHB) x25 x26 x20 t3 t4 t5 t6)
                                    F (wz e_asan_memcpy) fc None m (seg_rom bosegs)))) POST.
Proof.
  intros until n. intros RA0 RA2 D0 NP DN I0 IN DI0 K.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL' CR TP].
  pose proof DI0 as ([ZS ST] & _ & _ & _ & ENV & PR & _ & ZSM). pose proof ZSM as (LVe & FRe & SPe & VSe & CRe).
  pose proof (sto_dinB RT Σ0 L flush inp rest0 lo r me CTX m PR) as DINm.
  pose proof (din_bytesB m L inp i n DINm I0 ltac:(lia) IN) as SRC.
  assert (NE : inp <> []) by (intros E; rewrite E in IN; unfold zlength in IN; cbn [length Z.of_nat] in IN; lia).
  pose proof ENV as [HA _ _ LOWf _ _ _ _ _ _ _ _].
  assert (NPi : 0 < zlength inp)
    by (unfold zlength; destruct (length inp) eqn:EL; [apply length_zero_iff_nil in EL; congruence| lia]).
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO NPi) as IOF. destruct IOF as [NI0 _ _ _ _ SEP _ _ _ _ _ _ _ _ _ _ _]. unfold apart in SEP.
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; unfold ZA_STO_STACK, RT_STACK, USTACK_TOP in *; lia).
  (* gzio: the input is a live chunk, or on the client's stack at or above sp (the deflate input widening) *)
  assert (CHK : checked_src RT Σ m fbw lo (dl_NI L + i) n).
  { destruct INC as [E|[(p & pk & INp & P1 & P2)|(K1 & K2 & K3)]]; [exact (False_ind _ (NE E))| |].
    - rewrite <- LVe in INp. exact (checked_src_live RT AF Σ m fbw lo p pk (dl_NI L + i) n HA INp ltac:(lia) ltac:(unfold zlength in *; lia) LOWf).
    - unfold ZA_STO_STACK, RT_STACK in LO. apply checked_src_stk; [lia| unfold zlength in *; lia| rewrite EU; lia|].
      apply (acc_sub bosegs m (dl_NI L) (zlength inp) _ n (K3 Σ m HA VSe SPe)); unfold zlength in *; lia. }
  apply (call_mcwcB Σ c X ra x18 x20 x21 x22 x25 x26 x27 F fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m
           (arr_of_list inp) (dl_NI L + i) doff i n RA0 RA2 D0 ltac:(lia) DN ltac:(unfold zlength in *; lia) CHK ltac:(clear - SEP D0 NP DN I0 IN; lia) DI0 SRC).
  intros F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI'. exact (K F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI').
Qed.

End LOOP.
Arguments KBRK : clear implicits.
