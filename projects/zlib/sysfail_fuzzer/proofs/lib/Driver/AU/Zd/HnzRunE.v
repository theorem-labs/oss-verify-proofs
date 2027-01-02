(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout ZSLayout SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZsPtrsZin0S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_ckitF ZdLiftKit2A ZdDeflW4RunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtFrameFk6a FrameA DeflPremA DeflBlkApiF6aE DeflKitA6aE DeflKitF6aE DeflApiF6aE TreesApiF6aE.
Local Open Scope Z_scope.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Local Notation wz := (Z_to_bv 64).
Local Notation K := ZcDeflStmtA.DEFL_STACK_A.
Section Run.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Lemma hnz_evt_of_erun : forall (safe : GzHeader.gz_header -> deflate_state -> Z -> Prop)
  L RNG st LB m S p zp ds flush gzh FR fc
  (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  DeflApiF6aE.deflate_run6agFE (fx := OP.mkFP FR fc) heap ZdLiftKit2A.ROMA K safe ->
  BtFrameFk6a.stack_malloc_run6aPFk (fx := OP.mkFP FR fc) heap 1 -> FrameA.fake_release_a heap ->
  DeflKitA6aE.DKHA ZdLiftKit2A.ROMA m S p zp ds flush ra (bv_unsigned sp) K 0 ->
  DeflKitF6aE.DKF RNG K S (bv_unsigned sp) p zp ds ->
  DeflApiF6aE.DPTRSA S p (ZsPtrsZin0S.zin0 zp) -> cs_avail_in (ds_strm ds) = 0 ->
  ZSLayout.zp_msg zp (MSG_ERR Z_STREAM_ERROR) = DeflApiF6aE.ZMSG_SE_A ->
  ZSLayout.zp_msg zp (MSG_ERR Z_BUF_ERROR) = DeflApiF6aE.ZMSG_BE_A ->
  TreesApiF6aE.trees_tab_shz m -> DeflPremA.dcfg_okA m -> ShadowWrA.stk_shw psegsAUS m (bv_unsigned sp) K ->
  heap L RNG st LB m -> AFake_iface.afake_rng L RNG -> tp = wz RATP_A ->
  ATOP + 4096 + K <= bv_unsigned sp -> bv_unsigned sp <= ABase.al_top L ->
  DeflBlkApiF6aE.lz_apart_fake L LB S p zp ds -> DeflBlkApiF6aE.lz_live LB S p zp ds ->
  DeflApiF6aE.fakeA S p zp ds (bv_unsigned sp) K L LB ->
  DeflKitA6aE.rwin m (DSLayout.p_head p) (2 * ds_hash_size ds) -> DeflKitA6aE.rwin m S DSLayout.dsl_SIZE ->
  rng RNG (shadow_of (bv_unsigned sp - K)) (Z.of_nat (nshz (bv_unsigned sp - K) K)) ->
  ds_gzhead ds = 0 -> safe gzh ds flush -> bv_unsigned ra mod 2 = 0 ->
  evtF psegsAUS RNG (ZdDeflW4RunA.run_postGA AI gzh L RNG st LB m S p zp ds flush FR fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (DSLayout.p_strm p)) (wz flush) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_deflate) fc None m (seg_rom psegsAUS)).
Proof.
  intros safe L RNG st LB m S p zp ds flush gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 DRG SM FRL DK DF DP EMPTY SE BE TT DC SW HP FA TP
    LO HI AP LIVE FK WH WS SR G0 SAF RA.
  set (regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (DSLayout.p_strm p)) (wz flush) a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  destruct (DRG RNG L st LB m S p zp ds flush ra (bv_unsigned sp) regs gzh 0 0 0 SM FRL DK DF DP
    (or_intror EMPTY) SE BE TT DC SW HP FA TP LO HI AP LIVE FK WH WS SR (fun NZ => False_ind _ (NZ G0))
    SAF eq_refl eq_refl ltac:(unfold SymEx2Expr.zw; rewrite Z_to_bv_bv_unsigned; reflexivity) eq_refl)
    as (R & m' & WALK & ZR & AF & R10 & _ & KEEP & AG & ROD & ROM & GROW & LZ & HP' & R1 & FRK).
  eapply (A_ckitF.evtF_of_mstepsF_mkR psegsAUS RNG _ regs FR _ _ fc m m' (seg_rom psegsAUS) R);
    [apply RegsFull.rfull_mkR | exact WALK |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23
    y24 y25 y26 y27 y28 y29 y30 y31 ER. subst R.
  unfold regs in KEEP. apply ZdDeflW4RunA.keep_lz_mkRA in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  change (y1 = ra) in R1. change (y10 = wz (snd (DeflateGz.deflate_core_g gzh ds flush))) in R10.
  subst y1 y10. apply evtF_done.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m'.
  split; [rewrite (ZdDeflW4RunA.ret_pc_wA ra RA); reflexivity|].
  exact (conj ZR (conj AF (conj AG (conj ROD (conj ROM (conj GROW (conj LZ (conj HP' FRK)))))))).
Qed.
End Run.
