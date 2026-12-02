(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW2U GzZrC0U GzZrC0bU GzZrC1U GzZrC1bU GzZrC9aU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).

Section ZeroExit.
  Context {rc : runConstT}.

  Lemma zexit : forall (Dz Tz : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word)
      (fc0 : bv 32) (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem)
      (Xk : Z -> Prop) (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0' s2' s3' t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    GzZrC0U.ZCPRE Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 48 <= Dz ->
    Frame.munch [(bv_unsigned sp - 48, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
    GzZrC1U.ZCPOSTC (Z_to_bv 64 (bv_unsigned sp + -48)) tp LB LBL0 Xk lo m1 stF dF mF LBLF fcF B ->
    rw_cells PS mF (bv_unsigned sp + -48) (GzZrW2U.zfr j s3 s2 s1 s0 ra) ->
    (forall a, Xk a -> gzfp (Lof d0 LBL0) p g0 a \/ bv_unsigned sp + -48 <= a < bv_unsigned sp) ->
    GzCallP.gz_bkeep d0 dF LBL0 (gzfp (Lof d0 LBL0) p g0) -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 dF LBL0 LBLF ->
    GzZrC0U.ZWH mF dF LBLF p gF ->
    evt PS (GzZrC0bU.ZWPOST5 GzZrC0U.ZWH ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m0 g0 d0
              ((r, gF), dF) stF)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' (Z_to_bv 64 r) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3'
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (Z_to_bv 64 (AddrUS.f_gz_zero + 356)) fcF None mF (seg_rom PS)).
  Proof.
    intros Dz Tz m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 Xk r gF mF stF
      dF LBLF fcF ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0' s2' s3' t3 t4 t5 t6 F' PRE HD MU1 WM1 CP FR HX BK LK HW.
    destruct (GzZrC1bU.zcpre_mem Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE) as (MI0 & ST0 & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (_ & _ & _ & _ & HSPB & _). destruct XP as (_ & _ & _ & _ & HB47 & _).
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST0) as LO0.
    pose proof (proj2 (proj2 ST0)) as _.
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      by (apply unsigned_lit; lia).
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & STF & _).
    rewrite Espk in STF.
    eapply (GzZrW2U.zero_epi ra' gp tp t0 t1 t2 s0' (Z_to_bv 64 r) s2' s3' a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10
              s11 t3 t4 t5 t6 F' fcF mF lo sp j s3 s2 s1 s0 ra _ FR STF LO0 ltac:(lia) SPR).
    intros STE.
    unfold GzZrC0bU.ZWPOST5. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
    split; [reflexivity|].
    split; [| split; [exact BK| split; [exact LK| exact HW]]].
    apply (GzZrC9aU.zpost_wf Dz Tz m0 st0 d0 LB LBL0 ra sp (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc0 fcF lo B m1 mF mF Xk
             (gzfp (Lof d0 LBL0) p g0) stF dF LBLF PRE).
    - rewrite Espk. lia.
    - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
    - exact WM1.
    - exact CP.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact MIF.
    - rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR) as STK.
      cbn [GzZrW2U.zfr cells_size csize] in STK.
      replace (bv_unsigned sp + -48 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in STK by lia.
      exact STK.
    - intros a Ha. rewrite Espk. exact (HX a Ha).
  Qed.
End ZeroExit.
