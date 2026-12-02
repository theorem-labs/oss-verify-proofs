(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzRunFacts GzReadRunPd GzReadDecompB GzReadDecompBPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 RMalloc_iface
  GzZrC0 GzZrC1 GzRocDS GzReadSkipW GzReadReadW AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadLoopInvP GzReadLoopInv1bP GzReadComposeP
  GzReadPushP GzReadBstoreP GzReadTurnCopyP GzReadTurnFetchP GzReadFetchStepP GzReadCurViewP GzReadErrStepP
  GzReadTurnExitP GzReadInitP GzReadModelFactsP GzReadSkipP GzReadPgrpP GzReadProgFactsP GzReadTurnGzipP GzReadCopyDP
  GzReadTopP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStrErrCalleeS GzReadFuelSPf GzReadFacts GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation TURN := GzReadLoopInvP.TURN_stmt.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).

Section AsmPieces.
  Context {rc : runConstT}.
   
  Variables (Dr Tr : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem).
  Variable f : nat.
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -112)).

  Hypothesis PRE0 : GzZrC0.ZCPRE Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDr : 112 <= Dr.
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 112, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.
  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis HTr0 : 0 <= Tr.
  Hypothesis MI1 : mem_inv PS m1.
  Hypothesis ST1 : stk PS m1 lo (bv_unsigned sp + -112).
  Hypothesis H_G0IN : gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0).
  Hypothesis HPRL : forall ma mb : mem, GzCallConcP.gzc_prelro0 ma ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcP.gzc_prelro0 mb.

   
  Hypothesis H_GZERR : GzReadErrStepP.GZERR_HYP (rc:=rc).
  Hypothesis H_FETCH : GzReadLoopInvP.FETCH_HYP (rc:=rc).
   
  Hypothesis H_DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis H_DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.

   
  #[local] Abbreviation ra1 := (Z_to_bv 64 0).
  Lemma asm_pre1 : GzZrC0.ZCPRE (Dr - 112) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1.
    refine (GzReadPushP.rc_pre_push112 Dr Tr m0 m1 st0 d0 LB LBL0 ra ra1 sp tp fc0 lo B PRE0 HDr HTr0 _ MU1 WM1 MI1 ST1).
    vm_compute. reflexivity.
  Qed.

  Lemma asm_store : GzReadLoopInvP.INV_STORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1.
    exact (GzReadLoopInv1bP.rl1_inv_store Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 PRE0 HDr ra1 asm_pre1).
  Qed.

  Lemma asm_callee : GzReadLoopInvP.INV_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL.
    exact (GzReadLoopInv1bP.rl1_inv_callee Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f PRE0 HDr ra1 asm_pre1 H_ENTRY H_G0IN
             (GzReadBstoreP.rl1_pre_bstore Dr d0 LB LBL0 sp tp lo B p g0 b len f H_ENTRY HPRL)).
  Qed.

  Lemma asm_bapart : GzReadLoopInvP.BAPART_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr H_ENTRY.
    exact (GzReadLoopInv1bP.rl1_bapart Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f PRE0 HDr H_ENTRY).
  Qed.

   
  Lemma asm_exit : GzReadLoopInvP.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY.
    exact (GzReadTurnExitP.gz_read_exitP Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY asm_store).
  Qed.

  Lemma asm_teof : TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                     GzReadLoopInvP.C_EOF.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL H_GZERR.
    exact (GzReadTurnExitP.gz_read_turn_eofP Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY H_GZERR asm_callee asm_bapart
             (GzReadLoopInv1bP.rl1_bufkeep Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f PRE0 HDr H_ENTRY)
             (GzReadCurViewP.zs_cur_to_head_ex p) GzReadSkipP.sk_heap_not_ro).
  Qed.

   
  Lemma asm_init : GzReadLoopInvP.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY.
    exact (GzReadInitP.rl1_init Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f PRE0 HDr ra1 asm_pre1 H_ENTRY).
  Qed.

   
  Lemma asm_thave : TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                      GzReadLoopInvP.C_HAVE.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL.
    apply (GzReadTurnCopyP.gz_read_turn_haveP Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY asm_store).
    - eapply GzReadBstoreP.rl1_inv_bstore; first [exact H_ENTRY | exact HPRL | idtac].
      intros m st d LBL fc g HK.
      eapply GzReadLoopInv1bP.rl1_inv_buf_client; first [exact HK | exact H_ENTRY | exact PRE0 | exact HDr | idtac].
    - intros m st d LBL fc g HK. eapply GzReadLoopInv1bP.rl1_inv_mem; exact HK.
    - intros m st d LBL fc g HK. eapply GzReadLoopInv1bP.rl1_inv_frame; exact HK.
  Qed.

   
  Lemma asm_looprunW : forall (fuel : nat) (lenl : Z) (acc : list Z) (g : gzst), 0 < lenl -> GzReadSkipW.INVW g ->
    GzRunFacts.gz_runL 7 7 ZHooksD.G0
      (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                   fuel f lenl acc g)
      (gz_blks g) (GzReadRun.rrelI GzReadSkipW.INVW g).
  Proof using H_DUL H_DUS.
    intros fuel lenl acc g LP HI.
    apply (GzRunFacts.gz_runL_weaken (GzReadReadW.Lr g) (GzReadReadW.Lr g) 7 7 ZHooksD.G0 _ (gz_blks g)
             (GzReadRun.rrelI GzReadSkipW.INVW g) (GzReadRun.rrelI GzReadSkipW.INVW g) (GzReadReadW.rdl_Lr_le7 g)
             (GzReadReadW.rdl_Lr_le7 g) (fun _ _ H => H)).
    exact (GzReadReadW.gz_read_loop_runW GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS H_DUL H_DUS
             fuel f lenl acc g LP HI).
  Qed.

  Lemma asm_tfetch : TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                       GzReadLoopInvP.C_FETCH.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL H_FETCH H_DUL H_DUS.
    exact (GzReadTurnFetchP.gz_read_turn_fetchP Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY (GzReadCurViewP.zs_cur_to_head_ex p) asm_looprunW
             (GzReadFetchStepP.gz_read_fetch_stepP Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY H_FETCH asm_callee asm_bapart
                (GzReadLoopInv1bP.rl1_bufkeep Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f PRE0 HDr H_ENTRY))).
  Qed.

   
  Lemma asm_skip : GzReadLoopInvP.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL H_GZERR H_FETCH.
    exact (GzReadSkipP.skip_ok Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY asm_store H_FETCH H_GZERR asm_callee asm_bapart
             (GzReadLoopInv1bP.rl1_bufkeep Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f PRE0 HDr H_ENTRY)).
  Qed.

   
  Hypothesis H_DECU : GzReadLoopInvP.DECU_HYP (rc:=rc).

  Lemma asm_pgrp : GzReadLoopInvP.PGRP_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY.
    apply (GzReadPgrpP.gz_read_pgrpP Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY asm_store).
    - intros m st d LBL fc g HK. eapply GzReadLoopInv1bP.rl1_inv_mem; exact HK.
    - intros m st d LBL fc g HK. eapply GzReadLoopInv1bP.rl1_inv_frame; exact HK.
  Qed.

  Lemma asm_tgzipd : TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                       GzReadLoopInvP.C_GZIPD.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL H_DECU H_DUL H_DUS.
    apply (GzReadTurnGzipP.gz_read_turn_gzipP Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f HPRL H_ENTRY H_DECU asm_callee asm_store asm_pgrp
             (GzReadProgFactsP.rp_prog_lfr f) (GzReadProgFactsP.rp_prog_run H_DUL H_DUS f) asm_bapart).
    - intros m st d LBL fc g HK.
      eapply GzReadLoopInv1bP.rl1_inv_buf_client; first [exact HK | exact H_ENTRY | exact PRE0 | exact HDr | idtac].
    - intros strerror_m f1 G hk. exact (GzEAKeepLoad.gz_decomp_ea strerror_m f1 hk).
  Qed.

   
  Hypothesis H_READ : TrampSysStmtS.tramp_sys_read_stmtS.
  Hypothesis H_STRERR : @GzStrErrCalleeS.strerror_gz_spec_S_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B
                          GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
                          GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
                          AddrPS.f_strerror.

  Lemma asm_bstore : GzReadLoopInvP.INV_BSTORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr H_ENTRY HPRL.
    eapply GzReadBstoreP.rl1_inv_bstore; first [exact H_ENTRY | exact HPRL | idtac].
    intros m st d LBL fc g HK.
    eapply GzReadLoopInv1bP.rl1_inv_buf_client; first [exact HK | exact H_ENTRY | exact PRE0 | exact HDr | idtac].
  Qed.

  Lemma asm_copyd_load : GzReadLoopInvP.COPYD_LOAD_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                           s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL H_GZERR H_READ H_STRERR.
    exact (GzReadCopyDP.copyd_load_ok Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY asm_callee asm_store asm_bstore H_READ H_STRERR H_GZERR
             asm_bapart
             (GzReadLoopInv1bP.rl1_bufkeep Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f PRE0 HDr H_ENTRY)).
  Qed.

  

  Definition asm_kc (fuel : nat) (lenl : Z) (acc : list Z) (r : Z * list Z * gzst) : GH -> SMG (list Z * gzst) :=
    fun hk => let '(rc1, bytes, g1) := r in
      if Z.of_nat (length bytes) <=? lenl
      then GzReadLoopInvP.PROG f fuel lenl acc (Z.of_nat (length bytes)) bytes (rc1 =? -1) g1 hk
      else ZIface.sret (acc, g1).

  Lemma asm_kc_run : forall fuel lenl acc r, GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (asm_kc fuel lenl acc r) (gz_blks (snd r)) (fun _ _ => True).
  Proof using H_DUL H_DUS.
    intros fuel lenl acc [[rc1 bytes] g1] (RH & RW). cbn [snd] in *. unfold asm_kc. cbv beta iota.
    destruct (Z.of_nat (length bytes) <=? lenl) eqn:EB.
    - apply Z.leb_le in EB.
      apply (GzRunFacts.gz_runL_weaken 8 8 8 8 ZHooksD.G0 _ (gz_blks g1) (fun r kept => GzReadRun.rrelW g1 r kept)
               (fun _ _ => True) ltac:(lia) ltac:(lia) (fun _ _ _ => I)).
      exact (GzReadProgFactsP.rp_prog_run H_DUL H_DUS f fuel lenl acc (Z.of_nat (length bytes)) bytes (rc1 =? -1) g1
               ltac:(lia) RH RW).
    - apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

  Lemma asm_kc_lfr : forall fuel lenl acc r, GzRunFacts.gz_lfr ZHooksD.G0 (asm_kc fuel lenl acc r).
  Proof using Type.
    intros fuel lenl acc [[rc1 bytes] g1]. unfold asm_kc. cbv beta iota.
    destruct (Z.of_nat (length bytes) <=? lenl).
    - exact (GzReadProgFactsP.rp_prog_lfr f fuel lenl acc (Z.of_nat (length bytes)) bytes (rc1 =? -1) g1).
    - apply GzRunFacts.gz_lfr_ret.
  Qed.

   
  Lemma asm_run_eq : forall {A} (m m' : GH -> SMG A) (d : DS) (st : PState) Q ms,
    m HK0 (ZHooksS.gs0 d) = m' HK0 (ZHooksS.gs0 d) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
  Proof using Type.
    intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
    apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
  Qed.

  Lemma asm_tcopyd : TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                       GzReadLoopInvP.C_COPYD.
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL H_GZERR H_DUL H_DUS H_READ H_STRERR.
    intros fuel HLOOP acc g d st LBL fc m ms HI HLP HFU HTB HC HMS.
    pose proof HC as (HV & HNE & HNL & HSZ & HCO).
    destruct HFU as (FJ & HRP).
    pose proof FJ as ((RH & MO) & RW & W & CP & QB).
    pose proof (CP HCO) as A0.
    set (lenl := len - Z.of_nat (length acc)) in *.
    assert (L0 : 0 <= Z.min lenl 4294967295) by lia.
    assert (T1 : negb (gz_have g =? 0) = false) by (rewrite HV; reflexivity).
    assert (T2 : negb (gz_eof g =? 0) && (gz_avail_in g =? 0) = false).
    { destruct (gz_eof g =? 0) eqn:E1; [reflexivity|]. destruct (gz_avail_in g =? 0) eqn:E2; [|reflexivity].
      exfalso. apply HNE. split; [apply Z.eqb_neq; exact E1 | apply Z.eqb_eq; exact E2]. }
    assert (T3 : (gz_how g =? LOOK) || (Z.min lenl 4294967295 <? 2 * gz_size g) = false).
    { apply orb_false_iff. split; [apply Z.eqb_neq; exact HNL | apply Z.ltb_ge; exact HSZ]. }
    assert (T4 : (gz_how g =? COPY) = true) by (apply Z.eqb_eq; exact HCO).
     
    assert (EM : GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) HK0
                   (S fuel) f lenl acc g (ZHooksS.gs0 d)
                 = ZIface.sbind (GzReadM.gz_load_m strerr gzerr HK0 g (Z.min lenl 4294967295))
                     (fun r => asm_kc fuel lenl acc r HK0) (ZHooksS.gs0 d)).
    { cbn [GzReadM.gz_read_loop]. cbv beta iota zeta. rewrite T1, T2, T3, T4. unfold ZIface.sbind.
      destruct (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g (Z.min lenl 4294967295) (gz_blks g) L0 MO
                  (GzReadM.gz_rhinv_path g RH) (Permutation_refl _) (ZHooksS.gs0 d) W)
        as ([[rc1 bytes] g1] & gh1 & es & EL & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & LB2)).
      cbv beta in EL. cbn [fst snd] in LB2. rewrite EL. cbn [Prog.mbind fst snd].
      unfold asm_kc. cbv beta iota.
      rewrite (proj2 (Z.leb_le (Z.of_nat (length bytes)) lenl) ltac:(lia)). reflexivity. }
    apply (asm_run_eq _ (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (Z.min lenl 4294967295))
                                    (fun r => asm_kc fuel lenl acc r hk)) d st _ ms EM).
    assert (HTB' : GzReadLoopInvP.TICKB d0
                     (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (Z.min lenl 4294967295))
                                  (fun r => asm_kc fuel lenl acc r hk)) d).
    { destruct HTB as (rF & ghF & EW & TF). exists rF, ghF. split; [|exact TF].
      cbv beta in EW |- *. rewrite <- EM. exact EW. }
    refine (asm_copyd_load _ (asm_kc fuel lenl acc) _ 8 8 (fun r => gz_blks (snd r)) (fun _ _ _ => True)
              (asm_kc_run fuel lenl acc) (asm_kc_lfr fuel lenl acc) ltac:(lia) acc g d st LBL fc m ms _ HI HLP HC HMS
              HTB').
    intros rc1 bytes g1 d1 st1 LBL1 fc1 m' ms1 gh1 EL A1 A2 A3 A4 A5 PI PM TB1.
    destruct (GzReadFuelSPf.gz_load_fl ZHooksD.G0 strerr g _ (ZHooksS.gs0 d) ((rc1, bytes), g1) gh1
                (GzReadFuelSPf.sysok_of_wf _ W) L0 EL) as (_ & _ & LF1 & LB2 & LD).
    cbn [fst snd] in LF1, LB2, LD.
    destruct (GzReadFacts.gz_load_m_keeps strerr _ _ g _ (ZHooksS.gs0 d) rc1 bytes g1 gh1 EL)
      as (RC & _ & _ & _ & _ & _ & K7).
    assert (EB : (Z.of_nat (length bytes) <=? lenl) = true) by (apply Z.leb_le; lia).
    unfold asm_kc in TB1 |- *. cbv beta iota in TB1 |- *. rewrite EB in TB1 |- *.
    apply (asm_pgrp fuel HLOOP acc bytes rc1 g1 d1 st1 LBL1 fc1 m' ms1 PI HLP RC PM); [|exact TB1].
     
    intros HLT HR0.
    destruct (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g (Z.min lenl 4294967295) (gz_blks g) L0 MO
                (GzReadM.gz_rhinv_path g RH) (Permutation_refl _) (ZHooksS.gs0 d) W)
      as ([[rc' bytes'] g1'] & gh1' & es & EL' & _ & _ & _ & _ & _ & _ & _ & _ & W1 & (_ & MO1 & CE & _)).
    cbv beta in EL'. rewrite EL in EL'. injection EL' as J1 J2 J3 J4. subst rc' bytes' g1' gh1'.
    cbn [fst snd] in MO1, CE.
    pose proof (K7 RH) as RH1.
    pose proof CE as CE0.
    destruct CE as (_ & _ & _ & _ & _ & _ & _ & _ & CA & _ & CH & _ & CW & _).
    assert (QG : GzReadFuelSPf.qm g1 gh1 = GzReadFuelSPf.qm g (ZHooksS.gs0 d) - 2 * Z.of_nat (length bytes))
      by (unfold GzReadFuelSPf.qm; rewrite LD, CA; lia).
    assert (FJ1 : GzReadFuelSPf.fj g1 gh1).
    { split; [exact (conj RH1 MO1)|]. split; [exact (GzReadFuelSPf.rdW_core g1 g CE0 RW)|].
      split; [exact W1|]. split; [intros _; rewrite CA; exact A0|].
      pose proof (GzReadFuelSPf.qm_nonneg g (ZHooksS.gs0 d) RH). lia. }
    assert (GS : ZHooksS.gs_sys (ZHooksS.gs0 d1) = ZHooksS.gs_sys gh1) by exact A4.
    set (gx := GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1 + Z.of_nat (length bytes)) (gz_skip g1) g1).
    assert (JX : GzReadFuelSPf.fj gx gh1) by exact (GzReadFuelSPf.xfer_pos_fj g1 gh1 _ FJ1).
    split.
    - destruct JX as (X1 & X2 & X3 & X4 & X5). split; [exact X1|]. split; [exact X2|].
      split; [rewrite GS; exact X3|]. split; [exact X4|]. unfold GzReadFuelSPf.qm in *. rewrite GS. exact X5.
    - assert (RE : GzReadFuelSPf.rphi (lenl - Z.of_nat (length bytes)) gx (ZHooksS.gs0 d1)
                   = 4 * (lenl - Z.of_nat (length bytes)) + GzReadFuelSPf.fm g1 gh1 + 3 * GzReadFuelSPf.hz g1
                     + 3 * GzReadFuelSPf.ez g1).
      { unfold GzReadFuelSPf.rphi, GzReadFuelSPf.fm, GzReadFuelSPf.qm. rewrite GS. reflexivity. }
      rewrite RE.
      assert (FW0 : GzReadFuelSPf.fw g = 0) by (unfold GzReadFuelSPf.fw; rewrite HCO; reflexivity).
      assert (FW1 : GzReadFuelSPf.fw g1 = 0) by (unfold GzReadFuelSPf.fw; rewrite CW, HCO; reflexivity).
      assert (HZ : GzReadFuelSPf.hz g = 1) by (unfold GzReadFuelSPf.hz; rewrite HV; reflexivity).
      assert (HZ1 : GzReadFuelSPf.hz g1 = 1) by (unfold GzReadFuelSPf.hz; rewrite CH, HV; reflexivity).
      assert (EZ : GzReadFuelSPf.ez g = 1).
      { unfold GzReadFuelSPf.ez. destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)) eqn:X; [|reflexivity].
        apply andb_true_iff in X as (X1 & X2). apply negb_true_iff in X2. exfalso. apply HNE.
        split; [apply Z.eqb_neq; exact X2 | apply Z.eqb_eq; exact X1]. }
      assert (EZ1 : 0 <= GzReadFuelSPf.ez g1 <= 1)
        by (unfold GzReadFuelSPf.ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
      unfold GzReadFuelSPf.rphi, GzReadFuelSPf.fm in HRP |- *. rewrite QG, FW1, HZ1. rewrite FW0, HZ, EZ in HRP.
      destruct bytes as [|b0 bs].
      + assert (EF : gz_eof g1 <> 0).
        { refine (GzReadFuelSPf.gz_load_eof ZHooksD.G0 strerr g _ (ZHooksS.gs0 d) ((rc1, []), g1) gh1
                    (GzReadFuelSPf.sysok_of_wf _ W) L0 EL _ eq_refl). cbn [fst]. lia. }
        assert (EZ0 : GzReadFuelSPf.ez g1 = 0).
        { unfold GzReadFuelSPf.ez. rewrite CA, A0. cbn.
          destruct (gz_eof g1 =? 0) eqn:Y; [apply Z.eqb_eq in Y; contradiction | reflexivity]. }
        rewrite EZ0. cbn [length Z.of_nat] in *. lia.
      + cbn [length] in *. lia.
  Qed.

   
  Lemma asm_pieces :
    TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_HAVE
    /\ TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_EOF
    /\ TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_FETCH
    /\ TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_COPYD
    /\ TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_GZIPD
    /\ GzReadLoopInvP.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1
    /\ GzReadLoopInvP.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
    /\ GzReadLoopInvP.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1
    /\ (forall (m : mem) (acc : list Z),
          GzReadLoopInvP.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk])
    /\ (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
          GzRunFacts.gz_runL 7 7 ZHooksD.G0
            (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                         hk f f len [] g) (gz_blks g) (fun _ _ => True))
    /\ (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
          GzRunFacts.gz_runL 7 7 ZHooksD.G0
            (fun hk => ZIface.sbind
                         (GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr)
                            (@GzReadFuel.rd_decomp strerr f) hk f f len [] g)
                         (fun r => GzReadComposeP.TAIL len r hk)) (gz_blks g) (fun _ _ => True))
    /\ (forall g : gzst,
          GzRunFacts.gz_lfr ZHooksD.G0
            (fun hk => ZIface.sbind
                         (GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr)
                            (@GzReadFuel.rd_decomp strerr f) hk f f len [] g)
                         (fun r => GzReadComposeP.TAIL len r hk)))
    /\ (forall (m : mem) (d : DS) (LBL : list block) (g : gzst),
          GzReadLoopInvP.RHND LB p m d LBL g -> GzReadLoopInvP.FUELR f len g d).
  Proof using PRE0 HDr MU1 WM1 HTr0 MI1 ST1 H_ENTRY H_G0IN HPRL H_GZERR H_FETCH H_DUL H_DUS H_DECU H_READ
    H_STRERR.
    refine (conj asm_thave (conj asm_teof (conj asm_tfetch (conj asm_tcopyd (conj asm_tgzipd (conj asm_exit (conj asm_skip
            (conj asm_init (conj _ (conj _ (conj _ (conj _ _)))))))))))).
    - exact (GzReadTurnCopyP.rtc_buf_join b len).
    - exact (GzReadModelFactsP.rmf_looprun len f H_DUL H_DUS).
    - exact (GzReadModelFactsP.rmf_ltrun len f H_DUL H_DUS).
    - exact (GzReadModelFactsP.rmf_ltlfr len f).
    - exact (GzReadModelFactsP.rmf_fueli Dr d0 LB LBL0 sp tp lo B p g0 b len f H_ENTRY).
  Qed.
End AsmPieces.

Section AsmTop.
  Context {rc : runConstT}.

   
  Hypothesis H_GZERR : GzReadErrStepP.GZERR_HYP (rc:=rc).
  Hypothesis H_FETCH : GzReadLoopInvP.FETCH_HYP (rc:=rc).
  Hypothesis H_DECU : GzReadLoopInvP.DECU_HYP (rc:=rc).
  Hypothesis H_READ : TrampSysStmtS.tramp_sys_read_stmtS.
  Hypothesis H_STRERR : @GzStrErrCalleeS.strerror_gz_spec_S_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B
                          GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
                          GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
                          AddrPS.f_strerror.

   
  Lemma rd_pieces : GzReadDecompB.gz_decomp_user_runPdL_stmtB -> GzReadDecompB.gz_decomp_user_runPdS_stmtB ->
    GzReadTopP.RD_PIECES (rc:=rc).
  Proof using H_GZERR H_FETCH H_DECU H_READ H_STRERR.
    intros HDUL HDUS. unfold GzReadTopP.RD_PIECES.
    intros Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
           PRE0 HDr MU1 WM1 HEN HTr0 MI1 ST1 HG0 HPRL.
    exact (asm_pieces Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
             PRE0 HDr MU1 WM1 HEN HTr0 MI1 ST1 HG0 HPRL H_GZERR H_FETCH HDUL HDUS H_DECU H_READ H_STRERR).
  Qed.

   
  Theorem gz_read_P :
    @GzReadPW2.gz_read_stmtPW2 rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
      GzRepsC.gz_infrepC AddrPS.f_gz_read GzRocDS.GZREAD_DEPTH_P.
  Proof using H_GZERR H_FETCH H_DECU H_READ H_STRERR.
    exact (GzReadTopP.gz_read_topP
             (rd_pieces GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B)
             GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B).
  Qed.
End AsmTop.
