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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzRunFacts GzReadRunPd GzReadDecompBPf GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRocDSU GzHandleSU GzRheapRoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU GzReadLoopInv1bU GzReadBstoreU GzReadProgFactsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadPushU GzReadInitU GzReadPgrpU GzReadSkipCallU GzReadLen0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadTurnCopyU GzReadTurnExitU GzReadTurnFetchU GzReadFetchStepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadTurnGzipU GzReadComposeU GzReadTopU GzReadAsmU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Lemma cl_heap_nro {rc : runConstT} : forall (st : PState) (LBs : list block) (m : mem) (k : block) (x : Z),
  GzCallConcU.gzc_RHEAPU st LBs m -> In k LBs -> blk_addr k <= x < blk_addr k + blk_size k ->
  Mem.ro_addr PS (Z_to_bv 64 x) = false.
Proof. intros st LBs m k x H Hk Hx. exact (GzRheapRoU.gzc_rheap_not_roU st LBs m x H (ex_intro _ k (conj Hk Hx))). Qed.

 
Lemma cl_ea1 : forall (strerror_m : Z -> list Z) (f : nat) (G : Type) (hk : ZHooksS.gzhooks G) g tgt n s r s',
  gz_how g <> COPY -> (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0) ->
  @GzReadFuel.rd_decomp strerror_m f G hk g tgt n s = Prog.MRet (r, s') ->
  gz_how (snd r) <> COPY -> gz_eof (snd r) <> 0 -> gz_again (snd r) = 0 \/ gz_avail_in (snd r) = 0.
Proof. intros strerror_m f G hk. exact (GzEAKeepLoad.gz_decomp_ea strerror_m f hk). Qed.

 
Lemma cl_bufjoin : forall (b len : Z) (m : mem) (acc : list Z),
  GzReadLoopInvU.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk].
Proof. exact GzReadTurnCopyU.rtc_buf_join. Qed.

Section CloseU.
  Context {rc : runConstT}.
   
  Hypothesis H_GZERR : GzReadLoopInvU.GZERR_HYP_U (rc:=rc) GzReadLoopInvU.ROSTR.
  Hypothesis H_FETCH : GzReadLoopInvU.FETCH_HYP_U (rc:=rc).
  Hypothesis H_DECU : GzReadLoopInvU.DECU_HYP_U (rc:=rc).
  Hypothesis H_SKIP : GzReadLoopInvU.SKIP_HYP_U (rc:=rc).
  Hypothesis H_LOADK : GzReadLoopInvU.LOADK_HYP_U (rc:=rc).

   
  Lemma cl_len0 : GzReadTopU.RD_LEN0_U (rc:=rc).
  Proof using Type.
    unfold GzReadTopU.RD_LEN0_U.
    intros p g a1 a2 b len Ha1 Ha2 HLEN EL0 f sf HF HSF. rewrite EL0 in Ha2 |- *.
    apply (GzReadLen0U.gz_read_len0BUC GzRocDSU.GZREAD_DEPTH_U GzReadPW2.GZREAD_TICKS_W).
    - apply Z.leb_le. vm_compute. reflexivity.
    - intros x (_ & HRI & HWQ & HUI & _ & _ & HCP & _). exact (conj HRI (conj HWQ (conj HUI HCP))).
    - intros m L tp (_ & HBP & _). exact (proj1 HBP).
    - exact Ha2.
  Qed.

   
  Lemma cl_after_main : GzReadTopU.RC_AFTER_MAIN_U (rc:=rc).
  Proof using Type. unfold GzReadTopU.RC_AFTER_MAIN_U. exact (@GzReadComposeU.rc_after_main rc). Qed.
  Lemma cl_after_skip : GzReadTopU.RC_AFTER_SKIP_U (rc:=rc).
  Proof using Type. unfold GzReadTopU.RC_AFTER_SKIP_U. exact (@GzReadComposeU.rc_after_skip rc). Qed.

   
  Section AtEntry.
    Variables (Dr Tr : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
              (lo B p : Z) (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
    Hypothesis RE : GzReadAsmU.RD_ENTRYU (rc:=rc) Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f.
    #[local] Abbreviation ra1 := (Z_to_bv 64 0).
    #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -80)).

    Lemma cl_pre0 : GzReadLoopInvU.ZCPREU (rc:=rc) Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
    Proof using RE. exact (proj1 RE). Qed.
    Lemma cl_hdr : 80 <= Dr.
    Proof using RE. exact (proj1 (proj2 RE)). Qed.
    Lemma cl_entry : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
    Proof using RE. destruct RE as (_ & _ & _ & _ & H & _). exact H. Qed.
    Lemma cl_g0in : GzStateP.gz_in_heap (GzCallConcU.gzc_bmapU (DState.d_blocks d0) LBL0) g0 (LB ++ LBL0).
    Proof using RE. destruct RE as (_ & _ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
    Lemma cl_prl : forall ma mb : mem, GzCallConcU.gzc_prelro0U ma ->
      (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcU.gzc_prelro0U mb.
    Proof using RE. destruct RE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H). exact H. Qed.
    Lemma cl_spb : bv_unsigned sp <= B.
    Proof using RE. destruct cl_pre0 as ((_ & _ & _ & _ & HSPB & _) & _). exact HSPB. Qed.

     
    Lemma cl_push : GzReadLoopInvU.ZCPREU (rc:=rc) (Dr - 80) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.
    Proof using RE.
      destruct RE as (PRE0 & HDr & MU1 & WM1 & HEN & HTr0 & MI1 & ST1 & HG0 & HPRL).
      refine (GzReadPushU.rc_pre_push80 Dr Tr m0 m1 st0 d0 LB LBL0 ra ra1 sp tp fc0 lo B PRE0 HDr HTr0 _ MU1 WM1 MI1 ST1).
      vm_compute. reflexivity.
    Qed.

     
    Lemma cl_store : GzReadLoopInvU.INV_STORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1.
    Proof using RE.
      exact (GzReadLoopInv1bU.rl1_inv_store Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
               s0 s1 s2 s3 s4 s5 s6 m1 cl_pre0 cl_hdr ra1 cl_push).
    Qed.
    Lemma cl_bapart : GzReadLoopInvU.BAPART_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 m1.
    Proof using RE.
      exact (GzReadLoopInv1bU.rl1_bapart Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
               s0 s1 s2 s3 s4 s5 s6 m1 f cl_pre0 cl_hdr cl_entry).
    Qed.
    Lemma cl_nstore : GzReadLoopInvU.INV_NSTORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 m1.
    Proof using RE.
      exact (GzReadBstoreU.rl1_inv_nstore Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f
               cl_entry cl_spb).
    Qed.
    Lemma cl_bstore : GzReadLoopInvU.INV_BSTORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 m1.
    Proof using RE.
      exact (GzReadBstoreU.rl1_inv_bstore Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f
               cl_entry cl_prl
               (GzReadLoopInv1bU.rl1_inv_buf_client Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                  s0 s1 s2 s3 s4 s5 s6 m1 f cl_pre0 cl_hdr cl_entry)).
    Qed.
    Lemma cl_callee : GzReadLoopInvU.INV_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 m1.
    Proof using RE.
      exact (GzReadLoopInv1bU.rl1_inv_callee Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
               s0 s1 s2 s3 s4 s5 s6 m1 f cl_pre0 cl_hdr ra1 cl_push cl_entry cl_g0in
               (GzReadBstoreU.rl1_pre_bstore Dr d0 LB LBL0 sp tp lo B p g0 b len f cl_entry cl_prl)).
    Qed.

     
    Local Ltac cl_close := first
      [ exact cl_entry | exact cl_pre0 | exact cl_hdr | exact cl_prl | exact cl_g0in | exact cl_push | exact cl_spb
      | exact cl_store | exact cl_nstore | exact cl_bstore | exact cl_bapart | exact cl_callee
      | exact H_GZERR | exact H_FETCH | exact H_DECU | exact H_SKIP | exact H_LOADK
      | exact cl_heap_nro | exact cl_ea1
       
      | (let fu := fresh "fu" in let ll := fresh "ll" in let ac := fresh "ac" in let gg := fresh "gg" in
         let LP := fresh "LP" in let HI := fresh "HI" in
         intros fu ll ac gg LP HI;
         apply (GzRunFacts.gz_runL_weaken (GzReadReadW.Lr gg) (GzReadReadW.Lr gg) 7 7 ZHooksD.G0 _ (gz_blks gg)
                  (GzReadRun.rrelI GzReadSkipW.INVW gg) (GzReadRun.rrelI GzReadSkipW.INVW gg)
                  (GzReadReadW.rdl_Lr_le7 gg) (GzReadReadW.rdl_Lr_le7 gg) (fun _ _ H => H));
         exact (GzReadReadW.gz_read_loop_runW GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS
                  GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B fu f ll ac gg LP HI))
      | exact (GzReadProgFactsU.rp_prog_lfr f)
      | exact (GzReadProgFactsU.rp_prog_run GzReadDecompBPf.gz_decomp_user_runPdL_B
                 GzReadDecompBPf.gz_decomp_user_runPdS_B f)
      | exact (GzReadLoopInv1bU.rl1_inv_buf_client Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                 s0 s1 s2 s3 s4 s5 s6 m1 f cl_pre0 cl_hdr cl_entry)
      | progress (eapply GzReadLoopInv1bU.rl1_bufkeep; cl_close)
      | progress (eapply GzReadFetchStepU.gz_read_fetch_stepU; cl_close)
      | progress (eapply GzReadPgrpU.gz_read_pgrpU; cl_close) ].

    Lemma cl_pgrp : GzReadLoopInvU.PGRP_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
    Proof using RE. eapply GzReadPgrpU.gz_read_pgrpU; cl_close. Qed.
    Lemma cl_init : GzReadLoopInvU.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                      s0 s1 s2 s3 s4 s5 s6 m1.
    Proof using RE.
      exact (GzReadInitU.rl1_init Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f
               cl_pre0 cl_hdr ra1 cl_push cl_entry).
    Qed.
    Lemma cl_exit : GzReadLoopInvU.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
    Proof using RE. eapply GzReadTurnExitU.gz_read_exitU; cl_close. Qed.
    Lemma cl_teof : GzReadLoopInvU.TURN_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_EOF.
    Proof using RE H_GZERR. eapply GzReadTurnExitU.gz_read_turn_eofU; cl_close. Qed.
    Lemma cl_thave : GzReadLoopInvU.TURN_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_HAVE.
    Proof using RE. eapply GzReadTurnCopyU.gz_read_turn_haveU; cl_close. Qed.
    Lemma cl_tfetch : GzReadLoopInvU.TURN_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_FETCH.
    Proof using RE H_FETCH. eapply GzReadTurnFetchU.gz_read_turn_fetchU; cl_close. Qed.
    Lemma cl_tgzipd : GzReadLoopInvU.TURN_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_GZIPD.
    Proof using RE H_DECU. eapply GzReadTurnGzipU.gz_read_turn_gzipU; cl_close. Qed.
    Lemma cl_skipok : GzReadLoopInvU.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
    Proof using RE H_SKIP. eapply GzReadSkipCallU.gz_read_skip_okU; cl_close. Qed.
  End AtEntry.

   
  Theorem gz_read_UC : GzReadTopU.GZ_READ_U (rc:=rc).
  Proof using H_GZERR H_FETCH H_DECU H_SKIP H_LOADK.
    exact (GzReadAsmU.gz_read_U cl_thave cl_teof cl_tfetch cl_tgzipd cl_exit cl_skipok cl_init cl_pgrp cl_push H_LOADK
             cl_bufjoin cl_after_main cl_after_skip cl_len0).
  Qed.
End CloseU.
