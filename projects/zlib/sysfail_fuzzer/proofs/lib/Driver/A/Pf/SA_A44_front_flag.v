(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Cells Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA ShadowA StackA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_nsiteS ArmFrameKitSA ASpPresSA AFpZoneSA LawsGlueA A_zsiteSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A53_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitSimSA ASpKitSA ASpCloseSA ArmFrameEntSA A_dflagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require U16PreMinvSA A_dflagA_proof SA_A44_front_close.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

Section Flag.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma sa44_sent : forall F FB R0 d0 m0 sv w pv R d s m c bs s6 s8 s9 s10 s11 fc ms,
    ctx53 RESV F FB sv -> carry44 librep hp AI F FB R0 d0 m0 sv w pv R d s m c -> IO44 F R m bs -> frm0 fc ->
    ret53 F FB (wz 2) SA44_RET_STAGE (wz (zlength bs)) s6 (wz pv) s8 s9 s10 s11 fc m ms ->
    implMDA R (DslPrimD.dsl_flag d) s (sent_post44 librep hp AI F FB R0 d0 m0 sv w pv bs s8 s9 s10 s11) ms.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros until ms. intros CTX CAR IO FC (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & ->).
    pose proof CTX as (OK & ESP & BK & _). pose proof CAR as (_ & (FP & MC & _) & _ & (AR & _ & MF & _) & _).
    pose proof OK as (_ & LOW & STK & _ & _ & _ & _ & TOP & _).
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & err & MO).
    pose proof MO as (_ & REL & WF & _).
    assert (POS : 0 < zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF); exact (proj2 AR)).
    assert (SP : ac_lo F+16 <= ac_s1 F <= ac_sp F) by (unfold ARM_STACK_A, SA_DS_FRAME in *; lia).
    assert (RS : ExecF.rng R (ac_lo F) (ac_s1 F - ac_lo F)).
    { eapply ExecF.rng_sub; [exact (proj1 FP)|lia|unfold SA_DS_FRAME in ESP; lia]. }
    destruct (U16PreMinvSA.u16_pre_of_minvA librep hp AI (arm_ctxA F FB) R d s m c LA LBL err (ac_s1 F) SITE FP MO POS SP RS)
      as (V & RO & MI & PRE & ST & SLO & ALO & VS & PL & PP & SH & ZV & ZP & RV & RP & IV & RL & RI & Rv & Rvs & Rp & Rps).
    pose proof PRE as (CW & VA & _).
    assert (B : mv_bits c = d_bits d /\ mv_nbits c = d_nbits d) by (unfold vm_rel in REL; tauto).
    assert (FOK : flag_ok c) by (unfold flag_ok; rewrite (proj1 B), (proj2 B); exact (conj (vw_bits _ WF) (vw_nbits _ WF))).
    pose proof (proj1 (ArmKitSimSA.flag_simA hp (ac_pay F) (ac_cfg F) d c REL WF)) as VAL.
    apply (A_hsiteSA.implMDA_run R _ ArmKitSimSA.flagDA); [apply ArmKitSimSA.dsl_flag_runA|].
    unfold arm_regsSA. eapply sa44_flag_call. eapply ExecF.evtF_mono.
    - eapply (A_dflagA_proof.dsl_flag_specSA R (ac_s1 F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
        eassumption.
    - intros ms' (ra' & t0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & mx & -> & MU & WM & MIx & Vx & _ & STx & _).
      exists fc, mx, (flag_vmc c (to_bytes (d_prog d))). split.
      { exists ra', t0', t1, t2, a1', a2', a3', a4', a5', a6', a7', t3, t4, t5, t6, FR.
        assert (RET : ret_pc (wz SA44_RET_FLAG) = wz SA44_RET_FLAG) by (apply bv_eq; vm_compute; reflexivity).
        rewrite VAL, RET. reflexivity. }
      split; [exact FC|].
      exact (SA_A44_front_close.flag_close44 RESV librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
        F FB R0 d0 m0 sv w pv R d s m c bs mx CTX CAR IO MU WM MIx Vx STx).
  Qed.
End Flag.
