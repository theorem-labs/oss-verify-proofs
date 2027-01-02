From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes Decode RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require MainExport.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokKernA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvXA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepF2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require AMallocKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require Import MokInvA MokKernA MokInvXA MokStepB MokStepE MokStepF MokStepF2 AMallocKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokRulesA MokRoomA MokHpreA MokFreeA MokFreeFitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicFdsA MokRulesFdsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require StepB.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Theorem afree_safe_wf : forall {rc : runConstT} NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX,
  CAPC H CARVE_MAX ->
  D17b.ASU.MokA.MokRulesFdsA.AFREE_SAFE_XF NMAX B6 L6 B8 NL0 NA0 N0 Y0 H
    (D17b.ASU.MokA.MokFreeA.FPRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX).
Proof.
  intros rc NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX CAP.
  unfold D17b.ASU.MokA.MokRulesFdsA.AFREE_SAFE_XF. intros G GS.
  intros st mo RNG A k p (RM & LIM0 & K0 & AK & AH & HW & FA & MI & HH0 & HSZ & CR & HB & PW & SW & KA & FI) HG.
  pose proof AK as (AO & AW & QI & AC & NF).
  assert (PH : forall n mo0, ((minvA mo0 /\ m_halted mo0 = None) /\ G mo0) -> D17b.ASU.MokA.MokA.noNR n -> nsafeA NMAX n mo0 ->
                 StepB.NF n mo0 -> D17b.ASU.MokA.MokA.roomA NMAX n mo0 -> D17b.ASU.MokA.MokA.PhiA NMAX n mo0).
  { intros n mo0 [[Mi Hh] _] NR S Fn Rn. unfold D17b.ASU.MokA.MokA.PhiA. tauto. }
  assert (MV : forall mo1 mo2, vm_only mo1 mo2 -> m_vm_materialized mo2 = [] ->
                 (minvA mo1 /\ m_halted mo1 = None) /\ G mo1 -> (minvA mo2 /\ m_halted mo2 = None) /\ G mo2).
  { intros mo1 mo2 Hv Hm [HM1 HG1]. split; [exact (D17b.ASU.MokA.MokFreeA.mah_move mo1 mo2 Hv Hm HM1)| exact (GS mo1 mo2 Hv HG1)]. }
  apply (D17b.ASU.MokA.MokFreeA.walk_top NMAX ATOP [] B6 L6 B8 NL0 NA0 N0 Y0 H CARVE_MAX PTR_MAX SEC_MAX K_SEC RMAP_MAX LIM
           (vm_limit (m_vmmaps mo)) k (D17b.ASU.MokA.MokA.PhiA NMAX) (fun mo0 => (minvA mo0 /\ m_halted mo0 = None) /\ G mo0) PH MV
           CAP RM LIM0 K0); [| exact AK| exact AH| exact HSZ| exact CR| exact HB|].
  - unfold D17b.ASU.MokA.MokFreeA.WS. split; [exact (conj (proj1 KA) (conj (proj2 KA) FI))|].
    split; [exact (conj (conj MI HH0) HG)|]. split; [reflexivity|]. split; [exact AO|]. split; [exact AW|].
    split; [exact AC|]. split; [exact HW|]. split; [exact FA|]. split; [exact PW| exact SW].
  - intros s_f mo' RNG' A' W' ((AK' & _ & AH' & HW' & FA') & XP).
    destruct W' as (HI' & [[MI' HH'] HG'] & HV' & _).
    pose proof XP as ((_ & _ & _ & _ & _ & _ & HL & _) & _).
    split; [| exact HG'].
    unfold D17b.ASU.MokA.MokRulesA.fpost.
    refine (conj (conj (proj1 HI') (proj1 (proj2 HI'))) (conj (proj2 (proj2 HI')) (conj AK' (conj AH' (conj HW'
              (conj HV' (conj MI' (conj HH' (conj FA' (conj _ (conj _ XP))))))))))).
    + rewrite HL. apply lookup_delete_eq.
    + intros q Hq. rewrite HL. apply lookup_delete_ne. congruence.
Qed.

Section FreeFdsFitA.
  Context {rc : runConstT}.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z).
  Hypothesis HB : 0 <= NL0 <= 2 ^ 30 /\ 0 <= NA0 <= 5 * 2 ^ 20 /\ 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45
                  /\ 0 <= K_SEC <= 2 ^ 22.
  Local Notation NMAX := D17b.ASU.MokA.MokRoomA.NMAX_A.
  Local Notation H := D17b.ASU.MokA.MokRoomA.H_A.
  Local Notation LIM := D17b.ASU.MokA.MokRoomA.LIM_A.
  Local Notation FPRE := (D17b.ASU.MokA.MokFreeA.FPRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM D17b.ASU.MokA.MokRoomA.CARVE_MAX_A D17b.ASU.MokA.MokRoomA.PTR_MAX_A
                            D17b.ASU.MokA.MokRoomA.SEC_MAX_A K_SEC D17b.ASU.MokA.MokRoomA.RMAP_MAX_A).

  Lemma hsafe_f_fds_fit : D17b.ASU.MokA.MokRulesFdsA.AFREE_SAFE_XF NMAX B6 L6 B8 NL0 NA0 N0 Y0 H FPRE.
  Proof. apply afree_safe_wf. exact D17b.ASU.MokA.MokRoomA.capc_A. Qed.

  Theorem hfr_fds_fit : D17b.ASU.MokA.MokLogicFdsA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (D17b.ASU.MokA.MokRulesA.OWNA_A LIM).
  Proof.
    exact (D17b.ASU.MokA.MokRulesFdsA.afree_fds_ok NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM FPRE hsafe_f_fds_fit
             (D17b.ASU.MokA.MokFreeFitA.hfpre_fit B6 L6 B8 NL0 NA0 N0 Y0 K_SEC HB) (D17b.ASU.MokA.MokHpreA.hoxpop_A LIM)).
  Qed.
End FreeFdsFitA.
