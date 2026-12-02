(* The splice's free piece: MokInstA's free rule at the instance,
   every hypothesis by the lemma of its home text: HSAFE_F := MokFreeA.afree_safe_w at FPRE_W (CAPC by MokRoomA.capc_A), HFPRE :=
   MokHpreA.hfpre_A, HOXPOP := hoxpop_A, at NMAX_A / H_A / LIM_A and the maxima. Open: HB. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl AsanCtrlProps AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainExport.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HighWaterA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HwFaA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require RSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokKernA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvXA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStepE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStepF2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require AMallocKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRulesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRoomA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokHpreA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokFreeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA MokLogicA MokRulesA MokRoomA MokHpreA MokFreeA.
Import ListNotations.
Open Scope Z_scope.

Section FreeFitA.
  Context {rc : runConstT}.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z).
  Hypothesis HB : 0 <= NL0 <= 2 ^ 30 /\ 0 <= NA0 <= 5 * 2 ^ 20 /\ 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45
                  /\ 0 <= K_SEC <= 2 ^ 22.
  Local Notation NMAX := MokRoomA.NMAX_A.
  Local Notation H := MokRoomA.H_A.
  Local Notation LIM := MokRoomA.LIM_A.
  Local Notation FPRE := (MokFreeA.FPRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM MokRoomA.CARVE_MAX_A MokRoomA.PTR_MAX_A
                            MokRoomA.SEC_MAX_A K_SEC MokRoomA.RMAP_MAX_A).

  Lemma hsafe_f_fit : MokRulesA.AFREE_SAFE_X NMAX B6 L6 B8 NL0 NA0 N0 Y0 H FPRE.
  Proof using . apply MokFreeA.afree_safe_w. exact MokRoomA.capc_A. Qed.

  Lemma hfpre_fit : forall X p n s mo RNG A k,
    MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (MokRulesA.OWNA_A LIM) ((p, n) :: X) s mo RNG A k ->
    FPRE (psa_m s) mo RNG A k p.
  Proof using HB. intros X p n s mo RNG A k HI. exact (MokHpreA.hfpre_A B6 L6 B8 NL0 NA0 N0 Y0 K_SEC HB X p n s mo RNG A k HI). Qed.

  (** MokInstA's HFR_inst at the instance, every hypothesis by the lemma of its home text *)
  Theorem hfr_fit : MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (MokRulesA.OWNA_A LIM).
  Proof using HB.
    exact (MokRulesA.afree_rule_ok NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM FPRE hsafe_f_fit hfpre_fit
             (MokHpreA.hoxpop_A LIM)).
  Qed.
End FreeFitA.
