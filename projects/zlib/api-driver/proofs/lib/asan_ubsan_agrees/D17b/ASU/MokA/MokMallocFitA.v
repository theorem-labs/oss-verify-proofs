                                                                     
                                                                                                                           
                                                                                                   
                                        
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl AsanCtrlProps AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokStepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require AMallocKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokReqA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRoomA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokHpreA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require AMallocSafeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA MokLogicA MokRulesA MokReqA MokRoomA MokHpreA AMallocSafeA.
Import ListNotations.
Open Scope Z_scope.

Section MallocFitA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z).
  Hypothesis HB : 0 <= NL0 <= 2 ^ 30 /\ 0 <= NA0 <= 5 * 2 ^ 20 /\ 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45
                  /\ 0 <= K_SEC <= 2 ^ 22.
  Local Notation NMAX := D17b.ASU.MokA.MokRoomA.NMAX_A.
  Local Notation H := D17b.ASU.MokA.MokRoomA.H_A.
  Local Notation LIM := D17b.ASU.MokA.MokRoomA.LIM_A.
  Local Notation PRE := (D17b.ASU.MokA.AMallocSafeA.PRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM D17b.ASU.MokA.MokRoomA.CARVE_MAX_A D17b.ASU.MokA.MokRoomA.PTR_MAX_A
                           D17b.ASU.MokA.MokRoomA.SEC_MAX_A K_SEC D17b.ASU.MokA.MokRoomA.RMAP_MAX_A).

  Lemma hsafe_m_fit : D17b.ASU.MokA.MokRulesA.AMALLOC_SAFE_X NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H PRE.
  Proof using . apply D17b.ASU.MokA.AMallocSafeA.amalloc_safe_w; [exact D17b.ASU.MokA.MokRoomA.capc_A| apply Z.leb_le; vm_compute; reflexivity]. Qed.

  Lemma hpre_fit : forall X s mo RNG A k n kb,
    D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (D17b.ASU.MokA.MokRulesA.OWNA_A LIM) X s mo RNG A k -> D17b.ASU.MokA.MokReqA.REQOK_A X n ->
    k + D17b.ASU.MokA.MokInvA.kinc n <= kb -> kb <= K_SEC -> PRE (psa_m s) mo RNG A k n /\ n <= Q_MAX.
  Proof using HB. intros X s mo RNG A k n kb HI HR Hk Hkb. exact (D17b.ASU.MokA.MokHpreA.hpre_A B6 L6 B8 NL0 NA0 N0 Y0 K_SEC HB X s mo RNG A k n kb HI HR Hk Hkb). Qed.

                                                                                            
  Theorem amr_fit : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (D17b.ASU.MokA.MokRulesA.OWNA_A LIM) D17b.ASU.MokA.MokReqA.REQOK_A.
  Proof using HB.
    exact (D17b.ASU.MokA.MokRulesA.amalloc_rule_ok NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM PRE hsafe_m_fit D17b.ASU.MokA.MokReqA.REQOK_A
             hpre_fit (D17b.ASU.MokA.MokHpreA.hoxpush_A RESV LIM)).
  Qed.
End MallocFitA.
