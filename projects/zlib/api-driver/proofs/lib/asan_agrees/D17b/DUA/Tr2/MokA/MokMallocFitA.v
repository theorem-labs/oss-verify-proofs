(* The splice's malloc piece: MokInstA's malloc rule at the instance,
   with every hypothesis discharged by the lemma of its home text: HSAFE_M := AMallocSafeA.amalloc_safe_w at PRE_W (CAPC by
   MokRoomA.capc_A), HPRE := MokHpreA.hpre_A, HOXPUSH := hoxpush_A, at NMAX_A / H_A / LIM_A and the
   maxima. Open: the start bounds HB. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokStepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require AMallocKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRulesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokReqA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokRoomA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokHpreA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require AMallocSafeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA MokLogicA MokRulesA MokReqA MokRoomA MokHpreA AMallocSafeA.
Import ListNotations.
Open Scope Z_scope.

Section MallocFitA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z).
  Hypothesis HB : 0 <= NL0 <= 2 ^ 30 /\ 0 <= NA0 <= 5 * 2 ^ 20 /\ 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45
                  /\ 0 <= K_SEC <= 2 ^ 22.
  Local Notation NMAX := MokRoomA.NMAX_A.
  Local Notation H := MokRoomA.H_A.
  Local Notation LIM := MokRoomA.LIM_A.
  Local Notation PRE := (AMallocSafeA.PRE_W NMAX B6 L6 B8 NL0 NA0 N0 Y0 H LIM MokRoomA.CARVE_MAX_A MokRoomA.PTR_MAX_A
                           MokRoomA.SEC_MAX_A K_SEC MokRoomA.RMAP_MAX_A).

  Lemma hsafe_m_fit : MokRulesA.AMALLOC_SAFE_X NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H PRE.
  Proof using . apply AMallocSafeA.amalloc_safe_w; [exact MokRoomA.capc_A| apply Z.leb_le; vm_compute; reflexivity]. Qed.

  Lemma hpre_fit : forall X s mo RNG A k n kb,
    MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (MokRulesA.OWNA_A LIM) X s mo RNG A k -> MokReqA.REQOK_A X n ->
    k + MokInvA.kinc n <= kb -> kb <= K_SEC -> PRE (psa_m s) mo RNG A k n /\ n <= Q_MAX.
  Proof using HB. intros X s mo RNG A k n kb HI HR Hk Hkb. exact (MokHpreA.hpre_A B6 L6 B8 NL0 NA0 N0 Y0 K_SEC HB X s mo RNG A k n kb HI HR Hk Hkb). Qed.

  (** MokInstA's AMR_inst at the instance, every hypothesis by the lemma of its home text *)
  Theorem amr_fit : MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (MokRulesA.OWNA_A LIM) MokReqA.REQOK_A.
  Proof using HB.
    exact (MokRulesA.amalloc_rule_ok NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM PRE hsafe_m_fit MokReqA.REQOK_A
             hpre_fit (MokHpreA.hoxpush_A RESV LIM)).
  Qed.
End MallocFitA.
