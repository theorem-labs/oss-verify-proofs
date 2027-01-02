                                                                                                                      
                                                                                                                      
                                                                                                                      
                                                                                                                         
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSimProg AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokCapsA MokRulesA MokIoA MokOwnXA.
Import ListNotations.
Open Scope Z_scope.

Section MokInstA.
  Context {rc : runConstT}.
  Variable NMAX : nat.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z) (LIM : Z).
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Local Notation OWNA := (D17b.ASU.MokA.MokRulesA.OWNA_A LIM).
  Local Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).

  Variable PRE : astate -> Model -> footprint -> alw -> Z -> Z -> Prop.
  Variable FPRE : astate -> Model -> footprint -> alw -> Z -> aptr -> Prop.
  Hypothesis HSAFE_M : D17b.ASU.MokA.MokRulesA.AMALLOC_SAFE_X NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H PRE.
  Hypothesis HSAFE_F : D17b.ASU.MokA.MokRulesA.AFREE_SAFE_X NMAX B6 L6 B8 NL0 NA0 N0 Y0 H FPRE.
  Hypothesis HPRE : forall X s mo RNG A k n kb,
    D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA X s mo RNG A k -> REQOK X n ->
    k + MokInvA.kinc n <= kb -> kb <= K_SEC -> PRE (psa_m s) mo RNG A k n /\ n <= Q_MAX.
  Hypothesis HFPRE : forall X p n s mo RNG A k,
    D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA ((p, n) :: X) s mo RNG A k -> FPRE (psa_m s) mo RNG A k p.
  Hypothesis MI2 : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> RSimProg.io_node n ->
    minv (strip mo) -> m_halted mo = None -> minv (strip mo') /\ m_halted mo' = None.
                                                                                       
  Hypothesis HOXPUSH : forall X s mo st' p n, OWNA X s mo -> REQOK X n ->
    AsanQTotM.amalloc_post (RESV ++ asec_ranges (psa_m s)) ATOP (psa_m s) n (st', Some p) ->
    D17b.ASU.MokA.MokOwnXA.OWNX ((p, n) :: X) st'.
  Hypothesis HOXPOP : forall X p n s mo st', OWNA ((p, n) :: X) s mo -> D17b.ASU.MokA.MokRulesA.afree_xpost (psa_m s) p st' ->
    D17b.ASU.MokA.MokOwnXA.OWNX X st'.

  Definition AMR_inst : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK :=
    D17b.ASU.MokA.MokRulesA.amalloc_rule_ok NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM PRE HSAFE_M REQOK HPRE HOXPUSH.
  Definition HFR_inst : D17b.ASU.MokA.MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA :=
    D17b.ASU.MokA.MokRulesA.afree_rule_ok NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM FPRE HSAFE_F HFPRE HOXPOP.
  Definition IOR_inst : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA :=
    D17b.ASU.MokA.MokIoA.io_rule_ok NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM MI2.

  Lemma RPR_inst : @D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX _ RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA DslZlib.zt DslZlib.zobj LOGOK.
  Proof.
    eapply D17b.ASU.MokA.MokLogicA.replay_rule.
    - exact AMR_inst.
    - exact HFR_inst.
    - exact (D17b.ASU.MokA.MokRulesA.OWNA_A_perm LIM).
    - exact (D17b.ASU.MokA.MokCapsA.LZA_ok REQOK).
    - exact (D17b.ASU.MokA.MokCapsA.LZD_ok REQOK).
    - exact (D17b.ASU.MokA.MokCapsA.LZF_ok REQOK).
  Qed.
End MokInstA.
