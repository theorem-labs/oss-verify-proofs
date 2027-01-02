(*           (side-2 MODEL-OK, the splice's rule layer at the instance; r0           , NEW, DEV): MokDrvA.DRV_T's rule
   hypotheses (IOR / AMR / HFR / RPR / OWNA_so / OWNA_perm) at OWNA := MokRulesA.OWNA_A, LOGOK := MokCapsA.LOGOK, from
   MokRulesA / MokIoA / MokCapsA / MokLogicA.replay_rule, with the walks' AMALLOC_SAFE_X / AFREE_SAFE_X, the room ties
   HPRE / HFPRE (piece B) and J3's MI2 as Section hypotheses. A fit check of the pieces' arities, ahead of the splice. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require RSimProg AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokCapsA MokRulesA MokIoA MokOwnXA.
Import ListNotations.
Open Scope Z_scope.

Section MokInstA.
  Context {rc : runConstT}.
  Variable NMAX : nat.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z) (LIM : Z).
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Local Notation OWNA := (MokRulesA.OWNA_A LIM).
  Local Notation LOGOK := (MokCapsA.LOGOK REQOK).

  Variable PRE : astate -> Model -> footprint -> alw -> Z -> Z -> Prop.
  Variable FPRE : astate -> Model -> footprint -> alw -> Z -> aptr -> Prop.
  Hypothesis HSAFE_M : MokRulesA.AMALLOC_SAFE_X NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 H PRE.
  Hypothesis HSAFE_F : MokRulesA.AFREE_SAFE_X NMAX B6 L6 B8 NL0 NA0 N0 Y0 H FPRE.
  Hypothesis HPRE : forall X s mo RNG A k n kb,
    MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA X s mo RNG A k -> REQOK X n ->
    k + MokInvA.kinc n <= kb -> kb <= K_SEC -> PRE (psa_m s) mo RNG A k n /\ n <= Q_MAX.
  Hypothesis HFPRE : forall X p n s mo RNG A k,
    MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA ((p, n) :: X) s mo RNG A k -> FPRE (psa_m s) mo RNG A k p.
  Hypothesis MI2 : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> RSimProg.io_node n ->
    minv (strip mo) -> m_halted mo = None -> minv (strip mo') /\ m_halted mo' = None.
  (** r1 (MokRulesA r5): OWNX's malloc / free steps (       's ownx_push / ownx_pop) *)
  Hypothesis HOXPUSH : forall X s mo st' p n, OWNA X s mo -> REQOK X n ->
    AsanQTotM.amalloc_post (RESV ++ asec_ranges (psa_m s)) ATOP (psa_m s) n (st', Some p) ->
    MokOwnXA.OWNX ((p, n) :: X) st'.
  Hypothesis HOXPOP : forall X p n s mo st', OWNA ((p, n) :: X) s mo -> MokRulesA.afree_xpost (psa_m s) p st' ->
    MokOwnXA.OWNX X st'.

  Definition AMR_inst : MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK :=
    MokRulesA.amalloc_rule_ok NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM PRE HSAFE_M REQOK HPRE HOXPUSH.
  Definition HFR_inst : MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA :=
    MokRulesA.afree_rule_ok NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM FPRE HSAFE_F HFPRE HOXPOP.
  Definition IOR_inst : MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA :=
    MokIoA.io_rule_ok NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H LIM MI2.

  Lemma RPR_inst : @MokLogicA.REPLAY_RULE NMAX _ RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA DslZlib.zt DslZlib.zobj LOGOK.
  Proof.
    eapply MokLogicA.replay_rule.
    - exact AMR_inst.
    - exact HFR_inst.
    - exact (MokRulesA.OWNA_A_perm LIM).
    - exact (MokCapsA.LZA_ok REQOK).
    - exact (MokCapsA.LZD_ok REQOK).
    - exact (MokCapsA.LZF_ok REQOK).
  Qed.
End MokInstA.
