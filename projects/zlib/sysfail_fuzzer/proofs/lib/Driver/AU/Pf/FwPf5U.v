(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState GzErrorS GzErrorRun GzFlushM GzWriteRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FwPf4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzFlushMFacts.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section FwPf5U.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation liftAU := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

  Lemma gzf5_splitA : forall (RNG : footprint) (d : DSA) (g : gzst) (flush : Z) (s : PStateA)
      (Q1 : gzst * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) = false ->
    SysState.sys_wf (DslZlibS.zt_sys (d_t d)) ->
    GzWriteRun.gz_wokw g ->
    implMDA RNG (liftAU (fun hk => GzErrorS.gz_error_h hk g Z_OK None) d) s Q1 ms ->
    (forall d1 s1 RNG1 ms1, Q1 (gz_error_m g Z_OK None None, d1) s1 RNG1 ms1 ->
       implMDA RNG1 (liftAU (fun hk => GzFlushMFacts.K1 (gz_error_m g Z_OK None None) flush hk) d1) s1 Q ms1) ->
    implMDA RNG (liftAU (fun hk => GzFlushM.gzflush_m hk g flush) d) s Q ms.
  Proof.
    intros RNG d g flush s Q1 Q ms B SW W HM K.
    assert (W' : GzWriteRun.gz_wokw (gz_error_m g Z_OK None None)) by exact (GzErrorRun.gz_error_m_wokw g Z_OK None None W).
    destruct W as (_ & HA & _).
    destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g Z_OK (gz_blks g) HA (Permutation_refl _) (ZHooksS.gs0 d) SW)
      as (a1 & gh1 & es & E1 & _ & S1 & C1 & _ & _ & _ & _ & _ & SW1 & (_ & Ea1)).
    subst a1.
    destruct gh1 as [t1 sc1 cf1 s1 e1 l1]. cbn in S1, C1, SW1. subst sc1 cf1.
    destruct (GzFlushMFacts.K1_run (gz_error_m g Z_OK None None) flush (ZHooksS.mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 []) W' SW1)
      as (b & gh2 & E2 & S2 & C2).
    destruct gh2 as [t2 sc2 cf2 s2 e2 l2]. cbn in S2, C2. subst sc2 cf2.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
             (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => GzFlushMFacts.K1 g1 flush hk)) _ d s Q ms).
    { cbv beta. rewrite (FwPf4.flush_m_goA (ZHooksS.hooksS ZHooksD.G0) g flush B). reflexivity. }
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0
             (fun hk => GzErrorS.gz_error_h hk g Z_OK None) (fun g1 hk => GzFlushMFacts.K1 g1 flush hk) d
             (gz_error_m g Z_OK None None) t1 s1 e1 l1 b t2 s2 e2 l2 s Q1 Q ms).
    - exact E1.
    - intros l.
      pose proof (GzFlushMFacts.K1_lfr (gz_error_m g Z_OK None None) flush (ZHooksS.mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 []) b _ E2 l)
        as E3.
      cbn [GzRunFacts.gs_app ZHooksS.gs_with ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys
           ZHooksS.gs_errno ZHooksS.gs_log app] in E3.
      exact E3.
    - exact HM.
    - exact K.
  Qed.
End FwPf5U.
