(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitSoA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseM ZHooksS GzipCloseBlocks GzipCloseOutcome GzipCloseReplay.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU PinnedCloseSpecAU GzRepsCAU LibRepFullA kill_stmtSAU ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_s0kit LibRepA GzRhinvCAU KillKeepSA DriverRuntimeKitA
  DriverCloseDepthA DriverCloseEntryA DriverCloseReturnA DriverGzipSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCloseReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAUx.
Section Site.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Local Notation depth := DriverCloseDepthA.depth.
  Local Notation kit := DriverRuntimeKitA.kit.
  Local Notation LR := DriverAstrRepAU.rep.
  Let HR table m d ps LA LBL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH table m d ps LA LBL /\ KeepDefsSAU.astr_okSAU m.

  Definition close_spec := @PinnedCloseSpecAU.gzclose_spec_sAU_stmt rc
    (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA
    GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA
    GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv)
    resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA depth AciLocaleSAU.LOCP_SAU.

  Theorem fixed (native : close_spec) HA F d i g pv :
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
    DriverGzipSiteA.kill kit (HR HA) HP AI kill_stmtSAU.SAU_GZCLOSE depth kill_frame_gz (ZArmsModelSA.ZKGA resv g) pv F i d.
  Proof.
    intros slot reserved. unfold DriverGzipSiteA.kill.
    intros RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
      site fp mk di stack top stop alg GP TP RA A0 flags loc runtime budget.
    subst tp a0.
    destruct mk as (err & vat & vm & wf & chain & scratch & heap & [lib buffer] & tail).
    assert (mk : ArmStmtSAUx.MemInvKcA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA) HP AI F RNG i pv d s m c LA LBL).
    { exists err. do 7 (split; [eassumption|]). exact tail. }
    clear err vat vm wf chain scratch heap lib tail.
    destruct (DriverCloseEntryA.from_site resv HA F RNG i pv g d s m c LA LBL ra sp fc site fp mk di slot reserved
      stack stop alg RA flags loc runtime budget) as (range & pin & pre).
    assert (prefix : GzipPrintShadowAU.prefix_clean m).
    { destruct mk as [errno inv]. do 25 (destruct inv as [_ inv]). destruct inv as [env _].
      exact (proj1 (SAU_s0kit.pfx_of_penv RNG m (proj1 env) (proj2 env))). }
    pose proof (DriverCloseEntryA.model_ok resv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre) as ok.
    pose proof mk as (err & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & zt & _) & _).
    assert (owned : forall b, In b (GzStateS.gz_blks g) -> In b (map fst (d_blocks d))).
    { intros b in_g. destruct pre as (_ & _ & _ & mapped & _). destruct (mapped b in_g) as (k & found & _).
      exact (GzipCloseBlocks.mapped_id _ _ _ _ found). }
    destruct (GzipCloseOutcome.run d i g di ok zt owned budget) as (a & gh & run & shape).
    pose proof (native ra sp gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc (ac_L F) RNG m s (hclr i d) (ac_lb F ++ LA) LBL (ac_fk F)
      pv g (ac_lo F) (ac_ab F) (MState.unsigned_lit pv ltac:(lia)) (proj1 range) (GzipRuntimePinAU.make_pin _ _ _ _ pin prefix (proj2 runtime)) pre) as call.
    set (model := fun hk : ZHooksS.gzhooks ZHooksS.zgS => GzCloseM.gzclose_m hk g).
    pose proof (GzipCloseReplay.refine (ModelA.amallocD resv) ModelA.afreeD psegsAUS (NodesA.at_nodeA psegsAUS)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.fstepS Z RNG ZHooksD.G0 model (hclr i d) a gh s _ _ run call) as refined.
    pose proof (ArmBudLemSAU.implMDA_tall_and RNG _ s _ (fun p => psa_so (snd p) = psa_so s) _ refined
      (ZliftSExitSoA.zliftS_keeps psa_so (ModelA.amallocD resv) ModelA.afreeD
        (ZliftSExitSoA.amallocD_keeps_so resv) ZliftSExitSoA.afreeD_keeps_so Z ZHooksD.G0 model (hclr i d) s)) as execution.
    unfold ZArmsModelSA.ZKGA, ZArmsD.zkillD_gz.
    eapply KillKeepSA.implMDA_bindDS; [exact execution|].
    intros r d' s' RNG' ms' ((got & _ & ps & count & eqd) & stdout).
    cbn [fst snd] in eqd, stdout. subst d'.
    destruct (shape ps count) as (released & bounded & zt' & frame).
    apply KillKeepSA.implMDA_retDS. apply ExecF.evtF_done.
    exact (DriverAstrCloseReturnAU.from_call resv HA F RNG i pv g d s m c LA LBL ra sp fc gh ps r s' RNG' ms'
      gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      site fp mk di slot stack eq_refl pre buffer released bounded zt' frame stdout got).
  Qed.

  Theorem close (native : close_spec) F d i g pv :
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
    DriverGzipSiteA.kill kit LR HP AI kill_stmtSAU.SAU_GZCLOSE depth kill_frame_gz (ZArmsModelSA.ZKGA resv g) pv F i d.
  Proof.
    intros slot reserved. unfold DriverGzipSiteA.kill. intros until LBL.
    intros ctx fp (err & vat & vm & wf & chain & scratch & heap & [(table & rep) buffer] & tail).
    intros inv room top stop sp16 GP TP RA A0 flags locale runtime budget.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - eapply (fixed native table); try eassumption.
      exists err. do 6 (split; [eassumption|]). exact (conj (conj rep buffer) tail).
    - intros r st rng ms (kept & ret). split; [exact kept|].
      unfold kill_stmtSAU.kill_postPSAU in ret |- *.
      repeat lazymatch type of ret with ex _ => let w := fresh in destruct ret as [w ret]; exists w end.
      destruct ret as (pc & fc0 & (la & lb & er & v & m1 & w & c1 & sc & heap2 & [r1 buffer2] & after) & rest).
      split; [exact pc|]. split; [exact fc0|]. split; [|exact rest].
      exists la, lb, er. do 6 (split; [eassumption|]). split; [split; [now exists table|exact buffer2]|exact after].
  Qed.
End Site.
