(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslRun.
Import -(notations) DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzqM ZHooksS GzipDirectRun GzReadM GzReadRun GzRunFacts GzWrErrno SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDirectFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
Local Open Scope Z_scope.
#[local] Abbreviation footprint := ExecF.footprint.
#[local] Abbreviation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

Section Direct.
  Context {rc : runConstT}.
  Lemma facts resv RNG (d:DS) s i g (Q:(Z*gzst)*DS->PStateA->footprint->machine_state->Prop) ms :
    dinv d -> h_p (nthN i (d_h d) h_empty)=Some (ZO_gz g) ->
    Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->
    d_alloc_n d + 4 < 2^31 -> SysState.sys_wf (zt_sys (d_t d)) ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g) -> GzReadRun.gz_msgok g -> ZtInvU.ZT_ERRNO_RANGE d ->
    implMDA RNG (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fun hk=>GzqM.gzdirect_hm hk g) d) s Q ms ->
    implMDA RNG (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fun hk=>GzqM.gzdirect_hm hk g) d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ fst (fst r)=GzqS.gzdirect_m (snd (fst r)) /\ GzipDirectRun.changed g (snd (fst r))
        /\ GzArmCallSAU.zlift_exitA d (snd r) /\ d_alloc_n d <= d_alloc_n (snd r) <= d_alloc_n d + 4
        /\ ZtInvU.ZT_ERRNO_RANGE (snd r) /\ psa_so s'=psa_so s
        /\ ZliftSRefileA.gz_refile_facts d (snd r) i g (snd (fst r)) 4) ms.
  Proof.
    intros DI HG PB AC SW RH MO E0 H.
    destruct (GzipDirectRun.read_inputs g RH MO) as [RIE KS].
    pose proof (GzipDirectFacts.gzdirect_runB55 g RIE MO) as bounds.
    destruct (bounds (ZHooksS.gs0 d) SW) as (q & gh & es & RUN & _ & _ & _ & _ & TK & NT & _).
    destruct (GzipDirectFacts.gzdirect_keeps55 (ZHooksS.hooksS ZHooksD.G0) g KS _ q gh I RUN) as [[VR change] _].
    pose proof (GzWrErrno.gzdirect_hm_errno ZHooksD.G0 g (ZHooksS.gs0 d) q gh E0 RUN) as ER.
    pose proof (ArmBudLemSAU.implMDA_tall_and RNG _ s Q (fun p : ((Z*gzst)*DS)*PStateA => psa_so (snd p)=psa_so s) ms H
      (ZliftSExitSoA.zliftS_keeps psa_so (amallocD resv) afreeD (ZliftSExitSoA.amallocD_keeps_so resv)
        ZliftSExitSoA.afreeD_keeps_so (Z*gzst) ZHooksD.G0 (fun hk=>GzqM.gzdirect_hm hk g) d s)) as H1.
    pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD resv) afreeD RNG _ ZHooksD.G0
      (fun hk=>GzqM.gzdirect_hm hk g) d _ gh s _ ms RUN H1) as H2.
    pose proof (ZliftSRefileA.zliftS_refile psegsAUS _ _ (amallocD resv) afreeD RNG (Z*gzst) ZHooksD.G0
      (fun hk=>GzqM.gzdirect_hm hk g) snd (GzipDirectFacts.rdir55 g) 4 4 d i g s _ ms
      bounds (fun a kept H=>proj1 H) SW HG PB
      (proj2 (di_ids _ DI)) (proj1 (di_ids _ DI)) (proj1 (vw_alloc_n _ (di_wf _ DI))) ltac:(lia) H2) as H3.
    eapply implMDA_mono;[exact H3|]. intros [g' d'] s' R' ms' (((POST & SO) & EQ & ZE & AT & ET) & RF).
    cbn [fst snd] in *. subst q.
    assert (N : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 4).
    { rewrite AT, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs0 ZHooksS.gs_tick].
      pose proof (vw_alloc_n _ (di_wf _ DI)). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    unfold ZtInvU.ZT_ERRNO_RANGE. rewrite ET. exact (conj POST (conj VR (conj change (conj ZE (conj N (conj ER (conj SO RF))))))).
  Qed.
End Direct.
