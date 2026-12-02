(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzGrowS_proof GzRdErrno GzRdOpsM GzReadM GzReadRunPd GzReadDecompBPf GzRdWBridge GzRdSFuel GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS GzRdRunW GzRdRunWPS GzGrowArmsS GzGrowArmsS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Definition model g := fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel (GzRdSFuel.GZ_RD_SFUEL g) fuel g.
Lemma entry m d lib p g : handle m d lib p g -> GzStateS.gz_mode g=GzStateS.GZ_READ -> GzRdDinvS.rd_entry g.
Proof.
  intros hand mode. destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  pose proof rh as (_ & _ & buffers & _). split;[|auto].
  split;[exact (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 (proj2 hand)))|].
  split;[left;auto|]. split;[|exact (GzipGetcInvokeAU.msgok m d lib p g hand)].
  intros none. destruct buffers as [(size & i & o)|(size & _)];[auto|lia].
Qed.
Lemma run g : GzRdDinvS.rd_entry g -> exists j, GzRunFacts.gz_runL 9 j ZHooksD.G0 (model g) (GzStateS.gz_blks g)
    (fun a kept=>Permutation (GzStateS.gz_blks (snd a)) kept).
Proof.
  assert (law:GzRdRunW.gzgetc_runK_stmt).
  { eapply GzRdRunWPS.gzgetc_runK_of;first [exact GzReadRunPd.gz_fetch_runPdL|exact GzReadRunPd.gz_fetch_runPdS|
       exact GzReadDecompBPf.gz_decomp_user_runPdL_B|exact GzReadDecompBPf.gz_decomp_user_runPdS_B|exact GzRdWBridge.gz_rdW_of_oi|exact GzReadRunPd.gz_look_runW]. }
  exact (law g).
Qed.
Section Replay.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma lift R m d lib p g slot s ms Q :
  handle m d lib p g -> GzStateS.gz_mode g=GzStateS.GZ_READ -> GzBoundS.gz_bndU g ->
  dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) ->
  h_p (nthN slot (d_h d) h_empty)=Some (DslZlibS.ZO_gz g) -> Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
  d_alloc_n d+32<2^31 ->
  impl R (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (model g) d) s Q ms ->
  impl R (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (model g) d) s (fun r sx Rx mx=>let '((val,g'),dx):=r in
    Q r sx Rx mx /\ ZliftSRefileA.gz_refile_facts d dx slot g g' 9 /\ GzArmCallSAU.zlift_exitA d dx /\ psa_so sx=psa_so s /\
    d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+9 /\ GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g'<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP /\ ZtInvU.ZT_ERRNO_RANGE dx) ms.
Proof.
  intros hand mode bound inv errno wf slot0 perm budget native.
  pose proof (entry m d lib p g hand mode) as rd.
  destruct (run g rd) as [j facts]. pose proof (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ facts) as law.
  destruct (law (ZHooksS.gs0 d) eq_refl wf) as ([val g'] & gh & trace & schedule & config & events & tick & cost & _).
  pose proof (GzGrowS_proof.gzgetc_grow g fuel fuel (GzRdSFuel.GZ_RD_SFUEL g) (ZHooksS.gs0 d) (val,g') gh rd bound wf trace (proj1 bound)) as (low & sum).
  pose proof (GzGrowArmsS_proof.gz_getc_arm_cap) as step. cbn [snd] in low,sum.
  pose proof (di_wf _ inv) as vm. pose proof (vw_alloc_n _ vm) as an. destruct (di_ids _ inv) as [ids nd].
  change (ZHooksS.gs_tick gh=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (d_alloc_n d)) in tick.
  assert (counted:ZHooksS.gs_tick gh=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh))).
  { etransitivity;[exact tick|apply write_ticks44;lia]. }
  pose proof (ArmBudLemSAU.implMDA_tall_and R _ s Q (fun x:((Z*g44)*ds44)*PStateA=>psa_so (snd x)=psa_so s) ms native
    (ZliftSExitSoA.zliftS_keeps psa_so (amallocD resv) afreeD (ZliftSExitSoA.amallocD_keeps_so resv) ZliftSExitSoA.afreeD_keeps_so _ ZHooksD.G0 (model g) d s)) as preserved.
  pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 (model g) d (val,g') gh s _ ms trace preserved) as exit.
  eapply ImplAKit.implMDA_mono.
  - eapply (ZliftSRefileA.zliftS_refile psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 (model g) snd _ 9 j d slot g s _ ms facts);
      first [intros a kept same;exact same|exact wf|exact slot0|exact perm|exact nd|exact ids|solve [lia]|exact exit].
  - intros [[v g0] dx] sx Rx mx (((done & so) & same & ze & al & er) & filed). cbn [fst snd] in same,al,er,ze,filed. injection same as -> ->.
    split;[exact done|]. split;[exact filed|]. split;[exact ze|]. split;[exact so|]. split;[lia|]. split;[exact low|].
    split;[unfold GzGrowArmsS.gz_getc_arm_cap_stmt in step;lia|]. unfold ZtInvU.ZT_ERRNO_RANGE;rewrite er.
    exact (GzRdErrno.gzgetc_errno ZHooksD.G0 fuel fuel (GzRdSFuel.GZ_RD_SFUEL g) fuel g (ZHooksS.gs0 d) (val,g') gh errno trace).
Qed.
End Replay.
