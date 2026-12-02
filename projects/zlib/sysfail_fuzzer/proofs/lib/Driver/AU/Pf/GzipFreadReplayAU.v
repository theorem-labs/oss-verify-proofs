(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReplayAU GzipGetcReadTraceAU GzipFreadReadResultAU GzipFreadRetryModelAU GzipFreadRejectModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzGrowS_proof GzRdErrno GzReadRun GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdRunWC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
Local Open Scope Z_scope.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Module Model := GzipFreadModel.
Module Read := GzipGetcReadTraceAU.

Section Replay.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma lift_selected R m d lib p g size items slot s ms Q :
  handle m d lib p g -> GzStateS.gz_mode g=GzStateS.GZ_READ -> (GzStateS.gz_again g=0 ->
  GzReadM.gz_serious g=false \/ 0<GzStateS.gz_have g) -> GzBoundS.gz_bndU g ->
  0<=size -> 0<=items -> (size*items=0 -> GzStateS.gz_again g<>0) -> (size*items<=32768 \/ 2^64<=size*items) -> dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) ->
  h_p (nthN slot (d_h d) h_empty)=Some (DslZlibS.ZO_gz g) ->
  Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
  d_alloc_n d+9<2^31 -> impl R (Model.read resv size items g d) s Q ms ->
  impl R (Model.read resv size items g d) s (fun r sx Rx mx=>let '(((v,bytes),g'),dx):=r in
    Q r sx Rx mx /\ ZliftSRefileA.gz_refile_facts d dx slot g g' 9 /\ GzArmCallSAU.zlift_exitA d dx /\ psa_so sx=psa_so s /\
    d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+9 /\ ZtInvU.ZT_ERRNO_RANGE dx /\
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g'<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP /\
    GzStateS.gz_mode g'=GzStateS.GZ_READ /\ GzReadRun.gz_rdWB g' /\ Forall (fun b=>0<=b<256) bytes) ms.
Proof.
  intros hand mode status bound sz it zero_retry width inv errno wf hit perm room native.
  pose proof (GzipGetcReplayAU.entry m d lib p g hand mode) as entry.
  destruct (GzRdRunWC.gzfread_runK g size items entry ltac:(lia) ltac:(lia)) as [j facts].
  change (GzRunFacts.gz_runL 9 j ZHooksD.G0 (Model.fread size items g) (GzStateS.gz_blks g)
    (fun r kept=>Permutation (GzStateS.gz_blks (snd r)) kept)) in facts.
  destruct (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ facts (ZHooksS.gs0 d) eq_refl wf)
    as ([[v bytes] g'] & gh & trace & _ & _ & _ & tick & cost & _).
  assert (result:GzStateS.gz_mode g'=GzStateS.GZ_READ /\ GzReadRun.gz_rdWB g' /\ Forall (fun b=>0<=b<256) bytes).
  { destruct width as [width|high].
    2:{ exact (GzipFreadRejectModelAU.facts size items g m d lib p v bytes g' gh mode ltac:(nia) high hand wf trace). }
    destruct (Z.eq_dec (GzStateS.gz_again g) 0) as [idle|retry].
    - specialize (status idle). assert (size*items<>0) by (intros z;exact (zero_retry z idle)).
      destruct (Read.read_facts_at (size*items) m d lib p g fuel (GzRdSFuel.GZ_RD_SFUEL g) ltac:(nia) hand mode (ZHooksS.gs0 d) wf)
        as ([bs gx] & ghost & es & inner & _ & _ & _ & _ & _ & _ & _ & _ & _ & relation & octets).
      pose proof trace as both. rewrite GzipFreadReadResultAU.model in both by (first [assumption|nia]).
      unfold ZIface.sbind in both. change (GzipFreadReadResultAU.inner g (size*items) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((bs,gx),ghost)) in inner.
      rewrite inner in both. injection both as _ <- <- _. destruct relation as (((rh & _) & _) & wb & _).
      exact (conj (proj1 rh) (conj wb octets)).
    - destruct (Z.eq_dec (size*items) 0) as [z|nonempty].
      + exact (GzipFreadRetryModelAU.empty_facts size items g m d lib p v bytes g' gh mode retry z hand wf trace).
      + exact (GzipFreadRetryModelAU.facts size items g m d lib p v bytes g' gh mode retry ltac:(nia) hand wf trace). }
  pose proof (GzGrowS_proof.gzfread_grow g fuel fuel (GzRdSFuel.GZ_RD_SFUEL g) size items (ZHooksS.gs0 d)
    (v,bytes,g') gh entry bound ltac:(lia) ltac:(lia) ltac:(lia) wf trace (proj1 bound)) as [low grow].
  pose proof (GzGrowArmsS_proof.gz_fread_arm_cap size items ltac:(lia) ltac:(lia) ltac:(lia)) as cap.
  pose proof (di_wf _ inv) as vm. pose proof (vw_alloc_n _ vm) as an. destruct (di_ids _ inv) as [ids nd].
  change (ZHooksS.gs_tick gh=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (d_alloc_n d)) in tick.
  pose proof (eq_trans tick (write_ticks44 (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (d_alloc_n d) ltac:(lia) ltac:(lia))) as counted.
  pose proof (ArmBudLemSAU.implMDA_tall_and R _ s Q (fun x:(((Z*list Z)*g44)*ds44)*PStateA=>psa_so (snd x)=psa_so s) ms native
    (ZliftSExitSoA.zliftS_keeps psa_so (amallocD resv) afreeD (ZliftSExitSoA.amallocD_keeps_so resv) ZliftSExitSoA.afreeD_keeps_so
      _ ZHooksD.G0 (Model.fread size items g) d s)) as kept.
  pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 (Model.fread size items g)
    d (v,bytes,g') gh s _ ms trace kept) as exited.
  eapply ImplAKit.implMDA_mono.
  - eapply (ZliftSRefileA.zliftS_refile psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 (Model.fread size items g) snd
      _ 9 j d slot g s _ ms facts);first [intros a k same;exact same|eassumption|solve [lia]].
  - intros [[[ret data] final] dx] sx Rx mx (((done & so) & same & exit & al & er) & filed).
    cbn [fst snd] in same,exit,al,er,filed. injection same as -> -> ->.
    split;[exact done|]. split;[exact filed|]. split;[exact exit|]. split;[exact so|]. split;[lia|].
    split;[unfold ZtInvU.ZT_ERRNO_RANGE;rewrite er;exact (GzRdErrno.gzfread_errno ZHooksD.G0 fuel fuel (GzRdSFuel.GZ_RD_SFUEL g)
      fuel size items g (ZHooksS.gs0 d) (v,bytes,g') gh errno trace)|].
    cbn [fst snd] in grow. split;[exact low|]. split;[lia|exact result].
Qed.
Lemma lift_bounded R m d lib p g size items slot s ms Q :
  handle m d lib p g -> GzStateS.gz_mode g=GzStateS.GZ_READ -> (GzStateS.gz_again g=0 ->
  GzReadM.gz_serious g=false \/ 0<GzStateS.gz_have g) -> GzBoundS.gz_bndU g ->
  0<=size -> 0<=items -> (size*items=0 -> GzStateS.gz_again g<>0) -> size*items<=32768 -> dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) ->
  h_p (nthN slot (d_h d) h_empty)=Some (DslZlibS.ZO_gz g) ->
  Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
  d_alloc_n d+9<2^31 -> impl R (Model.read resv size items g d) s Q ms ->
  impl R (Model.read resv size items g d) s (fun r sx Rx mx=>let '(((v,bytes),g'),dx):=r in
    Q r sx Rx mx /\ ZliftSRefileA.gz_refile_facts d dx slot g g' 9 /\ GzArmCallSAU.zlift_exitA d dx /\ psa_so sx=psa_so s /\
    d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+9 /\ ZtInvU.ZT_ERRNO_RANGE dx /\
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g'<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP /\
    GzStateS.gz_mode g'=GzStateS.GZ_READ /\ GzReadRun.gz_rdWB g' /\ Forall (fun b=>0<=b<256) bytes) ms.
Proof.
  intros hand mode status bound sz it zero_retry width. apply lift_selected with (m:=m)(lib:=lib)(p:=p);auto.
Qed.
Lemma lift_positive R m d lib p g size items slot s ms Q :
  handle m d lib p g -> GzStateS.gz_mode g=GzStateS.GZ_READ -> (GzStateS.gz_again g=0 ->
  GzReadM.gz_serious g=false \/ 0<GzStateS.gz_have g) -> GzBoundS.gz_bndU g ->
  0<size -> 0<items -> size*items<=32768 -> dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) ->
  h_p (nthN slot (d_h d) h_empty)=Some (DslZlibS.ZO_gz g) ->
  Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
  d_alloc_n d+9<2^31 -> impl R (Model.read resv size items g d) s Q ms ->
  impl R (Model.read resv size items g d) s (fun r sx Rx mx=>let '(((v,bytes),g'),dx):=r in
    Q r sx Rx mx /\ ZliftSRefileA.gz_refile_facts d dx slot g g' 9 /\ GzArmCallSAU.zlift_exitA d dx /\ psa_so sx=psa_so s /\
    d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+9 /\ ZtInvU.ZT_ERRNO_RANGE dx /\
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g'<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP /\
    GzStateS.gz_mode g'=GzStateS.GZ_READ /\ GzReadRun.gz_rdWB g' /\ Forall (fun b=>0<=b<256) bytes) ms.
Proof.
  intros hand mode status bound sz it. apply lift_bounded with (m:=m)(lib:=lib)(p:=p);first [assumption|lia|intros z;nia].
Qed.
Lemma lift R m d lib p g size items slot s ms Q :
  handle m d lib p g -> GzStateS.gz_mode g=GzStateS.GZ_READ -> GzStateS.gz_again g=0 ->
  (GzReadM.gz_serious g=false \/ 0<GzStateS.gz_have g) -> GzBoundS.gz_bndU g ->
  0<size -> 0<items -> size*items<=32768 -> dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) ->
  h_p (nthN slot (d_h d) h_empty)=Some (DslZlibS.ZO_gz g) ->
  Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
  d_alloc_n d+9<2^31 -> impl R (Model.read resv size items g d) s Q ms ->
  impl R (Model.read resv size items g d) s (fun r sx Rx mx=>let '(((v,bytes),g'),dx):=r in
    Q r sx Rx mx /\ ZliftSRefileA.gz_refile_facts d dx slot g g' 9 /\ GzArmCallSAU.zlift_exitA d dx /\ psa_so sx=psa_so s /\
    d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+9 /\ ZtInvU.ZT_ERRNO_RANGE dx /\
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g'<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP /\
    GzStateS.gz_mode g'=GzStateS.GZ_READ /\ GzReadRun.gz_rdWB g' /\ Forall (fun b=>0<=b<256) bytes) ms.
Proof. intros hand mode idle status. exact (lift_positive R m d lib p g size items slot s ms Q hand mode (fun _=>status)). Qed.
End Replay.
