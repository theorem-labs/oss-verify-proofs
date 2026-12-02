(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReplayAU GzipGetcReadTraceAU GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA ZliftSExitSoA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzGrowS_proof GzRdErrno GzReadRun GzReadM GzRdSFuel GzReadFuel GzBytesS GzBytesLC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadRunW2PfS GzGrowArmsS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ZArmsRun39S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadRunLenC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcBytesP GzLiftSeqP Arm39Facts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.

Local Open Scope Z_scope.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Definition model len g := fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel (GzRdSFuel.GZ_RD_SFUEL g) fuel len g.

Section Replay.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation read len g := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (model len g)).
Lemma lift R m d lib p g len slot s ms Q :
  handle m d lib p g -> GzStateS.gz_mode g=GzStateS.GZ_READ -> GzBoundS.gz_bndU g -> 0<=len<=32768 ->
  dinv d -> ZtInvU.ZT_ERRNO_RANGE d -> SysState.sys_wf (zt_sys (d_t d)) ->
  h_p (nthN slot (d_h d) h_empty)=Some (DslZlibS.ZO_gz g) ->
  Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
  d_alloc_n d+9<2^31 -> impl R (read len g d) s Q ms ->
  impl R (read len g d) s (fun r sx Rx mx=>let '(((val,bytes),g'),dx):=r in
    Q r sx Rx mx /\ ZliftSRefileA.gz_refile_facts d dx slot g g' 9 /\ GzArmCallSAU.zlift_exitA d dx /\ psa_so sx=psa_so s /\
    d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+9 /\ ZtInvU.ZT_ERRNO_RANGE dx /\ SysState.sys_wf (zt_sys (d_t dx)) /\
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g'<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP /\
    GzStateS.gz_mode g'=GzStateS.GZ_READ /\ GzReadRun.gz_rdWB g' /\ GzStateS.gz_self g'=GzStateS.gz_self g /\
    -1<=val<=len /\ (0<val -> val=Z.of_nat (length bytes)) /\ Z.of_nat (length bytes)<=len /\ Forall (fun b=>0<=b<256) bytes /\
    exists gh, model len g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((val,bytes,g'),gh) /\
      zt_sys (d_t dx)=ZHooksS.gs_sys gh /\ zt_errno (d_t dx)=ZHooksS.gs_errno gh /\ d_alloc_n dx=ZHooksS.gs_tick gh) ms.
Proof.
  intros hand mode bound length_ok inv errno wf hit perm room native.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & _).
  pose proof (conj rh (GzipGetcInvokeAU.msgok m d lib p g hand)) as start.
  assert (stream:GzReadRun.gz_rdW g) by exact (conj wb (conj wq ui)).
  pose proof (GzReadRunW2PfS.gzread_runW2C g fuel (GzRdSFuel.GZ_RD_SFUEL g) len ltac:(lia) start stream) as facts.
  change (GzRunFacts.gz_runL 9 9 ZHooksD.G0 (model len g) (GzStateS.gz_blks g) (GzReadRun.rrelW g)) in facts.
  pose proof (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ facts) as law.
  destruct (law (ZHooksS.gs0 d) eq_refl wf) as ([[val bytes] g'] & gh & trace & _ & _ & _ & tick & cost & _ & _ & wf' & relation).
  destruct relation as (((rh' & _) & _ & self) & wb' & _). cbn [snd] in rh',self,wb'.
  pose proof (GzipGetcReplayAU.entry m d lib p g hand mode) as entry.
  pose proof (GzGrowS_proof.gzread_grow g fuel fuel (GzRdSFuel.GZ_RD_SFUEL g) len (ZHooksS.gs0 d) (val,bytes,g') gh entry bound ltac:(lia) wf trace (proj1 bound)) as [low sum].
  pose proof (GzGrowArmsS_proof.gz_read_arm_cap len length_ok) as cap. cbn [snd] in low,sum.
  pose proof (GzReadRunLenC.gzread_resL fuel (GzRdSFuel.GZ_RD_SFUEL g) len g (ZHooksS.gs0 d) val bytes g' gh start stream wf
    ltac:(unfold GzReadM.GZ_RD_LEN_MAX;lia) trace) as (lower & count & upper).
  assert (value:-1<=val<=len) by (destruct (Z_lt_ge_dec 0 val);[rewrite count by assumption|];lia).
  pose proof (proj1 (proj1 hand)) as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
    zr1 & zr2 & _ & _ & _ & _ & _ & _ & ranges & _).
  pose proof (GzGetcBytesP.rd_rbc_of g (GzBytesS.gz_ranges_bytes g ranges) wb rh) as rb.
  assert (ib:GzBytesLC.Ib (ZHooksS.gs0 d)) by (destruct wf as (_ & file_bytes & _); exact file_bytes).
  pose proof (Arm39Facts.gzread_bytes39 g len (ZHooksS.gs0 d) val bytes g' gh rb ib trace) as byte_values.
  pose proof (GzRdErrno.gzread_errno ZHooksD.G0 fuel fuel (GzRdSFuel.GZ_RD_SFUEL g) fuel len g (ZHooksS.gs0 d) (val,bytes,g') gh errno trace) as errno'.
  pose proof (di_wf _ inv) as vm. pose proof (vw_alloc_n _ vm) as an. destruct (di_ids _ inv) as [ids nd].
  change (ZHooksS.gs_tick gh=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (d_alloc_n d)) in tick.
  pose proof (eq_trans tick (write_ticks44 (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (d_alloc_n d) ltac:(lia) ltac:(lia))) as counted.
  set (c:=read len g) in *.
  pose proof (ArmBudLemSAU.implMDA_tall_and R _ s Q (fun x:(((Z*list Z)*g44)*ds44)*PStateA=>psa_so (snd x)=psa_so s) ms native
    (ZliftSExitSoA.zliftS_keeps psa_so (amallocD resv) afreeD (ZliftSExitSoA.amallocD_keeps_so resv) ZliftSExitSoA.afreeD_keeps_so _ ZHooksD.G0 (model len g) d s)) as preserved.
  pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 (model len g) d (val,bytes,g') gh s _ ms trace preserved) as exited.
  pose proof (GzLiftSeqP.gzl_lift_leaves (amallocD resv) afreeD _ ZHooksD.G0 (model len g) d (val,bytes,g') gh trace) as leaves.
  pose proof (GzipGetcReadTraceAU.observe R c d s ms _ _ leaves exited) as observed.
  eapply ImplAKit.implMDA_mono.
  - eapply (ZliftSRefileA.zliftS_refile psegsAUS _ _ (amallocD resv) afreeD R _ ZHooksD.G0 (model len g) snd _ 9 9 d slot g s _ ms facts);
      first [intros a kept [[_ [same _]] _];exact same|exact wf|exact hit|exact perm|exact nd|exact ids|solve [lia]|exact observed].
  - intros [[[v bs] g0] dx] sx Rx mx ((((done & so) & same & exit & al & er) & _ & _ & _ & _ & sys & _) & filed).
    cbn [fst snd] in *. injection same as -> -> ->.
    split;[exact done|]. split;[exact filed|]. split;[exact exit|]. split;[exact so|]. split;[lia|].
    split;[unfold ZtInvU.ZT_ERRNO_RANGE;rewrite er;exact errno'|]. split;[now rewrite sys|].
    split;[exact low|]. split;[lia|]. split;[exact (proj1 rh')|]. split;[exact wb'|]. split;[exact self|].
    split;[exact value|]. split;[exact count|]. split;[exact upper|]. split;[exact byte_values|].
    exists gh;auto.
Qed.
End Replay.

Lemma object_after (d:ds44) len g val bytes g' gh step :
  OIdef.OI_DE (DslZlibS.ZO_gz g) -> GzStateS.gz_mode g=GzStateS.GZ_READ -> 0<=len<2^32 ->
  SysState.sys_wf (zt_sys (d_t d)) -> List.NoDup (GzStateS.gz_blks g') ->
  model len g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((val,bytes,g'),gh) ->
  0<=step<GzBoundS.GZ_STEPS_MAX -> GzBoundS.gz_runU step g ->
  GzBoundS.gz_lowU g' -> GzBoundS.gz_sum g'<=GzBoundS.gz_sum g+GzBoundS.GZ_STEP ->
  OIdef.OI_DEB (DslZlibS.ZO_gz g').
Proof.
  intros [obj eof] mode len_ok wf distinct trace steps budget low growth.
  destruct (ZArmsRun39S.gzread_runOI_arm g len obj (proj1 len_ok)) as [j run].
  pose proof (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ run) as law.
  destruct (law (ZHooksS.gs0 d) eq_refl wf) as (a & gh0 & t & _ & _ & _ & _ & _ & _ & _ & _ & out).
  change (model len g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (a,gh0)) in t. rewrite trace in t. injection t as <- <-.
  destruct ((proj1 (OIdef.OI_D_gz g)) obj) as (_ & [(read & rh & wq & ui & wb & _)|[write _]] & msg).
  2:{ rewrite mode in write. discriminate. }
  pose proof (GzReadRunW2PfS.gzread_runW2C g fuel (GzRdSFuel.GZ_RD_SFUEL g) len len_ok
    (conj rh msg) (conj wb (conj wq ui))) as read_run.
  destruct (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ read_run (ZHooksS.gs0 d) eq_refl wf)
    as (a & gh0 & t & _ & _ & _ & _ & _ & _ & _ & _ & [_ [kept _]] & _).
  change (model len g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (a,gh0)) in t. rewrite trace in t. injection t as <- <-.
  apply OIdef.OI_DEB_intro.
  - apply OIdef.OI_DE_intro.
    + exact (proj2 (out (Permutation_NoDup kept distinct))).
    + exact (GzEAKeepLoad.gzread_keepR StrError.strerror_m fuel fuel (GzRdSFuel.GZ_RD_SFUEL g) fuel len g eof
        ZHooksD.G0 (ZHooksS.gs0 d) (val,bytes,g') gh trace).
  - intros _. apply (GzBoundS_proof.gz_runU_bnd (step+1) g' ltac:(lia)).
    exact (GzBoundS_proof.gz_runU_step step g g' ltac:(lia) budget low growth).
Qed.
