(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzRunFacts GzRunS GzReadRun GzReadRunPd GzReadM
  GzReadFuel GzReadLfrS GzReadDecompBPf GzEAKeepLoad GzReadSzPf StrError GzErrorS SysState ZHooksS GzipReadTicks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzReadTurnFetchP gzgets_siteP_model gzgets_siteP_kit.
Import ListNotations. Local Open Scope Z_scope.
Local Notation hooks := (ZHooksS.hooksS ZHooksD.G0).
Local Notation state ptr := (DState.dstate ptr DslZlibS.zt DslZlibS.zobj).
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
   (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).
Local Notation fetch := gzgets_siteP_kit.fetch_m.
Local Notation rest := GzReadTurnFetchP.rtf_K.

Lemma ticks {ptr} limit f fuel n acc (d dx:state ptr) g code h gh es :
  GzipReadTicks.bounded limit (loop f (S fuel) n acc g) (ZHooksS.gs0 d) -> 0<n<=32768 ->
  gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> (gz_how g=LOOK \/ n<2*gz_size g) ->
  fetch f g hooks (ZHooksS.gs0 d)=Prog.MRet ((code,h),gh) ->
  gh=GzRunFacts.gs_app (ZHooksS.gs0 dx) (ZHooksS.gs_log gh) ->
  gzgets_siteP_model.gm_PDR g (code,h) (GzRunS.gz_kept (gz_blks g) es) ->
  SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 dx)) -> 0<=DState.d_alloc_n dx<2^31 ->
  DState.d_alloc_n dx<=limit /\ GzipReadTicks.bounded limit (rest f fuel n acc (code,h)) (ZHooksS.gs0 dx).
Proof.
  intros whole width empty live how ran synced [relation _] wf fit.
  eapply (GzipReadTicks.step limit (fetch f g) (rest f fuel n acc) (ZHooksS.gs0 d) (code,h) gh (ZHooksS.gs0 dx)
    7 7 (gz_blks h) (fun _ _=>True));try solve [assumption|cbn [ZHooksS.gs0 ZHooksS.gs_tick];lia].
  - eapply GzipReadTicks.ext;[|exact whole]. eapply GzReadTurnFetchP.rtf_loop_fetch;
      first [assumption|rewrite Z.min_l by lia;exact how|tauto].
  - unfold rest. destruct ((n=?0)||((code=? -1)&&(gz_have h=?0)))%bool.
    + apply GzRunFacts.gz_runL_ret;[lia|lia|exact I].
    + eapply GzRunFacts.gz_runL_weaken;[apply GzReadReadW.rdl_Lr_le7|apply GzReadReadW.rdl_Lr_le7|intros;exact I|].
      apply (GzReadReadW.gz_read_loop_runW GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS
        GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B);
        [lia|exact (conj (proj1 (proj1 relation)) (proj2 relation))].
  - unfold rest. destruct ((n=?0)||((code=? -1)&&(gz_have h=?0)))%bool.
    + apply GzRunFacts.gz_lfr_ret.
    + apply GzReadLfrS.gz_read_loop_lfr_rd.
Qed.

Lemma fields {ptr} f (d dx:state ptr) g code h gh es :
  GzReadM.gz_rhinv g -> GzEAKeepLoad.gz_ea g -> GzReadSzPf.SZ0 g ->
  fetch f g hooks (ZHooksS.gs0 d)=Prog.MRet ((code,h),gh) ->
  gzgets_siteP_model.gm_PDR g (code,h) (GzRunS.gz_kept (gz_blks g) es) ->
  GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es ->
  DState.d_alloc_n dx=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n dx<2^31 ->
  GzReadM.gz_rhinv h /\ GzEAKeepLoad.gz_ea h /\ GzReadSzPf.SZ0 h /\ gz_self h=gz_self g /\
  (forall id,In id (gz_blks h) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id).
Proof.
  intros rh again size ran [((after & perm & self) & _) _].
  intros events count low room. split;[exact (proj1 after)|]. split.
  - exact (GzEAKeepLoad.gz_fetch_m_ea StrError.strerror_m f hooks f g (ZHooksS.gs0 d) (code,h) gh again ran).
  - split;[exact (proj1 (GzReadSzPf.fetch_sz ZHooksD.G0 f f g size (GzReadSzPf.rhinv_want g rh) _ _ _ ran))|].
    split;[exact self|]. intros id live. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) id (Permutation_in _ perm live))
      as [original|granted];[now left|right].
    eapply (GzLiftSeqP.gzl_granted_ge es (DState.d_alloc_n d) (gz_blks g) [] events low ltac:(lia) id granted).
Qed.

Lemma ghost {ptr} f (d dx:state ptr) g v gh :
  GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d)) ->
  fetch f g hooks (ZHooksS.gs0 d)=Prog.MRet (v,gh) ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n dx=ZHooksS.gs_tick gh ->
  ZHooksS.gs_sys (ZHooksS.gs0 dx)=ZHooksS.gs_sys gh -> ZHooksS.gs_errno (ZHooksS.gs0 dx)=ZHooksS.gs_errno gh ->
  gh=GzRunFacts.gs_app (ZHooksS.gs0 dx) (ZHooksS.gs_log gh).
Proof.
  intros inv work wf ran sched cfg tick system errno.
  destruct (gzgets_siteP_model.gm_fetch_runPdR g f inv work _ wf)
    as (v' & last & es & executed & _ & schedule & config & _).
  change (fetch f g hooks (ZHooksS.gs0 d)=Prog.MRet (v',last)) in executed.
  rewrite ran in executed;injection executed as <- <-.
  apply GzipReadTicks.restored;[reflexivity|exact tick|now rewrite schedule|now rewrite config|exact system|exact errno].
Qed.
