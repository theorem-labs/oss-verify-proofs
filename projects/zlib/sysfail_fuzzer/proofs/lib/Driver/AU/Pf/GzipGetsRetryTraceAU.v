(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS GzRunS GzRunFacts GzReadRun GzReadSzPf GzGrowS_proof GzReadM GzRdSFuel ZHooksS GzipGetsSkipResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP gzgets_siteP_closePf gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 ZliftDexitA GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU GzipGetcReadTraceAU GzipGetcInvokeAU GzipGetcCallerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipGetsNativeFetchAU.
Module W := GzReadSAUW2.
Local Notation hand := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzErrorS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSkipTraceAU.
Local Notation program g := (fun hk=>GzErrorS.gz_error_h hk g 0 None).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem observe {rc:runConstT} resv R m d lib p g st ms Q :
  GzBoundS.gz_lowU g -> GzReadSzPf.SZ0 g -> SysState.sys_wf (DslZlibS.zt_sys (d_t d)) ->
  0<=d_alloc_n d<2^31 -> Forall (fun k=>Z.of_N (fst k)<d_alloc_n d) (d_blocks d) -> NoDup (map fst (d_blocks d)) ->
  hand m d lib p g -> impl R (lift resv (program g) d) st Q ms ->
  impl R (lift resv (program g) d) st
    (fun '(h,dx) sx Rx last=>GzipGetsSkipTraceAU.result d g dx h /\ Q (h,dx) sx Rx last) ms.
Proof.
  intros low stationary sys [nonnegative bounded] old unique active run.
  destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g active)
    (Permutation_refl _) (ZHooksS.gs0 d) sys) as (val & gh & es & execution & log & sched & cfg & events & tick & cost & req & peak & wf & order & ->).
  rewrite app_nil_r in log.
  pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (program g) d _ gh (gz_blks g) execution
    ltac:(now rewrite log,rev_involutive) nonnegative ltac:(rewrite log,rev_involutive;lia) unique) as new.
  pose proof (GzLiftDropP.gzl_dropped (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (program g) d _ gh (gz_blks g) execution
    ltac:(now rewrite log,rev_involutive) nonnegative ltac:(rewrite log,rev_involutive;lia) unique (proj1 (Forall_forall _ _) old)) as survivors.
  assert (owned:forall b,In b (gz_blks (gz_error_m g 0 None None)) -> In b (gz_blks g)).
  { intros b member. apply (Permutation_in b (GzErrorRun.blks_errmsg 0 GzNoMsg g)) in member.
    apply (Permutation_in b (Permutation_sym (GzErrorRun.gz_blks_msg g))). now apply in_or_app;right. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.observe R (lift resv (program g)) d st _ _ (fun _ dx=>F.kept_blocks d dx g) survivors).
    eapply (GzipGetcReadTraceAU.observe R (lift resv (program g)) d st _ _ (fun _ dx=>F.fresh_blocks d dx) new).
    exact (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 (program g) d _ gh st _ _ execution run).
  - intros [h dx] sx Rx last [[(at_site & value & _ & _ & alloc) fresh] kept].
    cbn [fst] in value;subst h.
    assert (spent:d_alloc_n dx=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
    { cbn [snd] in alloc;rewrite alloc,tick;unfold GzRunFacts.gz_tick_end;apply ZLiftFacts.ticks_eq;cbn [ZHooksS.gs_tick ZHooksS.gs0];lia. }
    refine (conj (conj fresh (conj kept (conj eq_refl (conj _ (conj low (conj (Z.le_refl _) (conj stationary _))))))) at_site).
    + intros;left;auto.
    + lia.
Qed.
