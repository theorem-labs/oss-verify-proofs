(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzReadRun GzReadRunL GzRunFacts ZHooksS
  DslZlibS GzipUngetcSeekModel GzReadDecompBPf GzReadSzPf GzGrowS GzGrowS_proof GzipGetsSkipResult StrError.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzipReadTicks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadModelFactsP GzReadComposeP gzgets_siteP_prefix gzgets_siteP_closePf GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzWriteSAU GzRepsCAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipBulkReadInitialAU GzipGetcReadTraceAU
  GzipGetcInvokeAU GzipGetsSkipTraceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Read:=GzipGetcReadTraceAU. Module W:=GzReadSAUW2.
Module Seek:=GzipGetsSkipTraceAU. Local Notation skl:=gzgets_siteP_prefix.skl.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation hooks:=(ZHooksS.hooksS ZHooksD.G0).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Definition remainder f n (r:Z*gzst) (hk:ZHooksS.gzhooks ZHooksS.zgS) := let '(code,h):=r in
  if code=? -1 then ZIface.sret (([]:list Z),h) else ZIface.sbind (Loop.model f f n [] h hk) (fun v=>GzReadComposeP.TAIL n v hk).

Lemma read f sf n g : 0<n -> 0<gz_skip g ->
  Read.read_n n g f sf=fun hk=>ZIface.sbind (skl f sf g hk) (fun r=>remainder f n r hk).
Proof.
  intros width pending. unfold Read.read_n,GzReadM.gz_read_m. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),(proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)).
  reflexivity.
Qed.

Lemma seek_run f sf g : GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
  GzRunFacts.gz_runL 7 (GzReadRunL.gz_psiL g+1) ZHooksD.G0 (skl f sf g) (gz_blks g) (GzReadRun.rrelI GzReadSkipW.INVW g).
Proof.
  intros [inv rd]. eapply GzRunFacts.gz_runL_of_runLd;[intros [code h];exact (GzipGetsSkipResult.tick_bound g code h)|].
  exact (gzgets_siteP_closePf.gz_skip_runWd_f g sf f inv rd).
Qed.

Lemma remaining_run f n code h : 0<n -> GzReadSkipW.INVW h ->
  GzRunFacts.gz_runL 7 7 ZHooksD.G0 (remainder f n (code,h)) (gz_blks h) (fun _ _=>True).
Proof.
  intros width inv. unfold remainder;destruct (code=? -1).
  - apply GzRunFacts.gz_runL_ret;[lia|lia|exact I].
  - exact (GzReadModelFactsP.rmf_ltrun n f GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B h width inv).
Qed.
Lemma remaining_lfr f n r : GzRunFacts.gz_lfr ZHooksD.G0 (remainder f n r).
Proof. destruct r as [code h]. unfold remainder;destruct (code=? -1);[apply GzRunFacts.gz_lfr_ret|exact (GzReadModelFactsP.rmf_ltlfr n f h)]. Qed.

Section Calls.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma bind R f sf n g d st ms Q child m lib p :
  0<n -> 0<gz_skip g -> hand m d lib p g -> gz_mode g=GZ_READ -> W.rd_f2sA g d ->
  impl R (lift (skl f sf g) d) st child ms ->
  (forall r dx sx Rx last,child (r,dx) sx Rx last -> impl Rx (lift (remainder f n r) dx) sx Q last) ->
  impl R (lift (Read.read_n n g f sf) d) st Q ms.
Proof.
  intros width pending held opened files native next. rewrite read by lia.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
    (skl f sf g) (remainder f n) d 7 (GzReadRunL.gz_psiL g+1) 7 7 (gz_blks g) (GzReadRun.rrelI GzReadSkipW.INVW g)
    (fun r=>gz_blks (snd r)) (fun _ _ _=>True));[exact (proj1 (proj2 files))| | |apply remaining_lfr|exact native|exact next].
  - apply seek_run;exact (GzipBulkReadInitialAU.read_inputs d lib m p g held opened).
  - intros [code h] kept [inv _]. exact (remaining_run f n code h width inv).
Qed.

Lemma resume_ticks f sf n g d m lib p h dx gh :
  0<n<=32768 -> 0<gz_skip g -> hand m d lib p g -> gz_mode g=GZ_READ -> W.rd_f2sA g d ->
  0<=d_alloc_n d -> d_alloc_n d+15<2^31 ->
  skl f sf g hooks (ZHooksS.gs0 d)=Prog.MRet ((0,h),gh) -> gh=GzRunFacts.gs_app (ZHooksS.gs0 dx) (ZHooksS.gs_log gh) ->
  GzReadSkipW.INVW h -> W.rd_f2sA h dx -> d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+7 -> Loop.ticks f d n f [] h dx.
Proof.
  intros width pending held opened files low room ran resume inv files1 spent.
  set (limit:=d_alloc_n d+8). pose proof (Read.read_facts_at n m d lib p g f sf ltac:(lia) held opened) as entire.
  assert (cap:GzipReadTicks.bounded limit (Read.read_n n g f sf) (ZHooksS.gs0 d)).
  { apply (GzipReadTicks.start 8 8 _ _ _ (ZHooksS.gs0 d) limit entire (proj1 (proj2 files)) low);unfold limit;change (ZHooksS.gs_tick (ZHooksS.gs0 d)) with (d_alloc_n d);lia. }
  rewrite read in cap by lia.
  destruct (GzipReadTicks.step limit (skl f sf g) (remainder f n) (ZHooksS.gs0 d) (0,h) gh (ZHooksS.gs0 dx) 7 7
    (gz_blks h) (fun _ _=>True) cap ran resume (remaining_run f n 0 h ltac:(lia) inv) (remaining_lfr f n (0,h))
    (proj1 (proj2 files1)) ltac:(change (0<=d_alloc_n dx);lia) ltac:(change (d_alloc_n dx+7<2^32);lia)) as [_ bounded].
  destruct bounded as ([result out] & final & executed & bytes).
  unfold remainder in executed;change (0=? -1) with false in executed. unfold ZIface.sbind in executed.
  unfold Loop.ticks;cbn [length Z.of_nat];rewrite Z.sub_0_r.
  destruct (Loop.model f f n [] h hooks (ZHooksS.gs0 dx)) as [[[readbytes rh] raw]|bs tail|code|branch] eqn:raw_run;cbn [Prog.mbind fst snd] in executed;try discriminate.
  change (Prog.MRet ((readbytes,Loop.finish n readbytes rh),raw)=Prog.MRet ((result,out),final)) in executed.
  injection executed as _ _ <-. exists (readbytes,rh),raw;exact (conj raw_run bytes).
Qed.
Definition facts f d n g code h dx :=
  Seek.result d g dx h /\ GzipGetcInvokeAU.conditions h /\ gz_mode h=GZ_READ /\
  GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\
  (code=0 -> W.rd_f2sA h dx -> Loop.ticks f d n f [] h dx).

Lemma observe f sf n R m d lib p g st ms Q :
  0<n<=32768 -> 0<gz_skip g -> GzBoundS.gz_bndU g -> GzipGetcInvokeAU.conditions g ->
  0<=d_alloc_n d -> d_alloc_n d+15<2^31 ->
  Forall (fun k=>Z.of_N (fst k)<d_alloc_n d) (d_blocks d) -> NoDup (map fst (d_blocks d)) ->
  hand m d lib p g -> gz_mode g=GZ_READ -> W.rd_f2sA g d ->
  impl R (lift (skl f sf g) d) st Q ms ->
  impl R (lift (skl f sf g) d) st (fun '((code,h),dx) sx Rx last=>Q ((code,h),dx) sx Rx last /\ facts f d n g code h dx) ms.
Proof.
  intros width pending bounded cond low room ids unique held opened files native.
  destruct (GzipBulkReadInitialAU.read_inputs d lib m p g held opened) as [inv reader].
  pose proof (proj1 (proj2 files)) as wf.
  destruct (seek_run f sf g (conj inv reader) (ZHooksS.gs0 d) wf) as
    ([code h] & gh & es & ran & log & schedule & config & legal & counter & cost & req & peak & wf1 & final & _).
  cbn [snd] in final. pose proof (proj1 (proj1 (proj1 final))) as mode.
  pose proof (GzipUngetcSeekModel.after_skip f sf g code h (ZHooksS.gs0 d) gh (proj1 cond) ran mode) as ea.
  pose proof (proj1 (GzGrowS_proof.rhinv_have g (proj1 inv))) as have.
  pose proof (proj2 bounded) as bound. unfold GzBoundS.gz_sum,GzBoundS.GZ_BND in bound.
  destruct (GzGrowS_proof.skip_loop_grow f sf g (ZHooksS.gs0 d) (code,h) gh (gz_pos g+gz_skip g)
    inv reader wf (proj1 bounded) (Z.le_refl _) ltac:(lia) ran) as (_ & ending & available & _).
  cbn [snd] in ending,available.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (Read.observe R (lift (skl f sf g)) d st ms _ (fun a dx=>a=(code,h) /\
      d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n dx=ZHooksS.gs_tick gh /\
      DslZlibS.zt_sys (d_t dx)=ZHooksS.gs_sys gh /\ DslZlibS.zt_errno (d_t dx)=ZHooksS.gs_errno gh)).
    + exact (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (skl f sf g) d (code,h) gh ran).
    + exact (Seek.observe resv f sf R m d lib p g st ms Q bounded low room ids unique held opened
        (GzReadSzPf.rhinv_want g (proj1 inv)) (proj2 cond) files native).
  - intros [[actual out] dx] sx Rx last [[seen done] [same [sch [cfg [tick [system errno]]]]]].
    injection same as -> ->. split;[exact done|]. unfold facts. split;[exact seen|].
    destruct seen as (_ & _ & _ & _ & _ & _ & size & spent).
    split;[exact (conj ea size)|]. split;[exact mode|]. split.
    + unfold GzBoundS.gz_sum,GzGrowS.GZ_B2,GzBoundS.GZ_BND,GzBoundS.GZ_STEP in *;lia.
    + intros -> files1. eapply (resume_ticks f sf n g d m lib p h dx gh);try eassumption.
      apply GzipReadTicks.restored;[reflexivity|exact tick|now rewrite schedule|now rewrite config|exact system|exact errno].
Qed.
End Calls.
