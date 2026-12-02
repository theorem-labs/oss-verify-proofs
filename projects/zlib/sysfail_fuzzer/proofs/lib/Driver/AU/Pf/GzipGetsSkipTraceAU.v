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
Local Notation program f turns g := (gzgets_siteP_prefix.skl f turns g).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition result (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) g dx h :=
  F.fresh_blocks d dx /\ F.kept_blocks d dx g /\ gz_self h=gz_self g /\
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) /\
  GzBoundS.gz_lowU h /\ gz_pos h+gz_skip h<=gz_pos g+gz_skip g /\
  GzReadSzPf.SZ0 h /\ d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+7.

Theorem observe {rc:runConstT} resv f turns R m d lib p g st ms Q :
  GzBoundS.gz_bndU g -> 0<=d_alloc_n d -> d_alloc_n d+15<2^31 ->
  Forall (fun k=>Z.of_N (fst k)<d_alloc_n d) (d_blocks d) -> NoDup (map fst (d_blocks d)) ->
  hand m d lib p g -> gz_mode g=GZ_READ -> 0<gz_want g -> GzReadSzPf.SZ0 g -> W.rd_f2sA g d ->
  impl R (lift resv (program f turns g) d) st Q ms ->
  impl R (lift resv (program f turns g) d) st (fun '((code,h),dx) sx Rx last=>result d g dx h /\ Q ((code,h),dx) sx Rx last) ms.
Proof.
  intros [low upper] nonnegative budget old unique active mode want zero_size state run.
  destruct ((proj1 (proj2 (proj1 active))) mode) as (rh & wq & ui & wb & _).
  pose proof (GzipGetcInvokeAU.msgok m d lib p g active) as msg.
  pose proof (proj1 (proj2 state)) as sys.
  destruct (gzgets_siteP_closePf.gz_skip_runWd_f g turns f (conj rh msg) (conj wb (conj wq ui))
    (ZHooksS.gs0 d) sys) as ([code h] & gh & es & execution & log & sched & cfg & events & tick & cost & req & peak & wf & relation).
  rewrite app_nil_r in log. destruct relation as (_ & order & self);cbn [snd] in order,self.
  assert (space:d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)<2^31).
  { pose proof (GzipGetsSkipResult.tick_bound g code h);lia. }
  pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (program f turns g) d _ gh (gz_blks g) execution
    ltac:(now rewrite log,rev_involutive) nonnegative ltac:(now rewrite log,rev_involutive) unique) as new.
  pose proof (GzLiftDropP.gzl_dropped (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (program f turns g) d _ gh (gz_blks g) execution
    ltac:(now rewrite log,rev_involutive) nonnegative ltac:(now rewrite log,rev_involutive) unique (proj1 (Forall_forall _ _) old)) as survivors.
  assert (owned:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
  { intros b member. apply (Permutation_in b order) in member. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b member) as [prior|born];[now left|right].
    eapply GzLiftSeqP.gzl_granted_ge;[exact events|exact nonnegative|exact space|exact born]. }
  pose proof (proj1 (GzGrowS_proof.rhinv_have g rh)) as have.
  destruct (GzGrowS_proof.skip_loop_grow f turns g (ZHooksS.gs0 d) (code,h) gh (gz_pos g+gz_skip g)
    (conj rh msg) (conj wb (conj wq ui)) sys low (Z.le_refl _) ltac:(unfold GzBoundS.gz_sum,GzBoundS.GZ_BND in upper;lia) execution)
    as (lower & bound & _).
  pose proof (proj1 (GzReadSzPf.skip_loop_sz ZHooksD.G0 f turns f g zero_size want (ZHooksS.gs0 d) (code,h) gh execution)) as stationary.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.observe R (lift resv (program f turns g)) d st _ _ (fun _ dx=>F.kept_blocks d dx g) survivors).
    eapply (GzipGetcReadTraceAU.observe R (lift resv (program f turns g)) d st _ _ (fun _ dx=>F.fresh_blocks d dx) new).
    exact (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 (program f turns g) d _ gh st _ _ execution run).
  - intros [[k y] dx] sx Rx last [[(at_site & value & _ & _ & alloc) fresh] kept].
    cbn [fst snd] in value;injection value as -> ->.
    assert (spent:d_alloc_n dx=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
    { cbn [snd] in alloc;rewrite alloc,tick;unfold GzRunFacts.gz_tick_end;apply ZLiftFacts.ticks_eq;cbn [ZHooksS.gs_tick ZHooksS.gs0];lia. }
    refine (conj (conj fresh (conj kept (conj self (conj owned (conj lower (conj bound (conj stationary _))))))) at_site).
    pose proof (GzipGetsSkipResult.tick_bound g code h);lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsFetchFrameAU GzipGetcIdleAU GzipReadBufferLoopFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
Module Frame := GzipGetsFetchFrameAU.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation window d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf AddrAUS.d_sc_io n a).

Lemma tracked {rc:runConstT} resv D T0 T1 L R Rx m start final st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g h n :
  4368<=D -> 0<=n<=32768 ->
  pre resv D T0 L R m st d lb lib fk ra sp tp fc lo B -> pre resv D T1 L R start st d lb lib fk ra sp tp fc lo B ->
  hand m d lib p g -> hand start d lib p g -> hand final dx libx p h ->
  munch [(bv_unsigned sp-144,bv_unsigned sp)] m start -> wmono psegsAUS m start ->
  post D sp tp L R lb lib fk (fp d lib p g) lo start sx dx final libx fcx B Rx -> GzCallAU.gz_lkeepA d dx lib libx ->
  result d g dx h -> Frame.tracked D L lb fk lo B p n sp tp R m d lib g Rx final sx dx libx h.
Proof.
  intros depth width original initial handle0 handle1 handle2 writes wm last listed (fresh & kept & self & owned & low & bound & zero & count).
  assert (opened:post D sp tp L R lb lib fk (window d lib p g n) lo m st d start lib fc B R).
  { pose proof initial as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) _].
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & _).
    eapply GzipReadBufferLoopFrameAU.caller;first [exact original|exact handle0|eassumption|lia|idtac].
    eapply munch_weaken;[|exact writes]. intros a away;cbn [outside] in *;intuition lia. }
  pose proof (Frame.start D L lb fk lo B p n sp tp R m st d lib g R start fc opened) as first.
  eapply (Frame.add D L lb fk lo B p n ra sp tp resv T0 R m st d lib g fc original ltac:(lia)
    R start st d lib g Rx final sx dx libx h fcx (fp d lib p g));try eassumption.
  - pose proof last as [(_ & _ & _ & _ & _ & table & _) _].
    exact (Frame.kept D T1 R L start st d lb lib fk ra sp tp fc lo B resv p g dx libx h initial handle1 table (proj2 handle2) self fresh kept).
  - lia.
  - intros;now left.
Qed.
