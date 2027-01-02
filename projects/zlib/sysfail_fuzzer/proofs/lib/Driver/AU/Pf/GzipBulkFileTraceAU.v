(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRunPf GzRunFacts GzRunS GzErrorS GzReadFacts GzReadCP0
  ZHooksS StrError DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileModelAU GzipBulkFileReadyAU GzipBulkFileLoadStopAU
  GzipReadRetryFactsAU GzipGetcReadTraceAU GzipGetcInvokeAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzipBulkFileModelAU. Module Read:=GzipGetcReadTraceAU. Module F:=GzipAvailFrameAU.
Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation hk:=(ZHooksS.hooksS ZHooksD.G0). Local Notation gs:=ZHooksS.gs0.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl:=AU.D6A.ImplA.implMDA. Local Notation fresh:=GzipReadRetryFactsAU.fresh.
Definition observed (d:DS) g n (v:Z*list Z*gzst) (dx:DS) :=
  fresh d dx /\ d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+1 /\
  (forall b,In b (gz_blks (snd v)) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) /\
  gz_self (snd v)=gz_self g /\ exists gh,M.model g n hk (gs d)=Prog.MRet (v,gh).
Section Trace.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).
Lemma run R m d lib p g n st ms Q :
  0<=n -> hand m d lib p g -> gz_mode g=GZ_READ -> GzReadSAUW2.rd_f2sA g d ->
  0<=d_alloc_n d -> d_alloc_n d+1<2^31 -> NoDup (map fst (d_blocks d)) ->
  impl R (lift (M.model g n) d) st Q ms ->
  impl R (lift (M.model g n) d) st (fun ans sx Rx last=>Q ans sx Rx last /\ observed d g n (fst ans) (snd ans)) ms.
Proof.
  intros width held mode file low room unique native. pose proof (proj1 (proj2 file)) as wf.
  pose proof (proj1 ((proj1 (proj2 (proj1 held))) mode)) as rh.
  destruct (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g n (gz_blks g) width (GzipGetcInvokeAU.msgok m d lib p g held)
      (GzReadM.gz_rhinv_path _ rh) (Permutation_refl _) (gs d) wf) as
    ([[code bytes] h] & gh & es & run & log & sch & cfg & events & counters & used & req & peak & wf1 & perm & msg & eqs & bound).
  rewrite app_nil_r in log. fold (M.model g n hk (gs d)) in run.
  assert (counter:ZHooksS.gs_tick gh=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
  { rewrite counters;unfold GzRunFacts.gz_tick_end;apply ZLiftFacts.ticks_eq;lia. }
  assert (owners:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
  { intros b member. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (Permutation_in b perm member)) as [old|created];[now left|right].
    eapply (GzLiftSeqP.gzl_granted_ge es (d_alloc_n d) (gz_blks g) [] events low ltac:(lia));exact created. }
  eapply AU.D6A.ImplAKit.implMDA_mono.
  - eapply (Read.observe R (lift (M.model g n)) d st ms (fun ans sx Rx last=>Q ans sx Rx last /\ fresh d (snd ans))
       (fun a dx=>a=(code,bytes,h) /\ d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n dx=ZHooksS.gs_tick gh /\
         DslZlibS.zt_sys (d_t dx)=ZHooksS.gs_sys gh /\ DslZlibS.zt_errno (d_t dx)=ZHooksS.gs_errno gh)).
    + exact (GzLiftSeqP.gzl_lift_leaves (amallocD resv) afreeD _ ZHooksD.G0 (M.model g n) d (code,bytes,h) gh run).
    + eapply (Read.observe R (lift (M.model g n)) d st ms Q (fun a dx=>fresh d dx));[|exact native].
      eapply (GzLiftSeqP.gzl_fresh (amallocD resv) afreeD _ ZHooksD.G0 (M.model g n) d (code,bytes,h) gh (gz_blks g));try assumption;
        rewrite log,rev_involutive;first [exact events|lia].
  - intros [actual dx] sx Rx last [[done recent] [-> (same_sched & same_cfg & tick & _)]]. cbn [fst snd] in *. split;[exact done|].
    unfold observed;cbn [fst snd];split;[exact recent|]. split;[exact same_sched|]. split;[exact same_cfg|]. split;[lia|].
    exact (conj owners (conj (proj1 eqs) (ex_intro _ gh run))).
Qed.
End Trace.
Lemma diagnostic_shape (d:DS) g n r bytes sy er h dx :
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (d_t d)) 0=(r,bytes,sy,er) ->
  GzipBulkFileLoadStopAU.reported r er bytes=true -> observed d g n (-1,bytes,h) dx ->
  exists alloc,h=gz_error_m (GzipBulkFileReadyAU.flagged g r er) (-1) (Some (StrError.strerror_m er)) alloc.
Proof.
  intros trace report (_ & _ & _ & _ & _ & _ & gh & ran).
  rewrite (M.reported d g n r bytes sy er trace report) in ran.
  destruct (GzReadCP0.sbind_mret _ _ _ _ ran) as (result & finish & called & end_).
  injection end_ as -> _. eapply GzReadFacts.gz_error_h_shape;exact called.
Qed.
