(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzErrorRun GzErrorS GzRunS ZHooksS GzReadRunPf GzReadFacts
  GzReadM GzStateBlkA LibBlkMapKeepA SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallAU GzCallInstSAU GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU GzipReadRetryFactsAU SAU_A44_write_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzRunFacts GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Facts.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lift := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).
Definition after g d g' dx :=
  GzipReadRetryFactsAU.fresh d dx /\ gz_self g'=gz_self g /\ GzReadRun.gz_rdWB g' /\
  (forall b,In b (gz_blks g') -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) /\
  d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+8 /\
  SysState.sys_wf (DslZlibS.zt_sys (d_t dx)) /\ -2^31<=DslZlibS.zt_errno (d_t dx)<2^31.

Lemma read n R m d lib p g f sf s ms Q :
  0<=n<=32768 -> handle m d lib p g -> gz_mode g=GZ_READ -> GzReadSAUW2.rd_f2sA g d ->
  0<=d_alloc_n d -> d_alloc_n d+8<2^31 -> NoDup (map fst (d_blocks d)) ->
  impl R (lift (GzipGetcReadTraceAU.read_n n g f sf) d) s Q ms ->
  impl R (lift (GzipGetcReadTraceAU.read_n n g f sf) d) s (fun r sx Rx mx=>Q r sx Rx mx /\ after g d (snd (fst r)) (snd r) /\
    exists gh,GzipGetcReadTraceAU.read_n n g f sf (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (fst r,gh)) ms.
Proof.
  intros width hand mode dpre low room unique native. pose proof dpre as (_ & wf & er).
  destruct (GzipGetcReadTraceAU.read_facts_at n m d lib p g f sf ltac:(lia) hand mode (ZHooksS.gs0 d) wf)
    as ([bytes h] & gh & es & run & log & sched & cfg & events & tick & ticks & req & peak & wf' & ((rh & perm & self) & wb & _) & octets).
  rewrite app_nil_r in log. cbn [snd] in perm,self,wb.
  assert (total:ZHooksS.gs_tick gh=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
  { unfold GzRunFacts.gz_tick_end in tick. cbn [ZHooksS.gs_tick ZHooksS.gs0] in tick. etransitivity;[exact tick|apply SAU_A44_write_model.write_ticks44;lia]. }
  pose proof (GzRdErrno.gz_read_errno ZHooksD.G0 f f sf f n g (ZHooksS.gs0 d) (bytes,h) gh er run) as er'.
  assert (owned:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
  { intros b member. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (Permutation_in b perm member)) as [old|grant];[now left|right].
    eapply (GzLiftSeqP.gzl_granted_ge es (d_alloc_n d) (gz_blks g) [] events low ltac:(lia));exact grant. }
  set (call:=lift (GzipGetcReadTraceAU.read_n n g f sf)).
  eapply ImplAKit.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.observe R call d s ms (fun r sx Rx mx=>Q r sx Rx mx /\ GzipReadRetryFactsAU.fresh d (snd r)) (fun a dx=>a=(bytes,h) /\
       d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n dx=ZHooksS.gs_tick gh /\ DslZlibS.zt_sys (d_t dx)=ZHooksS.gs_sys gh /\
       DslZlibS.zt_errno (d_t dx)=ZHooksS.gs_errno gh)).
    + exact (GzLiftSeqP.gzl_lift_leaves (amallocD resv) afreeD _ ZHooksD.G0 (GzipGetcReadTraceAU.read_n n g f sf) d (bytes,h) gh run).
    + eapply (GzipGetcReadTraceAU.observe R call d s ms Q (fun a dx=>GzipReadRetryFactsAU.fresh d dx));[|exact native].
      eapply (GzLiftSeqP.gzl_fresh (amallocD resv) afreeD _ ZHooksD.G0 (GzipGetcReadTraceAU.read_n n g f sf) d (bytes,h) gh (gz_blks g));try assumption;
        rewrite log,rev_involutive;first [exact events|lia].
  - intros [actual dx] sx Rx mx [[done fresh] [-> (sch & cfg' & count & sys & errno)]]. cbn [fst snd] in *.
    split;[exact done|]. split;[|now exists gh]. unfold after.
    repeat first [assumption|solve [rewrite sys;exact wf']|solve [rewrite errno;exact er']|solve [lia]|split].
Qed.
End Facts.
