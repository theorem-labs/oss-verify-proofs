(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzRunS SysState ZHooksS.
Local Open Scope Z_scope.
Local Notation hooks := (ZHooksS.hooksS ZHooksD.G0).
Local Notation action A := (ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A).

Definition bounded {A} limit (m:action A) gh :=
  exists result final,m hooks gh=Prog.MRet (result,final) /\ ZHooksS.gs_tick final<=limit.

Lemma ext {A} limit (m k:action A) gh :
  m hooks gh=k hooks gh -> bounded limit m gh -> bounded limit k gh.
Proof. intros same (r & last & run & cost);exists r,last;now rewrite <-same. Qed.

Lemma start {A} cost peak (m:action A) own post gh limit :
  GzRunFacts.gz_runL cost peak ZHooksD.G0 m own post -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  0<=ZHooksS.gs_tick gh -> ZHooksS.gs_tick gh+cost<2^32 -> ZHooksS.gs_tick gh+cost<=limit ->
  bounded limit m gh.
Proof.
  intros runs wf low room cap.
  destruct (runs gh wf) as (r & last & es & run & _ & _ & _ & _ & tick & used & _).
  exists r,last. split;[exact run|]. rewrite tick. unfold GzRunFacts.gz_tick_end.
  rewrite ZLiftFacts.ticks_eq by lia. lia.
Qed.

Lemma restored gh resumed :
  ZHooksS.gs_log resumed=nil -> ZHooksS.gs_tick resumed=ZHooksS.gs_tick gh ->
  ZHooksS.gs_sched32 resumed=ZHooksS.gs_sched32 gh -> ZHooksS.gs_cfg resumed=ZHooksS.gs_cfg gh ->
  ZHooksS.gs_sys resumed=ZHooksS.gs_sys gh -> ZHooksS.gs_errno resumed=ZHooksS.gs_errno gh ->
  gh=GzRunFacts.gs_app resumed (ZHooksS.gs_log gh).
Proof.
  destruct gh,resumed;cbn [ZHooksS.gs_log ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno].
  intros;subst;reflexivity.
Qed.

Lemma step {A B} limit (m:action A) (k:A->action B) first a gh resumed cost peak own post :
  bounded limit (fun hk=>ZIface.sbind (m hk) (fun v=>k v hk)) first ->
  m hooks first=Prog.MRet (a,gh) ->
  gh=GzRunFacts.gs_app resumed (ZHooksS.gs_log gh) ->
  GzRunFacts.gz_runL cost peak ZHooksD.G0 (k a) own post -> GzRunFacts.gz_lfr ZHooksD.G0 (k a) ->
  SysState.sys_wf (ZHooksS.gs_sys resumed) -> 0<=ZHooksS.gs_tick resumed -> ZHooksS.gs_tick resumed+cost<2^32 ->
  ZHooksS.gs_tick resumed<=limit /\ bounded limit (k a) resumed.
Proof.
  intros (r & final & run & bound) ran same runs frame wf low room.
  destruct (runs resumed wf) as (v & last & es & next & _ & _ & _ & _ & tick & used & _).
  unfold ZIface.sbind in run. rewrite ran in run;cbn [Prog.mbind fst snd] in run.
  pose proof (frame resumed v last next (ZHooksS.gs_log gh)) as replay.
  rewrite <-same,run in replay. injection replay as _ equality.
  assert (ZHooksS.gs_tick final=ZHooksS.gs_tick last) by (rewrite equality;reflexivity).
  split;[unfold GzRunFacts.gz_tick_end in tick;rewrite ZLiftFacts.ticks_eq in tick by lia;lia|].
  exists v,last;split;[exact next|lia].
Qed.
