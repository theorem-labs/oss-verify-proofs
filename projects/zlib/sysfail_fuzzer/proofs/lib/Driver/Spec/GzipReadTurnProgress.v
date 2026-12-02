(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuelSPf GzReadRun GzReadRunL GzRunS DslZlibS SysState ZHooksS GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnFetchP GzLiftSeqP GzFetchModelP gzgets_siteP_model gzgets_siteP_kit.
Import ListNotations. Local Open Scope Z_scope.
Module Fuel:=GzReadFuelSPf.
Local Notation file d:= (ZHooksS.gs0 d).
Local Notation run f g d := (gzgets_siteP_kit.fetch_m f g (ZHooksS.hooksS ZHooksD.G0) (file d)).

Definition state {ptr} fuel n (g:gzst) (d:dstate ptr DslZlibS.zt DslZlibS.zobj) : Prop :=
  Fuel.fj g (file d) /\ Fuel.rphi n g (file d)<Z.of_nat fuel.

Lemma start {ptr} fuel n g (d:dstate ptr DslZlibS.zt DslZlibS.zobj) :
  Fuel.fj g (file d) -> 0<=n<=32768 -> (GzReadM.GZ_RD_FUEL<=fuel)%nat -> state fuel n g d.
Proof.
  intros okay size enough. split;[exact okay|].
  pose proof (Fuel.rphi_lt_fuel n g (file d) okay size);lia.
Qed.

Lemma positive {ptr} fuel n g (d:dstate ptr DslZlibS.zt DslZlibS.zobj) :
  state fuel n g d -> 0<=n<=32768 -> (0<fuel)%nat.
Proof.
  intros [inv bound] size. pose proof (Fuel.rphi_lt_fuel n g (file d) inv size);lia.
Qed.

Definition sync {ptr} f g (d:dstate ptr DslZlibS.zt DslZlibS.zobj) v (dx:dstate ptr DslZlibS.zt DslZlibS.zobj) :=
  forall gh,run f g d=Prog.MRet (v,gh) ->
    ZHooksS.gs_sys (file dx)=ZHooksS.gs_sys gh /\ ZHooksS.gs_errno (file dx)=ZHooksS.gs_errno gh.

Lemma trace {ptr S} (alloc:Z->Monad.M S (option ptr)) (free:ptr->Monad.M S unit) f g d :
  GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys (file d)) ->
  ZcLift.mleaves (sync f g d) (ZHooksS.zliftS alloc free ZHooksD.G0 (gzgets_siteP_kit.fetch_m f g)) d.
Proof.
  intros inv writable wf. destruct (gzgets_siteP_model.gm_fetch_runPdR g f inv writable (file d) wf) as (v & gh & es & executed & _).
  eapply ZcLift.mleaves_mono;[eapply GzLiftSeqP.gzl_lift_leaves;exact executed|].
  intros result dx (-> & _ & _ & _ & system & errno) last done.
  change (run f g d=Prog.MRet (v,gh)) in executed. rewrite executed in done;injection done as <-. exact (conj system errno).
Qed.

Lemma fetch {ptr} f fuel n g (d dx:dstate ptr DslZlibS.zt DslZlibS.zobj) code h gh es :
  state (S fuel) n g d -> (gz_how g<>COPY -> gz_eof g<>0 -> gz_again g=0 \/ gz_avail_in g=0) ->
  gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  run f g d=Prog.MRet ((code,h),gh) -> ZHooksS.gs_sys (file dx)=ZHooksS.gs_sys gh ->
  Z.of_nat (GzRunS.gz_ntick es)<=GzReadRunL.gz_fetch_nL g (code,h) ->
  d_alloc_n dx=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) ->
  ~ (code= -1 /\ gz_have h=0) ->
  state fuel n h dx /\ d_alloc_n dx+GzReadRunL.gz_psiL h<=d_alloc_n d+GzReadRunL.gz_psiL g.
Proof.
  intros [inv bound] law empty active enough execution sys cost count continues.
  destruct (GzReadTurnFetchP.rtf_turn_fuel f n g (file d) code h gh inv law empty ltac:(tauto) enough execution continues)
    as [after smaller].
  split.
  - split;[eapply GzFetchModelP.fj_sys;[symmetry;exact sys|exact after]|].
    assert (equal:Fuel.rphi n h (file dx)=Fuel.rphi n h gh) by (unfold Fuel.rphi,Fuel.fm,Fuel.qm;now rewrite sys).
    rewrite equal. rewrite Nat2Z.inj_succ in bound;lia.
  - assert (exit:GzReadRun.gz_exitR (code,h)=false).
    { unfold GzReadRun.gz_exitR;cbn [fst snd];apply Bool.andb_false_iff.
      destruct (Z.eq_dec code (-1)) as [->|other];[right|left];apply Z.eqb_neq;tauto. }
    assert (at_eof:GzReadRun.gz_atE g=false).
    { unfold GzReadRun.gz_atE;destruct active as [->|avail];[reflexivity|].
      rewrite (proj2 (Z.eqb_neq _ _) avail);apply Bool.andb_false_r. }
    unfold GzReadRunL.gz_fetch_nL,GzReadRun.gz_chg in cost;rewrite exit,at_eof,Bool.andb_false_r in cost;cbn [andb snd] in cost;lia.
Qed.

Lemma consumed {ptr} fuel n k g (d:dstate ptr DslZlibS.zt DslZlibS.zobj) :
  state (S fuel) n g d -> 0<k<=gz_have g -> k<n ->
  state fuel (n-k) (GzipBufferedRead.consumed g k) d.
Proof.
  intros [okay bound] used remains. split;[apply Fuel.xfer_fj;[exact okay|lia]|].
  assert (was:Fuel.hz g=0) by (unfold Fuel.hz;rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia));reflexivity).
  assert (flag:0<=Fuel.hz (GzipBufferedRead.consumed g k)<=1)
    by (unfold Fuel.hz;destruct (gz_have (GzipBufferedRead.consumed g k)=?0);lia).
  change (4*(n-k)+Fuel.fm g (file d)+3*Fuel.hz (GzipBufferedRead.consumed g k)+3*Fuel.ez g<Z.of_nat fuel).
  unfold Fuel.rphi in bound;rewrite was,Nat2Z.inj_succ in bound;lia.
Qed.
