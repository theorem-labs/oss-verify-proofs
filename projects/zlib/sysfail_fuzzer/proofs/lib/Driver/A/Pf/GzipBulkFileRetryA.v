(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadTurnProgress GzipReadTicks GzReadFuelSPf GzReadFuel GzipReadFileModel
 GzipReadFileRetryModel GzReadRun GzReadFacts GzReadM GzErrorS StrError SysState ZHooksS DslZlibS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzReadCopyDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadLoopA GzipReadFileFrameA GzipReadFileHandleA GzipGetcInvokeA.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzReadFuelSPf. Module Loop:=GzipBulkReadLoopA. Module File:=GzipReadFileHandleA. Module Retry:=GzipReadFileRetryModel.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation ghost:=ZHooksS.gs0.
Local Notation sys d:=(DslZlibS.zt_sys (d_t d)). Local Notation hk:=(ZHooksS.hooksS ZHooksD.G0).
Lemma next f d0 n fuel acc g d r bytes sy :
  let left:=n-len acc in let k:=len bytes in let out:=acc++bytes in let h:=Retry.resumed g bytes in let dx:=GzipReadFileFrameA.state d sy SysState.EAGAIN in
  0<left<=32768 -> n<=32768 -> GzipReadTurnProgress.state (S fuel) left g d -> Loop.ticks f d0 n (S fuel) acc g d ->
  GzipReadFileModel.direct g left -> GzReadSAW2.rd_f2sA g d -> 0<gz_size g -> gz_ranges g -> File.room g k ->
  GzBoundS.gz_lowU g -> gz_pos g+gz_skip g<=GzBoundS.GZ_BND+len acc -> r<0 -> bytes<>[] ->
  GzLoadKitP.load_run (S (Z.to_nat left)) (gz_fd g) left [] (sys d) 0=(r,bytes,sy,SysState.EAGAIN) ->
  GzipReadTurnProgress.state fuel (n-len out) h dx /\ Loop.ticks f d0 n fuel out h dx /\
  GzReadSAW2.rd_f2sA h dx /\ GzipGetcInvokeA.conditions h /\ GzBoundS.gz_lowU h /\ GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\
  gz_pos h+gz_skip h<=GzBoundS.GZ_BND+len out.
Proof.
  intros left k out h dx width size [good bound] budget direct file positive ranges room low upper failed nonempty trace.
  pose proof direct as (clean & empty & live & how & big).
  pose proof good as ((rh & msg) & writable & wf & cp & quota).
  assert (count:len out=len acc+k) by (unfold out,k;rewrite length_app,Nat2Z.inj_add;reflexivity).
  assert (partial:0<k<left) by (pose proof (Retry.residual left g (sys d) r bytes sy (proj1 width) wf failed nonempty trace);unfold k;lia).
  assert (leftover:n-len out=left-k) by (rewrite count;unfold left;ring).
  pose proof (GzLoadKitP.gz_load_m_run_again StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g left
      (d_alloc_n d) (d_sched32 d) (d_cfg d) (sys d) (DslZlibS.zt_errno (d_t d)) [] r bytes sy SysState.EAGAIN trace failed eq_refl nonempty) as run.
  set (flag:=gz_set_again 1 (gz_set_again 0 g)).
  destruct (M.gz_load_fl ZHooksD.G0 StrError.strerror_m g left (ghost d) (0,bytes,flag) (ghost dx)
    (M.sysok_of_wf _ wf) ltac:(lia) run) as (_ & _ & used & _ & fd).
  pose proof (GzReadFacts.gz_load_m_keeps StrError.strerror_m _ _ g left (ghost d) 0 bytes flag (ghost dx) run) as (_ & _ & _ & _ & _ & _ & keep).
  cbn [fst snd] in used,fd.
  assert (amount:M.qm flag (ghost dx)=M.qm g (ghost d)-2*k).
  { unfold M.qm;rewrite fd;change (gz_avail_in flag) with (gz_avail_in g);unfold k;lia. }
  split.
  - split.
    + apply M.xfer_pos_fj. split;[exact (conj (keep rh) msg)|]. split;[exact writable|]. split.
      * destruct (GzReadCopyDP.load_run_keep _ _ _ _ _ _ _ _ _ _ trace ltac:(cbn;lia)) as (_ & _ & keeps);exact (keeps wf).
      * split;[exact cp|change (M.qm flag (ghost dx)<=M.QMAX);rewrite amount;lia].
    + rewrite leftover. unfold M.rphi,M.fm in bound |- *. rewrite Nat2Z.inj_succ in bound.
      change (M.qm h (ghost dx)) with (M.qm flag (ghost dx));rewrite amount.
      change (M.hz h) with (M.hz g);change (M.ez h) with (M.ez g);change (M.fw h) with (M.fw g);lia.
  - split.
    + destruct budget as (ans & last & whole & bound1). exists ans,last;split;[|exact bound1].
      unfold Loop.model in whole |- *. fold left in whole;rewrite leftover. rewrite (Retry.turn StrError.strerror_m (@GzErrorS.gz_error_h)
        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) ZHooksD.G0 fuel f left acc g
        (d_alloc_n d) (d_sched32 d) (d_cfg d) (sys d) (DslZlibS.zt_errno (d_t d)) [] r bytes sy width direct wf failed nonempty trace) in whole;exact whole.
    + split;[exact (File.file_state d g left (S (Z.to_nat left)) r bytes sy SysState.EAGAIN file (Z.lt_le_incl _ _ (proj1 width)) trace)|].
      split;[split;[intros impossible;change (gz_how g<>COPY) in impossible;tauto|intros zero;change (gz_size g=0) in zero;lia]|].
      pose proof (proj1 (File.offsets_room g k ranges room ltac:(lia))) as pos. destruct low as [a b].
      split;[change (0<=gz_skip g /\ 0<=SysState.s64 (gz_pos g+k)+gz_have g);rewrite pos;lia|].
      split.
      * change (SysState.s64 (gz_pos g+k)+gz_skip g+gz_have g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP);rewrite pos,empty;
        unfold GzBoundS.GZ_STEP,left in *;lia.
      * change (SysState.s64 (gz_pos g+k)+gz_skip g<=GzBoundS.GZ_BND+len out);rewrite pos,count;lia.
Qed.
