(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadTurnProgress GzipReadTicks GzipReadFileModel
  GzReadFuelSPf GzReadM GzReadFuel GzReadRun GzReadFacts SysState ZHooksS DslZlibS GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzReadCopyDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileModelAU GzipBulkFileReadyAU GzipBulkFileLoadStopAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module Model:=GzipBulkFileModelAU. Module Measure:=GzReadFuelSPf.
Local Notation hk:=(ZHooksS.hooksS ZHooksD.G0). Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation flag:=GzipBulkFileReadyAU.flagged. Local Notation gs:=ZHooksS.gs0.
Local Notation file d:=(DslZlibS.zt_sys (DState.d_t d)).
Local Notation advance:=GzipReadFileModel.advance.
Local Notation loop f fuel n acc g:=(fun hooks=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hooks fuel f n acc g).

Theorem next (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) g n r bytes sy er f fuel acc limit :
  let h:=flag g r er in let dx:=F.state d sy er in let k:=len bytes in
  GzipReadTurnProgress.state (S fuel) n g d -> GzipReadTicks.bounded limit (loop f (S fuel) n acc g) (gs d) ->
  0<n<=32768 -> gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=COPY -> 2*gz_size g<=n ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (file d) 0=(r,bytes,sy,er) ->
  GzipBulkFileLoadStopAU.reported r er bytes=false -> k<n ->
  GzipReadTurnProgress.state fuel (n-k) (advance h k) dx /\
  GzipReadTicks.bounded limit (loop f fuel (n-k) (acc++bytes) (advance h k)) (gs dx).
Proof.
  intros h dx k [good bound] ticks width empty live how large trace normal short.
  pose proof (Model.ordinary d g n r bytes sy er trace normal) as run. fold h dx in run.
  pose proof good as ((rh & msg) & rw & wf & cp & upper).
  destruct (Measure.gz_load_fl ZHooksD.G0 StrError.strerror_m g n (gs d) (0,bytes,h) (gs dx)
    (Measure.sysok_of_wf _ wf) ltac:(lia) run) as (_ & _ & progress & _ & fd).
  pose proof (GzReadFacts.gz_load_m_keeps StrError.strerror_m _ _ g n (gs d) 0 bytes h (gs dx) run) as (_ & avail & _ & _ & _ & _ & keep).
  cbn [snd fst] in progress,fd. assert (same_avail:gz_avail_in h=gz_avail_in g) by reflexivity.
  assert (measure:Measure.qm h (gs dx)=Measure.qm g (gs d)-2*k) by (unfold Measure.qm;rewrite fd,same_avail;unfold k;lia).
  assert (empty_in:gz_avail_in g=0) by (exact (cp how)).
  assert (eof:gz_eof g=0) by tauto.
  split.
  - split.
    + apply Measure.xfer_pos_fj. split;[exact (conj (keep rh) msg)|]. split;[exact rw|]. split.
      * destruct (GzReadCopyDP.load_run_keep _ _ _ _ _ _ _ _ _ _ trace ltac:(cbn;lia)) as (_ & _ & wf1);exact (wf1 wf).
      * split;[exact cp|rewrite measure;unfold k;lia].
    + assert (before:Measure.hz g=1 /\ Measure.ez g=1 /\ Measure.fw g=0) by
       (unfold Measure.hz,Measure.ez,Measure.fw;rewrite empty,empty_in,eof,how;repeat split;reflexivity).
      destruct before as (hz & ez & fw).
      change (Measure.rphi (n-k) h (gs dx)<Z.of_nat fuel).
      assert (hz1:Measure.hz h=1) by exact hz. assert (fw1:Measure.fw h=0) by exact fw.
      pose proof (Measure.fw_range h). assert (ez1:0<=Measure.ez h<=1)
        by (unfold Measure.ez;destruct ((gz_avail_in h=?0) && negb (gz_eof h=?0));lia).
      unfold Measure.rphi,Measure.fm in bound |- *. rewrite hz,ez,fw,Nat2Z.inj_succ in bound.
      rewrite hz1,fw1,measure. destruct bytes as [|b bs].
      * pose proof (Measure.gz_load_eof ZHooksD.G0 StrError.strerror_m g n (gs d) (0,[],h) (gs dx)
           (Measure.sysok_of_wf _ wf) ltac:(lia) run ltac:(discriminate) eq_refl) as at_eof.
        change (gz_eof h<>0) in at_eof. unfold Measure.ez;rewrite same_avail,empty_in,(proj2 (Z.eqb_neq _ _) at_eof).
        change (4*(n-k)+(2*(Measure.qm g (gs d)-2*k)+0)+3*1+3*0<Z.of_nat fuel);lia.
      * unfold k;cbn [length];lia.
  - destruct ticks as (value & final & whole & budget). exists value,final;split;[|exact budget].
    cbn [GzReadM.gz_read_loop] in whole.
    rewrite empty,eof,Z.eqb_refl in whole;cbn [negb andb] in whole. rewrite how,(Z.min_l n 4294967295 ltac:(lia)) in whole.
    change (COPY=?LOOK) with false in whole. rewrite (proj2 (Z.ltb_ge _ _) large),Z.eqb_refl in whole. cbn [orb andb] in whole.
    unfold ZIface.sbind in whole;unfold Model.model in run;rewrite run in whole;cbn [Prog.mbind fst snd] in whole. fold k in whole.
    assert (remaining:(n-k=?0)=false) by (apply Z.eqb_neq;lia). rewrite remaining in whole;exact whole.
Qed.
