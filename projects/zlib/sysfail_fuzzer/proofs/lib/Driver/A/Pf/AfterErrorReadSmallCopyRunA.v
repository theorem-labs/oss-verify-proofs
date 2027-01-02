(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import List ZArith Lia Wf_nat.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuel StrError GzErrorS GzBoundS GzipReadSmallCopyModel GzipReadFileErrorModel
  GzipReadFileRetryModel GzipBufferedRead ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require AfterErrorReadSmallCopyStepA GzipReadSmallCopyLiftA GzipReadFileLoopLiftA
  GzipReadFileLiftA AfterErrorReadFileLoopRunA GzipReadFileHandleA GzipReadFileFrameA AfterErrorReadFileReportedReturnA.
Import ListNotations. Local Open Scope Z_scope.
Module Step := AfterErrorReadSmallCopyStepA.
Module Small := GzipReadSmallCopyModel.
Module Run := AfterErrorReadFileLoopRunA.
Module Lift := GzipReadFileLoopLiftA.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation state := GzipReadFileFrameA.state.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Lemma joined_count len prior bytes : 0<=len -> count (Step.joined len prior bytes)=count prior+Step.amount len bytes.
Proof.
  intros pos. unfold Step.joined. rewrite length_app,Nat2Z.inj_add,length_firstn.
  assert (range:0<=Step.amount len bytes<=count bytes) by (unfold Step.amount;lia).
  rewrite Nat.min_l,Z2Nat.id;lia.
Qed.

Local Lemma carry len g bo oo r bytes :
  gz_ranges g -> gz_have g=0 -> gz_out g=Some (bo,oo) -> GzipReadFileHandleA.room g (len+131072) ->
  r<0 -> 0<count bytes<len ->
  let k:=Step.amount len bytes in let h:=Step.moved len g bo oo r bytes in
  gz_size h=gz_size g /\ GzReadM.gz_serious h=GzReadM.gz_serious g /\ gz_self h=gz_self g /\ gz_blks h=gz_blks g /\
  GzipReadFileHandleA.room h (len-k+131072).
Proof.
  intros ranges empty allocated room negative copied k h.
  assert (taken:k=count bytes) by (unfold k,Step.amount;rewrite Z.min_r by lia;reflexivity).
  pose proof (proj1 (GzipReadFileHandleA.offsets_room g k ranges
    ltac:(unfold GzipReadFileHandleA.room in *;lia) ltac:(lia))) as position.
  unfold h,Step.moved. fold k. rewrite (proj2 (Z.eqb_neq k 0) ltac:(lia)).
  unfold Small.fetched. rewrite (proj2 (Z.ltb_lt r 0) negative).
  do 3 (split;[reflexivity|]). split.
  - unfold gz_blks. rewrite allocated. reflexivity.
  - unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in room |- *.
    change (SysState.s64 (gz_pos g+k)+gz_skip g+(count bytes-k)+(len-k+131072)<=GZ_OFF_MAX).
    rewrite position;lia.
Qed.

Theorem run_for {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ff (accept:gzst->Prop) :
  (forall g,accept g -> Step.eligible g) -> (forall g,Step.normal g -> accept g) ->
  n<=32768 ->
  Step.ordinary_for resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 accept ->
  Step.reported_for resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 accept ->
  forall fuel m d g prior ms, 2*(n-count prior)<=Z.of_nat fuel ->
    Step.ready_for resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 accept m d g prior ms ->
    ImplA.implMDA R (lift resv (Lift.program fuel (S ff) n prior g) d) st
      (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros accepts regular width ordinary reported fuel. induction fuel as [fuel IH] using lt_wf_ind.
  intros m d g prior ms enough ready. set (len:=n-count prior) in *.
  pose proof ready as (small & status & room & header). fold len in small,room.
  destruct fuel as [|[|fuel]];try (cbn [Z.of_nat] in enough;lia).
  pose proof header as (offset & mode & how & empty & eof & skip & space & suffix & j0 & j8 & j56 & r2 & r4 & r9 & link &
     t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & site & pre & pin & hand & frame & prefix & tail).
  pose proof pre as [(_ & _ & _ & _ & _ & system & _) _].
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (cells & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ cells) as wf.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & no_input).
  pose proof (no_input how) as avail.
  pose proof rh as (_ & _ & [(zero & _)|(size & bi & ii & bo & oo & _ & _ & allocated & capacity)] & _);[lia|].
  pose proof (proj1 (proj1 hand)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
     _ & _ & _ & _ & _ & _ & ranges & _).
  assert (allowed:(GzReadM.gz_serious g && (gz_again g=?0))%bool=false) by exact (accepts g status).
  destruct (Step.load g d) as [[[r bytes] next] err] eqn:trace.
  assert (cases:Small.ordinary r err bytes \/ (r<0 /\ GzipReadFileErrorModel.report err bytes)).
  { destruct (Z_lt_dec r 0) as [negative|nonnegative];[|left;left;lia].
    destruct (Z.eq_dec err SysState.EAGAIN) as [retry|other].
    - destruct bytes;[right;split;[exact negative|right;reflexivity]|left;right;split;[exact retry|discriminate]].
    - right;split;[exact negative|left;exact other]. }
  destruct cases as [ok|[failed diagnose]].
  - pose proof (Small.copy ff fuel len prior g bo oo (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
       (sy d) (DslZlibS.zt_errno (DState.d_t d)) [] r bytes next err small ltac:(unfold len;lia) empty eof avail how allocated ltac:(lia) allowed wf ok trace) as model.
    pose proof (ordinary m d g prior ms bo oo r bytes next err ready allocated trace ok) as native.
    set (out:=Step.joined len prior bytes) in *. set (h:=Step.moved len g bo oo r bytes) in *.
    change (Lift.loop (S (S fuel)) (S ff) n prior g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) =
      (if Small.stops len g r bytes then ZIface.sret (out,h) else
        GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
          (@GzReadFuel.rd_decomp StrError.strerror_m (S ff)) (ZHooksS.hooksS ZHooksD.G0) fuel (S ff) (len-Step.amount len bytes) out h)
      (ZHooksS.gs0 (state d next err))) in model.
    unfold Step.outcome in native. fold len out h in native.
    destruct (Small.stops len g r bytes) eqn:stop.
    + eapply GzipReadFileLiftA.lift;[|exact native]. unfold Lift.program,ZIface.sbind. rewrite model;reflexivity.
    + pose proof (Small.shorter g len _ r bytes next err small wf ok trace stop) as (negative & retry & reduces).
      assert (copied:0<count bytes<len).
      { unfold Small.stops in stop. apply Bool.orb_false_iff in stop as [pair _].
        apply Bool.orb_false_iff in pair as [incomplete _]. apply Z.leb_gt in incomplete.
        rewrite Z.min_r in reduces by lia. lia. }
      pose proof (carry len g bo oo r bytes ranges empty allocated room negative copied) as (hsize & hstatus & self & blocks & margin).
      fold h in hsize,hstatus,self,blocks,margin.
      pose proof (joined_count len prior bytes ltac:(lia)) as joined. fold out in joined.
      assert (remaining:n-count out=len-Step.amount len bytes) by (rewrite joined;unfold len;ring).
      eapply GzipReadFileLiftA.transport with (after:=Lift.program fuel (S ff) n out h)(sy:=next)(err:=err).
      { unfold Lift.program,ZIface.sbind;rewrite model. unfold Lift.loop. rewrite remaining. reflexivity. }
      apply A_zallocA.implMDA_prefix. eapply evtF_mono;[exact native|].
      intros cut (final & fcx & next_header & first). eapply ImplAKit.implMDA_mono.
      * apply (IH fuel ltac:(lia) final (state d next err) h out cut).
        -- rewrite !Nat2Z.inj_succ in enough. rewrite remaining. change (0<len-Step.amount len bytes<len) in reduces;lia.
        -- unfold Step.ready_for. rewrite remaining,hsize. split;[change (0<len-Step.amount len bytes<len) in reduces;lia|].
           split;[|exact (conj margin next_header)]. apply regular;unfold Step.normal;rewrite hstatus.
           unfold Small.stops in stop. apply Bool.orb_false_iff in stop as [_ normal_code].
           apply Bool.negb_false_iff,Z.eqb_eq in normal_code. unfold GzReadM.gz_serious;rewrite normal_code;reflexivity.
      * intros [[delivered handle] dx] sx Rx mx ret.
        eapply AfterErrorReadFileReportedReturnA.prefix with (di:=state d next err)(gi:=h)(first:=final)(fc:=fcx)(st:=st);
          [reflexivity|exact blocks|exact self|exact first|exact ret].
  - eapply (GzipReadSmallCopyLiftA.reported_filed resv R fuel ff n prior g bo oo d st _ ms r bytes next err);
      [exact small|unfold len in *;lia|exact empty|exact eof|exact how|exact allocated|lia|exact allowed|exact wf|exact failed|exact diagnose|exact trace|].
    exact (reported m d g prior ms bo oo r bytes next err ready allocated trace failed diagnose).
Qed.

Theorem run {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ff :
  n<=32768 ->
  Step.ordinary resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  Step.reported resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  forall fuel m d g prior ms, 2*(n-count prior)<=Z.of_nat fuel ->
    Step.ready resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms ->
    ImplA.implMDA R (lift resv (Lift.program fuel (S ff) n prior g) d) st
      (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  apply run_for with (accept:=Step.normal);[intros g normal;unfold Step.eligible;now rewrite normal|auto].
Qed.
