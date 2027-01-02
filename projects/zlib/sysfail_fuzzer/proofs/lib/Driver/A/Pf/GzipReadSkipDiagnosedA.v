(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts GzBoundS SysState StrError
  GzipReadSmallCopyModel GzipReadSmallCopyError GzipReadFileErrorModel GzipReadSkipReportedTail
  GzipReadPendingSkipModel GzipReadAtSkipBufferModel GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchCopyModelP GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLoadXhPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadPendingSkipContractsA GzipReadSkipLoopA
  GzipReadFileLoopRunA GzipReadFileReportedReturnA GzipReadFileHandleA GzipReadSkipFailureA
  GzipReadSmallCopyReturnA GzipReadSeriousGuardA.
Import ListNotations. Local Open Scope Z_scope.
Module Seek := GzipReadPendingSkipModel.
Module Skip := GzipReadAtSkipBufferModel.
Module Buf := GzipBufferedRead.
Module Error := GzipReadSmallCopyError.
Module Tail := GzipReadSkipReportedTail.
Module Contract := GzipReadPendingSkipContractsA.
Module S := GzipReadSkipLoopA.
Module Run := GzipReadFileLoopRunA.
Local Notation count xs := (Z.of_nat (length xs)).
Local Notation stored g bo oo bytes err := (GzipReadSmallCopyModel.stored bo oo bytes (Error.flagged g err)).

Lemma shape g bo oo bytes err alloc :
  let h:=gz_error_m (stored g bo oo bytes err) (-1) (Some (StrError.strerror_m err)) alloc in
  GzReadM.gz_rhinv g -> gz_have g=0 -> gz_out g=Some (bo,oo) -> count bytes<=2*gz_size g -> err<>SysState.EAGAIN ->
  GzReadM.gz_rhinv h /\ gz_have h=count bytes /\ gz_skip h=gz_skip g /\ gz_pos h=gz_pos g /\
  gz_mode h=gz_mode g /\ gz_how h=gz_how g /\ gz_size h=gz_size g /\ gz_eof h=gz_eof g /\
  gz_avail_in h=gz_avail_in g /\ gz_again h=0 /\ GzReadM.gz_serious h=true /\ gz_self h=gz_self g.
Proof.
  intros h rh empty opened fits other. unfold h,Error.flagged,GzipReadFileErrorModel.flagged.
  rewrite (proj2 (Z.eqb_neq _ _) other). split.
  - apply GzReadFacts.rhinv_error_m;[|change (In (-1) [0;-5;-1;-2;-3;-4]);cbn;tauto].
    apply GzFetchCopyModelP.cm_rhinv_copy_out;[|exact opened|reflexivity|exact fits].
    exact (GzLoadXhPfU.rhinv_xend_xfer g O rh empty).
  - destruct alloc;repeat split;reflexivity.
Qed.

Definition value n h :=
  let v:=Skip.skipped h in
  if gz_have h <? gz_skip h then ([],GzReadM.gz_skip_have_m h)
  else if gz_have h =? gz_skip h then ([],v)
  else Error.drain n [] (Buf.bytes v (gz_have v)) v.

Lemma read_loop f ff n h hk : Seek.read f ff n h hk=GzipReadFileLoopLiftA.program f ff n [] h hk.
Proof. unfold Seek.read,GzipReadFileLoopLiftA.program,GzipReadFileLoopLiftA.loop;reflexivity. Qed.

Lemma model sf f ff n h hk :
  0<n<=32768 -> GzReadM.gz_rhinv h -> 0<gz_have h -> 0<gz_skip h ->
  gz_how h=COPY -> gz_eof h=0 -> gz_again h=0 -> GzReadM.gz_serious h=true ->
  (gz_skip h=gz_have h -> n<2*gz_size h) ->
  Seek.program (S sf) (S f) ff n h hk=ZIface.sret (value n h).
Proof.
  intros width rh have pending how eof again serious small.
  unfold value. destruct (Z.ltb_spec (gz_have h) (gz_skip h)) as [short|covered].
  - apply Tail.incomplete;assumption || lia.
  - rewrite Seek.done by lia. destruct (Z.eqb_spec (gz_have h) (gz_skip h)) as [same|more].
    + rewrite read_loop. set (v:=Skip.skipped h).
      assert (len:0<n-count (@nil Z)<2*gz_size v).
      { change (0<n-0<2*gz_size h). specialize (small ltac:(lia));lia. }
      assert (zero:gz_have v=0) by (change (gz_have h-gz_skip h=0);lia).
      exact (GzipReadSeriousGuardA.model f ff n [] v hk (proj2 width) len how zero eof again serious).
    + apply Tail.occupied;first [assumption|apply Skip.invariant;[exact rh|lia]|change (0<gz_have h-gz_skip h);lia|idtac].
      change (gz_err h<>0). unfold GzReadM.gz_serious in serious. intro bad. rewrite bad in serious. discriminate.
Qed.

Theorem native {rc:runConstT} resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d h junk fc ms :
  4368<=D -> 0<n<=32768 -> Contract.margin h n -> gz_mode h=GZ_READ -> gz_how h=COPY -> gz_avail_in h=0 ->
  gz_eof h=0 -> gz_again h=0 -> GzReadM.gz_serious h=true -> 0<gz_have h -> 0<gz_skip h ->
  (gz_skip h=gz_have h -> n<2*gz_size h) ->
  S.frame resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d h junk fc ms ->
  evtF psegsAS R (Run.result D L R m d lb lib fk p h n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (value n h,d) st R) ms.
Proof.
  intros depth width margin mode how avail eof again serious have pending small frame.
  pose proof serious as errors. unfold GzReadM.gz_serious in errors.
  apply Bool.negb_true_iff,Bool.orb_false_iff in errors as [ne0 ne5]. apply Z.eqb_neq in ne0,ne5.
  unfold value;destruct (Z.ltb_spec (gz_have h) (gz_skip h)) as [short|covered].
  - eapply evtF_cut;[exact (S.partial resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d h junk fc ms depth width mode ltac:(lia) frame)|].
    intros cut (mid & next & first). set (v:=GzReadM.gz_skip_have_m h) in *.
    assert (zero:gz_have v=0 /\ 0<gz_skip v) by
      (change (gz_have h-Z.min (gz_have h) (gz_skip h)=0 /\ 0<gz_skip h-Z.min (gz_have h) (gz_skip h));lia).
    eapply evtF_cut;[exact (S.fetch resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mid d v junk fc cut mode (proj1 zero) eof next)|].
    intros fetch_call call. eapply evtF_mono;[exact (GzipReadSkipFailureA.guarded resv D T L R mid st d lb lib fk lo B p v n junk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fetch_call depth width mode how (proj1 zero) eof (proj2 zero) ne0 ne5 again call)|].
    intros ret result. unfold Run.result in *. eapply GzipReadFileReportedReturnA.prefix
      with (di:=d)(gi:=v)(first:=mid)(fc:=fc);[reflexivity|reflexivity|reflexivity|exact first|exact result].
  - eapply evtF_cut;[exact (S.done resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d h junk fc ms depth width mode ltac:(lia) frame)|].
    intros cut (mid & ready & first). set (v:=Skip.skipped h) in *.
    eapply evtF_mono;[|intros ret last;unfold Run.result in *;eapply GzipReadFileReportedReturnA.prefix
      with (di:=d)(gi:=v)(first:=mid)(fc:=fc);[reflexivity|reflexivity|reflexivity|exact first|exact last]].
    destruct (Z.eqb_spec (gz_have h) (gz_skip h)) as [same|more].
    + assert (len:0<n-count (@nil Z)<2*gz_size v).
      { change (0<n-0<2*gz_size h). specialize (small ltac:(lia));lia. }
      assert (zero:gz_have v=0) by (change (gz_have h-gz_skip h=0);lia).
      exact (GzipReadSeriousGuardA.returned resv D T n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        mid d v [] cut depth (proj2 width) len mode how zero eof again serious ready).
    + pose proof ready as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & hand & _).
      pose proof (proj1 ((proj1 (proj2 (proj1 hand))) mode)) as rh.
      assert (positive:0<gz_have v) by (change (0<gz_have h-gz_skip h);lia).
      set (data:=Buf.bytes v (gz_have v)).
      assert (measured:count data=gz_have v) by (apply Buf.bytes_length;[exact rh|lia]).
      assert (room:GzipReadFileHandleA.room v n).
      { pose proof (proj1 (proj1 hand)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
          _ & _ & _ & _ & _ & _ & ranges & _).
        assert (lim:gz_posbound v) by (unfold gz_ranges in ranges;tauto).
        pose proof (GzReadM.gz_rhinv_want v rh) as [_ cap].
        destruct rh as (_ & _ & _ & _ & live & _). specialize (live positive).
        pose proof frame as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & original & _).
        pose proof (proj1 (proj1 original)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
          _ & _ & _ & _ & _ & _ & oldranges & _).
        pose proof (GzUngetcRepP.s64_skip_have h oldranges) as pos. rewrite Z.min_r in pos by lia.
        unfold GzipReadFileHandleA.room,GzBoundS.gz_sum,Contract.margin in *.
        change (SysState.s64 (gz_pos h+gz_skip h)+0+gz_have v+n<=GZ_OFF_MAX).
        rewrite pos. lia. }
      pose proof (GzipReadSmallCopyReturnA.drain resv D T n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        mid d v [] data cut) as copy.
      cbv zeta in copy;cbn [length Z.of_nat] in copy;rewrite Z.sub_0_r,measured,(proj2 (Z.eqb_neq (gz_have v) 0) ltac:(lia)) in copy.
      apply copy;[exact depth|lia|exact (proj2 width)|reflexivity|exact mode|exact how|reflexivity|exact avail|exact eof|exact ne0| |exact room|exact ready].
      unfold data,GzipReadSmallCopyStepA.amount;rewrite measured. symmetry;apply Tail.prefix;lia.
Qed.
