(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzReadFuelSPf GzReadRun GzEAKeepLoad GzReadSzPf
 GzRunFacts GzRunS GzipReadTurnProgress GzipReadTicks GzipBulkDecompTicks GzipBulkDecompProgress DslZlibS ZHooksS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzReadTurnGzipP GzReadLoopInvP.
Import ListNotations. Local Open Scope Z_scope.
Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation state ptr:=(DState.dstate ptr DslZlibS.zt DslZlibS.zobj).
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).

Theorem result {ptr} f fuel n acc limit (d dx:state ptr) g code bytes h :
  0<n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=GZIP -> 2*gz_size g<=n ->
  GzEAKeepLoad.gz_ea g -> GzReadSzPf.SZ0 g -> GzipReadTurnProgress.state (S fuel) n g d ->
  GzipReadTicks.bounded limit (loop f (S fuel) n acc g) (ZHooksS.gs0 d) ->
  GzipBulkDecompProgress.observed f n d g (code,bytes,h) dx -> gz_have h=len bytes -> (code=0 \/ code= -1) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+2<2^31 ->
  len bytes<=n /\ DState.d_alloc_n d<=DState.d_alloc_n dx<=limit /\
  gz_pos h=gz_pos g /\ gz_skip h=gz_skip g /\ gz_mode h=GZ_READ /\ GzEAKeepLoad.gz_ea h /\ GzReadSzPf.SZ0 h /\
  gz_self h=gz_self g /\ (forall id,In id (gz_blks h) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id) /\
  (((n=?len bytes)||(code=? -1))%bool=false ->
    GzipReadTurnProgress.state fuel (n-len bytes) (GzipBulkDecompProgress.advanced bytes h) dx /\
    GzipReadTicks.bounded limit (loop f fuel (n-len bytes) (acc++bytes) (GzipBulkDecompProgress.advanced bytes h)) (ZHooksS.gs0 dx)).
Proof.
  intros width enough empty live how large again size progress ticks observation produced codeok low cap.
  pose proof observation as (gh & es & ran & system & errno & count & used & events & [[rh1 [perm self]] work1] & wf1 & skip & pos & sync).
  cbn [snd] in rh1,perm,self,work1,skip,pos.
  pose proof progress as ((rh & work & wf & _) & _).
  pose proof (GzReadTurnGzipP.gzd_decomp_user_have f g n (ZHooksS.gs0 d) (code,bytes,h) gh rh work how ltac:(lia) wf ran) as have.
  cbn [snd] in have.
  destruct (GzipBulkDecompTicks.bound limit f fuel n acc d dx g code bytes h ticks width empty live how large observation have ltac:(lia)) as (upper & tail).
  pose proof (proj1 (proj1 rh1)) as mode.
  assert (ea:GzEAKeepLoad.gz_ea h).
  { apply (GzEAKeepLoad.rd_decomp_ear GZ_READ StrError.strerror_m f (ZHooksS.hooksS ZHooksD.G0) g GzReadM.GzToUser n
      (ZHooksS.gs0 d) (code,bytes,h) gh ltac:(rewrite how;discriminate) (fun _=>again) ran mode). }
  assert (persistent:gz_size h=gz_size g) by exact (GzReadTurnGzipP.gzd_decomp_size ZHooksD.G0 f g GzReadM.GzToUser n
    (ZHooksS.gs0 d) (code,bytes,h) gh ran).
  split;[lia|]. split;[lia|]. split;[exact pos|]. split;[exact skip|]. split;[exact mode|]. split;[exact ea|].
  split;[intros zero;rewrite persistent in zero;destruct (size zero) as [look _];rewrite how in look;discriminate|].
  split;[exact self|]. split.
  - intros id member. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) id (Permutation_in _ perm member)) as [old|new];[now left|right].
    eapply (GzLiftSeqP.gzl_granted_ge es (DState.d_alloc_n d) (gz_blks g) [] events low ltac:(lia) id new).
  - intros more. apply Bool.orb_false_iff in more as [different ok]. apply Z.eqb_neq in different.
    assert (code0:code=0) by (destruct codeok as [z|z];[exact z|rewrite z,Z.eqb_refl in ok;discriminate]).
    split.
    + eapply (GzipBulkDecompProgress.next fuel f n g d dx code bytes h gh progress width enough empty live how ran rh1 work1 wf1 system code0);lia.
    + eapply GzipReadTicks.ext;[|exact tail]. unfold GzipBulkDecompTicks.progress,GzReadLoopInvP.PROG;cbv beta iota zeta.
      rewrite produced,(proj2 (Z.eqb_neq (n-len bytes) 0) ltac:(lia)),ok. reflexivity.
Qed.
