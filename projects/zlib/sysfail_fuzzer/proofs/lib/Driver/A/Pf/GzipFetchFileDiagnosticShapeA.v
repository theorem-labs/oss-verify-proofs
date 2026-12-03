(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzipBufferedRead StrError SysState GzipReadFileErrorModel
  GzipReadSmallCopyError GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchCopyRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA.
Local Open Scope Z_scope.
Local Notation count bs := (Z.of_nat (length bs)).
Module Small := GzipReadSmallCopyModel.
Module Error := GzipReadSmallCopyError.

Lemma facts g bo oo bytes err h len :
  let k:=Z.min len (count bytes) in
  0<=len -> (length bytes<=length oo)%nat -> count bytes<=131072 ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_skip g=0 -> gz_avail_in g=0 -> gz_eof g=0 -> gz_have g=0 ->
  GzipReadFileHandleA.room g (len+131072) ->
  (exists alloc,h=gz_error_m (Small.stored bo oo bytes (Error.flagged g err)) (-1) (Some (StrError.strerror_m err)) alloc) ->
  gz_have h=count bytes /\ gz_mode h=GZ_READ /\ gz_how h=COPY /\ gz_skip h=0 /\ gz_avail_in h=0 /\ gz_eof h=0 /\
  gz_err h<>0 /\ GzipBufferedRead.bytes h k=firstn (Z.to_nat k) bytes /\ GzipReadFileHandleA.room h len /\ gz_self h=gz_self g.
Proof.
  intros k len0 fits maxbytes mode copy skip avail eof empty room [alloc ->].
  unfold Small.stored. rewrite !GzFetchCopyRepP.gz_error_m_setho.
  set (h:=gz_error_m (Error.flagged g err) (-1) (Some (StrError.strerror_m err)) alloc).
  change (let ready:=Small.stored bo oo bytes h in
    gz_have ready=count bytes /\ gz_mode ready=GZ_READ /\ gz_how ready=COPY /\ gz_skip ready=0 /\ gz_avail_in ready=0 /\ gz_eof ready=0 /\
    gz_err ready<>0 /\ GzipBufferedRead.bytes ready k=firstn (Z.to_nat k) bytes /\ GzipReadFileHandleA.room ready len /\ gz_self ready=gz_self g).
  assert (bound:0<=k<=count bytes) by (unfold k;lia).
  assert (start:gz_next h=0) by (unfold h,Error.flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN),alloc;reflexivity).
  pose proof (Small.stored_bytes bo oo bytes h k start bound fits) as data.
  assert (sum:GzBoundS.gz_sum (Small.stored bo oo bytes h)=gz_pos g+gz_skip g+count bytes)
    by (unfold h,Error.flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN),alloc;reflexivity).
  assert (space:GzipReadFileHandleA.room (Small.stored bo oo bytes h) len)
    by (unfold GzipReadFileHandleA.room in room |- *;rewrite sum;unfold GzBoundS.gz_sum in room;rewrite empty in room;lia).
  cbv zeta. unfold h,Error.flagged,GzipReadFileErrorModel.flagged in *.
  destruct (err=?SysState.EAGAIN),alloc;repeat split;first [exact data|exact space|exact mode|exact copy|exact avail|exact skip|exact eof|reflexivity|discriminate].
Qed.
