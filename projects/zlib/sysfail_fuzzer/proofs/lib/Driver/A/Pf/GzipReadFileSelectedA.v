(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileErrorModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileRequestA.
Import ListNotations. Local Open Scope Z_scope.

Definition reported_state g n d :=
  let '(r,bytes,_,err) := GzipReadFileRequestA.result g n d in
  r<0 /\ GzipReadFileErrorModel.report err bytes.

Definition partial_retry_state g n d :=
  let '(r,bytes,_,err) := GzipReadFileRequestA.result g n d in
  r<0 /\ err=SysState.EAGAIN /\ bytes<>[].

Lemma negative_cases g n d : GzipReadFileRequestA.last_read g n d<0 ->
  reported_state g n d \/ partial_retry_state g n d.
Proof.
  unfold GzipReadFileRequestA.last_read,reported_state,partial_retry_state,GzipReadFileErrorModel.report.
  destruct (GzipReadFileRequestA.result g n d) as [[[r bytes] sy] err]. cbn [fst].
  destruct (Z.eq_dec err SysState.EAGAIN),bytes;intuition discriminate.
Qed.
