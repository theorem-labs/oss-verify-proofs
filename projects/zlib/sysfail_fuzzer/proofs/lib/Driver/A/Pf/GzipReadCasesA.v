(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadBufferedPrefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtBufferA GzipReadAtSkipBufferA GzipReadAtEofModel GzipReadAtEofA
  GzipReadStaticCallA GzipReadZeroContractA GzipReadFrameA GzipReadAtPrefixA.
Local Open Scope Z_scope.

Definition remaining g n := 0<n /\ (gz_skip g<0 \/ gz_have g<gz_skip g+n) /\ ~GzipReadAtEofModel.at_end g /\
  ~(gz_skip g=0 /\ 0<gz_have g<n /\ GzipReadBufferedPrefix.stops g).

Lemma stops_cases g : GzipReadBufferedPrefix.stops g \/ ~GzipReadBufferedPrefix.stops g.
Proof.
  unfold GzipReadBufferedPrefix.stops.
  destruct (Z.eq_dec (gz_err g) ZIface.Z_OK);[|left;tauto].
  destruct (Z.eq_dec (gz_eof g) 0);[right;tauto|].
  destruct (Z.eq_dec (gz_avail_in g) 0);[|right;tauto].
  destruct (Z.eq_dec (gz_how g) GZIP);tauto.
Qed.

Lemma eof_cases g : GzipReadAtEofModel.at_end g \/ ~GzipReadAtEofModel.at_end g.
Proof.
  unfold GzipReadAtEofModel.at_end.
  destruct (Z.eq_dec (gz_again g) 0);[|right;tauto].
  destruct (Z.eq_dec (gz_have g) 0);[|right;tauto].
  destruct (Z.eq_dec (gz_eof g) 0);[right;tauto|].
  destruct (Z.eq_dec (gz_avail_in g) 0);[|right;tauto].
  destruct (Z.eq_dec (gz_how g) GZIP);[|left;tauto].
  destruct (Z.eq_dec (gz_err g) ZIface.Z_OK);tauto.
Qed.

Theorem reduce_to {rc:runConstT} resv D g n (goal:Prop) :
  (GzipReadStaticCallA.at_handle resv D g n -> goal) -> 4368<=D -> 0<=n<=32768 ->
  (remaining g n -> goal) -> goal.
Proof.
  intros native depth width rest. destruct (Z.eq_dec n 0) as [->|positive].
  - apply native,GzipReadStaticCallA.from_length, GzipReadZeroContractA.zero. unfold GzipReadFrameA.frame_size;lia.
  - destruct (eof_cases g) as [end_of_file|more].
    + apply native,GzipReadAtEofA.at_handle_at_end;first [assumption|lia].
    + destruct (Z_lt_dec (gz_skip g) 0) as [negative|nonnegative];
        [apply rest;unfold remaining;intuition lia|].
      destruct (Z_le_dec (gz_skip g+n) (gz_have g)) as [buffered|refill].
      * destruct (Z.eq_dec (gz_skip g) 0) as [idle|pending].
        -- apply native,GzipReadAtBufferA.at_handle;first [assumption|lia].
        -- apply native,GzipReadAtSkipBufferA.at_handle;first [assumption|lia].
      * destruct (Z.eq_dec (gz_skip g) 0) as [idle|pending];[|apply rest;unfold remaining;intuition lia].
        destruct (Z_lt_dec 0 (gz_have g)) as [some|empty];[|apply rest;unfold remaining;intuition lia].
        destruct (stops_cases g) as [stop|continue].
        -- apply native,GzipReadAtPrefixA.at_handle;first [assumption|lia].
        -- apply rest;unfold remaining;intuition lia.
Qed.

Theorem reduce {rc:runConstT} resv D g n : 4368<=D -> 0<=n<=32768 ->
  (remaining g n -> GzipReadStaticCallA.at_handle resv D g n) -> GzipReadStaticCallA.at_handle resv D g n.
Proof. apply (reduce_to resv D g n _ (fun native=>native)). Qed.
