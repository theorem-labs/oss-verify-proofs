(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM ZHooksS GzipReadAtSkipBufferModel GzipReadPendingSkipModel
  GzipBufferedRead GzipReadSmallCopyError GzipReadFileRetryModel GzipReadFileModel.
Import ListNotations. Local Open Scope Z_scope.
Module Seek := GzipReadPendingSkipModel.
Module Buf := GzipBufferedRead.
Module Error := GzipReadSmallCopyError.
Local Notation count xs := (Z.of_nat (length xs)).

Lemma prefix g n : 0<=n<=gz_have g ->
  firstn (Z.to_nat n) (Buf.bytes g (gz_have g))=Buf.bytes g n.
Proof.
  intros bounds. unfold Buf.bytes. destruct (gz_out g) as [[bo oo]|].
  - rewrite firstn_firstn,Nat.min_l by lia;reflexivity.
  - apply firstn_nil.
Qed.

Lemma occupied f ff n g hk : 0<n<=32768 -> 0<gz_have g -> GzReadM.gz_rhinv g -> gz_eof g=0 -> gz_err g<>0 ->
  Seek.read (S f) ff n g hk=ZIface.sret (Error.drain n [] (Buf.bytes g (gz_have g)) g).
Proof.
  intros width have rh eof error.
  pose proof (Buf.bytes_length g (gz_have g) rh ltac:(lia)) as length.
  set (k:=Z.min n (gz_have g)).
  assert (take:0<k<=gz_have g) by (unfold k;lia).
  unfold Error.drain;rewrite length;fold k.
  rewrite (proj2 (Z.eqb_neq k 0) ltac:(lia)),prefix by lia.
  unfold Seek.read;rewrite Z.sub_0_r. cbn [GzReadM.gz_read_loop].
  rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)), (Z.min_l n 4294967295 ltac:(lia)).
  change ZIface.Z_OK with 0. rewrite (proj2 (Z.eqb_neq _ _) error),Bool.orb_true_r.
  change (@ZIface.sret ZHooksS.zgS _ (GzipReadFileRetryModel.returned n (Buf.bytes g k) (Buf.consumed g k))=
    ZIface.sret (Buf.bytes g k,Buf.consumed g k)).
  unfold GzipReadFileRetryModel.returned. change (gz_eof (Buf.consumed g k)) with (gz_eof g).
  rewrite eof,Z.eqb_refl,Bool.andb_false_r;reflexivity.
Qed.

Theorem buffered sf f ff n g hk :
  let h:=GzipReadAtSkipBufferModel.skipped g in let k:=Z.min n (gz_have g-gz_skip g) in
  0<n<=32768 -> 0<gz_skip g<gz_have g -> GzReadM.gz_rhinv g -> gz_eof g=0 -> gz_err g<>0 ->
  Seek.program (S sf) (S f) ff n g hk=ZIface.sret (Buf.bytes h k,Buf.consumed h k) /\
  count (Buf.bytes h k)=k /\ gz_have (Buf.consumed h k)=gz_have g-gz_skip g-k.
Proof.
  intros h k width skip rh eof error.
  assert (live:GzReadM.gz_rhinv h) by (apply GzipReadAtSkipBufferModel.invariant;[assumption|lia]).
  assert (have:gz_have h=gz_have g-gz_skip g) by reflexivity.
  assert (amount:0<k<=gz_have h) by (unfold k;lia).
  split.
  - rewrite Seek.done by lia. fold h. rewrite occupied;first [exact width|exact live|exact eof|exact error|lia|idtac].
    unfold Error.drain. rewrite (Buf.bytes_length h (gz_have h) live ltac:(lia)),have. fold k.
    rewrite (proj2 (Z.eqb_neq k 0) ltac:(lia)),prefix by lia;reflexivity.
  - split;[apply Buf.bytes_length;assumption|reflexivity].
Qed.

Lemma incomplete sf f ff n g hk : 0<gz_have g<gz_skip g -> gz_eof g=0 ->
  GzReadM.gz_serious g=true -> gz_again g=0 ->
  Seek.program (S sf) f ff n g hk=ZIface.sret ([],GzReadM.gz_skip_have_m g).
Proof.
  intros short eof serious again. rewrite Seek.partial by lia.
  destruct sf as [|sf];[apply Seek.exhausted|]. apply Seek.stopped_fetch.
  - change (gz_have g-Z.min (gz_have g) (gz_skip g)=0);lia.
  - exact eof.
  - right. change ((GzReadM.gz_serious g && (gz_again g=?0))%bool=true);now rewrite serious,again.
Qed.

Lemma exact_direct g n : gz_skip g=gz_have g -> gz_eof g=0 -> gz_how g=COPY ->
  2*gz_size g<=n -> GzipReadFileModel.direct (GzipReadAtSkipBufferModel.skipped g) n.
Proof.
  intros same eof how large. unfold GzipReadFileModel.direct.
  change (0=0 /\ gz_have g-gz_skip g=0 /\ (gz_eof g=0 \/ gz_avail_in g<>0) /\ gz_how g=COPY /\ 2*gz_size g<=n).
  intuition lia.
Qed.
