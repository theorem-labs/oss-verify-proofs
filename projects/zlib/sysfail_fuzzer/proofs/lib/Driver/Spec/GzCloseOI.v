(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzWrite_m GzWriteRun GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma gzclose_ok_of_OI : forall g,
  List.NoDup (gz_blks g) ->
  (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
  (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->                                
  (gz_mode g = GZ_READ -> gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->          
  GzCloseRunS.gzclose_ok g.
Proof.
  intros g ND RD WR MD MSG. unfold GzCloseRunS.gzclose_ok.
  split; [exact ND|].
  destruct MD as [MR|MW].
  - pose proof (RD MR) as RH.
    split; [left; exact (conj MR RH)|].
    split.
    + intros S0. destruct RH as (_ & _ & B & _).
      destruct B as [(_ & I & O)|(P & _)]; [exact (conj I O)| lia].
    + exact (MSG MR).
  - pose proof (WR MW) as WH.
    split; [right; exact (conj MW WH)|].
    destruct WH as (WK & WX).
    split.
    + intros S0. destruct WK as (_ & _ & _ & _ & _ & _ & _ & _ & Z0 & _).
      destruct (Z0 S0) as (I & O & _). exact (conj I O).
    + destruct WX as (EM & _). exact EM.
Qed.



Lemma gz_error_m_memmsg : forall g err msg alloc,
  gz_err (gz_error_m g err msg alloc) = Z_MEM_ERROR -> gz_msg (gz_error_m g err msg alloc) = GzNoMsg.
Proof.
  intros g err msg alloc. unfold gz_error_m, gz_set_errmsg.
  destruct msg as [s|].
  - destruct (Z.eqb_spec err Z_MEM_ERROR) as [E|NE].
    + destruct g; cbn; intros _; reflexivity.
    + destruct alloc as [b|].
      * destruct g; cbn; intros H; exfalso; exact (NE H).
      * destruct g; cbn; intros _; reflexivity.
  - destruct g; cbn; intros _; reflexivity.
Qed.

 
Lemma gz_reset_m_memmsg : forall g, gz_err (gz_reset_m g) = Z_MEM_ERROR -> gz_msg (gz_reset_m g) = GzNoMsg.
Proof. intros g. destruct g; cbn; intros _; reflexivity. Qed.



Lemma gzclose_ok_of_OI_D : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) -> GzCloseRunS.gzclose_ok g.
Proof.
  intros g H. apply (proj1 (OIdef.OI_D_gz g)) in H. destruct H as (ND & MD & MSG).
  apply gzclose_ok_of_OI.
  - exact ND.
  - intros MR. destruct MD as [(_ & RH & _)|(MW & _)]; [exact RH|].
    exfalso. rewrite MR in MW. unfold GZ_READ, GZ_WRITE in MW. lia.
  - intros MW. destruct MD as [(MR & _)|(_ & WH & _)]; [| exact WH].    
    exfalso. rewrite MW in MR. unfold GZ_READ, GZ_WRITE in MR. lia.
  - destruct MD as [(MR & _)|(MW & _)]; [left; exact MR| right; exact MW].
  - intros _. exact MSG.
Qed.
