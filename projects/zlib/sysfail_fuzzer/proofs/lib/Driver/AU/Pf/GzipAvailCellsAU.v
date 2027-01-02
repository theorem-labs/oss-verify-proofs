(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzipAvailModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP Pf.GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFinishAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image := psegsAUS. Local Notation wz:=(Z_to_bv 64).
Module K:=GzipAvailFinishAU.
Definition kept p a := ~(p+76<=a<p+80) /\ ~(p+88<=a<p+92) /\ ~(p+136<=a<p+148).

Lemma join m a left b right:
  rw_cells image m a left -> rw_cells image m b right -> a+Z.of_nat (cells_size left)=b ->
  rw_cells image m a (left++right).
Proof. intros l r <-;apply GzqLocalsP.rw_cells_app2;assumption. Qed.

Theorem update_flag (again:bool) m mf p g bi ii r got pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  let h:=result_flag again g bi ii r got in let ai:=gz_avail_in g+Z.of_nat (length got) in
  gz_mode g=GZ_READ -> rw_cells image m p cs -> wmono image m mf ->
  (forall a,p<=a<p+248 -> kept p a -> mf (wa a)=m (wa a)) ->
  rw_cells image mf (p+76) [C4 (wz (if again then 1 else 0))] -> K.written mf p ia ai (if r=?0 then 1 else 0) ->
  rw_cells image mf p (GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn ia no ao pd1 pd2 zr1 zr2).
Proof.
  intros cs h ai mode before mono agree retry (eof & cursor & avail).
  assert (part:forall i j,(forall a,p+Z.of_nat (cells_size (firstn i cs))<=a<
    p+Z.of_nat (cells_size (firstn i cs))+Z.of_nat (cells_size (firstn j (skipn i cs))) -> p<=a<p+248 /\ kept p a) ->
    rw_cells image mf (p+Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i j bounds; eapply GzStateP.rw_cells_agree;[apply GzqRepCellsP.rw_cells_slice;exact before|exact mono|].
    intros a range;destruct (bounds a range);auto. }
  set (new:=GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn ia no ao pd1 pd2 zr1 zr2).
  change (rw_cells image mf p (firstn 14 new++firstn 1 (skipn 14 new)++firstn 1 (skipn 15 new)++
    firstn 1 (skipn 16 new)++firstn 9 (skipn 17 new)++firstn 1 (skipn 26 new)++firstn 1 (skipn 27 new)++skipn 28 new)).
  apply (join _ p _ (p+76));[| |reflexivity].
  1: replace p with (p+0) at 1 by lia.
  2: apply (join _ (p+76) _ (p+80));[exact retry| |unfold new;cbn;lia].
  2: apply (join _ (p+80) _ (p+88));[| |unfold new;cbn;lia].
  3: apply (join _ (p+88) _ (p+92));[| |unfold new;cbn;lia].
  3: change (rw_cells image mf (p+88) [C4 (wz (GzStateP.pick (gz_mode g=?GZ_READ) (if r=?0 then 1 else 0) ef))]);
     rewrite mode,Z.eqb_refl;exact eof.
  3: apply (join _ (p+92) _ (p+136));[| |unfold new;cbn;lia].
  4: apply (join _ (p+136) _ (p+144));[| |unfold new;cbn;lia].
  4: change (rw_cells image mf (p+136) [C8 (wz (if ai=?0 then ia else ia+0))]);rewrite Z.add_0_r;destruct (ai=?0);exact cursor.
  4: apply (join _ (p+144) _ (p+148));[exact avail| |unfold new;cbn;lia].
  1: apply (part 0%nat 14%nat).
  2: apply (part 15%nat 1%nat).
  3: apply (part 17%nat 9%nat).
  4: apply (part 28%nat 40%nat).
  all:intros a inside;unfold kept,cs in *;cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 firstn skipn] in inside;intuition lia.
Qed.

Theorem update m mf p g bi ii r got pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  let h:=result g bi ii r got in let ai:=gz_avail_in g+Z.of_nat (length got) in
  gz_mode g=GZ_READ -> rw_cells image m p cs -> wmono image m mf ->
  (forall a,p<=a<p+248 -> kept p a -> mf (wa a)=m (wa a)) ->
  rw_cells image mf (p+76) [C4 (wz 0)] -> K.written mf p ia ai (if r=?0 then 1 else 0) ->
  rw_cells image mf p (GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn ia no ao pd1 pd2 zr1 zr2).
Proof. apply (update_flag false). Qed.
