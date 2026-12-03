(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Frame Mem Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Definition unchanged p a:=p<=a<p+64 \/ p+76<=a<p+148 \/ p+160<=a<p+172.

Lemma opaque m mf base n bytes :
  AddrAUS.img_hi<=base -> wmono image m mf -> rw_cells image m base [CB n bytes] ->
  exists fresh, rw_cells image mf base [CB n fresh].
Proof.
  intros above mono [_ granted].
  cbn [cells_size csize] in granted;rewrite Nat.add_0_r in granted.
  pose proof (wr_at_transport image m mf base (Z.of_nat n) granted mono) as now.
  destruct (Shadow.rw_cells_of_wr_at image mf base (Z.of_nat n) now
    (RtCells.no_image_asan _ _ above) (Nat2Z.is_nonneg _)) as (fresh & size & cells).
  rewrite Nat2Z.id in cells;exists fresh;exact cells.
Qed.

Theorem update m mf p g ist z ist' z' code j pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  gz_strm g=GzInf z ist -> gz_mode g=GZ_READ -> AddrAUS.img_hi<=p ->
  rw_cells image m p cs -> wmono image m mf -> (forall a, unchanged p a -> mf (wa a)=m (wa a)) ->
  rw_cells image mf (p+64) [C4 (wz 0)] -> rw_cells image mf (p+68) [C4 (wz j)] -> rw_cells image mf (p+72) [C4 (wz GZIP)] ->
  exists r1 r2, rw_cells image mf p
    (GzStateP.gz_cells (GzipLookResetModel.commit j g (ist',z',code)) pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 r1 r2).
Proof.
  intros cs stream mode above before mono hold direct junk how.
  assert (part:forall i j,(forall a,p+Z.of_nat (cells_size (firstn i cs))<=a<
    p+Z.of_nat (cells_size (firstn i cs))+Z.of_nat (cells_size (firstn j (skipn i cs))) -> unchanged p a) ->
    rw_cells image mf (p+Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i k range;eapply GzStateP.rw_cells_agree;[apply GzqRepCellsP.rw_cells_slice;exact before|exact mono|].
    intros a inside;apply hold,range;exact inside. }
  destruct (opaque m mf (p+148) 12 zr1 ltac:(lia) mono (GzqRepCellsP.rw_cells_slice image m p cs 28 1 before)) as [r1 new1].
  destruct (opaque m mf (p+172) 76 zr2 ltac:(lia) mono (GzqRepCellsP.rw_cells_slice image m p cs 31 1 before)) as [r2 new2].
  set (h:=GzipLookResetModel.commit j g (ist',z',code)).
  set (new:=GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 r1 r2).
  assert (read:GzStateP.gz_rd h=true) by (unfold GzStateP.gz_rd;change (gz_mode g=?GZ_READ=true);rewrite mode;reflexivity).
  assert (inactive:GzStateP.gz_has_def g=false) by (unfold GzStateP.gz_has_def;rewrite stream;reflexivity).
  assert (active:GzStateP.gz_next_live h=GzStateP.gz_next_live g).
  { unfold GzStateP.gz_next_live;rewrite read. unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity. }
  assert (prefix:firstn 11 new=firstn 11 cs).
  { unfold new,cs,GzStateP.gz_cells;rewrite active;reflexivity. }
  exists r1,r2. change (rw_cells image mf p (firstn 11 new++firstn 1 (skipn 11 new)++firstn 1 (skipn 12 new)++
    firstn 1 (skipn 13 new)++firstn 14 (skipn 14 new)++firstn 1 (skipn 28 new)++firstn 2 (skipn 29 new)++skipn 31 new)).
  apply (GzipAvailCellsAU.join _ p _ (p+64));[| |unfold new;cbn;lia].
  2:apply (GzipAvailCellsAU.join _ (p+64) _ (p+68));[exact direct| |unfold new;cbn;lia].
  2:apply (GzipAvailCellsAU.join _ (p+68) _ (p+72));[| |unfold new;cbn;lia].
  2:change (rw_cells image mf (p+68) [C4 (wz (GzStateP.pick (GzStateP.gz_rd h) j jk))]);rewrite read;exact junk.
  2:apply (GzipAvailCellsAU.join _ (p+72) _ (p+76));[| |unfold new;cbn;lia].
  2:change (rw_cells image mf (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd h) GZIP hw))]);rewrite read;exact how.
  2:apply (GzipAvailCellsAU.join _ (p+76) _ (p+148));[| |unfold new;cbn;lia].
  3:apply (GzipAvailCellsAU.join _ (p+148) _ (p+160));[exact new1| |unfold new;cbn;lia].
  3:apply (GzipAvailCellsAU.join _ (p+160) _ (p+172));[|exact new2|unfold new;cbn;lia].
  1:rewrite prefix;replace p with (p+0) at 1 by ring;apply (part 0%nat 11%nat).
  2:apply (part 14%nat 14%nat).
  3:pose proof (part 29%nat 2%nat ltac:(unfold cs,unchanged;cbn;intuition lia)) as out;
    change (rw_cells image mf (p+160) [C8 (wz (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no));
     C4 (wz (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao))]) in out;rewrite inactive in out;exact out.
  all:unfold cs,unchanged;cbn;intros;intuition lia.
Qed.
