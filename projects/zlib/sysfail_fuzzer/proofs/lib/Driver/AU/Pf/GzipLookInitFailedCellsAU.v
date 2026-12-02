(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU GzipLookInitCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Module Cells:=GzipLookInitCellsAU.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Theorem update m mf p g chosen raw_next pa ma ia oa i o nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let h:=gz_set_next_in chosen g in
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  gz_size g=0 -> gz_strm g=GzNoStrm -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_avail_in g=0 ->
  AddrAUS.img_hi<=p -> rw_cells image m p cs -> DrvAgree.magree image (Cells.kept p) m mf ->
  rw_cells image mf (p+40) [C4 (wz 0)] -> rw_cells image mf (p+48) [C8 (wz i)] ->
  rw_cells image mf (p+56) [C8 (wz o)] -> rw_cells image mf (p+136) [C8 (wz raw_next)] ->
  rw_cells image mf (p+144) [C4 (wz 0)] -> wr_at image mf (p+136) 112 ->
  exists z1 no' ao' z2,length z1=12%nat /\ length z2=76%nat /\
    rw_cells image mf p (GzStateP.gz_cells h pa ma i o nx st jk hw ef rs fn raw_next no' ao' pd1 pd2 z1 z2).
Proof.
  intros h cs zero empty mode have avail above before agree size iptr optr next cnt writable.
  destruct (Cells.window _ _ above writable) as (z1 & no' & ao' & z2 & l1 & l2 & tail).
  assert (live:GzStateP.gz_next_live g=false) by (unfold GzStateP.gz_next_live,GzStateP.gz_rd;rewrite mode,have;reflexivity).
  assert (live':GzStateP.gz_next_live h=false).
  { unfold GzStateP.gz_next_live,GzStateP.gz_rd;change (gz_mode h) with (gz_mode g);change (gz_have h) with (gz_have g);now rewrite mode,have. }
  assert (hd:GzStateP.gz_has_def g=false) by (unfold GzStateP.gz_has_def;now rewrite empty).
  set (new:=GzStateP.gz_cells h pa ma i o nx st jk hw ef rs fn raw_next no' ao' pd1 pd2 z1 z2).
  assert (parts:new=firstn 7 cs++[C4 (wz 0)]++firstn 1 (skipn 8 cs)++[C8 (wz i)]++[C8 (wz o)]++
    firstn 15 (skipn 11 cs)++[C8 (wz raw_next)]++[C4 (wz 0)]++[CB 12 z1;C8 (wz no');C4 (wz ao');CB 76 z2]).
  { assert (size':gz_size h=0) by exact zero. assert (avail':gz_avail_in h=0) by exact avail.
    assert (hd':GzStateP.gz_has_def h=false) by exact hd.
    unfold new,cs,GzStateP.gz_cells;rewrite live,live',avail,avail',size',hd,hd';reflexivity. }
  assert (original:forall first count,(forall a,p+Z.of_nat (cells_size (firstn first cs))<=a<
    p+Z.of_nat (cells_size (firstn first cs))+Z.of_nat (cells_size (firstn count (skipn first cs))) -> Cells.kept p a) ->
    rw_cells image mf (p+Z.of_nat (cells_size (firstn first cs))) (firstn count (skipn first cs))).
  { intros first count inside;eapply DrvAgree.rw_cells_magree;[exact agree|eapply GzqRepCellsP.rw_cells_slice;exact before|exact inside]. }
  exists z1,no',ao',z2;split;[exact l1|]. split;[exact l2|]. fold new;rewrite parts.
  eapply GzipAvailCellsAU.join with (b:=p+40);[| |unfold cs;cbn;lia].
  2:eapply GzipAvailCellsAU.join with (b:=p+44);[exact size| |cbn;lia].
  2:eapply GzipAvailCellsAU.join with (b:=p+48);[| |unfold cs;cbn;lia].
  3:eapply GzipAvailCellsAU.join with (b:=p+56);[exact iptr| |cbn;lia].
  3:eapply GzipAvailCellsAU.join with (b:=p+64);[exact optr| |cbn;lia].
  3:eapply GzipAvailCellsAU.join with (b:=p+136);[| |unfold cs;cbn;lia].
  4:eapply GzipAvailCellsAU.join with (b:=p+144);[exact next| |cbn;lia].
  4:eapply GzipAvailCellsAU.join with (b:=p+148);[exact cnt|exact tail|cbn;lia].
  - pose proof (original 0%nat 7%nat ltac:(unfold cs,Cells.kept;cbn;lia)) as part;now rewrite Z.add_0_r in part.
  - exact (original 8%nat 1%nat ltac:(unfold cs,Cells.kept;cbn;lia)).
  - exact (original 11%nat 15%nat ltac:(unfold cs,Cells.kept;cbn;lia)).
Qed.
