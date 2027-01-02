(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame Mem Cells Walk ZBridge Arr InitMem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzAvailPfU GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Definition state g bi fi bo fo sm:=gz_set_strm sm (GzLookAllocU.la_g1 g bi fi bo fo).
Definition kept p a:=p<=a<p+40 \/ p+44<=a<p+48 \/ p+64<=a<p+136.

Lemma window m p : AddrAUS.img_hi<=p -> wr_at image m (p+136) 112 ->
  exists z1 no ao z2,length z1=12%nat /\ length z2=76%nat /\
    rw_cells image m (p+148) [CB 12 z1;C8 (wz no);C4 (wz ao);CB 76 z2].
Proof.
  intros above writable.
  assert (piece:forall a k,p+136<=a -> a+Z.of_nat k<=p+248 ->
    exists bs,rw_cells image m a [CB k bs]).
  { intros a k low high;eapply A_dcKitA.cb_of_wrA;[exact writable|lia|lia|right;lia]. }
  destruct (piece (p+148) 12%nat ltac:(lia) ltac:(lia)) as [z1 c12].
  destruct (piece (p+160) 8%nat ltac:(lia) ltac:(lia)) as [b8 c8].
  destruct (piece (p+168) 4%nat ltac:(lia) ltac:(lia)) as [b4 c4].
  destruct (piece (p+172) 76%nat ltac:(lia) ltac:(lia)) as [z2 c76].
  assert (l8:length b8=8%nat) by exact (proj1 (proj1 (proj1 c8))).
  assert (l4:length b4=4%nat) by exact (proj1 (proj1 (proj1 c4))).
  exists z1,(bv_unsigned (le_bytes_to_word b8)),(bytes_le_to_Z b4),z2.
  split;[exact (proj1 (proj1 (proj1 c12)))|]. split;[exact (proj1 (proj1 (proj1 c76)))|].
  eapply GzipAvailCellsAU.join with (b:=p+160)(left:=[CB 12 z1])(right:=[C8 (wz (bv_unsigned (le_bytes_to_word b8)));C4 (wz (bytes_le_to_Z b4));CB 76 z2]);[exact c12| |cbn;lia].
  eapply GzipAvailCellsAU.join with (b:=p+168)(left:=[C8 (wz (bv_unsigned (le_bytes_to_word b8)))])(right:=[C4 (wz (bytes_le_to_Z b4));CB 76 z2]);[| |cbn;lia].
  2:eapply GzipAvailCellsAU.join with (b:=p+172)(left:=[C4 (wz (bytes_le_to_Z b4))])(right:=[CB 76 z2]);[|exact c76|cbn;lia].
  - rewrite Z_to_bv_bv_unsigned. eapply rw_cells_recast;[exact c8|cbn;auto| |reflexivity].
    cbn [cells_bytes cbytes];rewrite (GzAvailPfU.avail_le8_inv b8 l8);reflexivity.
  - eapply rw_cells_recast;[exact c4|cbn;auto| |reflexivity].
    cbn [cells_bytes cbytes];f_equal. unfold Mem.le4.
    pose proof (GzAvailPfU.avail_bytes_le_bound b4) as bound;rewrite l4 in bound.
    rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2^64). rewrite Z.mod_small by (change (8*Z.of_nat 4) with 32 in bound;lia).
    pose proof (GzAvailPfU.avail_le_bytes_inv b4) as eq;now rewrite l4 in eq.
Qed.

Theorem update m mf p g bi fi bo fo ist z pa ma ia oa i o nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let h:=state g bi fi bo fo (GzInf z ist) in
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  gz_strm g=GzNoStrm -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_avail_in g=0 ->
  AddrAUS.img_hi<=p -> rw_cells image m p cs -> DrvAgree.magree image (kept p) m mf ->
  rw_cells image mf (p+40) [C4 (wz (gz_want g))] -> rw_cells image mf (p+48) [C8 (wz i)] ->
  rw_cells image mf (p+56) [C8 (wz o)] -> rw_cells image mf (p+136) [C8 (wz 0)] ->
  rw_cells image mf (p+144) [C4 (wz 0)] -> wr_at image mf (p+136) 112 ->
  exists z1 no' ao' z2,length z1=12%nat /\ length z2=76%nat /\
    rw_cells image mf p (GzStateP.gz_cells h pa ma i o nx st jk hw ef rs fn 0 no' ao' pd1 pd2 z1 z2).
Proof.
  intros h cs empty mode have avail above before agree size iptr optr next cnt writable.
  destruct (window _ _ above writable) as (z1 & no' & ao' & z2 & l1 & l2 & tail).
  assert (live:GzStateP.gz_next_live g=false) by (unfold GzStateP.gz_next_live,GzStateP.gz_rd;rewrite mode,have;reflexivity).
  assert (live':GzStateP.gz_next_live h=false).
  { unfold GzStateP.gz_next_live,GzStateP.gz_rd;change (gz_mode h) with (gz_mode g);change (gz_have h) with (gz_have g);now rewrite mode,have. }
  assert (hd:GzStateP.gz_has_def g=false) by (unfold GzStateP.gz_has_def;now rewrite empty).
  set (new:=GzStateP.gz_cells h pa ma i o nx st jk hw ef rs fn 0 no' ao' pd1 pd2 z1 z2).
  assert (parts:new=firstn 7 cs++[C4 (wz (gz_want g))]++firstn 1 (skipn 8 cs)++[C8 (wz i)]++[C8 (wz o)]++
    firstn 15 (skipn 11 cs)++[C8 (wz 0)]++[C4 (wz 0)]++[CB 12 z1;C8 (wz no');C4 (wz ao');CB 76 z2]).
  { unfold new,cs,GzStateP.gz_cells;rewrite live,live',avail,hd;reflexivity. }
  assert (original:forall first count,(forall a,p+Z.of_nat (cells_size (firstn first cs))<=a<
    p+Z.of_nat (cells_size (firstn first cs))+Z.of_nat (cells_size (firstn count (skipn first cs))) -> kept p a) ->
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
  - pose proof (original 0%nat 7%nat ltac:(unfold cs,kept;cbn;lia)) as part;now rewrite Z.add_0_r in part.
  - exact (original 8%nat 1%nat ltac:(unfold cs,kept;cbn;lia)).
  - exact (original 11%nat 15%nat ltac:(unfold cs,kept;cbn;lia)).
Qed.
