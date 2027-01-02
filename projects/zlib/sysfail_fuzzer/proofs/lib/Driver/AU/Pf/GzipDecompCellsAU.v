(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem RunConst Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation AI:=AInstanceFSAU.AI_SA.
Module G:=GzInflCallSAU.

Lemma writable {rc:runConstT} L R st bs m p size :
  AMalloc_iface.AHEAP AI L R st bs m ->
  (exists id,In (GzCallAU.to_ablockS (id,p,size)) bs) -> 248<=size ->
  wr_at image m p 248.
Proof.
  intros hp [id found] enough.
  destruct (AMalloc_iface.AI_block AI L R st bs m id p size hp found) as (_ & _ & _ & _ & _ & grant & _).
  exact (GzDpostSeqAU.wr_at_subA image m p size p 248 grant (Z.le_refl _) ltac:(lia)).
Qed.

Theorem after_call m mf p g ist' zr header off pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 dst cap :
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  let next:=ia+off+zr_consumed zr in let left:=gz_avail_in g-zr_consumed zr in
  let h:=GzDcL0.dg2c g ((ist',zr),header) in
  gz_next_in g=GpBuf off -> AddrAUS.img_hi<=p -> rw_cells image m p cs ->
  LazyCallRegion.agrees image (fun a=>p<=a<p+136) m mf -> wr_at image mf p 248 ->
  G.gzi_cursorsAU mf (p+136) next left dst cap ->
  exists r1 r2, rw_cells image mf p (GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn next dst cap pd1 pd2 r1 r2).
Proof.
  intros cs next left h before above cells keep room (input & available & output & capacity).
  change (rw_cells image mf (p+136+0) [C8 (wz next)]) in input;rewrite Z.add_0_r in input.
  replace (p+136+AddrAUS.o_z_stream__avail_in) with (p+144) in available by (change AddrAUS.o_z_stream__avail_in with 8;lia).
  replace (p+136+AddrAUS.o_z_stream__next_out) with (p+160) in output by (change AddrAUS.o_z_stream__next_out with 24;lia).
  replace (p+136+AddrAUS.o_z_stream__avail_out) with (p+168) in capacity by (change AddrAUS.o_z_stream__avail_out with 32;lia).
  assert (raw:forall x n, p<=x -> x+Z.of_nat n<=p+248 -> exists fresh,rw_cells image mf x [CB n fresh]).
  { intros x n lower upper.
    pose proof (GzDpostSeqAU.wr_at_subA image mf p 248 x (Z.of_nat n) room lower upper) as write.
    assert (high:AddrAUS.img_hi<=x) by lia.
    destruct (Shadow.rw_cells_of_wr_at image mf x (Z.of_nat n) write
      (RtCells.no_image_asan x _ high) (Nat2Z.is_nonneg n)) as (fresh & size & grant).
    rewrite Nat2Z.id in grant. now exists fresh. }
  destruct (raw (p+148) 12%nat ltac:(lia) ltac:(lia)) as (r1 & gap).
  destruct (raw (p+172) 76%nat ltac:(lia) ltac:(lia)) as (r2 & tail).
  assert (prefix:rw_cells image mf p (firstn 26 cs)).
  { eapply A_uwhookA.rw_cells_eqonU.
    - replace p with (p+0) at 1 by ring. exact (GzqRepCellsP.rw_cells_slice image m p cs 0 26 cells).
    - intros a bound;apply keep;change (p<=a<p+136) in bound;exact bound. }
  assert (cur:GzStateP.gz_ptr_val ia (gz_next_in h)=next).
  { unfold h,GzDcL0.dg2c;cbn [fst snd];change (ia+(match gz_next_in g with GpBuf q=>q | _=>0 end+zr_consumed zr)=next).
    unfold next;rewrite before;lia. }
  set (new:=GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn next dst cap pd1 pd2 r1 r2).
  assert (same:firstn 26 new=firstn 26 cs) by reflexivity.
  assert (ptr:rw_cells image mf (p+136) (firstn 1 (skipn 26 new))).
  { change (rw_cells image mf (p+136) [C8 (wz (if gz_avail_in h=?0 then next else GzStateP.gz_ptr_val ia (gz_next_in h)))]).
    rewrite cur. destruct (gz_avail_in h=?0);exact input. }
  exists r1,r2. change (rw_cells image mf p (firstn 26 new++firstn 1 (skipn 26 new)++firstn 1 (skipn 27 new)++
     firstn 1 (skipn 28 new)++firstn 1 (skipn 29 new)++firstn 1 (skipn 30 new)++skipn 31 new)).
  apply (GzipAvailCellsAU.join _ p _ (p+136));[now rewrite same| |unfold new;cbn;lia].
  apply (GzipAvailCellsAU.join _ (p+136) _ (p+144));[exact ptr| |unfold new;cbn;lia].
  apply (GzipAvailCellsAU.join _ (p+144) _ (p+148));[exact available| |unfold new;cbn;lia].
  apply (GzipAvailCellsAU.join _ (p+148) _ (p+160));[exact gap| |unfold new;cbn;lia].
  apply (GzipAvailCellsAU.join _ (p+160) _ (p+168));[exact output| |unfold new;cbn;lia].
  apply (GzipAvailCellsAU.join _ (p+168) _ (p+172));[exact capacity|exact tail|unfold new;cbn;lia].
Qed.
