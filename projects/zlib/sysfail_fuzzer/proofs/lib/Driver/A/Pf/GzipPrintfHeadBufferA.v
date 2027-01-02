(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzCallA GzCallInstSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfCursorCellsA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Local Notation GD := GzRepsCA.gz_defrepCA.
Local Notation GI := GzRepsCA.gz_infrepCA.
Local Notation map d bs := (bmapA (DState.d_blocks d) bs).
Local Notation wz := (Z_to_bv 64).
Section Buffer.
Context {rc:runConstT}.
Theorem fields m d bs p g L R a LB FK :
  GzWriteSA.gz_whandleA GD GI m d bs p g -> gz_size g<>0 ->
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L R a (GzCallA.gz_blocksA LB bs FK) m ->
  exists b bytes k, let ib:=ab3_addr k in gz_in g=Some (b,bytes) /\ map d bs b=Some k /\
    0<ib /\ ib+2*gz_size g<=ATOP /\ 0<=gz_avail_in g<2^32 /\
    rw_cells psegsAS m (p+48) [C8 (wz ib)] /\ rw_cells psegsAS m (p+136) [C8 (wz (GzStateP.gz_ptr_val ib (gz_next_in g)))] /\
    rw_cells psegsAS m (p+144) [C4 (wz (gz_avail_in g))] /\
    (gz_next_in g=GpAt 0 \/ exists q,gz_next_in g=GpBuf q /\ 0<=q<=2*gz_size g /\
       (q+gz_avail_in g<=gz_size g \/ gz_avail_in g=0)).
Proof.
  intros (_ & rep & _ & (strict & cursor) & _) size arena.
  destruct (cursor size) as (b & bytes & k & buf & mapped & next).
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2
    & _ & cells & _ & _ & _ & _ & ranges & (_ & _ & _ & _ & buffers & _) & _).
  assert (live:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;apply negb_true_iff,Z.eqb_neq;exact size).
  destruct (buffers live) as [inside _]. rewrite buf in inside. destruct inside as ((k' & mapped' & addr & cap) & _).
  rewrite mapped in mapped'. injection mapped' as <-.
  destruct (GzipPrintfCursorCellsA.fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cells) as (_ & ptr & _ & avail).
  destruct (GzVprintfPfHeadU.hd_wok_next g strict size) as (sz & limit & (b' & data & found & len & _) & layout).
  rewrite buf in found;injection found as <- <-. unfold GzWrite_m.zlen in len.
  assert (member : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB bs FK)).
  { unfold GzCallA.gz_blocksA;apply in_or_app;left;apply in_map;apply in_or_app;right;eapply bmapA_In;exact mapped. }
  pose proof (C.gzc_aheap_above_imgA AInstanceFSA.AI_SA L R _ _ m (GzCallA.to_ablockS k) arena member) as floor.
  pose proof (C.gzc_aheap_below_lawA AInstanceFSA.AI_SA L R _ _ m (GzCallA.to_ablockS k) arena member) as (_,(_ & top)).
  change (AddrAS.img_hi<=ab3_addr k) in floor. assert (0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity).
  change (ab3_addr k+ab3_size k<=ATOP) in top. change (Z.of_nat (length bytes)<=ab3_size k) in cap.
  destruct ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & av & _).
  exists b,bytes,k. split;[exact buf|]. split;[exact mapped|]. split;[lia|]. split;[lia|]. split;[exact av|].
  split;[now rewrite addr|]. split;[exact next|]. split;[exact avail|].
  destruct layout as [(zero & [null | (q & here & range)]) | (q & here & positive & count & fits)].
  - now left.
  - right;exists q;split;[exact here|];split;[lia|now right].
  - right;exists q;split;[exact here|];split;[lia|now left].
Qed.
End Buffer.
