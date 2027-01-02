(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Walk InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitWritesAU GzipAvailFrameAU GzipDescriptorSurviveAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzipLookInitWritesAU. Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module DS:=GzipDescriptorSurviveAU.
Module AB:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation img:=psegsAUS. Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Lemma raw m table p g : rep m table p g -> gz_size g=0 -> gz_avail_in g=0 ->
    exists ni,rw_cells img m (p+40) [C4 (Z_to_bv 64 0)] /\ rw_cells img m (p+136) [C8 (Z_to_bv 64 ni)] /\
              rw_cells img m (p+144) [C4 (Z_to_bv 64 0)].
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & _ & data & _)
    zero avail. exists ni.
  set (cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2) in *.
  pose proof (GzqRepCellsP.rw_cells_slice img m p cs 7 1 data) as size.
  pose proof (GzqRepCellsP.rw_cells_slice img m p cs 26 1 data) as next.
  pose proof (GzqRepCellsP.rw_cells_slice img m p cs 27 1 data) as count.
  unfold cs in size,next,count;cbn [GzStateP.gz_cells firstn skipn cells_size csize Nat.add] in size,next,count.
  rewrite zero in size;rewrite avail in next,count;exact (conj size (conj next count)).
Qed.
Theorem prefix {rc:runConstT} D L R R1 R2 m m1 mint m2 m3 st s1 s2 (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) d1 d2 lb lib lib1 lib2 fk sp child tp fc lo B p id k :
  Heap.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> tp=Z_to_bv 64 C.gzc_RATPA ->
  tab d lib id=Some k -> tab d1 lib1 id=Some k ->
  F.post D sp tp L R lb lib fk (fun _=>False) lo m s1 d1 m1 lib1 fc B R1 -> munch [(p+48,p+56)] m1 mint -> wmono img m1 mint ->
  F.post AB.AMALLOC_STACK child tp L R1 lb lib1 fk (fun _=>False) lo mint s2 d2 m2 lib2 fc B R2 ->
  munch [(p+56,p+64)] m2 m3 -> wmono img m2 m3 ->
  DrvAgree.magree img (fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k /\ ~(p+48<=a<p+64)) m m3.
Proof.
  intros heap thread mapped live first in_store mi second out_store mo a numeric inside.
  set (area:=fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k /\ ~(p+48<=a<p+64)).
  assert (safe:forall a,area a -> 0<=a<2^64 /\ ~GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp a /\
      C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lib fk) (bv_unsigned sp) a /\
      C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lib1 fk) (bv_unsigned child) a).
  { intros x [band _]. pose proof (DS.listed lb lib fk k (bmapA_In _ _ _ _ mapped)) as mem0.
    pose proof (DS.listed lb lib1 fk k (bmapA_In _ _ _ _ live)) as mem1.
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap mem0) as (low & _ & top).
    change (0<=ab3_addr k) in low;change (ab3_addr k+ab3_size k<=ATOP) in top;pose proof (@ATOP_hi rc).
    split;[lia|]. split;[rewrite thread;eapply C.gzc_aheap_off_xsysA;[exact heap|exact mem0|exact band]|].
    split;[eapply (C.gzc_aclient_heapA AI);[exact mem0|exact band]|eapply (C.gzc_aclient_heapA AI);[exact mem1|exact band]]. }
  assert (through:LazyCallRegion.agrees img area m m3).
  { eapply W.trans;[eapply W.effect;[exact first|intros x band;specialize (safe _ band);tauto]|].
    eapply W.trans;[eapply LazyCallRegion.munch_agrees;[|exact in_store|exact mi]|].
    { intros x band;pose proof (proj1 (safe _ band));unfold area in band;cbn [outside];intuition lia. }
    eapply W.trans;[eapply W.effect;[exact second|intros x band;specialize (safe _ band);tauto]|].
    eapply LazyCallRegion.munch_agrees;[|exact out_store|exact mo].
    intros x band;pose proof (proj1 (safe _ band));unfold area in band;cbn [outside];intuition lia. }
  exact (through a inside).
Qed.
