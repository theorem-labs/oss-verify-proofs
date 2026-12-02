(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Walk SysStep InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitCellsAU GzipLookInitWritesAU
  LookBufferReleaseAU GzipDescriptorSurviveAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module Rel:=LookBufferReleaseAU.
Module DS:=GzipDescriptorSurviveAU. Module Cells:=GzipLookInitCellsAU.
Local Notation img:=psegsAUS. Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation hp L R st lb lib fk m:=(Heap.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m).

Lemma header p m mx :
  AddrAUS.img_hi<=p -> wr_at img m p 248 ->
  (forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 -> a+Z.of_nat (cells_size cs)<=p+40 \/ p+44<=a ->
       rw_cells img m a cs -> rw_cells img mx a cs) ->
  DrvAgree.magree img (Cells.kept p) m mx.
Proof.
  intros img_high writable stored a bounds inside. unfold Cells.kept in inside.
  assert (wr:wr_at img m a 1) by (eapply wr_at_sub;[exact writable|lia|lia]).
  assert (off:Shadow.no_image img a (a+1)) by (intros x within;eapply DAUSImg.ref_find_segment_none;lia).
  destruct (Shadow.rw_cells_of_wr_at img m a 1 wr off ltac:(lia)) as (bs & length' & first).
  pose proof (stored a [CB 1 bs] ltac:(lia) ltac:(cbn;lia) ltac:(cbn;lia) first) as last.
  pose proof (rw_cells_bytes_at img m a _ first) as (_ & _ & src).
  pose proof (rw_cells_bytes_at img mx a _ last) as (_ & _ & dst).
  cbn [cells_bytes cbytes] in src,dst;rewrite app_nil_r in src,dst.
  specialize (src 0%nat ltac:(rewrite length';cbn;lia));specialize (dst 0%nat ltac:(rewrite length';cbn;lia)).
  change (Z.of_nat 0) with 0 in src,dst;rewrite Z.add_0_r in src,dst.
  rewrite (Shadow.mrd_no_image img m a (a+1) a off ltac:(lia) ltac:(lia) ltac:(lia)) in src.
  rewrite (Shadow.mrd_no_image img mx a (a+1) a off ltac:(lia) ltac:(lia) ltac:(lia)) in dst.
  split;[congruence|]. intros _;destruct (proj2 last) as (_ & _ & live);specialize (live 0 ltac:(cbn;lia));now rewrite Z.add_0_r in live.
Qed.

Lemma away {rc:runConstT} L R st d lb lib fk m id k b addr n :
  hp L R st lb lib fk m -> lbl_relA (d_blocks d) lib -> List.NoDup (map fst (d_blocks d)) ->
  tab d lib id=Some k -> b<>Some id -> Rel.pointer b d lib addr n ->
  forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> ~Rel.window b addr n a.
Proof.
  intros heap rel unique mapped different live a band.
  destruct b as [b|];[destruct live as [pid read]|intros []].
  assert (ne:GzCallAU.to_ablockS k<>GzCallAU.to_ablockS (pid,addr,n)).
  { intros eq. assert (same:k=(pid,addr,n)) by (destruct k as [[q x] sz];inversion eq;reflexivity).
    subst k;apply different;f_equal;eapply GzFpKeepSAU.bmapA_inj;[exact rel|exact unique|eapply DS.ptrs;exact heap|exact read|exact mapped]. }
  pose proof (Heap.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap (DS.listed _ _ _ _ (bmapA_In _ _ _ _ mapped))
      (DS.listed _ _ _ _ (bmapA_In _ _ _ _ read)) ne) as apart.
  change (ab3_addr k+ab3_size k<=addr \/ addr+n<=ab3_addr k) in apart;cbn [Rel.window];lia.
Qed.

Lemma released {rc:runConstT} D L R m st d lb lib fk sp tp lo sx dx mx libx fc B Rx p bi i ni bo o no id k :
  hp L R st lb lib fk m -> lbl_relA (d_blocks d) lib -> List.NoDup (map fst (d_blocks d)) ->
  tp=Z_to_bv 64 C.gzc_RATPA -> tab d lib id=Some k -> bi<>Some id -> bo<>Some id ->
  Rel.pointer bi d lib i ni -> Rel.pointer bo d lib o no -> ab3_addr k+ab3_size k<=p \/ p+248<=ab3_addr k ->
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248 \/ Rel.window bi i ni a \/ Rel.window bo o no a) lo m sx dx mx libx fc B Rx ->
  DrvAgree.magree img (fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k) m mx.
Proof.
  intros heap rel unique thread mapped di do_ inp out no_self after a numeric inside.
  pose proof (DS.listed lb lib fk k (bmapA_In _ _ _ _ mapped)) as member.
  eapply (GzipLookInitWritesAU.effect D sp tp L R lb lib fk _ lo m sx dx mx libx fc B Rx
      (fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k) after);[|exact inside].
  intros x within. pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as (low & _ & high).
  change (0<=ab3_addr k) in low;change (ab3_addr k+ab3_size k<=ATOP) in high;pose proof (@ATOP_hi rc).
  split;[lia|]. split;[eapply (C.gzc_aclient_heapA AI);[exact member|exact within]|]. split.
  - intros [header|[bufi|bufo]];[lia|eapply (away _ _ _ _ _ _ _ _ _ _ _ _ _ heap rel unique mapped di inp);eassumption|
      eapply (away _ _ _ _ _ _ _ _ _ _ _ _ _ heap rel unique mapped do_ out);eassumption].
  - rewrite thread;eapply C.gzc_aheap_off_xsysA;[exact heap|exact member|exact within].
Qed.
