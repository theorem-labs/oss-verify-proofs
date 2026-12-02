(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzRepsCA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrPfA GzAvailIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompUserA GzipBulkDecompHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA.
Local Notation AI:=AInstanceFSA.AI_SA.
Local Notation heap:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAS.
Local Notation wz:=(Z_to_bv 64).

Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Module U:=GzipDecompUserA.
Lemma fields {rc:runConstT} L R m st bl lb lib fk p g dst n bytes :
  heap L R st (GzCallA.gz_blocksA lb lib fk) m ->
  U.Run.returned m (bmapA bl lib) p dst n bytes g ->
  gz_blkA m p /\ gz_fpA R p /\ p+248<=ATOP /\ rw_cells image m p [C4 (wz (Z.of_nat (length bytes)))].
Proof.
  intros heap1 [[old [physical [have [pointer agrees]]]] [rh facts]].
  destruct (GzAvailIdlePfA.gzrepA_avail_cellsA _ _ old _ p _ physical (proj1 rh)) as (_ & _ & block).
  destruct physical as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    (self & hit & addr & fitted) & data & _).
  assert (member:In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map;apply in_or_app;right;eapply bmapA_In;exact hit. }
  destruct (C.gzc_aheap_fp_lawA AI _ _ _ _ _ self heap1 member) as (area & shadow).
  destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ (GzCallA.to_ablockS self) heap1 member) as (base & extent & end_).
  change (0<=ab3_addr self) in base;change (ab3_addr self+ab3_size self<=ATOP) in end_;rewrite addr in area,shadow,base,end_.
  pose proof (GzRdOpsNrPfA.nshz_leA p 248 (ab3_size self) base ltac:(lia)) as bound.
  split.
  - eapply (gz_blkA_munch [(p,p+4);(p+8,p+16)] old m p);[lia| |exact block|].
    + intros x bandx. destruct block as (_ & _ & band). unfold amem_rng in band. cbn [outside];intuition lia.
    + intros x away;apply agrees;cbn [outside] in away;lia.
  - split;[split;[eapply rng_sub;[exact area|lia|lia]|eapply rng_sub;[exact shadow|lia|lia]]|].
    split;[lia|exact have].
Qed.

Theorem cleared {rc:runConstT} L R m final st d lb lib fk p g dst n bytes :
  let table:=bmapA (DState.d_blocks d) lib in
  heap L R st (GzCallA.gz_blocksA lb lib fk) m -> U.Run.returned m table p dst n bytes g ->
  GzStateBlkA.gz_in_heapA table g lib -> munch [(p,p+4)] m final -> wmono image m final ->
  rw_cells image final p [C4 (wz 0)] -> hand final d lib p (gz_set_have 0 g).
Proof.
  intros table heap0 [partial [rh [wq [ui [produced [out [copy [msg [wb suffix]]]]]]]]] owned changed mono zero.
  assert (mode:gz_mode g=GZ_READ) by exact (proj1 rh).
  pose proof (GzipBulkDecompHandleA.cleared L R m final st (DState.d_blocks d) lb lib fk p g dst
      (Z.of_nat (length bytes)) heap0 partial mode changed mono zero) as physical.
  split;[split;[exact physical|]|exact owned]. split.
  - intros _. exact (conj rh (conj wq (conj ui (conj wb copy)))).
  - intro write. change (gz_mode g=GZ_WRITE) in write. unfold GZ_READ,GZ_WRITE in *;lia.
Qed.
