(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU GzAvailIdlePfAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Lemma fields {rc:runConstT} L R m st bl lb lib fk p h :
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m ->
  rep m (bmapA bl lib) p h -> GzReadM.gz_rhinv h ->
  gz_blkA m p /\ gz_fpA R p /\ p+248<=ATOP /\ rw_cells image m (p+72) [C4 (wz (gz_how h))] /\
  rw_cells image m (p+144) [C4 (wz (gz_avail_in h))] /\ rw_cells image m (p+76) [C4 (wz (gz_again h))].
Proof.
  intros heap1 physical rh. destruct (GzAvailIdlePfAU.gzrepA_avail_cellsA _ _ m _ p h physical (proj1 rh)) as (_ & _ & block).
  destruct physical as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    (self & hit & addr & fitted) & data & _).
  assert (member:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map;apply in_or_app;right;eapply bmapA_In;exact hit. }
  destruct (C.gzc_aheap_fp_lawA AI _ _ _ _ _ self heap1 member) as (area & shadow).
  destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ (GzCallAU.to_ablockS self) heap1 member) as (base & extent & end_).
  change (0<=ab3_addr self) in base;change (ab3_addr self+ab3_size self<=ATOP) in end_;rewrite addr in area,shadow,base,end_.
  pose proof (GzRdOpsNrPfAU.nshz_leA p 248 (ab3_size self) base ltac:(lia)) as bound.
  split;[exact block|]. split;[split;[eapply rng_sub;[exact area|lia|lia]|eapply rng_sub;[exact shadow|lia|lia]]|].
  split;[lia|]. split.
  - pose proof (GzqRepCellsP.rw_cells_slice image m p _ 13 1 data) as mode.
    change (rw_cells image m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd h) (gz_how h) hw))]) in mode.
    unfold GzStateP.pick,GzStateP.gz_rd in mode;rewrite (proj1 rh),Z.eqb_refl in mode;exact mode.
  - split;[exact (GzqRepCellsP.rw_cells_slice image m p _ 27 1 data)|exact (GzqRepCellsP.rw_cells_slice image m p _ 14 1 data)].
Qed.
