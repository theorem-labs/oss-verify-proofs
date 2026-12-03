(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFetchCallAU GzipReadFrameAU GzipReadBufferLoopFrameAU
  GzipGetcCallerAU GzRdOpsNrLeafPfAU GzRdOpsNrPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module Fr:=GzipReadFrameAU.
Local Notation size:=GzipBulkFetchCallAU.frame_size. Local Notation top sp:=(bv_unsigned sp).
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation img:=psegsAUS.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Lemma facts {rc:runConstT} resv D T L R m st d lb lib fk ra sp tp fc lo B p g saved :
  4368<=D -> GzipGetcCallerAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  rw_cells img m (top sp-size) saved ->
  Fr.grd_midA m R (top sp) lo saved /\ gz_blkA m p /\ gz_fpA R p /\ p+248<=top sp-size.
Proof.
  intros depth parent held slots. pose proof (proj1 (proj1 held)) as represented.
  pose proof (proj2 held) as (unique & included & ids).
  assert (all:gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) lib) g (lb++lib)).
  { split;[exact unique|]. split;[|exact ids]. intros b known;destruct (included b known) as (k & hit & listed).
    exists k;exact (conj hit (in_or_app _ _ _ (or_intror listed))). }
  destruct (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent held)
    as (above & upper & floor & space & _).
  assert (pos:0<p) by (assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);lia).
  destruct (GzRdOpsNrPfAU.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok l resv)
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI)
    C.gzc_rt_shbase_lawA D T size L R m st d lb lib fk ra sp tp fc lo B p g ltac:(unfold size;lia) parent represented all)
    as (valid & whole & geo & cover & _ & [null|[shadow available]] & _);[lia|].
  destruct represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & block).
  split.
  - split;[exact slots|]. split;[exact (proj1 (stk_split img m lo (top sp-size) (top sp) whole ltac:(unfold size;lia)))|].
    exact (conj valid (conj geo cover)).
  - split;[exact block|]. split;[exact available|unfold size;lia].
Qed.
