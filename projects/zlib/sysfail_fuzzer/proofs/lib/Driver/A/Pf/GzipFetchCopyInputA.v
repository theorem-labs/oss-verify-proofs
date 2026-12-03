(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileFramesA GzipReadFileStartFrameA GzAvailIdlePfA.
Import ListNotations. Local Open Scope Z_scope.
Module FC:=GzipFetchFileFramesA. Module C:=GzCallInstSA.
Lemma frame {rc:runConstT} resv D T L R m st d lb lib fk ra sp tp fc lo B p g :
  0<=D -> GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA m d lib p g ->
  gz_mode g=GZ_READ -> FC.saved FC.public p m R (bv_unsigned sp) lo [].
Proof.
  intros width pre [[physical _] live] mode.
  assert (owned:GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) lib) g (lb++lib)).
  { destruct live as (ids & members & apart). split;[exact ids|]. split;[|exact apart]. intros id in_.
    destruct (members id in_) as (b & hit & mem);exists b;split;[exact hit|apply in_or_app;now right]. }
  destruct (GzAvailIdlePfA.fr_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _ C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AInstanceFSA.AI_SA)
    (C.gzc_aheap_fp_lawA AInstanceFSA.AI_SA) C.gzc_rt_shbase_lawA D T 0 L R m st d lb lib fk ra sp tp fc lo B p g
    ltac:(lia) pre physical owned) as (valid & stack & geo & fp & apart & shadow & cover & _).
  pose proof (proj2 (proj2 (GzAvailIdlePfA.gzrepA_avail_cellsA _ _ m _ p g physical mode))) as block.
  pose proof (bv_unsigned_in_range 64 sp) as limits. change (0<=bv_unsigned sp<2^64) in limits.
  unfold FC.saved;cbn [FC.size];rewrite Z.add_0_r.
  split;[exact block|]. split;[|exact (conj apart cover)]. split;[|exact (conj stack (conj valid (conj geo fp)))].
  split;[split;[constructor|apply bytes_at_nil;lia]|]. unfold wr_at;cbn [cells_size];intuition lia.
Qed.
