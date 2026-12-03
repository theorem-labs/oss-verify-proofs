(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzDpostSeqAU GzRepsCAU GzLeafStateAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcIdleAU GzRdOpsNrLeafPfAU WriterHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module N:=GzRdOpsNrLeafPfAU.
Local Notation img:=psegsAUS.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation wz:=(Z_to_bv 64).
Local Notation dr:=GzRepsCAU.gz_defrepCA.
Local Notation ir:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA dr ir).
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation post:=GzipGetcIdleAU.native_post.
Section Return.
Context {rc:runConstT}.
Lemma restore resv D T L R Rx m st d lb lib fk ra tp fc lo B p g top saved sx dx mx libx fc' :
  let q:=top-160 in
  N.nrl_geoA 160 top lo -> top<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  pre resv D T L R m st d lb lib fk ra (wz q) tp fc lo B ->
  rep m (table d lib) p g -> GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib) ->
  rw_cells img m q saved -> Z.of_nat (cells_size saved)=160 ->
  post D (wz q) tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fc' B Rx ->
  rw_cells img mx q saved /\ N.nrl_fpA Rx 160 top.
Proof.
  intros q (floor & _ & upper & high & _) ceiling entry physical owned before size after.
  pose proof entry as [(heap & _ & _ & _ & _ & _ & _ & _ & page & _ & _ & _ & _ & _ & oldfp & _) (thread & _)].
  change (ATOP+4096<=lo) in page. pose proof (@ATOP_lo rc) as zero. assert (positive:0<=lo) by lia.
  assert (qword:bv_unsigned (wz q)=q) by (apply wa_unsigned;unfold q;lia).
  pose proof (proj1 after) as (fpk & _).
  split.
  - assert (unchanged:forall a,q<=a<top -> mx (wa a)=m (wa a) /\
      (wview img m (wa a)<>None -> wview img mx (wa a)<>None)).
    { intros a band. eapply (GzDpostSeqAU.gz_call_post_stk_sameA img (Heap.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI)
      D (wz q) tp L R Rx lb lib libx fk (fp d lib p g) lo B m mx sx dx fc' a after).
      - rewrite qword;lia.
      - lia.
      - intros hit. destruct (WriterHandleAU.hnd_fp_blkA dr ir _ p g (lb++lib) m a physical owned hit) as (b & member & inside).
        assert (listed:In (GzCallAU.to_ablockS b) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;now apply in_map).
        pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap listed) as (_ & _ & below).
        change (ab3_addr b+ab3_size b<=ATOP) in below;unfold q in *;lia.
      - rewrite thread. intros hit. pose proof (C.gzc_xsys_belowA _ hit);unfold q in *;lia. }
    eapply GzLeafKeepAU.rw_cells_agree_wkA;[exact before| |];intros a inside;rewrite size in inside.
    + apply (proj2 (unchanged a ltac:(unfold q in *;lia))).
    + apply (proj1 (unchanged a ltac:(unfold q in *;lia))).
  - destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R Rx lo ltac:(apply Z.leb_le;reflexivity)
      ltac:(apply Z.leb_le;reflexivity) ltac:(lia) fpk oldfp) as (stack & _ & text & _).
    split;[exact text|eapply rng_sub;[exact stack|lia|lia]].
Qed.
Lemma append D sp tp L R0 R Rx lb lib0 lib libx fk X p g lo m0 m mx st sx d dx fc fc' B :
  post D sp tp L R0 lb lib0 fk X lo m0 st d m lib fc B R ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fc' B Rx ->
  post D sp tp L R0 lb lib0 fk (fun a=>X a \/ fp d lib p g a) lo m0 sx dx mx libx fc' B Rx.
Proof.
  intros first second; eapply GzDpostSeqAU.gz_call_post_transA;
    [apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact second].
Qed.
End Return.
