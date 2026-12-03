(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzCallA GzCallInstSA GzRepsCA GzWriteSA GzHandleSA GzWDepthBindA GzStackDepthsSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterBindingA WriterDirectCellsA WriterLoopFrameA WriterPositionWalkA WriterDirectA WriterBufferWalkA GzWritePf2A GzWritePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import WriterBufferModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
Local Notation dstate := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation handle := (GzWriteSA.gz_whandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation wz := (Z_to_bv 64).
Local Notation tpw := (wz GzCallInstSA.gzc_RATPA).
Local Notation depth := (GzWriteSA.GZWRITE_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
  GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
Local Notation ANY := GzWritePfA.gzw_any.


Section Returns.
  Context {rc:runConstT}.
  Variables (resv:list (Z*Z)) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
    (fc:bv 32) (m:mem) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) (R:footprint) (st:ModelA.PStateA) (d:dstate)
    (LB blocks:list ablk3) (FK:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (p:Z) (g:gzst) (len:Z) (src:list Z) (lo B:Z).
  Local Notation INV := (WriterBindingA.world resv ra sp tpw fc m L R st d LB blocks FK p g lo B).
  Local Notation spz := (bv_unsigned sp).
  Local Notation sc := (spz-160).
  Variables (j:list byte) (v8 v16:word).
  Local Notation FRAME := (WriterLoopFrameA.loop_frame p len j v8 v16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Local Notation Q := (@GzWriteSA.gz_w_postA rc (GzCallInstSA.gzc_AHEAPA AInstanceFSA.AI_SA)
    (GzCallInstSA.gzc_apresA AInstanceFSA.AI_SA) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA
    GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA depth handle ra sp gp tpw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L LB blocks FK lo B p m R g d).
  Lemma success mc R1 st1 d1 b1 g1 fc1 (F:bvmap 5 word)
    (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
    INV mc R1 st1 d1 b1 g1 fc1 -> handle mc d1 b1 p g1 -> DState.d_alloc_n d1<2^31 -> rw_cells psegsAS mc sc FRAME ->
    evtF psegsAS R1 (Q ((len,g1),d1) st1 R1) (ANY x1 spz gp tpw x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F GzWritePfA.GZW_788 fc1 mc).
  Proof.
    intros IV HD AN FR.
    pose proof (WriterDirectA.gwdA_wc _ _ _ _ _ _ _ HD) as HC.
    destruct (WriterBindingA.context resv ra sp fc m L R st d LB blocks FK p g src lo B mc R1 st1 d1 b1 g1 fc1 IV HC AN)
      as (_ & _ & _ & RI & RS & _).
    destruct (WriterLoopFrameA.slices p len j v8 v16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mc spz FR) as (_ & PUT & _).
    destruct (WriterLoopFrameA.epilogue p len j v8 v16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mc sc FR) as (scratch & F0).
    eapply (GzWritePfA.gzw_p788A R1 _ spz mc F fc1 (wz len));[exact RI|eapply rng_sub;[exact RS| |];lia|exact PUT|].
    eapply (WriterBindingA.finish resv ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m L R st d LB blocks FK p g src lo B
      len mc R1 st1 d1 b1 g1 fc1 scratch);assumption.
  Qed.

  Lemma failure mc R1 st1 d1 b1 g1 fc1 (F:bvmap 5 word) left
    (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word):
    INV mc R1 st1 d1 b1 g1 fc1 -> handle mc d1 b1 p g1 -> DState.d_alloc_n d1<2^31 -> rw_cells psegsAS mc sc FRAME ->
    0<=left<=len -> len<2^31 ->
    evtF psegsAS R1 (Q ((if gz_again g1=?0 then 0 else len-left,g1),d1) st1 R1)
      (ANY x1 spz gp tpw x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz left) x28 x29 x30 x31 F GzWritePf2A.GZW_796 fc1 mc).
  Proof.
    intros IV HD AN FR LE MAX.
    pose proof (WriterDirectA.gwdA_wc _ _ _ _ _ _ _ HD) as HC.
    destruct (WriterBindingA.context resv ra sp fc m L R st d LB blocks FK p g src lo B mc R1 st1 d1 b1 g1 fc1 IV HC AN)
      as (_ & _ & _ & RI & RS & _ & FP & BLK & P & _).
    destruct (WriterLoopFrameA.slices p len j v8 v16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mc spz FR) as (CSH & PUT & _).
    destruct (WriterLoopFrameA.epilogue p len j v8 v16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mc sc FR) as (scratch & F0).
    destruct (WriterDirectCellsA.gwc_cells_rd _ _ mc d1 b1 p g1 HC) as (_ & _ & _ & AGAIN & _).
    pose proof HD as (_ & _ & _ & ((W & _) & _) & _).
    destruct W as (_ & _ & _ & _ & _ & AG & _).
    eapply (WriterPositionWalkA.gzw_p796A R1 _ p (gz_again g1) len left spz mc F fc1);
      [exact RI|exact RS|exact P|exact BLK|exact FP|exact CSH|exact PUT|exact AGAIN|lia|exact LE|exact MAX| |].
    - intros A y10 y11 y12. rewrite A. eapply (WriterBindingA.finish resv ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        fc m L R st d LB blocks FK p g src lo B 0 mc R1 st1 d1 b1 g1 fc1 scratch);assumption.
    - intros A y10 y11 y12. rewrite (proj2 (Z.eqb_neq _ _) A).
      eapply (WriterBindingA.finish resv ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        fc m L R st d LB blocks FK p g src lo B (len-left) mc R1 st1 d1 b1 g1 fc1 scratch);assumption.
  Qed.
End Returns.
