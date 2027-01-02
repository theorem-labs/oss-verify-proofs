(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Step Walk MState Mem Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDopenM LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallA GzCallInstSA
  GzDpostSeqA GzRepsCA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDescriptorWalkA GzRdOpsNrPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Heap := AMalloc_iface.
Section Descriptor.
  Context {rc : runConstT} (resv : list (Z*Z)).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSA.cpreA rc (Heap.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSA.gz_open_post_atA rc (Heap.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
    C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  Lemma negative D T L R st d lb lbl fk lo B fd mode ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :
    32 <= D -> bv_signed a0 = fd -> fd < 0 ->
    pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
    ImplA.implMDA R (GzOpenSA.gzdopen_zA resv fd mode d) st
      (post D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAS.f_gzdopen) fc None m (seg_rom psegsAS)).
  Proof.
    intros depth <- fdneg entry.
    pose proof entry as [(_ & _ & _ & _ & sp_bound & sys & _ & _ & page & inv & _ & _ & _ & _ & footprint0 & _)
      (_ & _ & _ & _ & bound & _ & _ & _ & _ & _ & _ & ceiling & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
    destruct footprint0 as (stack_access & _ & image & _).
    pose proof GzRdOpsNrPfA.atop_geoA as (_ & above). unfold GzCallA.GZA_PAGE in page.
    assert (frame_access : rng R (bv_unsigned sp - 32) 32).
    { eapply rng_sub; [exact stack_access|lia|lia]. }
    assert (sign : 2^63 <= bv_unsigned a0).
    { rewrite zb_signed in fdneg. destruct (Z.ltb_spec (bv_unsigned a0) (2^63)); [pose proof (bv_unsigned_in_range 64 a0);lia|lia]. }
    unfold GzOpenSA.gzdopen_zA.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ None d st).
    { unfold GzDopenM.gzdopen_m. rewrite (proj2 (Z.ltb_lt _ _) fdneg). reflexivity. }
    eapply evtF_mono.
    { exact (GzipDescriptorWalkA.gzd_entry_neg R image lo ltac:(lia)
        ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 F fc m stack ltac:(lia) ltac:(lia) inv sign frame_access). }
    intros ms' (qt0 & qt1 & qt2 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & qt3 & qt4 & qt5 & qt6 & m' & -> &
      changed & mono & inv' & stack').
    exists qt0,qt1,qt2,u1,u2,u3,u4,u5,u6,u7,qt3,qt4,qt5,qt6,m',lbl,0,F,fc.
    split; [reflexivity|]. split.
    { eapply (GzDpostSeqA.gz_call_post_frameA psegsAS AddrAS.img_lo AddrAS.img_hi (Heap.AHEAP AI) (C.gzc_apresA AI)
        C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
        C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
        (fun L => Heap.aresv_ok L resv) (C.gzc_pre_frameA AI _ _)
        C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_apres_stk_lawA AI)).
      - exact entry.
      - split; [exact mono|]. intros x outside. apply changed. split; [intros [start finish]; apply outside; split; lia|exact I].
      - exact inv'.
      - exact stack'. }
    split; [intros x e lookup; now left|]. split.
    { intros x e k input output lookup. exact (LibBlkMapA.bmapA_In _ _ _ _ lookup). }
    split; reflexivity.
  Qed.
End Descriptor.
