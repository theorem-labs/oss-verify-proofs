(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobRelroA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipStreamWindowAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Section Call.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation cpre resv := (@GzDeflCvSAU.cpreA rc (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).

  Lemma geometry resv T L R m st d LB LBL FK ra sp tp fc lo B pv z ds :
    let map := bmapA (DState.d_blocks d) LBL in
    cpre resv 4208 T L R m st d LB LBL FK ra sp tp fc lo B ->
    GzDeflCvSAU.gzd_cv_strmA GzRepsCAU.gz_defrepCA m d LB LBL pv z ds ->
    ZdStmtA.zd_preA m lo sp ra fc 4208 /\ ZdStmtA.stk_apartA map pv ds lo sp /\
    ZdStmtA.zd_fpA R m map pv ds sp 4208 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.dcfg_okA m.
  Proof.
    intros map [(heap & _ & _ & _ & spB & sys & _ & _ & floor & inv & rtc & _ & shadow & _ & (stack_range & _ & img & image_shadow) & _)
      (thread & aligned & even & frm & high & _ & _ & _ & _ & _ & _ & upper & _)]
      (_ & ids & k & member & lower & end_).
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
    assert (listed : forall b, In b (LB++LBL) -> In (GzCallAU.to_ablockS b) (GzCallAU.gz_blocksA LB LBL FK)).
    { intros b hb. apply in_or_app; left; now apply in_map. }
    assert (below : forall b, In b (LB++LBL) -> ab3_addr b+ab3_size b <= ATOP).
    { intros b hb. apply (proj2 (proj2 (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap (listed b hb)))). }
    unfold GzCallAU.GZA_PAGE in floor.
    split.
    - unfold ZdStmtA.zd_preA. refine (conj inv (conj rtc (conj stack (conj _ (conj _ (conj _ (conj _ (conj aligned (conj shadow (conj even frm)))))))))).
      all: pose proof (@ATOP_lo rc); unfold ATOP_MIN, HIGHMEM_LO in *; lia.
    - split.
      + unfold ZdStmtA.stk_apartA,ZdStmtA.strm_ivlsA. constructor.
        * right. cbn [snd]. pose proof (below k member); lia.
        * apply Forall_forall. intros iv at_iv. unfold ZdDeflRepA.blk_ivlsA in at_iv.
          apply in_flat_map in at_iv as (b & mem & hit). destruct (map b) as [item|] eqn:found; [|contradiction].
          destruct hit as [<-|[]]. right. pose proof (below item (ids b item mem found)).
          change (ab3_addr item + ab3_size item <= lo). lia.
      + split.
        * unfold ZdStmtA.zd_fpA. refine (conj img (conj image_shadow (conj _ (conj _ _)))).
          -- eapply rng_sub; [exact stack_range|lia|lia].
          -- eapply (GzipStreamWindowAU.output_shadow AI); [exact heap|apply listed; exact member|exact lower|exact end_].
          -- intros b [[ptr a] n] mem found. change (ZdStmtA.slice_okA R m a n). eapply (GzipStreamWindowAU.output_shadow AI) with (k:=(ptr,a,n)); [exact heap|apply listed; eapply ids; eassumption|exact (Z.le_refl _)|exact (Z.le_refl _)].
        * split; [exact (Heap.AI_relro AI _ _ _ _ _ heap)|
            exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobRelroA.cfg_shz_artA m (Heap.AI_rtcells AI _ _ _ _ _ heap))].
  Qed.
End Call.
