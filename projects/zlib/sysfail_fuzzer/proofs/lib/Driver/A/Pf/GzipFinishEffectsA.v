(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA
  GzDpostSeqA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf2A GzipFlagStoreA GzipCompressedStartA GzipCompEntryA GzipOutputHandleA GzipCompressErrorStateA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipResetStartA GzipFinishBlankA GzipLoopRoundA GzipOutputWriteA GzipLoopRunA GzipLoopSourceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishTable LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA Pf.GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Pending.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSA.cpostA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryA.gzcm_entryA (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
    GzCallInstSA.gzc_rt_shbase_lawA (GzCallInstSA.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).




  Lemma same_table D sp tp L R R' LB old bs FK X lo m m' st d d' fc B :
    lbl_relA (DState.d_blocks d) old -> List.NoDup (map fst (DState.d_blocks d)) ->
    DState.d_blocks d'=DState.d_blocks d ->
    cpost D sp tp L R LB old FK X lo m st d' m' bs fc B R' ->
    GzCallA.gz_lkeepA d d' old bs -> old=bs.
  Proof.
    intros paired ids blocks ((range & valid & stack & aux & heap & paired' & _) & _) kept.
    rewrite blocks in paired'. unfold GzCallA.gz_lkeepA in kept; rewrite blocks in kept.
    eapply GzipFinishTable.unique; [exact ids|exact paired|exact paired'|].
    intros x k found.
    pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ paired found) as lookup.
    destruct (LibBlkMapKeepA.lookup_bmapA _ _ _ _ paired' lookup) as (k' & there & ptr & _).
    rewrite there. f_equal. eapply (GzCallInstSA.gzc_aheap_id_eqA AI _ _ _ _ _ k' k heap).
    - apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact there.
    - apply in_or_app; left; apply in_map; apply in_or_app; right; exact (kept _ _ _ lookup lookup found).
    - exact ptr.
  Qed.

  Local Ltac boundary := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA|
      solve [rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity]|
      solve [split; apply Z.leb_le; reflexivity]|apply Z.leb_le; reflexivity|apply Z.ltb_lt; reflexivity|reflexivity].

  Lemma fold_post D sp tp L R0 R R' LB bs0 bs bs' FK X lo m0 m m' st0 st d0 d fc0 fc B :
    cpost D sp tp L R0 LB bs0 FK X lo m0 st0 d0 m bs fc0 B R ->
    cpost D sp tp L R LB bs FK X lo m st d m' bs' fc B R' ->
    cpost D sp tp L R0 LB bs0 FK X lo m0 st d m' bs' fc B R'.
  Proof.
    intros first second. eapply GzDpostMonoA.gz_call_post_monoA with (X:=fun a=>X a \/ X a).
    - apply GzCallInstSA.gzc_apres_monoA.
    - eapply GzDpostSeqA.gz_call_post_transA; first [exact first|exact second|apply GzCallInstSA.gzc_apres_transA|
        apply GzCallInstSA.gzc_apres_monoA|apply GzCallInstSA.gzc_apres_listA].
    - tauto.
  Qed.

  Lemma store D sp tp L R LB bs FK X lo m m' st d fc B caller p g cs :
    let SP := bv_unsigned sp in
    288<=D -> cpre D 0 L R m st d LB bs FK caller sp tp fc lo B ->
    handle m d bs p g -> (forall x, p+144<=x<p+148 -> X x) ->
    rw_cells psegsAS m (SP-288) cs -> Z.of_nat (cells_size cs)=288 ->
    munch [(p+144,p+148)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    cpost D sp tp L R LB bs FK X lo m st d m' bs fc B R /\ rw_cells psegsAS m' (SP-288) cs.
  Proof.
    intros SP room pre original inside frame width changed mono valid.
    pose proof original as (_ & rep & _ & _ & owned).
    destruct (entry D 0 288 L R m st d LB bs FK caller sp tp fc lo B p g ltac:(lia) pre rep owned)
      as (_ & stack & (low & _) & _ & _ & _ & _ & (_ & top) & floor & _).
    fold SP in low,stack.
    destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (k & mapped & address & span) & _).
    assert (windows : GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB bs FK) lo SP X [(p+144,p+148)]).
    { constructor; [|constructor]. right; split.
      - exists k; split; [apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact mapped|cbn; lia].
      - intros a between. exact (inside a between). }
    assert (live : Frame.stk psegsAS m' lo SP).
    { eapply Frame.stk_transport_disjoint; [exact stack|exact changed|exact mono|].
      cbn [Frame.disjoint_from fst snd]; intuition lia. }
    split.
    - eapply GzDpostSeqA.gz_call_post_wrA with (spk:=lo) (W:=[(p+144,p+148)]) (TICKS:=0) (ra:=caller);
        [apply GzCallInstSA.gzc_aheap_wrA|apply GzCallInstSA.gzc_aheap_below_lawA|apply GzCallInstSA.gzc_apres_wr_lawA|
         apply GzCallInstSA.gzc_rauxv_wrA|apply GzCallInstSA.gzc_sched_wrA|apply GzCallInstSA.gzc_rt_wrA|
         apply GzCallInstSA.gzc_glob_wrA|apply GzCallInstSA.gzc_stksh_wrA|apply GzCallInstSA.gzc_sys_pre_lawA|
         apply GzCallInstSA.gzc_errno_cell_lawA|apply GzCallInstSA.gzc_sys_wrA|apply GzCallInstSA.gzc_errno_wrA|
         exact pre|lia|exact changed|exact mono|exact windows|exact valid|exact live]; boundary.
    - eapply Frame.rw_cells_transport; [exact frame|exact changed|exact mono|]. rewrite width.
      cbn [Frame.disjoint_from fst snd]; intuition lia.
  Qed.
End Pending.
