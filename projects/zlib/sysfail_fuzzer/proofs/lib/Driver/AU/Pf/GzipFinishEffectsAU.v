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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU
  GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf2AU GzipFlagStoreAU GzipCompressedStartAU GzipCompEntryAU GzipOutputHandleAU GzipCompressErrorStateAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipResetStartAU GzipFinishBlankAU GzipLoopRoundAU GzipOutputWriteAU GzipLoopRunAU GzipLoopSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishTable LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU Pf.GlobalShadowAU.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Pending.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryAU.gzcm_entryAU (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
    GzCallInstSAU.gzc_rt_shbase_lawA (GzCallInstSAU.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).




  Lemma same_table D sp tp L R R' LB old bs FK X lo m m' st d d' fc B :
    lbl_relA (DState.d_blocks d) old -> List.NoDup (map fst (DState.d_blocks d)) ->
    DState.d_blocks d'=DState.d_blocks d ->
    cpost D sp tp L R LB old FK X lo m st d' m' bs fc B R' ->
    GzCallAU.gz_lkeepA d d' old bs -> old=bs.
  Proof.
    intros paired ids blocks ((range & valid & stack & aux & heap & paired' & _) & _) kept.
    rewrite blocks in paired'. unfold GzCallAU.gz_lkeepA in kept; rewrite blocks in kept.
    eapply GzipFinishTable.unique; [exact ids|exact paired|exact paired'|].
    intros x k found.
    pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ paired found) as lookup.
    destruct (LibBlkMapKeepA.lookup_bmapA _ _ _ _ paired' lookup) as (k' & there & ptr & _).
    rewrite there. f_equal. eapply (GzCallInstSAU.gzc_aheap_id_eqA AI _ _ _ _ _ k' k heap).
    - apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact there.
    - apply in_or_app; left; apply in_map; apply in_or_app; right; exact (kept _ _ _ lookup lookup found).
    - exact ptr.
  Qed.

  Local Ltac boundary := first [exact AInstanceIshzSAU.AI_SA_free_ishz|exact GlobalShadowAU.gs_frame_AI_SA|
      solve [rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity]|
      solve [split; apply Z.leb_le; reflexivity]|apply Z.leb_le; reflexivity|apply Z.ltb_lt; reflexivity|reflexivity].

  Lemma fold_post D sp tp L R0 R R' LB bs0 bs bs' FK X lo m0 m m' st0 st d0 d fc0 fc B :
    cpost D sp tp L R0 LB bs0 FK X lo m0 st0 d0 m bs fc0 B R ->
    cpost D sp tp L R LB bs FK X lo m st d m' bs' fc B R' ->
    cpost D sp tp L R0 LB bs0 FK X lo m0 st d m' bs' fc B R'.
  Proof.
    intros first second. eapply GzDpostMonoAU.gz_call_post_monoA with (X:=fun a=>X a \/ X a).
    - apply GzCallInstSAU.gzc_apres_monoA.
    - eapply GzDpostSeqAU.gz_call_post_transA; first [exact first|exact second|apply GzCallInstSAU.gzc_apres_transA|
        apply GzCallInstSAU.gzc_apres_monoA|apply GzCallInstSAU.gzc_apres_listA].
    - tauto.
  Qed.

  Lemma store D sp tp L R LB bs FK X lo m m' st d fc B caller p g cs :
    let SP := bv_unsigned sp in
    272<=D -> cpre D 0 L R m st d LB bs FK caller sp tp fc lo B ->
    handle m d bs p g -> (forall x, p+144<=x<p+148 -> X x) ->
    rw_cells psegsAUS m (SP-272) cs -> Z.of_nat (cells_size cs)=272 ->
    munch [(p+144,p+148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    cpost D sp tp L R LB bs FK X lo m st d m' bs fc B R /\ rw_cells psegsAUS m' (SP-272) cs.
  Proof.
    intros SP room pre original inside frame width changed mono valid.
    pose proof original as (_ & rep & _ & _ & owned).
    destruct (entry D 0 272 L R m st d LB bs FK caller sp tp fc lo B p g ltac:(lia) pre rep owned)
      as (_ & stack & (low & _) & _ & _ & _ & _ & (_ & top) & floor & _).
    fold SP in low,stack.
    destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (k & mapped & address & span) & _).
    assert (windows : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB bs FK) lo SP X [(p+144,p+148)]).
    { constructor; [|constructor]. right; split.
      - exists k; split; [apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact mapped|cbn; lia].
      - intros a between. exact (inside a between). }
    assert (live : Frame.stk psegsAUS m' lo SP).
    { eapply Frame.stk_transport_disjoint; [exact stack|exact changed|exact mono|].
      cbn [Frame.disjoint_from fst snd]; intuition lia. }
    split.
    - eapply GzDpostSeqAU.gz_call_post_wrA with (spk:=lo) (W:=[(p+144,p+148)]) (TICKS:=0) (ra:=caller);
        [apply GzCallInstSAU.gzc_aheap_wrA|apply GzCallInstSAU.gzc_aheap_below_lawA|apply GzCallInstSAU.gzc_apres_wr_lawA|
         apply GzCallInstSAU.gzc_rauxv_wrA|apply GzCallInstSAU.gzc_sched_wrA|apply GzCallInstSAU.gzc_rt_wrA|
         apply GzCallInstSAU.gzc_glob_wrA|apply GzCallInstSAU.gzc_stksh_wrA|apply GzCallInstSAU.gzc_sys_pre_lawA|
         apply GzCallInstSAU.gzc_errno_cell_lawA|apply GzCallInstSAU.gzc_sys_wrA|apply GzCallInstSAU.gzc_errno_wrA|
         exact pre|lia|exact changed|exact mono|exact windows|exact valid|exact live]; boundary.
    - eapply Frame.rw_cells_transport; [exact frame|exact changed|exact mono|]. rewrite width.
      cbn [Frame.disjoint_from fst snd]; intuition lia.
  Qed.
End Pending.
