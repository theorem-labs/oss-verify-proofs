(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzZeroLiftF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.ZliftTblF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallInstSAU GzCallAU GzDpostMonoAU GzDpostSeqAU
  GzPostFoldAU GzKeepTransAU GzFpKeepSAU GzCallInstFkSAU GzRclientInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteFrameAU PublicWriteModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU Pf.GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharEffectsAU CharPrivateFrameAU CharNativeHandleAU
  WriterBufferInputAU WriterCommitAU WriterHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import WriterBufferModelAU.
Import ListNotations.
Local Open Scope Z_scope.
Section Effects.
  Context {rc:runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation fp d bs p g := (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g).

  Local Ltac boundary := first [exact AInstanceIshzSAU.AI_SA_free_ishz|exact GlobalShadowAU.gs_frame_AI_SA|
      solve [rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity]|
      solve [split; apply Z.leb_le; reflexivity]|apply Z.leb_le; reflexivity|apply Z.ltb_lt; reflexivity|reflexivity].

  #[local] Abbreviation gd := GzRepsCAU.gz_defrepCA.
  #[local] Abbreviation gi := GzRepsCAU.gz_infrepCA.
  #[local] Abbreviation writer := (GzWriteSAU.gz_whandleAU gd gi).
  Lemma store resv D T sp tp L R LB bs FK p g d lo B ra fc m st m' id s obj c :
    let own:=bmapA (DState.d_blocks d) bs in let dst:=ab3_addr obj+gzw_haveA g in
    write_prekit44 AI resv D T L R m st d LB bs FK ra sp tp fc lo B ->
    0<D -> writer m d bs p g -> gz_size g<>0 -> gzw_haveA g<gz_size g ->
    WriterBufferInputAU.input_cells m own p g 1 id s obj ->
    mem_inv psegsAUS m' -> wmono psegsAUS m m' -> munch [(p+136,p+148);(p+16,p+24);(dst,dst+1)] m m' ->
    post D sp tp L R LB bs FK (fp d bs p g) lo m st d m' bs fc B R /\
    DrvAgree.magree psegsAUS (CharPrivateFrameAU.protected FK (bv_unsigned sp)) m m' /\
    (gz_self (G_putc_model.putc_g' g c)=gz_self g /\ gz_blks (G_putc_model.putc_g' g c)=gz_blks g).
  Proof.
    intros own dst PRE DEP H NZ ROOM CEL VALID WM MU.
    pose proof H as (_ & REP & _ & (WK & _) & OWN).
    pose proof PRE as [(HE & _ & _ & _ & _ & SYS & _ & _ & LOW & _) _].
    pose proof (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ SYS) as (_ & STACK & FLOOR).
    change (lo<=bv_unsigned sp-D) in FLOOR. change (ATOP+4096<=lo) in LOW.
    destruct (CharNativeHandleAU.write_one g c (proj1 WK) NZ ROOM) as [COPY MODEL].
    set (windows:=WriterCommitAU.windows p (ab3_addr obj) (gzw_haveA g) (gzw_copyA g 1) lo lo).
    assert (FX:GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB bs FK) lo (bv_unsigned sp) (fp d bs p g) windows).
    { unfold windows. eapply WriterCommitAU.effects;[exact H|exact CEL|reflexivity|reflexivity|reflexivity|lia]. }
    assert (UNCH:munch windows m m').
    { eapply munch_weaken;[|exact MU]. intros x X. unfold windows,WriterCommitAU.windows in X. rewrite COPY in X.
      cbn [outside fst snd] in *. unfold dst;intuition lia. }
    assert (ST:stk psegsAUS m' lo (bv_unsigned sp)).
    { eapply WriterCommitAU.stack_up;[exact STACK|exact WM|]. pose proof (@ATOP_lo rc).
      assert (AddrAUS.img_hi<0x200000000000) by (vm_compute;reflexivity). lia. }
    assert (POST:post D sp tp L R LB bs FK (fp d bs p g) lo m st d m' bs fc B R).
    { eapply GzDpostSeqAU.gz_call_post_wrA with (spk:=lo) (W:=windows) (TICKS:=T) (ra:=ra);
        [apply GzCallInstSAU.gzc_aheap_wrA|apply GzCallInstSAU.gzc_aheap_below_lawA|apply GzCallInstSAU.gzc_apres_wr_lawA|
         apply GzCallInstSAU.gzc_rauxv_wrA|apply GzCallInstSAU.gzc_sched_wrA|apply GzCallInstSAU.gzc_rt_wrA|
         apply GzCallInstSAU.gzc_glob_wrA|apply GzCallInstSAU.gzc_stksh_wrA|apply GzCallInstSAU.gzc_sys_pre_lawA|
         apply GzCallInstSAU.gzc_errno_cell_lawA|apply GzCallInstSAU.gzc_sys_wrA|apply GzCallInstSAU.gzc_errno_wrA|
         exact PRE|lia|exact UNCH|exact WM|exact FX|exact VALID|exact ST]; boundary. }
    split;[exact POST|]. split.
    - eapply (CharPrivateFrameAU.preserved resv D T D L R R m st d LB bs FK ra sp tp fc lo B _ st d m' bs fc PRE POST);[|exact DEP].
      intros a touched. destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g bs m a REP OWN touched) as (k & member & range).
      exists k;split;[apply in_or_app;auto|exact range].
    - split;[unfold G_putc_model.putc_g';destruct (gz_avail_in g=?0);reflexivity|].
      rewrite <- MODEL. apply (proj1 (proj2 (bufA_facts g [c mod 256] 1 WK NZ ltac:(lia)
        ltac:(change (1<=1);lia) ltac:(constructor;[apply Z.mod_pos_bound;lia|constructor])))).
  Qed.
End Effects.
