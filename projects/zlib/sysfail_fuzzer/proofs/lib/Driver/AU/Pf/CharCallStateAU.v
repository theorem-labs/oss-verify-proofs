(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU GzCallInstSAU GzCallAU GzWriteSAU GzRepsCAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharErrorStateAU GzipRuntimePinAU WriterHandleAU GzLocpinXsysTopAU GzipPrintShadowAU GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU PinnedSequenceAU LocPin0InstSAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU ABase AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Section Caller.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (write_prekit44 AI resv).
  #[local] Abbreviation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
  #[local] Abbreviation whandle := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation cpost := (@GzOpenSAU.cpostA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation fp d bs p g := (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g).
  Local Ltac concrete := first [exact AInstanceIshzSAU.AI_SA_free_ishz|exact GlobalShadowAU.gs_frame_AI_SA|
    exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU|solve [split; apply Z.leb_le; reflexivity]|
    solve [rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity]|
    apply Z.leb_le;reflexivity|reflexivity].

  Lemma narrow D T D2 T2 L R m st d LB bs FK ra ra2 sp tp fc lo B :
    pre D T L R m st d LB bs FK ra sp tp fc lo B ->
    0<D2<=D -> T2<=T -> bv_unsigned ra2 mod 2=0 ->
    pre D2 T2 L R m st d LB bs FK ra2 sp tp fc lo B.
  Proof.
    intros [P X] ROOM TICK EVEN.
    destruct P as (HE & REL & ND & AUX & BND & SYS & ERR & SCH & LOW & MI & RT & SH & ZERO & WR & FP & EC).
    destruct X as (TP & ALIGN & OLD & FR & HI & LOC & SCHED & COUNT & BUD & CFG & IDS & UNW & TR & RS).
    pose proof (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ SYS) as (_ & ST & LIMIT).
    pose proof (bv_unsigned_in_range 64 sp) as SP.
    pose proof (GzCallInstSAU.gzc_sys_pushA D D2 m _ sp tp lo (bv_unsigned sp) SYS ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ST) as SYS2.
    pose proof (GzCallInstSAU.gzc_errno_pushA D D2 m sp tp _ (bv_unsigned sp) ERR ltac:(lia) ltac:(lia) ltac:(lia)) as ERR2.
    rewrite !Z_to_bv_bv_unsigned in SYS2,ERR2.
    pose proof (@RunDraw.atop_range rc). change (ATOP+4096<=lo) in LOW.
    destruct (GzDpostSeqAU.shok_sub psegsAUS m (bv_unsigned sp-D) D (bv_unsigned sp-D2) D2 (conj ZERO WR) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Z2 W2].
    split;[unfold GzCallAU.gz_dpreA|unfold GzCallAU.gz_xpreA];repeat first [assumption|split];lia.
  Qed.

  Lemma next D T inner T2 L R R' m st d LB bs FK ra ra2 sp tp fc lo B p g st' d' m' bs' fc' :
    pre D T L R m st d LB bs FK ra sp tp fc lo B -> pin m tp -> whandle m d bs p g ->
    0<inner<=D -> (bv_unsigned sp-inner) mod 8=0 -> bv_unsigned ra2 mod 2=0 ->
    cpost inner sp tp L R LB bs FK (fp d bs p g) lo m st' d' m' bs' fc' B R' ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d ->
    DState.d_alloc_n d<=DState.d_alloc_n d' -> DState.d_alloc_n d'+T2<2^31 ->
    pre D T2 L R' m' st' d' LB bs' FK ra2 sp tp fc' lo B /\ pin m' tp /\
    cpost D sp tp L R LB bs FK (fp d bs p g) lo m st' d' m' bs' fc' B R'.
  Proof.
    intros PRE PIN (_ & REP & _ & _ & IH) ROOM ALIGN EVEN POST S C N TICKS.
    assert (OWN:forall a, fp d bs p g a -> exists k,In k (LB++bs) /\ ab3_addr k<=a<ab3_addr k+ab3_size k).
    { intros a touch. destruct (WriterHandleAU.hnd_fp_blkA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA _ p g bs m a REP IH touch)
        as (k & member & range). exists k. split;[apply in_or_app;auto|exact range]. }
    pose proof (CharErrorStateAU.extend resv D T inner L R R' m st d LB bs FK ra sp tp fc lo B _ st' d' m' bs' fc'
      ROOM ALIGN PRE OWN POST) as FULL.
    pose proof (GzipErrorDeniedAU.heap_off_pin resv D T L R m st d LB bs FK ra sp tp fc lo B _ PRE OWN) as OFF.
    assert (NEXT:pre D T2 L R' m' st' d' LB bs' FK ra2 sp tp fc' lo B /\ pin m' tp).
    { eapply (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI)
        (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
        GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
        GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
        ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) AciLocaleSAU.LOCP_SAU) with (D:=D) (TICKS:=T) (X:=fp d bs p g);
      first [eassumption|exact GzCallInstSAU.gzc_sys_pre_lawA|exact GzCallInstSAU.gzc_sys_nextA|exact GzCallInstSAU.gzc_errno_nextA|
        solve [eapply GzCallInstSAU.gzc_errno_zapartA;concrete]|
        solve [apply GzipRuntimePinAU.across_call;[eapply LocPin0InstSAU.gzc_locpin0_apresA;concrete|exact GzipRuntimePinAU.native_client]]|
        solve [apply GzipRuntimePinAU.outside_controls;concrete]|solve [concrete]|lia]. }
    exact (conj (proj1 NEXT) (conj (proj2 NEXT) FULL)).
  Qed.
End Caller.
