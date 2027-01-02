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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.
Section Effects.
  Context {rc:runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation fp d bs p g := (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g).

  Definition effects_at (X:Z->Prop) D sp tp L R LB bs FK g d lo m st' d' m' bs' fc' B R' g' :=
    post D sp tp L R LB bs FK X lo m st' d' m' bs' fc' B R' /\
    GzCallAU.gz_bkeepA d d' bs X /\ GzCallAU.gz_lkeepA d d' bs bs' /\
    DState.d_alloc_n d<=DState.d_alloc_n d' /\ gz_self g'=gz_self g /\
    (forall id,In id (gz_blks g') -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id).

  Definition effects D sp tp L R LB bs FK p g d lo m st' d' m' bs' fc' B R' g' :=
    effects_at (fp d bs p g) D sp tp L R LB bs FK g d lo m st' d' m' bs' fc' B R' g'.

  Lemma cleared D sp tp L R LB bs FK p g d lo m st' d' m' bs' fc' B R' :
    let E:=GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) bs) p g in
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) bs) g bs ->
    post D sp tp L R LB bs FK E lo m st' d' m' bs' fc' B R' ->
    GzCallAU.gz_bkeepA d d' bs E -> GzCallAU.gz_lkeepA d d' bs bs' -> DState.d_alloc_n d'=DState.d_alloc_n d ->
    effects D sp tp L R LB bs FK p g d lo m st' d' m' bs' fc' B R' (gz_error_m g 0 None None).
  Proof.
    intros E (ND & _) CP BK LK T.
    assert (INC:forall a,E a->fp d bs p g a) by (intros a;apply PublicWriteFrameAU.w0_errx_fpA;exact ND).
    split;[eapply GzDpostMonoAU.gz_call_post_monoA;[apply GzCallInstSAU.gzc_apres_monoA|exact CP|exact INC]|].
    split;[intros x e found;destruct (BK x e found) as [kept|touch];[now left|right;intros k K ptr a A;exact (INC _ (touch k K ptr a A))]|].
    split;[exact LK|]. split;[lia|]. split;[reflexivity|].
    intros id owned. left. apply (proj1 (PublicWriteModelAU.cleared_blocks g id (proj1 (NoDup_ListNoDup _) ND) owned)).
  Qed.

  Lemma compose_at (X:Z->Prop) resv D T sp tp L R R1 R2 LB bs bs1 bs2 FK p g g1 g2 lo B
      m m1 m2 st st1 st2 d d1 d2 ra fc fc1 fc2 :
    write_prekit44 AI resv D T L R m st d LB bs FK ra sp tp fc lo B -> 0<D -> (forall a, fp d bs p g a -> X a) ->
    effects_at X D sp tp L R LB bs FK g d lo m st1 d1 m1 bs1 fc1 B R1 g1 ->
    post D sp tp L R1 LB bs1 FK (fp d1 bs1 p g1) lo m1 st2 d2 m2 bs2 fc2 B R2 ->
    GzCallAU.gz_bkeepA d1 d2 bs1 (fp d1 bs1 p g1) -> GzCallAU.gz_lkeepA d1 d2 bs1 bs2 ->
    DState.d_alloc_n d1<=DState.d_alloc_n d2 -> gz_self g2=gz_self g1 -> GzZeroLiftF.gz_oldkeepF d1 d2 ->
    (forall id,In id (gz_blks g2) -> In id (gz_blks g1) \/ DState.d_alloc_n d1<=Z.of_N id) ->
    effects_at X D sp tp L R LB bs FK g d lo m st2 d2 m2 bs2 fc2 B R2 g2.
  Proof.
    intros [(HE & LR & ND & _ & _ & SY & _ & _ & LOW & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS & _)]
      DEP HOOK (CP1 & BK1 & LK1 & T1 & SELF1 & FRESH1) CP2 BK2 LK2 T2 SELF2 OLD FRESH2.
    pose proof CP1 as [(_ & _ & _ & _ & HE1 & LR1 & _ & _ & _ & _ & KEPT & _) (_ & ND1 & _)].
    set (Y:=fp d1 bs1 p g1) in *.
    assert (win:forall a,Y a->X a \/ ~GzCallInstSAU.gzc_aclientA AI (GzCallAU.gz_blocksA LB bs FK) (bv_unsigned sp) a).
    { destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ SY) as (_ & _ & FLOOR).
      change (ATOP+4096<=lo) in LOW. change (lo<=bv_unsigned sp-D) in FLOOR.
      eapply (GzPostFoldAU.gz_win_premiseA (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_aclientA AI)
        (GzFpKeepSAU.fpk_a_of _ (GzCallInstSAU.gzc_aheap_blk_eqA AI) (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI))
        (GzRclientInstSAU.gzc_aclient_freshA AI) (GzCallInstFkSAU.gzc_aheap_fk_apartA AI) (GzCallInstSAU.gzc_aheap_below_lawA AI)
        L L R R1 _ _ d d1 LB bs bs1 FK m m1 p g g1 X X (bv_unsigned sp) HE HE1 LR ND LR1 ND1 KEPT BK1 IDS SELF1 FRESH1
        HOOK (fun x h=>h) ltac:(lia)). }
    split.
    - eapply GzPostFoldAU.gz_call_post_foldA with (Y:=Y) (aclientS:=GzCallInstSAU.gzc_aclientA AI);
        [apply GzRclientInstSAU.gzc_apres_nonclientA|apply GzCallInstSAU.gzc_aclient_heapA| |exact win].
      eapply GzDpostSeqAU.gz_call_post_transA;first [exact CP1|exact CP2|apply GzCallInstSAU.gzc_apres_transA|
        apply GzCallInstSAU.gzc_apres_monoA|apply GzCallInstSAU.gzc_apres_listA].
    - split.
      + eapply (GzPostFoldAU.gz_bkeep_foldA _ (GzCallInstSAU.gzc_aclient_heapA AI) d d2 LB bs FK X Y (bv_unsigned sp));[|exact win].
        eapply GzKeepTransAU.gz_bkeep_transA;[exact BK1|exact BK2|exact KEPT|tauto|tauto].
      + split.
        * eapply (GzKeepTransAU.gz_lkeep_transA _ (GzCallInstSAU.gzc_aheap_id_eqA AI) d d1 d2 bs bs1 bs2 LB FK L R1 _ m1);
            try eassumption. intros id e was now. apply OLD;[|exact now].
          destruct IDS as [BOUND _]. rewrite Forall_forall in BOUND.
          pose proof (BOUND _ (ZliftTblF.blk_lookup_In _ _ _ was)) as bound. cbn [fst] in bound;lia.
        * split;[lia|]. split;[congruence|]. intros id member. destruct (FRESH2 id member) as [mid|fresh];[now apply FRESH1|right;lia].
  Qed.

  Lemma compose resv D T sp tp L R R1 R2 LB bs bs1 bs2 FK p g g1 g2 lo B
      m m1 m2 st st1 st2 d d1 d2 ra fc fc1 fc2 :
    write_prekit44 AI resv D T L R m st d LB bs FK ra sp tp fc lo B -> 0<D ->
    effects D sp tp L R LB bs FK p g d lo m st1 d1 m1 bs1 fc1 B R1 g1 ->
    post D sp tp L R1 LB bs1 FK (fp d1 bs1 p g1) lo m1 st2 d2 m2 bs2 fc2 B R2 ->
    GzCallAU.gz_bkeepA d1 d2 bs1 (fp d1 bs1 p g1) -> GzCallAU.gz_lkeepA d1 d2 bs1 bs2 ->
    DState.d_alloc_n d1<=DState.d_alloc_n d2 -> gz_self g2=gz_self g1 -> GzZeroLiftF.gz_oldkeepF d1 d2 ->
    (forall id,In id (gz_blks g2) -> In id (gz_blks g1) \/ DState.d_alloc_n d1<=Z.of_N id) ->
    effects D sp tp L R LB bs FK p g d lo m st2 d2 m2 bs2 fc2 B R2 g2.
  Proof.
    intros PRE DEP E CP BK LK TICK SELF OLD FRESH.
    eapply compose_at;[exact PRE|exact DEP|intros a h;exact h|exact E|exact CP|exact BK|exact LK|exact TICK|exact SELF|exact OLD|exact FRESH].
  Qed.
End Effects.
