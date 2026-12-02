(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA LibBlkMapKeepA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzSeekPS TrampSysStmt ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzStateA GzOpenSA GzCloseCalleeSA
  GzSk64ErrInlineSA GzFreeStepSA GzFreeListSA GzFreeRouteKitA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrNullAtA GzFreeInstA GzSk64ErrWalkA GzSk64ErrStoresA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSk64WalkLibA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation bmap := LibBlkMapA.bmapA.
#[local] Abbreviation D := ABase.AFREE_STACK.
#[local] Abbreviation T := GzSeekPS.GZSEEK_TICKS.
#[local] Abbreviation ret := (Z_to_bv 64 (AddrAS.f_gzseek64 + 588)).

Local Lemma listed_block : forall (LB LBL : list ablk3) FK k, In k LBL ->
  In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK).
Proof. intros. unfold GzCallA.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; auto. Qed.

Local Lemma freed_one : forall (d : DSA) LBL b k,
  LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
  bmap (DState.d_blocks d) LBL b = Some k ->
  GzCloseCalleeSA.freed_postA d (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))) LBL
    (LibBlkMapA.lremA b (DState.d_blocks d) LBL) [b].
Proof.
  intros d LBL b k REL ND LK. unfold GzCloseCalleeSA.freed_postA.
  assert (EB : forall X, DState.d_blocks (DState.sd_blocks d X) = X) by (destruct d; reflexivity).
  rewrite EB. split; [reflexivity|]. split.
  - intros x. cbn [existsb]. rewrite Bool.orb_false_r. destruct (N.eqb_spec x b) as [->|NE].
    + exact (GzFreeRouteKitA.blk_lookup_remove_noneA b _ ND).
    + exact (GzFreeInstA.gzf_lookup_remove_neA x b _ NE).
  - split.
    + intros k' IN NK. pose proof (LibBlkMapA.lremA_perm b _ _ k REL LK) as PERM.
      destruct (Permutation_in k' (Permutation_sym PERM) IN) as [E|H]; [|exact H].
      exfalso. apply (NK b (or_introl eq_refl)). rewrite <- E. exact LK.
    + intros x k' NI Lk. rewrite (LibBlkMapA.bmapA_rem b _ LBL x ND ltac:(intros ->; apply NI; left; reflexivity) REL).
      exact Lk.
Qed.

Section Inline.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ABase.ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation sys_preA := (TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_preA := (TrampSysStmt.errno_pre psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation sys_cellsA := (TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_addrA := (fun tp : word => errno_addr tp).
  Variables rt_cellsS glob_shzS : mem -> Prop.
  Variables atraces_okS aresv_okS : ABase.alayout -> Prop.
  Variable RESV : list (Z * Z).

  Local Lemma L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Proof. intros depth m s sp tp lo (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)). Qed.
  Local Lemma L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Proof. intros depth m sp tp errv (H1 & _). exact H1. Qed.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA ABase.ATP.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis K_RAUXV : GzCallA.GZA_RAUXV_KEEP apresS rauxv_okA.
  Hypothesis K_SCHED : GzCallA.GZA_SCHED_KEEP apresS sched_rep.
  Hypothesis K_SYS : GzCallA.GZA_SYS_KEEP apresS sys_cellsA.
  Hypothesis K_ERRNO : GzCallA.GZA_ERRNO_KEEP psegsAS apresS errno_addrA ABase.ATP.
  Hypothesis K_RT : GzCallA.GZA_RT_HEAP AHEAPS apresS rt_cellsS.
  Hypothesis K_GLOB : GzCallA.GZA_GLOB_KEEP apresS glob_shzS.
  Hypothesis K_STKSH : @GzCallA.GZA_STKSH_KEEP rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis A_DROP : GzCallA.GZA_APRES_DROP AHEAPS apresS.
  Hypothesis A_BRIDGE : forall LBs sp (X : Z -> Prop) (m m' : mem),
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) LBs sp m m' -> apresS LBs sp X m m'.
  Hypothesis S_BLOCKS : GzCallA.GZA_SCHED_BLOCKS sched_rep.
  Hypothesis H_ROW : forall L : ABase.alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAS.f_gzseek64 + 588] (ABase.al_U L).

  

  Local Lemma after_free : forall L RNG R' s s' Bs Bs' m m' k p base sp cs fr,
    AHEAPS L RNG s Bs m -> AHEAPS L R' s' Bs' m' ->
    In (GzCallA.to_ablockS k) Bs -> In (GzCallA.to_ablockS k) Bs' ->
    LibBlkMapA.ab3_addr k = p -> 248 <= LibBlkMapA.ab3_size k ->
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) Bs' sp m m' ->
    sp = base -> base + 80 <= 2^47 -> 0 < p -> gz_blkA m p ->
    rw_cells psegsAS m p cs -> Z.of_nat (cells_size cs) = 248 ->
    rw_cells psegsAS m base fr -> Z.of_nat (cells_size fr) = 80 ->
    rw_cells psegsAS m' p cs /\ rw_cells psegsAS m' base fr /\ gz_fpA R' p /\
    u8ro psegsAS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31).
  Proof.
    intros L RNG R' s s' Bs Bs' m m' [[pid pk] n] p base sp cs fr HA HA' IN IN' EK NK PRES -> HI HP
      (AL & SH & _) HC SC FR SF. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in EK, NK. subst pk.
    split.
    { eapply AMalloc_iface.aheap_pres_rw_cells; [exact PRES|exact HC|]. rewrite SC. right; left.
      exists (GzCallA.to_ablockS (pid,p,n)). split; [exact IN'|].
      cbn [GzCallA.to_ablockS ABase.ab_addr ABase.ab_size fst snd]. lia. }
    split.
    { eapply AMalloc_iface.aheap_pres_rw_cells; [exact PRES|exact FR|]. rewrite SF. left; left. lia. }
    split.
    { destruct (L4 _ _ _ _ _ (pid,p,n) HA' IN') as [R1 R2].
      cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in R1,R2.
      split; [eapply ExecF.rng_sub; [exact R1|lia|lia]|].
      eapply ExecF.rng_sub; [exact R2|lia|].
      assert (N : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p n)).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. } lia. }
    assert (SH' : shz0 psegsAS m' p 248).
    { eapply (GzStateA.shz0_agreeA psegsAS m m' p 248); [lia|lia|exact SH|]. intros x Hx.
      exact (GzFreeStepSA.gz_blk_shadow_sameA AI L RNG s Bs m L R' s' Bs' m' pid p n x HA HA' IN IN' ltac:(lia)). }
    unfold shz0 in SH'. rewrite (nshz_248 p ltac:(lia) AL) in SH'. exact SH'.
  Qed.

  Theorem gzsk_err_inlineA : @GzSk64ErrInlineSA.gzsk_err_inlineA_stmt rc AHEAPS apresS sched_rep sched_fp
    rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA ABase.ATP rt_cellsS glob_shzS atraces_okS aresv_okS
    RESV D T.
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p ma g lo B -> Hp -> -> -> -> HE C120 C128 MSG (kS & Ik & Ak & Sk) BLK APART IDS
      (spe & s0o & s1o & s2o & s3o & s4o & s5o & s6o & s7o & s8o & rao & pos & pa & ia & oa & nx & st0 & jk & hw
       & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & Esp & Es0 & Es4 & Es5 & HP2 & HC & MI & ST & FR & LO
       & LA & HI & FSTK & FIMG & AL & SZ & RV & FPA & SEP) PRE.
    subst sp s0 s4 s5.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    set (sp := Z_to_bv 64 (bv_unsigned spe + -80)) in *.
    assert (USP : bv_unsigned sp = bv_unsigned spe + -80) by (unfold sp; apply unsigned_lit; lia).
    pose proof (listed_block LB LBL FK kS Ik) as INs.
    unfold GzCloseCalleeSA.cpreA in PRE.
    destruct (GzErrNullAtA.gze_route_splitA m _ g ma MSG) as [(M0 & EF & MF)|(b & sm & km & EM & _ & EF & MF & LK & AK)].
    - subst ma. apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ tt d st);
        [unfold GzErrorS.gz_msg_free_h; rewrite EF; reflexivity|].
      eapply (GzSk64ErrWalkA.gzsk_err_nomsgA RNG _ ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 s10 s11 t3 t4 t5 t6
                spe s0o s1o s2o s3o s4o s5o s6o s7o s8o rao F fc m lo p pos g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 Hp HP2 HE eq_refl HC MI ST FR LO LA HI FSTK FIMG AL SZ RV FPA SEP).
      intros m' MU WM MI' ST' FR' HC' SZ'. apply ExecF.evtF_done.
      unfold GzSk64ErrInlineSA.gzsk_err_inline_postA. cbv beta iota.
      exists ra,t0,t1,t2,(Z_to_bv 64 0),a2,a3,a4,a5,a6,a7,(Z_to_bv 64 (p+128)),
        (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)),t3,t4,t5,t6,F,fc,m',LBL.
      split; [reflexivity|].
      split.
      { unfold GzCloseCalleeSA.cpostA. eapply GzErrNullAtA.gze_post_idleA with (W := [(p+120,p+124)]);
          first [exact L1 | exact L2 | exact PRE | exact MI' | rewrite USP; exact ST' | eassumption | idtac].
        - unfold GzCallA.gz_wr_okA. constructor; [right; exists kS; cbn [fst snd]; split; [exact INs|lia]|constructor].
        - constructor; [right; intros a Ha; left; exact Ha|constructor]. }
      split.
      { rewrite MF. unfold GzCloseCalleeSA.freed_postA. split; [destruct d; reflexivity|]. split; [intros; reflexivity|].
        split; intros; assumption. }
      eapply GzSk64ErrStoresA.gzsk_err_zero_cellsA; exact HC'.
    - destruct km as [[pm am] nm]. cbn [LibBlkMapA.ab3_addr fst snd] in AK. subst am.
      pose proof PRE as PRE0. destruct PRE0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
        (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
      pose proof (listed_block LB LBL FK _ (LibBlkMapA.bmapA_In _ _ _ _ LK)) as INm.
      destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ P1 INm) as (MB1 & MB2 & MB3).
      cbn [GzCallA.to_ablockS ABase.ab_addr ABase.ab_size fst snd] in MB1,MB2,MB3.
      assert (I0 : 0 < ABase.AIMG_HI) by (vm_compute; reflexivity).
      assert (MA : 0 < ma < 2^64) by (clear - MB1 MB2 MB3 I0 AHI; lia).
      pose proof (L3 _ _ _ _ _ _ P1 INs) as HB. change (0 <= LibBlkMapA.ab3_addr kS /\ 0 <= LibBlkMapA.ab3_size kS /\
        LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS <= ATOP) in HB.
      assert (Himg : AddrAS.img_hi <= p).
      { rewrite <- Ak. exact (proj1 (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ P1 INs)). }
      assert (RAV : 0 <= AddrAS.f_gzseek64 + 588 < 2^47) by (vm_compute; split; [discriminate|reflexivity]).
      assert (URA : bv_unsigned ret = AddrAS.f_gzseek64 + 588) by (apply unsigned_lit; lia).
      assert (NE : kS <> (pm,ma,nm)).
      { intros E. subst kS. specialize (APART b sm _ EM LK). cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Ak,Sk,APART. lia. }
      pose proof (LibBlkMapA.lremA_perm b _ _ _ P2 LK) as PERM.
      set (LBL' := LibBlkMapA.lremA b (DState.d_blocks d) LBL) in *.
      assert (Iks' : In kS LBL').
      { destruct (Permutation_in kS (Permutation_sym PERM) Ik) as [E|Hin]; [congruence|exact Hin]. }
      pose proof (listed_block LB LBL' FK kS Iks') as INs'.
      pose proof (GzFreeListSA.lb_remove_lremS _ LBL b _ LB FK P2 LK (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ P1)) as ELB.
      cbn [fst] in ELB. fold LBL' in ELB.
      rewrite MF. unfold GzErrorS.gz_msg_free_h. rewrite EF. cbv beta iota.
      apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
        (fun hk => ZHooksS.gh_free hk b) d tt (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
        (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]) st _ _ eq_refl)).
      cbn [ZHooksS.gs_log rev app]. apply GzFreeRouteKitA.implMDA_prefixA.
      eapply (GzSk64ErrWalkA.gzsk_err_to_freeA RNG _ ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 s10 s11 t3 t4 t5 t6
                spe s0o s1o s2o s3o s4o s5o s6o s7o s8o rao F fc m lo p pos g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 Hp HP2 HE MA HC MI ST FR LO LA HI FSTK FIMG AL SZ RV FPA SEP).
      apply ExecF.evtF_done.
      eapply (GzFreeStepSA.gz_free_stepA AI RESV L RNG ret sp gp tp t0 t1 t2 _ _ _ _ _ _ a4 a5 a6 a7 _ _ _ _ _ _ _
                s9 s10 s11 t3 t4 t5 t6 F fc m st d (GzCallA.gz_blocksA LB LBL FK) b pm nm ma nm lo []).
      + exact (LibBlkMapKeepA.bmapA_lookup _ _ _ _ P2 LK).
      + exact P1.
      + exact INm.
      + exact MI.
      + rewrite USP. exact ST.
      + unfold GzCallA.GZA_PAGE in P9. lia.
      + exact (proj2 (proj2 (L1 _ _ _ _ _ _ P6))).
      + exact Y1.
      + reflexivity.
      + exact Y12.
      + rewrite USP, unsigned_lit by lia. lia.
      + rewrite URA. exact (H_ROW L Y13).
      + exact (proj1 P15).
      + rewrite URA. vm_compute. discriminate.
      + rewrite URA. unfold ABase.AFREE_PC. vm_compute. discriminate.
      + exact Y2.
      + intros st' R' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 FPK SOE MI3 ST3 PRES HEAP3.
        cbn [ZHooksD.replayD].
        match goal with |- ImplA.implMDA ?R _ ?s ?Q0 ?ms0 =>
          change (ExecF.evtF psegsAS R (Q0 (tt, ZliftSKitP.zexit
            (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
              (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
            (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) s R) ms0)
        end.
        rewrite GzFreeRouteKitA.zexit_blocksA.
        rewrite (ret_pc_even (AddrAS.f_gzseek64 + 588) ltac:(clear - RAV; lia) ltac:(vm_compute; reflexivity)).
        pose proof PRES as PRES'. rewrite ELB in PRES', HEAP3.
        destruct (after_free L RNG R' _ _ _ _ m m3 kS p (bv_unsigned spe + -80) (bv_unsigned sp) _ _
          P1 HEAP3 INs INs' Ak Sk PRES' USP ltac:(lia) Hp BLK HC eq_refl FR eq_refl) as (HC3 & FR3 & FPA3 & SZ3).
        assert (FS3 : ExecF.rng R' lo (bv_unsigned spe - lo))
          by (eapply AFpZone.rng_fpk; [exact FPK|exact FSTK|apply AFpZone.zapart_atop; exact LA]).
        assert (FI3 : ExecF.rng R' AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo))
          by (eapply AFpZone.rng_fpk; [exact FPK|exact FIMG|apply AFpZone.zapart_img; unfold ABase.AIMG_HI; lia]).
        rewrite USP in ST3.
        eapply (GzSk64ErrWalkA.gzsk_err_from_freeA R' _ ret gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7'
                  s9 s10 s11 t3' t4' t5' t6' spe s0o s1o s2o s3o s4o s5o s6o s7o s8o rao F fc m3 lo p pos g
                  pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hp HP2 HE HC3 MI3 ST3 FR3 LO LA HI FS3 FI3
                  AL SZ3 RV FPA3 SEP).
        intros m' MU WM MI' ST' FR' HC' SZ'. apply ExecF.evtF_done.
        assert (MU' : Frame.munch [(p+120,p+124);(p+128,p+136)] m3 m').
        { exact (GzSk64ErrStoresA.gzsk_err_munchA m3 m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                   pad1 pad2 zr1 zr2 Himg HP2 HC3 HC' MU). }
        unfold GzSk64ErrInlineSA.gzsk_err_inline_postA. cbv beta iota.
        exists ret,t0',t1',t2',(Z_to_bv 64 0),a2',a3',a4',a5',a6',a7',(Z_to_bv 64 (p+128)),
          (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)),t3',t4',t5',t6',F,fc,m',LBL'.
        split; [reflexivity|]. split.
        * unfold GzCloseCalleeSA.cpostA.
          eapply (GzFreeRouteKitA.gz_free_callpostA AI apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
            sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS atraces_okS aresv_okS L1 L2 L3 W_AHEAP W_RAUXV
            W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES K_RAUXV K_SCHED K_SYS K_ERRNO K_RT K_GLOB K_STKSH
            A_TRANS A_MONO A_DROP A_BRIDGE S_BLOCKS D T 0 L RNG R' m m m3 m' st st' d LB LBL FK ret sp tp fc lo B
            _ [] [(p+120,p+124);(p+128,p+136)] b pm ma nm ltac:(unfold ABase.AFREE_STACK; lia) PRE LK).
          -- intros a Ha. right; right. exists b. split; [exact EF|]. exists b,(pm,ma,nm).
             split; [left; reflexivity|]. split; [exact LK|exact Ha].
          -- apply Frame.munch_refl.
          -- apply Frame.wmono_refl.
          -- constructor.
          -- constructor.
          -- exact P1.
          -- exact FPK.
          -- rewrite Z.sub_0_r. exact PRES.
          -- exact HEAP3.
          -- exact MU'.
          -- exact WM.
          -- unfold GzCallA.gz_wr_okA. constructor; [right; exists kS; cbn [fst snd]; split; [exact INs'|lia]|].
             constructor; [right; exists kS; cbn [fst snd]; split; [exact INs'|lia]|constructor].
          -- constructor; [right; intros a Ha; left; exact Ha|].
             constructor; [right; intros a Ha; right; left; exact Ha|constructor].
          -- exact MI'.
          -- rewrite USP. exact ST'.
        * split; [exact (freed_one d LBL b _ P2 P3 LK)|].
          eapply GzSk64ErrStoresA.gzsk_err_zero_cellsA; exact HC'.
  Qed.
End Inline.
