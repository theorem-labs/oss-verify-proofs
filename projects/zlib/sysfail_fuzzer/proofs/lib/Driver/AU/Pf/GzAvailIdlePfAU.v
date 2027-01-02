(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzSeekM GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzReadSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsNrPfAU GzAvailLeafPfAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).

Section AvailIdleSAU.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZAVAIL_DEPTH_SAU : Z.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

   
  Hypothesis HDA : 80 <= GZAVAIL_DEPTH_SAU.
   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis FDH : GzStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.

  #[local] Abbreviation nr_callpost :=
    (GzRdOpsNrPfAU.nr_callpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
       sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 L2 L3 L5).
  #[local] Abbreviation nr_reppost := (GzRdOpsNrPfAU.nr_reppostA gz_defrep gz_infrep FDH FIH).

   
  Lemma fr_entryA : forall (D TICKS K : Z) L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    0 <= K <= D ->
    call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ GzRdOpsNrLeafPfAU.nrl_geoA K (bv_unsigned sp) lo /\ GzRdOpsNrLeafPfAU.nrl_fpA RNG K (bv_unsigned sp)
    /\ (p + 248 <= bv_unsigned sp - K \/ bv_unsigned sp <= p)
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
    /\ (0 <= p /\ p + 248 <= ATOP) /\ ATOP <= lo /\ lo <= bv_unsigned sp - D
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros D TICKS K L RNG m st d LB LBL FK ra sp tp fc lo B p g HK Hpre Hrep HIH.
    destruct (@GzRdOpsNrPfAU.atop_geoA rc) as (HH & HI).
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & ST & LD).
    destruct P15 as (F1 & F2 & F3 & F4).
    unfold GzCallAU.GZA_PAGE in P9.
    assert (HB : forall k, In k (LB ++ LBL) ->
              0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (L3 _ _ _ _ _ _ P1 INB). }
    unfold GzReadSAU.repA, GzStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin).
    rewrite Hk in Hk0. injection Hk0 as <-.
    assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
    destruct (HB k Hin) as (B0 & BS0 & B1).
    destruct (L4 _ _ _ _ _ k P1 INB) as (R1 & R2).
    rewrite Hka in R1, R2, B0, B1.
    pose proof (GzRdOpsNrPfAU.nshz_leA p 248 (LibBlkMapA.ab3_size k) B0 ltac:(lia)) as NL.
    apply (fun H => ExecF.rng_sub RNG p (LibBlkMapA.ab3_size k) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    split; [exact P10|]. split; [exact ST|].
    split; [unfold GzRdOpsNrLeafPfAU.nrl_geoA; repeat split; lia|].
    split; [split; [exact F3 | apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo)); [exact F1 | lia | lia]]|].
    split; [left; lia|].
    split; [exact (L6 m P11)|]. split; [exact (conj R1 R2)|].
    split; [lia|]. split; [lia|]. split; [exact LD | exact HB].
  Qed.

   
  Lemma gzrepA_avail_cellsA : forall m L p g, repA m L p g -> gz_mode g = GZ_READ ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
    /\ rw_cells psegsAUS m (p + 88) [C4 (Z_to_bv 64 (gz_eof g))] /\ gz_blkA m p.
  Proof.
    intros m L p g Hrep HM. unfold GzReadSAU.repA, GzStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & BK).
    unfold gz_cells, gz_rd in CL. rewrite HM, Z.eqb_refl in CL. cbn [pick negb] in CL.
    assert (CE : rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]).
    { pose proof CL as C1.
      match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
        apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 23 cs) (skipn 23 cs))) in C1 end.
      destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize c4 c8] in C1.
      match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 120) in C1 by lia end.
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))] _)) in C1.
      exact (proj1 C1). }
    assert (CF : rw_cells psegsAUS m (p + 88) [C4 (Z_to_bv 64 (gz_eof g))]).
    { pose proof CL as C1.
      match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
        apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 16 cs) (skipn 16 cs))) in C1 end.
      destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize c4 c8] in C1.
      match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 88) in C1 by lia end.
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 88) [C4 (Z_to_bv 64 (gz_eof g))] _)) in C1.
      exact (proj1 C1). }
    exact (conj CE (conj CF BK)).
  Qed.

   
  Theorem gz_avail_idle_specSAU : forall p g a1 a2,
    (gz_err g <> Z_OK /\ gz_err g <> GzSeekM.Z_BUF_ERROR) \/ gz_eof g <> 0 ->
    GzReadSAU.rd_contractA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
      RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep
      GZAVAIL_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) fst p g a1 a2
      (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ 0 < gz_size g) (fun _ _ tp => errno_addrA tp mod 4 = 0) GzReadP.no_buf
      (GzReadSAU.rd_hpostA gz_defrep gz_infrep snd p).
  Proof.
    intros p g a1 a2 COND. unfold GzReadSAU.rd_contractA, GzReadSAU.rdo_contractA.
    intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep HIH (Hp0 & HRH & HSZ) _ _.
    destruct Hargs as (Ha0 & _ & _).
    pose proof HRH as (HM & _ & _ & _ & _ & _ & _ & _ & _ & HEOF & _ & _ & _ & _ & _ & _ & _ & HERR & _).
    destruct (gzrepA_avail_cellsA m _ p g Hrep HM) as (CE & CF & BK).
    assert (ER : -2 ^ 31 <= gz_err g < 2 ^ 31).
    { pose proof HERR as HE. cbn [In] in HE.
      repeat (destruct HE as [E | HE]; [rewrite <- E; cbv; split; [discriminate | reflexivity] |]).
      contradiction. }
    assert (EF : 0 <= gz_eof g < 2 ^ 31) by lia.
    destruct (fr_entryA GZAVAIL_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S 80 L RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    pose proof (conj Ha0 (conj ER (conj EF (conj CE (conj CF (conj BK (conj MI (conj ST (conj GEO (conj FP
                 (conj APART (conj SB FB)))))))))))) as PREA.
    destruct (Z.eq_dec (gz_err g) Z_OK) as [EOK | ENOK].
    -  
      assert (EN : gz_eof g <> 0) by (destruct COND as [(C1 & _) | C2]; [contradiction | exact C2]).
      apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
      { unfold GzReadM.gz_avail_m. rewrite EOK. cbn [Z.eqb orb negb].
        destruct (Z.eqb_spec (gz_eof g) 0) as [E | E]; [contradiction | reflexivity]. }
      unfold Z_OK in EOK. rewrite EOK in PREA.
      eapply ExecF.evtF_mono.
      all: try exact (GzAvailLeafPfAU.gz_avail_eof0_walkAU ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5
                        s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p (gz_eof g) RNG lo PREA EN).
      intros ms' (b1 & b2 & m' & -> & EQ & MI' & ST' & WM).
      assert (CHG : chg lo (bv_unsigned sp) m m') by (split; [exact WM | intros x Hx; apply EQ; lia]).
      exists t0, t1, t2, b1, b2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
      split; [reflexivity|].
      split; [exact (nr_callpost GZAVAIL_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S L RNG m m' st d LB LBL FK ra sp tp fc lo B _
                       Hpre CHG MI' ST')|].
      unfold GzReadSAU.rd_hpostA. cbn [snd].
      exact (conj (proj1 (nr_reppost m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) Hrep HIH HB HP0 HPB HA CHG)) HRH).
    - destruct (Z.eq_dec (gz_err g) GzSeekM.Z_BUF_ERROR) as [EBUF | ENBUF].
      +  
        assert (EN : gz_eof g <> 0) by (destruct COND as [(_ & C1) | C2]; [contradiction | exact C2]).
        apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
        { unfold GzReadM.gz_avail_m. rewrite EBUF. cbn [Z.eqb orb negb].
          destruct (Z.eqb_spec (gz_eof g) 0) as [E | E]; [contradiction | reflexivity]. }
        unfold GzSeekM.Z_BUF_ERROR in EBUF. rewrite EBUF in PREA.
        eapply ExecF.evtF_mono.
        all: try exact (GzAvailLeafPfAU.gz_avail_eof5_walkAU ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4
                          s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p (gz_eof g) RNG lo PREA EN).
        intros ms' (b1 & b2 & m' & -> & EQ & MI' & ST' & WM).
        assert (CHG : chg lo (bv_unsigned sp) m m') by (split; [exact WM | intros x Hx; apply EQ; lia]).
        exists t0, t1, t2, b1, b2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
        split; [reflexivity|].
        split; [exact (nr_callpost GZAVAIL_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S L RNG m m' st d LB LBL FK ra sp tp fc lo B _
                         Hpre CHG MI' ST')|].
        unfold GzReadSAU.rd_hpostA. cbn [snd].
        exact (conj (proj1 (nr_reppost m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) Hrep HIH HB HP0 HPB HA CHG)) HRH).
      +  
        apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (-1, g) d st).
        { unfold GzReadM.gz_avail_m. cbv beta.
          match goal with |- (if ?c then _ else _) _ = _ => replace c with true end; [reflexivity|].
          symmetry. apply negb_true_iff, orb_false_iff. split; apply Z.eqb_neq; [exact ENOK | exact ENBUF]. }
        unfold Z_OK in ENOK. unfold GzSeekM.Z_BUF_ERROR in ENBUF.
        eapply ExecF.evtF_mono.
        all: try exact (GzAvailLeafPfAU.gz_avail_err_walkAU ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4
                          s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p (gz_err g) (gz_eof g) RNG lo PREA ENOK ENBUF).
        intros ms' (b1 & b2 & m' & -> & EQ & MI' & ST' & WM).
        assert (CHG : chg lo (bv_unsigned sp) m m') by (split; [exact WM | intros x Hx; apply EQ; lia]).
        exists t0, t1, t2, b1, b2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
        split; [reflexivity|].
        split; [exact (nr_callpost GZAVAIL_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S L RNG m m' st d LB LBL FK ra sp tp fc lo B _
                         Hpre CHG MI' ST')|].
        unfold GzReadSAU.rd_hpostA. cbn [snd].
        exact (conj (proj1 (nr_reppost m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) Hrep HIH HB HP0 HPB HA CHG)) HRH).
  Qed.
End AvailIdleSAU.
