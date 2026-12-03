(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzReadSA GzRdOpsSA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).

 
Lemma magree_of_chgA : forall (m m' : mem) lo sp, chg lo sp m m' ->
  DrvAgree.magree psegsAS (fun a => a < lo \/ sp <= a) m m'.
Proof.
  intros m m' lo sp (WM & EQ) a Ha Hp. split; [apply EQ; rewrite wa_unsigned by lia; lia | apply WM].
Qed.

 
Lemma nshz_leA : forall a n n', 0 <= a -> 0 < n <= n' -> Z.of_nat (nshz a n) <= Z.of_nat (nshz a n').
Proof.
  intros a n n' Ha Hn. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Section NrSA.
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
  Variables GZFREAD_DEPTH_SA GZUNGETC_DEPTH_SA : Z.

  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzReadSA.repA gz_defrep gz_infrep).
  #[local] Abbreviation gz_whinvA := (GzCallA.gz_whinvA psegsAS).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
  Hypothesis HDF : 64 <= GZFREAD_DEPTH_SA.
  Hypothesis HDU : 192 <= GZUNGETC_DEPTH_SA.
   
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
   
  Hypothesis L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
   
  Hypothesis L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
   
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
   
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
   
  Hypothesis L5 : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
   
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
  

  Hypothesis FDH : GzStateA.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzStateA.GZA_INFREP_HEAP_FRAME gz_infrep.
  Lemma L7 : forall m m' (Lm : N -> option ablk3) p g LBs lo sp, repA m Lm p g ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs -> 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    ATOP <= lo -> chg lo sp m m' -> repA m' Lm p g.
  Proof.
    intros m m' Lm p g LBs lo sp Hrep HIH HB HA (WM & EQ).
    exact (GzStateA.gzrepA_stk_chg gz_defrep gz_infrep m m' Lm p g LBs lo sp FDH FIH Hrep HIH HB HA WM EQ).
  Qed.

   
  Lemma atop_geoA : HIGHMEM_LO <= ATOP + 4096 /\ AddrAS.img_hi <= ATOP + 4096.
  Proof. pose proof (@ATOP_lo rc) as H. unfold HIGHMEM_LO. split; lia. Qed.

   
  Lemma nr_entryA : forall (D TICKS K : Z) L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    0 <= K <= D ->
    call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
    /\ GzRdOpsNrLeafPfA.nrl_geoA K (bv_unsigned sp) lo /\ GzRdOpsNrLeafPfA.nrl_fpA RNG K (bv_unsigned sp)
    /\ (p + 248 <= bv_unsigned sp - K \/ bv_unsigned sp <= p)
    /\ (p = 0 \/ (shbase_ok psegsAS m /\ gz_fpA RNG p))
    /\ (0 <= p /\ p + 248 <= ATOP) /\ ATOP <= lo /\ lo <= bv_unsigned sp - D
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros D TICKS K L RNG m st d LB LBL FK ra sp tp fc lo B p g HK Hpre Hrep HIH.
    destruct atop_geoA as (HH & HI).
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & ST & LD).
    destruct P15 as (F1 & F2 & F3 & F4).
    unfold GzCallA.GZA_PAGE in P9.
    assert (HB : forall k, In k (LB ++ LBL) ->
              0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (L3 _ _ _ _ _ _ P1 INB). }
    unfold GzReadSA.repA, GzStateA.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin).
    rewrite Hk in Hk0. injection Hk0 as <-.
    assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
    destruct (HB k Hin) as (B0 & BS0 & B1).
    destruct (L4 _ _ _ _ _ k P1 INB) as (R1 & R2).
    rewrite Hka in R1, R2, B0, B1.
    pose proof (nshz_leA p 248 (LibBlkMapA.ab3_size k) B0 ltac:(lia)) as NL.
    apply (fun H => ExecF.rng_sub RNG p (LibBlkMapA.ab3_size k) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    split; [exact P10|]. split; [exact ST|].
    split; [unfold GzRdOpsNrLeafPfA.nrl_geoA; repeat split; lia|].
    split; [split; [exact F3 | apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo)); [exact F1 | lia | lia]]|].
    split; [left; lia|].
    split; [right; exact (conj (L6 m P11) (conj R1 R2))|].
    split; [lia|]. split; [lia|]. split; [exact LD | exact HB].
  Qed.

   
  Lemma nr_callpostA : forall (D TICKS : Z) L RNG m m' st d LB LBL FK ra sp tp fc lo B (X : Z -> Prop),
    call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    chg lo (bv_unsigned sp) m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.
  Proof.
    intros D TICKS L RNG m m' st d LB LBL FK ra sp tp fc lo B X Hpre CHG MI' ST'.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    pose proof (HPF D TICKS L RNG m m' st d LB LBL FK ra sp tp fc lo B Hpre LD MI' CHG) as Hpre'.
    destruct Hpre' as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16) _].
    unfold GzCallA.GZA_PAGE in P9.
    unfold GzCallA.gz_call_postA, GzCallA.gz_xpostA, GzCallA.gz_dpostA.
    split; [| split; [exact X4 | split; [exact P3 | exact X11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact Q4|]. split; [exact Q1|]. split; [exact P2|].
    split; [apply (L5 _ lo (bv_unsigned sp) _ m m'); [lia | intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb))) | exact CHG]|].
    split; [exact (proj1 (L1 _ _ _ _ _ _ Q6))|].
    split; [exact (L2 _ _ _ _ _ Q7)|].
    split; [exact Q8|].
    split; [exact (fun k Hk => or_introl Hk)|].
    split; [exact Q11|]. split; [exact Q12|]. split; [exact Q13 | exact Q14].
  Qed.

   
  Lemma nr_reppostA : forall (m m' : mem) (Lm : N -> option ablk3) p g LBs lo sp,
    repA m Lm p g -> GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs -> 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> chg lo sp m m' ->
    repA m' Lm p g /\ (gz_whinvA m Lm p g -> gz_whinvA m' Lm p g).
  Proof.
    intros m m' Lm p g LBs lo sp Hrep HIH HB Hp HPB HA CHG.
    split; [exact (L7 m m' Lm p g LBs lo sp Hrep HIH HB HA CHG)|].
    intros (HWK & HIN136). split; [exact HWK|]. intros HSZ.
    destruct (HIN136 HSZ) as (b & s & k0 & Hin & Hk & Hcell).
    exists b, s, k0. split; [exact Hin|]. split; [exact Hk|].
    apply (DrvAgree.rw_cells_magree psegsAS _ m m' _ _ (magree_of_chgA m m' lo sp CHG) Hcell).
    unfold GzStateP.c8. cbn [cells_size csize]. intros a Ha. cbn in Ha. lia.
  Qed.

   
  Theorem gzfread_nr_specSA :
    @GzRdOpsSA.gzfread_nr_stmtSA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFREAD_DEPTH_SA.
  Proof.
    intros p g b size nitems. unfold GzReadSA.rdo_contractA.
    intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    destruct Hargs as (_ & _ & _ & Ha3).
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, [], g) d st).
    { unfold GzRdOpsM.gzfread_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    destruct (nr_entryA GZFREAD_DEPTH_SA 0 64 L RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) Hpre Hrep HIH)
      as (MI & ST & GEO & FP & APART & PRE & (HP0 & HPB) & HA & LD & HB).
    eapply ExecF.evtF_mono.
    all: try exact (GzRdOpsNrLeafPfA.gzfread_nr_walkA gz_defrep gz_infrep ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
                      a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m _ p g RNG lo Ha3 Hm Hrep MI ST GEO FP APART PRE).
    intros ms' (a4' & a5' & a6' & m' & -> & EQ & MI' & ST' & WM).
    assert (CHG : chg lo (bv_unsigned sp) m m') by (split; [exact WM | intros x Hx; apply EQ; lia]).
    exists t0, t1, t2, a1, a2, a3, a4', a5', a6', a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (nr_callpostA GZFREAD_DEPTH_SA 0 L RNG m m' st d LB LBL FK ra sp tp fc lo B _ Hpre CHG MI' ST')|].
    unfold GzRdOpsSA.rdo_nrpostA. split; [reflexivity|]. split; [reflexivity|].
    exact (nr_reppostA m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) Hrep HIH HB HP0 HPB HA CHG).
  Qed.

   
  Theorem gzungetc_nr_specSA :
    @GzRdOpsSA.gzungetc_nr_stmtSA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZUNGETC_DEPTH_SA.
  Proof.
    intros p g c Hc32. unfold GzReadSA.rdo_contractA.
    intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    destruct Hargs as (_ & Ha1).
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (-1, g) d st).
    { unfold GzRdOpsM.gzungetc_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    destruct (nr_entryA GZUNGETC_DEPTH_SA 0 192 L RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) Hpre Hrep HIH)
      as (MI & ST & GEO & FP & APART & PRE & (HP0 & HPB) & HA & LD & HB).
    eapply ExecF.evtF_mono.
    all: try exact (GzRdOpsNrLeafPfA.gzungetc_nr_walkA gz_defrep gz_infrep ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
                      a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m _ p g RNG lo Ha1 Hm Hrep MI ST GEO FP APART PRE).
    intros ms' (a1' & m' & -> & EQ & MI' & ST' & WM).
    assert (CHG : chg lo (bv_unsigned sp) m m') by (split; [exact WM | intros x Hx; apply EQ; lia]).
    exists t0, t1, t2, a1', a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (nr_callpostA GZUNGETC_DEPTH_SA 0 L RNG m m' st d LB LBL FK ra sp tp fc lo B _ Hpre CHG MI' ST')|].
    unfold GzRdOpsSA.rdo_nrpostA. split; [reflexivity|]. split; [reflexivity|].
    exact (nr_reppostA m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) Hrep HIH HB HP0 HPB HA CHG).
  Qed.
End NrSA.
