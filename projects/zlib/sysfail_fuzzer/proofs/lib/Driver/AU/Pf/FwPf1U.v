(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzWriteRun GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzFlushPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzSeekSAU GzFlushSpecAU ZliftSKitA GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzFlushWalkSAU.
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



Lemma gzf_cellsA : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
  /\ rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 (gz_again g))]
  /\ rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))]
  /\ rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 4 1 Hc) as K4.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 14 1 Hc) as K14.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 22 1 Hc) as K22.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 23 1 Hc) as K23.
  split; [exact K4|]. split; [exact K14|]. split; [exact K22 | exact K23].
Qed.

 
Lemma gzf_refuse_runA : forall garb g flush (d : DSA),
  (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) = true ->
  GzFlushM.gzflush_m (ZHooksS.hooksS garb) g flush (ZHooksS.gs0 d)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((GzWrite_m.ZW_STREAM_ERROR, g), ZHooksS.gs0 d).
Proof.
  intros garb g flush d B. unfold GzFlushM.gzflush_m. rewrite B. reflexivity.
Qed.

Section FwPf1U.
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
  Variable LOCPS : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZFLUSH_STACK_SA : Z.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation whinvA := (GzCallAU.gz_whinvA psegsAUS).
  #[local] Abbreviation postK := (@GzFlushSpecAU.gzflush_postSAK rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                                    errno_addrA sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep).

   
  Hypothesis DFIT0 : 48 <= GZFLUSH_STACK_SA.
   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.

   
  Lemma gzf_entryA : forall L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 48 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - GZFLUSH_STACK_SA
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
    /\ (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    eapply GzEntryKitAU.gz_entryA with (D := GZFLUSH_STACK_SA) (K := 48); try eassumption; lia.
  Qed.

   
  Lemma gzf_callpost_stkA : forall L RNG m m' st d LB LBL FK ra sp tp fc lo B (X : Z -> Prop),
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    chg lo (bv_unsigned sp) m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    call_postA GZFLUSH_STACK_SA sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.
  Proof.
    intros L RNG m m' st d LB LBL FK ra sp tp fc lo B X Hpre CHG MI' ST'.
    eapply GzDpostSeqAU.gz_call_post_frameA; eassumption.
  Qed.

   
  Lemma gzf_whinv_chgA : forall (m m' : mem) (Lm : N -> option ablk3) p g lo sp,
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> chg lo sp m m' ->
    whinvA m Lm p g -> whinvA m' Lm p g.
  Proof.
    intros m m' Lm p g lo sp P0 P1 LOA (WM & EQ) (W & HS).
    split; [exact W|]. intros SZ. destruct (HS SZ) as (b & s & k & Hin & Hk & HC).
    exists b, s, k. split; [exact Hin|]. split; [exact Hk|].
    apply (GzLeafKeepAU.rw_cells_agree_wkA m m' (p + 136) _ HC).
    - intros a Ha HW. exact (WM (wa a) HW).
    - intros a Ha. cbn in Ha. pose proof (@ATOP_hi rc) as AHI.
      apply EQ. rewrite wa_unsigned by lia. lia.
  Qed.

   
   
   
  Lemma gzflush_refuse_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (flush lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ whinvA m (bmapA (DState.d_blocks d) LBL) p g) ->
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) = true ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzFlushM.gzflush_m hk g flush) d) st
      (postK GZFLUSH_STACK_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzflush) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g flush lo B Ha0 Hp Hrep HIH HRH HWH Hpre BAD.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _
             (GzWrite_m.ZW_STREAM_ERROR, g) d st); [exact (gzf_refuse_runA ZHooksD.G0 g flush d BAD)|].
    destruct (gzf_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (MS32 : - 2 ^ 31 <= gz_mode g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (ES32 : - 2 ^ 31 <= gz_err g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (AS32 : - 2 ^ 31 <= gz_again g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    destruct (gzf_cellsA m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CM & CA & _ & CE).
    assert (NB : gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0)).
    { apply Bool.orb_true_iff in BAD. destruct BAD as [B1 | B1].
      - left. apply Bool.negb_true_iff in B1. apply Z.eqb_neq in B1. exact B1.
      - right. apply Bool.andb_true_iff in B1. destruct B1 as [B1 B2].
        apply Bool.negb_true_iff in B1. apply Z.eqb_neq in B1. apply Z.eqb_eq in B2.
        unfold Z_OK in B1. split; [exact B1 | exact B2]. }
    eapply (GzFlushWalkSAU.gzf_refuseA RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p (gz_mode g) (gz_err g) (gz_again g)
              Ea0 Hp ltac:(lia) MS32 ES32 AS32 NB CM CA CE MI ST LO48 LOA FSTK FIMG SB BLK FPA SEP).
    intros a2' a3' a4' m' MU WM MI' ST'. apply ExecF.evtF_done.
    assert (CHG : chg lo (bv_unsigned sp) m m')
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m' lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    unfold GzFlushSpecAU.gzflush_postSAK.
    exists t0, t1, t2, a1, a2', a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (gzf_callpost_stkA L RNG m m' st d LB LBL FK ra sp tp fc lo B _ Hpre CHG MI' ST')|].
    split; [intros x e Hx; left; exact Hx|].
    split; [intros x e k Hx _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|].
    split.
    { destruct CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    split; [exact HIH|]. split; [exact HRH|].
    intros MW. destruct (HWH MW) as (HV & WI). split; [exact HV|].
    exact (gzf_whinv_chgA m m' _ p g lo (bv_unsigned sp) HP0 HPB LOA CHG WI).
  Qed.
End FwPf1U.
