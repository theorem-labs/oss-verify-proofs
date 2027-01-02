(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU GzOpenSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrNullAU GzErrorWalkSAU GzErrorNullKitSAU GzErrorCellsSAU.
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

 
Lemma gea_wz_signedA : forall x : word, Z_to_bv 64 (bv_signed x) = x.
Proof.
  intros x. apply bv_eq. rewrite unsigned_lit_wrap, zb_signed.
  pose proof (bv_unsigned_in_range 64 x) as Hr. unfold bv_modulus in Hr. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Hr.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)).
  - apply Z.mod_small. lia.
  - replace (bv_unsigned x - 2^64) with (bv_unsigned x + (-1) * 2^64) by lia. rewrite Z.mod_add by lia.
    apply Z.mod_small. lia.
Qed.

 
Lemma gecn_in_heap_appA : forall (Lm : N -> option ablk3) g (LB LBL : list ablk3),
  GzStateBlkA.gz_in_heapA Lm g LBL -> GzStateBlkA.gz_in_heapA Lm g (LB ++ LBL).
Proof.
  intros Lm g LB LBL (H1 & H2 & H3). split; [exact H1|]. split; [| exact H3].
  intros b Hb. destruct (H2 b Hb) as (k & Hk & Hin). exists k. split; [exact Hk | apply in_or_app; right; exact Hin].
Qed.

Section GzErrorCaseNullWalkSA.
  Context {rc : runConstT}.

   
  

   
  Lemma gea_null_routeA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p err : Z) (w120 : word),
    a0 = Z_to_bv 64 p -> a1 = Z_to_bv 64 err -> 0 < p -> p + 248 <= 2 ^ 64 -> - 2 ^ 31 <= err < 2 ^ 31 ->
    (err = -4 \/ bv_unsigned a2 = 0) ->
    rw_cells psegsAUS m (p + 120) [C4 w120] -> rw_cells psegsAUS m (p + 128) [C8 (Z_to_bv 64 0)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall m' : mem,
       munch [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)] m m' -> wmono psegsAUS m m' ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' (p + 120) [C4 (Z_to_bv 64 err)] -> rw_cells psegsAUS m' (p + 128) [C8 (Z_to_bv 64 0)] ->
       ExecF.evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 (-4)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until w120. intros Ha0 Ha1 Hp Hp2 ER HC C120 C128 MI ST LO LOA SPHI FSTK FIMG SB BLK FPA SEP K.
    subst a1. pose proof BLK as (AL & _ & RV).
    apply (GzErrorWalkSAU.gea_entry_nomsgA RNG Q ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 err) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p Ha0 Hp Hp2 C128 MI ST LO LOA FSTK FIMG SB BLK FPA
             SEP).
    intros m1 j8 MU1 WM1 MI1 ST1 FR1 C128a SZ1.
    assert (C120a : rw_cells psegsAUS m1 (p + 120) [C4 w120]).
    { eapply rw_cells_transport; [exact C120 | exact MU1 | exact WM1 |].
      cbn [disjoint_from]. split; [| exact I]. cbn. lia. }
    assert (BLK1 : gz_blkA m1 p).
    { split; [exact AL|]. split; [| exact RV]. unfold shz0. rewrite (nshz_248 p ltac:(lia) AL). unfold shadow_of.
      exact SZ1. }
    apply (GzErrorWalkSAU.gea_set_retA RNG Q ra sp gp tp t0 t1 t2 a2 a0 (Z_to_bv 64 0) a3 a4 a5 a6 a7
             (Z_to_bv 64 (p + 128)) s3 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             ra s0 s1 s2 s3 s4 s5 s6 s7 j8 F fc m1 lo p err w120
             Hp Hp2 ER HC MI1 ST1 FR1 LO LOA SPHI FSTK C120a BLK1 FPA SEP).
    intros m2 MU2 WM2 MI2 ST2 C120b _.
    assert (S1 : sub_fp [(bv_unsigned sp - 80, bv_unsigned sp)]
                        [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)])
      by (intros x Hx; cbn [outside] in *; tauto).
    assert (S2 : sub_fp [(p + 120, p + 124)] [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)])
      by (intros x Hx; cbn [outside] in *; tauto).
    apply (K m2).
    - exact (munch_trans _ _ _ _ (munch_weaken _ _ _ _ S1 MU1) (munch_weaken _ _ _ _ S2 MU2)).
    - exact (wmono_trans _ _ _ _ WM1 WM2).
    - exact MI2.
    - exact ST2.
    - exact C120b.
    - eapply rw_cells_transport; [exact C128a | exact MU2 | exact WM2 |].
      cbn [disjoint_from]. split; [| exact I]. cbn. lia.
  Qed.
End GzErrorCaseNullWalkSA.

Section GzErrorCaseNullSAU.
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
  Variables (FREE_DEPTH_SA GZERROR_DEPTH_SA : Z).

  #[local] Abbreviation cpreS :=
    (@GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
       atraces_okS aresv_okS).
  #[local] Abbreviation postD :=
    (@GzOpenSAU.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_SA).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
   
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis HDEPTH : 80 + FREE_DEPTH_SA <= GZERROR_DEPTH_SA.
  Hypothesis HFDEPTH : 0 < FREE_DEPTH_SA.

  Lemma gecn_FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Proof. exact (GzLeafKeepAU.gz_defrep_frame_of_keepA gz_defrep FDK). Qed.
  Lemma gecn_FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  Proof. exact (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK). Qed.

   
  Lemma gecn_keepA : forall (m m' : mem) (Lm : N -> option ablk3) p g (LBs : list ablk3) lo sp,
    munch [(sp - 80, sp); (p + 120, p + 124)] m m' ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> lo <= sp - 80 ->
    GzLeafRebuildAU.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m' Lm p g LBs lo sp MU HIH HB Hap RV HP0 HPB LOA LO80.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (OWN : forall b k a, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              0 <= a < ATOP /\ (a < p \/ p + 248 <= a)).
    { intros b k a Hb Hk Hr.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). pose proof (Hap b k Hb Hk). lia. }
    assert (OWN0 : forall b k, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              0 <= LibBlkMapA.ab3_addr k <= ATOP).
    { intros b k Hb Hk.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). lia. }
     
    assert (SH : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. apply MU. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite wa_unsigned by (Z.div_mod_to_equations; lia).
      unfold amem_rng, SHB, HIGHMEM_LO in RV.
      cbn [outside]. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [| split].
    - intros a [Hp|(b & k & Hb & Hk & Hr)] Hw.
      + apply MU. rewrite wa_unsigned by lia. unfold GzStateP.gz_state_w in Hw.
        cbn [outside]. repeat split; try exact I; lia.
      + destruct (OWN b k a Hb Hk Hr) as (R1 & R2). apply MU. rewrite wa_unsigned by lia.
        cbn [outside]. repeat split; try exact I; lia.
    - intros a [Hp|(b & k & Hb & Hk & Hr)]; apply SH; [lia|].
      destruct (OWN b k a Hb Hk Hr) as (R1 & R2). lia.
    - intros b k Hb Hk. apply SH. exact (OWN0 b k Hb Hk).
  Qed.

   
   
   
  Lemma gecn_routeA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (lo B : Z),
      gz_msg g = GzNoMsg -> (msg = None \/ err = Z_MEM_ERROR) -> (msg = None -> bv_unsigned a2 = 0) ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
      cpreS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err msg d) st
        (postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g
           (bmapA (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p g err msg lo B Em Hc Hq Ha0 Hp Ha1 Herr Hrep HIH Hpre.
    unfold GzOpenSAU.gz_error_zA.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _
             (GzErrorNullKitSAU.gzerr_nullA g err) d st);
      [exact (GzErrorNullKitSAU.gzerr_null_runA ZHooksD.G0 g err msg d Em Hc)|].
    pose proof Hpre as Hpre0. unfold GzOpenSAU.cpreA in Hpre0.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc0 & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    assert (Ema : ma = 0).
    { destruct Hrest as (_ & _ & _ & Hmsg & _). unfold GzLeafStateAU.msg_okA in Hmsg. rewrite Em in Hmsg. exact Hmsg. }
    subst ma.
    pose proof Hs as (ks & Hks & Hka & Hkz).
    assert (INS : In ks LBL).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
      rewrite Hks in Hk0. injection Hk0 as <-. exact Hin0. }
    destruct (GzErrNullAU.gze_entryAU AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS FREE_DEPTH_SA GZERROR_DEPTH_SA L1 L3 L4 L6 HDEPTH HFDEPTH
                L RNG m st d LB LBL FK ra sp tp fc lo B p ks Hpre0 INS Hka Hkz)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    assert (S47 : bv_unsigned sp <= 2 ^ 47).
    { pose proof Hpre0 as Q0.
      destruct Q0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
      destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & _).
      unfold GzCallAU.GZA_PAGE in P9. lia. }
    pose proof (@ATOP_hi rc) as AHI.
    assert (ER : - 2 ^ 31 <= err < 2 ^ 31) by (unfold gz_s32 in Herr; lia).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : a1 = Z_to_bv 64 err) by (rewrite <- Ha1; symmetry; apply gea_wz_signedA).
    assert (HC : err = -4 \/ bv_unsigned a2 = 0).
    { destruct Hc as [E|E]; [right; exact (Hq E) | left; rewrite E; reflexivity]. }
    destruct (GzErrorCellsSAU.ge_cells_split psegsAUS m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                Hc0 LL1 LL2) as (K0 & K1 & K2 & K3 & K4 & K5 & K6).
    eapply (gea_null_routeA RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m lo p err (Z_to_bv 64 (gz_err g)) Ea0 Ea1 Hp ltac:(lia) ER HC K3 K5 MI ST LO80 LOA S47
              FSTK FIMG SB BLK FPA SEP).
    intros m' MU WM MI' ST' C120' C128'. apply ExecF.evtF_done.
     
    set (cs := GzStateP.gz_cells g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
    assert (SZ0 : Z.of_nat (cells_size (firstn 6 cs)) = 32) by (subst cs; reflexivity).
    assert (SZ2 : Z.of_nat (cells_size (firstn 16 (skipn 7 cs))) = 80) by (subst cs; reflexivity).
    assert (SZ6 : Z.of_nat (cells_size (skipn 26 cs)) = 112) by (subst cs; reflexivity).
    assert (T0 : rw_cells psegsAUS m' p (firstn 6 cs)).
    { eapply rw_cells_transport; [exact K0 | exact MU | exact WM |]. rewrite SZ0. cbn [disjoint_from].
      repeat split; try exact I; lia. }
    assert (T1 : rw_cells psegsAUS m' (p + 32) [C8 (Z_to_bv 64 pa)]).
    { eapply rw_cells_transport; [exact K1 | exact MU | exact WM |]. cbn [disjoint_from].
      repeat split; try exact I; cbn; lia. }
    assert (T2 : rw_cells psegsAUS m' (p + 40) (firstn 16 (skipn 7 cs))).
    { eapply rw_cells_transport; [exact K2 | exact MU | exact WM |]. rewrite SZ2. cbn [disjoint_from].
      repeat split; try exact I; lia. }
    assert (T4 : rw_cells psegsAUS m' (p + 124) [CB 4 pad2]).
    { eapply rw_cells_transport; [exact K4 | exact MU | exact WM |]. cbn [disjoint_from].
      repeat split; try exact I; cbn; lia. }
    assert (T6 : rw_cells psegsAUS m' (p + 136) (skipn 26 cs)).
    { eapply rw_cells_transport; [exact K6 | exact MU | exact WM |]. rewrite SZ6. cbn [disjoint_from].
      repeat split; try exact I; lia. }
    assert (CN : rw_cells psegsAUS m' p
                   (GzStateP.gz_cells (GzErrorNullKitSAU.gzerr_nullA g err) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1
                      pad2 zr1 zr2)).
    { subst cs.
      exact (GzErrorCellsSAU.ge_cells_join psegsAUS m' p g (GzErrorNullKitSAU.gzerr_nullA g err) pa 0 0 ia oa nx st0 jk hw
               ef rs fn ni no ao pad1 pad2 zr1 zr2
               (GzErrorCellsSAU.ge_cells_errmsg g err GzNoMsg pa 0 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
               LL1 T0 T1 T2 C120' T4 C128' T6). }
    assert (KP : GzLeafRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m m').
    { pose proof BLK as (_ & _ & RV).
      apply (gecn_keepA m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) MU (gecn_in_heap_appA _ g LB LBL HIH) HB Hap RV
               HP0 HPB LOA ltac:(lia)). }
    assert (INB : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INS).
     
    unfold GzOpenSAU.gz_error_postDA. exists F, fc. split; [intros k _; reflexivity|].
    unfold GzOpenSAU.gz_error_postCA. cbv beta iota.
    exists t0, t1, t2, a0, a1, (Z_to_bv 64 (-4)), a3, a4, a5, a6, a7, t3, t4, t5, t6, m', LBL.
    split; [reflexivity|].
    split.
    { unfold GzOpenSAU.cpostA.
      apply (GzErrNullAU.gze_post_idleAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS GZERROR_DEPTH_SA L1 L2 L3
               W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES
               L RNG m m' st d LB LBL FK ra sp tp fc lo B _
               [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)] Hpre0 MU WM);
        [| | exact MI' | exact ST'].
      - unfold GzCallAU.gz_wr_okA.
        apply Forall_cons; [cbn [fst snd]; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INB | lia]|].
        apply Forall_nil.
      - unfold GzOpenSAU.gz_error_xA.
        apply Forall_cons; [cbn [fst snd]; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; lia|].
        apply Forall_nil. }
    split; [intros x e Hx; left; exact Hx|].
    split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|].
    split.
    { exact (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m m' _ p g (GzErrorNullKitSAU.gzerr_nullA g err)
               pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 gecn_FDH gecn_FIH Hrep
               (GzErrorNullKitSAU.gzerr_null_sameA g err)
               (GzErrorNullKitSAU.gzerr_null_restA gz_defrep gz_infrep m _ p g err pa 0 ia oa Em Hrest)
               (GzErrorNullKitSAU.gzerr_null_rangesA g err Hrg Herr) Hbf Hmd LL1 LL2 LL3 LL4 WM KP CN). }
    split; [exact (GzErrorNullKitSAU.gzerr_null_heapA _ g err LBL Em HIH)|].
    intros x e Hx _. exact Hx.
  Qed.
End GzErrorCaseNullSAU.
