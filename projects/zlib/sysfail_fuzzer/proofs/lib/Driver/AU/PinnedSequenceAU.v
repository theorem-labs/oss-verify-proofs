(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Section GzDpostSeqA.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variables (img_lo img_hi : Z).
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
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable LOCPS : Z.

  #[local] Abbreviation cpreA :=
    (@GzCallAU.gz_call_preA rc psegsS img_lo img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA
       rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsS).
  #[local] Abbreviation PRE_FRAME :=
    (@GzCallAU.GZA_PRE_FRAME rc psegsS img_lo img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA
       rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation SYS_PRE := (GzCallAU.GZA_SYS_PRE psegsS sys_preA sys_cellsA).
  #[local] Abbreviation ERRNO_CELL := (GzCallAU.GZA_ERRNO_CELL psegsS errno_preA errno_addrA).
  #[local] Abbreviation AHEAP_BELOW := (@GzCallAU.GZA_AHEAP_BELOW rc AHEAPS).
  #[local] Abbreviation APRES_STK := (@GzCallAU.GZA_APRES_STK rc psegsS apresS).

  #[local] Abbreviation SYS_NEXT := (GzCallAU.GZA_SYS_NEXT psegsS sys_preA sys_cellsA).
  #[local] Abbreviation ERRNO_NEXT := (GzCallAU.GZA_ERRNO_NEXT psegsS errno_preA errno_addrA).
  #[local] Abbreviation LOCPIN_APRES := (GzipRuntimePinAU.call_law psegsS apresS RATPA LOCPS).
  #[local] Abbreviation LOCPIN_XSYS := (GzipRuntimePinAU.controls_law sched_fp errno_addrA sys_fpA RATPA LOCPS).
  #[local] Abbreviation lpinA := (GzipRuntimePinAU.pin psegsS LOCPS).
  #[local] Abbreviation lfpA := (GzipRuntimePinAU.region LOCPS).
  #[local] Abbreviation ERRNO_ZAPART := (@GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA).
  #[local] Abbreviation APRES_LIST := (GzCallAU.GZA_APRES_LIST apresS).

   
  Definition gz_call_post_pinA_stmt : Prop :=
    LOCPIN_APRES -> LOCPIN_XSYS ->
    forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3) (FK : list ablock)
           (X : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32),
      tp = Z_to_bv 64 RATPA -> lpinA m tp ->
      cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
      (forall a, lfpA tp a -> ~ X a) ->
      lpinA m' tp.

  Lemma gz_call_post_pinA : gz_call_post_pinA_stmt.
  Proof.
    intros LPA LPX D sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' HT PIN Hpost HX.
    destruct Hpost as ((_ & _ & _ & _ & _ & _ & AP2 & _) & _).
    subst tp. apply (LPA _ _ _ m m' PIN AP2).
    intros a Ha [H | H]; [exact (HX a Ha H) | exact (LPX a Ha H)].
  Qed.

  

  Definition gz_call_pre_nextA_stmt : Prop :=
    SYS_PRE -> SYS_NEXT -> ERRNO_NEXT -> LOCPIN_APRES -> LOCPIN_XSYS -> ERRNO_ZAPART ->
    img_lo <= img_hi -> img_hi <= ABase.AIMG_HI ->
    forall (D TICKS D2 TICKS2 : Z) (L : alayout) (RNG RNG' : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
           (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      lpinA m tp ->
      cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
      (forall a, lfpA tp a -> ~ X a) ->
      0 < D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + TICKS2 < 2 ^ 31 ->
      cpreA D2 TICKS2 L RNG' m' st' d' LB LBL' FK ra2 sp tp fc' lo B /\ lpinA m' tp.

  Lemma gz_call_pre_nextA : gz_call_pre_nextA_stmt.
  Proof.
    intros L1 LSN LEN LPA LPX LEZ HI0 HI D TICKS D2 TICKS2 L RNG RNG' m st d LB LBL FK ra ra2 sp tp fc lo B X st' d' m' LBL' fc'
      Hpre PIN Hpost HX HD2 HRA HS32 HCFG HAN HANT.
    assert (PIN' : lpinA m' tp).
    { destruct Hpre as [_ (X1 & _)].
      exact (gz_call_post_pinA LPA LPX D sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' X1 PIN Hpost HX). }
    split; [| exact PIN'].
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    unfold GzCallAU.GZA_PAGE in *. pose proof (@GzDpostSeqAU.atop_hmA rc) as HM. unfold HIGHMEM_LO in HM.
    destruct (GzDpostSeqAU.shok_sub psegsS m' (bv_unsigned sp - D) D (bv_unsigned sp - D2) D2 (conj SZ2 SW2)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [SZ SW].
    assert (LOC : GzLocaleP.LOCALE_OK psegsS m' tp) by exact (GzCallAU.gz_locale_pin_okA psegsS LOCPS m' tp (proj1 PIN')).
    split.
    - split; [exact AH2|]. split; [exact LR2|]. split; [exact ND|]. split; [exact RX2|]. split; [exact P5|].
      split; [exact (LSN D D2 m m' _ _ sp tp lo P6 SC2 STK2 MI2 ltac:(lia))|].
      split; [exact (LEN D D2 m m' sp tp _ _ P7 EC2 ltac:(lia))|].
      split; [exact SR2|]. split; [exact P9|]. split; [exact MI2|]. split; [exact RT2|]. split; [exact GL2|].
      split; [exact SZ|]. split; [exact SW|].
      split; [exact (@GzDpostSeqAU.gz_fp0A_fpkA rc img_lo img_hi L RNG RNG' lo HI0 HI ltac:(lia) FPK P15)|].
      apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK P16). rewrite X1. apply LEZ.
    - split; [exact X1|]. split; [exact X2|]. split; [exact HRA|]. split; [exact XP|]. split; [exact X5|].
      split; [exact LOC|]. split; [rewrite HS32; exact X7|]. split; [lia|]. split; [exact HANT|].
      split; [rewrite HCFG; exact X10|]. split; [exact IDS|]. split; [exact X12|]. split; [exact X13 | exact X14].
  Qed.

End GzDpostSeqA.
