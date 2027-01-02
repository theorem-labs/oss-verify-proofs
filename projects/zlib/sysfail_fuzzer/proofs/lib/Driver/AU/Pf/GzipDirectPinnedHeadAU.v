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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzqS GzqM GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzStateAU GzDirectSAU GzDirectSAUK ZliftSKitA GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel StrError GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftThenA GzDpostSeqAU GzReadSAU GzReadSAUW2 GzReadSAUW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafRebuildAU GzStateRewinAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDirectWalkSAU.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DirectHandleAU.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU.
Section Selected.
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
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZLOOK_DEPTH_SAU : Z.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation DSTK := (GzDirectSAU.GZDIRECT_STACK_SAU GZLOOK_DEPTH_SAU).

  Hypothesis DEPTH0 : 0 < GZLOOK_DEPTH_SAU.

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

  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.

  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.

  Hypothesis P_FRAME : GzipRuntimePinAU.stack_law psegsAUS RATPA LOCPS.

  Hypothesis E_ALIGN : GzCallAU.GZA_ERRNO_ALIGN errno_addrA RATPA.

  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.

  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.

  Hypothesis X_BELOW : @GzCallAU.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.

  Hypothesis W_AHEAP : GzCallAU.GZA_AHEAP_WR psegsAUS AHEAPS.

  Hypothesis W_APRES : GzCallAU.GZA_APRES_WR psegsAUS apresS.

  Hypothesis W_RAUXV : GzCallAU.GZA_RAUXV_WR psegsAUS AHEAPS rauxv_okA.

  Hypothesis W_SCHED : GzCallAU.GZA_SCHED_WR psegsAUS AHEAPS sched_rep.

  Hypothesis W_RT : GzCallAU.GZA_RT_WR psegsAUS AHEAPS rt_cellsS.

  Hypothesis W_GLOB : GzCallAU.GZA_GLOB_WR psegsAUS AHEAPS glob_shzS.

  Hypothesis W_STKSH : GzCallAU.GZA_STKSH_WR psegsAUS AHEAPS.

  Hypothesis W_SYS : GzCallAU.GZA_SYS_WR psegsAUS AHEAPS sys_cellsA.

  Hypothesis W_ERRNO : GzCallAU.GZA_ERRNO_WR psegsAUS AHEAPS errno_addrA RATPA.

  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.

  Hypothesis A_SHIFT : GzCallAU.GZA_APRES_SHIFT apresS.

  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.

  Hypothesis X_STKSH : GzCallAU.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.

  Hypothesis A_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.

  Hypothesis A_POS : GzCallAU.GZA_AHEAP_POS AHEAPS.


  Local Notation look_post := (DirectHandleAU.gzd_lookQ AHEAPS apresS sched_rep sched_fp rauxv_okA
    sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep GZLOOK_DEPTH_SAU).
  Definition look_extra (g:gzst) (d:DSA) (m:mem) (tp:word) : Prop :=
    ltac:(let old:=eval unfold DirectHandleAU.gzd_lookE in (DirectHandleAU.gzd_lookE LOCPS g d m tp) in
      lazymatch old with context C [GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp] =>
        let new:=context C [GzipRuntimePinAU.pin psegsAUS LOCPS m tp] in exact new end).
  Local Notation entry := (DirectHandleAU.gzd_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA
    errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep GZLOOK_DEPTH_SAU DEPTH0 L1 L3 L4 L6).
  Local Notation tail := (DirectHandleAU.gzdirect_look_tailA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS
    gz_defrep gz_infrep GZLOOK_DEPTH_SAU DEPTH0 L1 L3 L4 L6 FDH FIH C_APRES C_ABOVE X_BELOW W_AHEAP W_APRES
    W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_SYS W_ERRNO A_TRANS A_SHIFT C_STKSH X_STKSH A_OFFSH A_POS).

  Definition look_at (p:Z) (g:gzst) (d:DSA) (st:PStateA) : Prop.
  Proof.
    let T:=eval hnf in (GzReadSAUW2C.gz_look_stmtSAUW2K AHEAPS apresS sched_rep sched_fp rauxv_okA
      sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
      aclientS LOCPS RESV gz_defrep gz_infrep GZLOOK_DEPTH_SAU) in
    let pinned:=lazymatch T with context C [GzCallAU.gz_locale_pinA psegsAUS LOCPS] =>
      let new:=context C [GzipRuntimePinAU.pin psegsAUS LOCPS] in new end in
    lazymatch pinned with forall ptr h x y,@?rest ptr h x y =>
      refine (forall a1 a2:word, _);
      let contract:=eval hnf in (rest p g a1 a2) in
      lazymatch contract with forall L RNG dx sx,@?run L RNG dx sx =>
        exact (forall L RNG,run L RNG d st)
      end
    end.
  Defined.
  Definition contract_at (IH : (N -> option ablk3) -> gzst -> list ablk3 -> Prop)
    (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (p:Z) (g:gzst) : Prop :=
    forall (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p ->
      call_preA GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      GzReadM.gz_rinv g -> gz_how g = LOOK -> look_extra g d m tp ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
           (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g) d) st
        (look_post IH L RNG d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B p g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).

  Lemma from_read L RNG d st LB LBL FK p g : look_at p g d st ->
    contract_at (fun L' gl LBs=>GzStateBlkA.gz_in_heapA L' gl LBs) L RNG d st LB LBL FK p g.
  Proof.
    intros HL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 t3 t4 t5 t6 F fc lo B Ha0 Hp0 Hpre Hrep HIH HRI HOW (E1 & E2 & E3 & E4 & EC & E5 & E6 & E7 & E8).
    eapply implMDA_monoD.
    - eapply (HL a1 a2 L RNG).
      + split; [exact Ha0|]. split; reflexivity.
      + exact Hpre.
      + exact Hrep.
      + exact HIH.
      + split; [exact Hp0|]. split; [exact HRI|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
        split; [exact HOW|]. split; [exact E5 | exact E6].
      + exact E7.
      + split; [| exact E8]. pose proof Hpre as [_ (XT & _)].
        first [rewrite XT | rewrite <- XT]. exact E_ALIGN.
      + intros a [].
      + intros a [].
    - intros r st' RNG' ms' HQ. destruct r as [res d'].
      destruct HQ as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m'
                      & LBL' & E & CP & LK & IHp & DP & ((HPA & WQ & UI & CO) & MK & MO & RW)).
      exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m', LBL'.
      split; [exact E|]. split; [exact CP|]. split; [exact HPA|]. split; [exact IHp|]. split; [exact LK|].
      split; [exact MK|]. split; [exact WQ|]. split; [exact UI|]. split; [exact MO|]. split; [exact RW|].
      split; [exact CO | exact DP].
  Qed.

  Lemma look_head : forall (IH : (N -> option ablk3) -> gzst -> list ablk3 -> Prop),
      forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    contract_at IH L RNG d st LB LBL FK p g -> bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    GzReadM.gz_rhinv g ->
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = true -> look_extra g d m tp ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g) d) st
      (fun r st' RNG' ms' => exists (m2 : mem) (j8 : list byte),
         munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2
         /\ rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
         /\ look_post IH L RNG d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gzdirect + 144))
              (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 0)
              (Z_to_bv 64 (Z.shiftr p 3 + SHB)) s4 s5 s6 s7 s8 s9 s10 s11 lo B p g m2 r st' RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzdirect) fc None m (seg_rom psegsAUS)).
  Proof.
    intros IH L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B HLK Ha0 Hp Hrep HIH HRH Hpre GL HLE.
    destruct (gzd_looks_factsA g GL) as (MR & HO0 & HV0).
    destruct (entry L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO32 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    destruct (gzd_cellsA m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CV & CM & _ & CH).
    rewrite HV0 in CV. rewrite MR in CM.
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; apply Z.eqb_eq; exact MR).
    unfold GzStateP.pick in CH. rewrite RD, HO0 in CH.
    apply implMDA_prefixD.
    eapply (GzDirectWalkSAU.gzd_entry_to_lookAU RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p Ea0 Hp ltac:(lia) CV CM CH MI ST LO32 LOA FSTK FIMG SB BLK FPA
              SEP).
    intros a1' a2' m2 j8 MU WM MI2 ST2 FR.
    apply ExecF.evtF_done. cbv beta.
    assert (CHG : chg lo (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    assert (CHGq : chg (bv_unsigned sp + -48) (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 (bv_unsigned sp + -48) (bv_unsigned sp) 48);
          [lia | lia | exact MU | exact WM]).
     
    assert (Hpre2 : call_preA GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S L RNG m2 st d LB LBL FK
                      (Z_to_bv 64 (AddrAUS.f_gzdirect + 144)) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo B).
    { eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
                DSTK GzReadP.GZLOOK_TICKS_S GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S L RNG m m2 st d LB LBL FK ra _ sp
                tp fc (bv_unsigned sp + -48) lo B Hpre).
      - exact DEPTH0.
      - unfold GzDirectSAU.GZDIRECT_STACK_SAU. lia.
      - lia.
      - lia.
      - replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by lia. reflexivity.
      - lia.
      - vm_compute. reflexivity.
      - exact CHGq.
      - exact MI2.
      - replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) by lia. exact ST2. }
    assert (Hrep2 : repA m2 (bmapA (DState.d_blocks d) LBL) p g).
    { destruct CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m2 _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    eapply implMDA_monoD.
    - eapply HLK.
      + apply unsigned_lit; lia.
      + exact Hp.
      + exact Hpre2.
      + exact Hrep2.
      + exact (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH).
      + split; [exact HRH | exact HV0].
      + exact HO0.
      + destruct HLE as (E1 & E2 & E3 & E4 & EC & E5 & E6 & E7 & E8).
        split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact EC|].
        split; [exact E5|].
        split; [exact E6|]. split; [exact E7|].
        pose proof Hpre as [_ (XT & _)].
        assert (PIN : forall t : word, t = Z_to_bv 64 RATPA -> GzipRuntimePinAU.pin psegsAUS LOCPS m t ->
                  GzipRuntimePinAU.pin psegsAUS LOCPS m2 t).
        { intros t Et Hpin. subst t. exact (P_FRAME m m2 lo (bv_unsigned sp) Hpin LOA CHG). }
        apply PIN; [first [exact XT | symmetry; exact XT] | exact E8].
    - intros r st' RNG' ms' HQ. exists m2, j8.
      split; [exact MU|]. split; [exact WM|]. split; [exact FR | exact HQ].
  Qed.

  Lemma route : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    look_at p g d st -> bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = true -> look_extra g d m tp ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g) d) st
      (GzDirectSAUK.gzdirect_postSAUK AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
         rt_cellsS glob_shzS gz_defrep gz_infrep GZLOOK_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         L RNG d LB LBL FK lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzdirect) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B H_LOOK Ha0 Hp Hrep HIH HRH Hpre GL HLE.
    assert (HRH0 : GzReadM.gz_rhinv g) by (apply HRH; exact (proj1 (gzd_looks_factsA g GL))).
     
    eapply (ZliftThenA.zliftS_thenA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0 _
              (fun hk => ZIface.sbind (GzReadFuel.rd_look StrError.strerror_m hk g)
                           (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))))
              (fun q => Prog.MRet ((GzqS.gzdirect_m (fst q), fst q), snd q))
              (fun g1 => (GzqS.gzdirect_m g1, g1)) d st
              (fun r st' RNG' ms' =>
                 GzDirectSAUK.gzdirect_postSAUK AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                   rt_cellsS glob_shzS gz_defrep gz_infrep GZLOOK_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 L RNG d LB LBL FK lo p B g m ((GzqS.gzdirect_m (fst r), fst r), snd r) st' RNG' ms')).
    - unfold GzqM.gzdirect_hm. rewrite GL. reflexivity.
    - intros a gs. reflexivity.
    - eapply (ZliftThenA.zliftS_thenA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0 _
                (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g)
                (fun q => Prog.MRet (GzReadM.gz_skip_have_m (snd (fst q)), snd q))
                (fun rg => GzReadM.gz_skip_have_m (snd rg)) d st).
      + reflexivity.
      + intros a gs. reflexivity.
      + exact (look_head _ L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B (from_read L RNG d st LB LBL FK p g H_LOOK) Ha0 Hp
                 Hrep HIH HRH0 Hpre GL HLE).
      + intros r1 g1 E1 d1 st1 RNG1 ms1 (m2 & j8 & MU & WM & FR & HQ).
        exact (tail L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL FK p g lo
                 B m2 j8 r1 d1 st1 RNG1 ms1 Hp Hrep HIH Hpre GL MU WM FR HQ).
    - intros g2 gs2 E2 d2 st2 RNG2 ms2 HQ. apply ExecF.evtF_done. exact HQ.
  Qed.
End Selected.
