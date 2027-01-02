(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP RMallocE TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model PA_zsite PA_lib PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS cstr_siteG_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zalloc_siteAS dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 cstr_siteO_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A08_lib S_A08_R.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A08_NC S_A08_NC2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Local Ltac gzt8 := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

Lemma rw_cells_nilN8 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Section S8N.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
  Hypothesis ZALLOC : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    zalloc_siteAS.zalloc_siteAS_stmt librep' hp.
  Hypothesis CSTR : forall librep' : mem -> DS -> list Z -> list block -> list block -> Prop,
    LR_FRAME_lawS librep' -> LR_VM_lawS librep' -> LR_ARENA_lawS librep' -> cstr_siteO_S.cstr_siteO_S_stmt librep' hp.

  #[local] Abbreviation ZG := zinl_mallocO_r2.zgrant.
  #[local] Abbreviation ZC := zinl_grantO_r2.zgrow_c.

  Theorem s8_N_of_C : s8_C_stmt librep hp -> s8_N_stmt librep hp.
  Proof using LR_FRAME FLAG ZALLOC CSTR.
    intros COMM. unfold s8_N_stmt.
    intros F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex hb eb pe FR fc
           y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ROOM K STR TR OSR XFR HBE DE FRM.
     
    pose proof K as ((LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX)
                     & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof (S_A15_lib.u8_pre_ofS hp F dC st mC cC (pre ++ LA0) LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_pre_heap8 (ac_lb F) pre LA0 LBL hb INhb)) as RBH.
    pose proof RBH as (RH1 & RH2 & RH3 & RH4 & RH5). rewrite HBS in RH3, RH4, RH5.
    set (P := to_bytes (d_prog dC)) in *.
     
    unfold HT8.hdr_name8.
    eapply (PA_lib.implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & FREL & FWF & FKEEP). fold P in FV, FREL.
    pose proof FKEEP as (F_pg & F_cf & F_fe & F_h & F_t & F_ar & F_bl & F_sc & F_an & _).
    assert (FVR : 0 <= flag_val cC P <= 1) by (rewrite <- FV; destruct (fst (PA_model.flagD dC)); cbn; lia).
     
    apply PA_fr_lib.implM_prefix'. unfold s8_ms.
    eapply (t8_namef _ mC FR fc).
    eapply evt_cut.
    { change (Z_to_bv 64 AddrPS.f_dsl_flag) with (Z_to_bv 64 flag_siteS.S_DSL_FLAG).
      eapply (FLAG (ac_sp F - 336) (ac_sp F + S_V_OFF) cC P mC FR fc).
      - exact V.
      - unfold u8ro. rewrite E1. exact PAY.
      - exact MEMI.
      - exact PRE.
      - exact (S_A08_R.flag_ok8R hp _ _ dC cC REL WF). }
    cbv beta. intros ms' (x1' & x11' & x12' & x13' & x14' & m1 & -> & MU1 & WM1 & MI1 & V1 & U1).
    rewrite (ret_pc_even S_T8_RET_F4) by (unfold S_T8_RET_F4; cbn; lia).
    set (dF := snd (PA_model.flagD dC)) in *. set (c1 := flag_vmc cC P) in *.
    assert (PCFE : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
    assert (ST1F : stk psegsS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn [disjoint_from]; repeat split; try exact I; lia]).
    assert (CW1 : S_A08_lib.s8_callW F [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24);
                                        (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)]).
    { unfold S_A08_lib.s8_callW, VSIZE. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    assert (DIF : dinv dF) by exact (PA_model.flagD_dinv dC DI).
    assert (K1 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 c1).
    { eapply (S_A08_lib.s8K_callV librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dF st mC m1 cC c1 _
                AOK K MU1 WM1 CW1 MI1 ST1F V1 FREL FWF);
        [ reflexivity | reflexivity | exact F_ar | exact F_h | exact F_t | exact F_bl | exact F_pg | exact F_cf | exact F_sc | exact F_an
        | apply S_A08_R.flagD_steps8R | exact DIF | exact (PA_model.flagD_mf dC PCFE) ]. }
    assert (STR1 : s8_struct m1 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0)
                     pe 0 0)
      by exact (S_A08_lib.s8_struct_callV librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC m1 cC _
                  _ _ _ _ _ _ _ _ _ AOK K STR MU1 WM1 CW1).
    assert (KB1 : forall b0 A0 cs, In b0 pre -> rw_cells psegsS mC A0 cs -> blk_addr b0 <= A0 ->
                    A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegsS m1 A0 cs).
    { intros b0 A0 cs Hb RC H1 H2.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_pre_heap8 (ac_lb F) pre LA0 LBL b0 Hb)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      eapply rw_cells_transport; [exact RC| exact MU1| exact WM1|].
      eapply S_A08_lib.s8_callW_low; [exact CW1| clear - ARS; lia| clear - H2 Q4 ALO; lia]. }
    assert (HBE1 : hbufO m1 pre ex eb pe) by exact (hbuf_keep mC m1 pre pre ex eb pe HBE (fun x H => H) KB1).
     
    eapply (t8_f4back _ (flag_val cC P) m1 FR fc); [lia| |].
    -  
      intros FZ.
      assert (FF : fst (PA_model.flagD dC) = false)
        by (revert FV; destruct (fst (PA_model.flagD dC)); intros FV; [cbn in FV; lia| reflexivity]).
      apply evt_done. rewrite FF. cbv beta iota.
      eapply (PA_lib.implMD_run_bind _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd].
      unfold s8_C_stmt, s8_ms in COMM.
      eapply (COMM F d dF m m1 st c1 sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex None hb eb hb pe 0 FR fc);
        [ exact AOK | exact ROOM | exact K1 | exact STR1 | exact TR | exact OSR | exact XFR | exact HBE1 | reflexivity | exact DE
        | intros X; exfalso; apply X; reflexivity | intros l X; discriminate X | exact FRM ].
    -  
      intros FNZ.
      assert (FT : fst (PA_model.flagD dC) = true)
        by (revert FV; destruct (fst (PA_model.flagD dC)); intros FV; [reflexivity| cbn in FV; lia]).
      apply evt_done. rewrite FT. cbv beta iota.
      pose proof K1 as ((LBL1 & MB1) & PA1 & PH1 & PT1 & PB1 & DI1 & MF1 & BLK1 & SLT1 & NTH1 & PWSL1 & PVR1 & HNR1 & USED1 & RWR1
                        & _ & _ & BD1 & PRA1).
      pose proof MB1 as (_ & _ & _ & _ & _ & HP1 & _).
      destruct (s8_minvb_to_NL hp _ F dF st m1 c1 (pre ++ LA0) LBL1 MB1) as [NL1 LR1].
      assert (CSD : (cstr_siteG_S.CSTR_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in CSD.
      eapply implMD_bind.
      { eapply (CSTR (librepPin librep LA0 b) (pin_frame librep LA0 b LR_FRAME) (pin_vm librep LA0 b) (pin_arena librep LA0 b) (ZALLOC (librepPin librep LA0 b)) F 128%N dF st m1 c1 (pre ++ LA0) LBL1 (ac_sp F - 336) []
                  FR fc).
        - clear. lia.
        - exact AOK.
        - exact NL1.
        - exact LR1.
        - exact DIF.
        - apply rw_cells_nilN8. clear - ALO ARS ATR AB47 AL. lia.
        - cbn. unfold S_DS_FRAME. clear. lia.
        - clear - A16. Z.div_mod_to_equations. lia.
        - unfold S_DS_FRAME. clear. lia.
        - clear - ARS CSD. lia.
        - unfold S_T8_RET_CS1. cbn. reflexivity.
        - exact FRM. }
      intros o d' st' ms' PO. cbv beta. unfold cstr_siteO_S.cstrSO_post in PO. cbv zeta in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & SOE & FRC & PR2 & RP2 & DK & MF0
                      & DIt & CASE).
      unfold wz in *.
      rewrite (ret_pc_even S_T8_RET_CS1) by (unfold S_T8_RET_CS1; cbn; lia).
      set (dt := snd (A26D.takeD 128%N dF)) in *.
      pose proof DK as (D_pg & D_cf & D_fe & D_h & D_t & D_ar & D_bl & D_sc & D_an & _).
      assert (NXV : forall a, 0 <= a < ATOP -> ~ winVS F a) by (intros a Ha X; unfold winVS in X; clear - Ha X ALO ARS EVO; lia).
      pose proof (pre_keep_rpres8 st (ac_lb F) pre LA0 LBL1 (ac_sp F - 336) (winVS F) m1 m2 HP1 RP2 NXV) as KEEPB2.
      assert (STR2 : s8_struct m2 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0)
                       pe 0 0).
      { eapply s8_struct_keep; [exact HBS| exact STR1|]. intros A0 cs RC H1 H2. exact (KEEPB2 hb A0 cs INhb RC H1 H2). }
      assert (BD2 : s8_bands F m2 sv hnv).
      { eapply s8_bands_keep; [| exact BD1]. intros A0 cs RC H1 H2.
        eapply PA_hnO.rw_cells_presS_keepO; [exact RC| exact PR2| unfold S_DS_FRAME; lia| clear - H2 ATR AB47; lia|].
        intros a Ha X. unfold winVS in X. clear - Ha X H2 EVO. lia. }
      assert (PRA2 : presS F (winArmS F) m m2).
      { eapply PA_fr_lib.presS_trans; [exact PRA1|]. eapply P_fr_lib.presS_mono; [| exact PR2]. intros a X. left. exact X. }
      assert (MF2 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d dt) by (eapply mf_trans; [exact MF1| exact MF0| gzt8; lia| lia]).
      rewrite Z.add_0_r in MF2.
       
      destruct STR2 as (S21 & S22 & S23 & S24).
      change [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
              CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
        with ([C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0)] ++ [C8 (Z_to_bv 64 0)]
              ++ [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]) in S22.
      apply (proj1 (rw_cells_app psegsS _ _ _ _)) in S22 as [S22a S22].
      apply (proj1 (rw_cells_app psegsS _ _ _ _)) in S22 as [S22b S22c].
      cbn [cells_size csize Nat.add] in S22b, S22c.
      replace (blk_addr hb + 40 + Z.of_nat 16) with (blk_addr hb + 16 + 40) in S22b by lia.
      replace (blk_addr hb + 40 + Z.of_nat 16 + Z.of_nat 8) with (blk_addr hb + 64) in S22c by lia.
      destruct o as [bs|]; cbv iota in CASE.
      +  
        destruct CASE as (p & A & Ed' & Ea0 & RBR & LIVE & NL2 & LR2 & CEL2 & LEN2 & BYT2 & NUL2). subst d' a0.
        set (nbk := (p, A, 16 + zlength bs) : block) in *.
        pose proof RBR as (RA1 & RA2 & RA3 & RA4 & RA5).
        destruct (PA_zsite.zgrant_fields dt p (16 + zlength bs)) as (G_ar & G_h & G_t & G_bl & _).
        pose proof NL2 as (_ & _ & _ & _ & _ & HP2 & _).
        assert (NIN : ~ In nbk pre).
        { intros Hin. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND.
          rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
          apply NI. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hin. }
        assert (NHB : nbk <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        assert (PCT : d_pc dt <= d_fe dt) by (pose proof (vw_cur _ (di_wf _ DIt)) as X; lia).
        assert (MF3 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d (ZG dt p (16 + zlength bs)))
          by (eapply mf_trans; [exact MF2| exact (zgrant_mf8 dt p _ PCT)| gzt8; lia| lia]).
        rewrite Z.add_0_r in MF3.
        lazymatch type of LR2 with librepPin _ _ _ _ _ (pws ?c) _ _ => set (ct := c) in * end.
        assert (K2 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (nbk :: pre) (ZG dt p (16 + zlength bs)) st' m2
                       (ZC ct A (16 + zlength bs))).
        { split.
          { exists LBL1. apply s8_minvb_of_NL; [exact NL2|].
            change (pws (ZC ct A (16 + zlength bs))) with (pws ct).
            exact (pin_arena librep LA0 b m2 _ (pws ct) (pre ++ LA0) LBL1 dt p A (16 + zlength bs) G_ar G_h G_t G_bl LR2). }
          split; [rewrite G_ar, D_ar, PA1; reflexivity|].
          split; [rewrite G_h, D_h; exact PH1|]. split; [rewrite G_t, D_t; exact PT1|]. split; [rewrite G_bl, D_bl; exact PB1|].
          split; [apply PA_zsite.zgrant_dinv; [exact DIt| clear - LEN2; unfold zlength in *; lia| exact LIVE]|].
          split; [exact MF3|].
          split; [eapply BlkDef.dblk_eqh; [exact BLK1| rewrite G_h, D_h; reflexivity]|].
          split; [exact SLT1|]. split; [rewrite G_h, D_h; exact NTH1|]. split; [exact PWSL1|].
          split; [exact PVR1|]. split; [exact HNR1|]. split; [exact USED1|]. split; [exact RWR1|].
          split; [right; exact INhb|]. split; [exact HBS|].
          split; [exact BD2| exact PRA2]. }
        pose proof NL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
        assert (HBE2 : hbufO m2 (nbk :: pre) ex eb pe) by exact (hbuf_keep m1 m2 pre (nbk :: pre) ex eb pe HBE1 (fun x H => or_intror H) KEEPB2).
        assert (HBN2 : hbufO m2 (nbk :: pre) (Some bs) nbk (A + 16)).
        { unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
          split; [cbn; clear - LEN2; unfold zlength in *; lia|]. split; [exact CEL2|]. split; [exact BYT2| clear - LEN2; unfold zlength in *; lia]. }
         
        apply PA_fr_lib.implM_prefix'.
        eapply (t8_cs1back _ (blk_addr hb + 16) _ (Z_to_bv 64 0) m2 FR fc);
          [ clear - RH1; lia | clear - RH4 AH; lia | exact MI2 | exact S22b | ].
        intros m3 C3 MU3 WM3 MI3. apply evt_done.
        assert (K3 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (nbk :: pre) (ZG dt p (16 + zlength bs)) st' m3
                       (ZC ct A (16 + zlength bs))).
        { eapply (S_A08_lib.s8K_storeH librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb (nbk :: pre) _ st' m2 m3 _ hb
                    (blk_addr hb + 16 + 40) (blk_addr hb + 16 + 48));
            [ exact AOK | exact K2 | right; exact INhb | clear - HBS; lia | clear; lia | clear; lia | clear - HBS; lia
            | exact MU3 | exact WM3 | exact MI3 ]. }
        assert (STR3 : s8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0)
                         pe (A + 16) 0).
        { split; [eapply rw_cells_transport; [exact S21| exact MU3| exact WM3| cbn; clear; lia]|].
          split.
          { change [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 (A + 16)); C4 (Z_to_bv 64 0);
                    CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
              with ([C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0)] ++ [C8 (Z_to_bv 64 (A + 16))]
                    ++ [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]).
            apply (proj2 (rw_cells_app psegsS _ _ _ _)). split.
            - eapply rw_cells_transport; [exact S22a| exact MU3| exact WM3| cbn; clear; lia].
            - apply (proj2 (rw_cells_app psegsS _ _ _ _)). split.
              + cbn [cells_size csize Nat.add]. replace (blk_addr hb + 40 + Z.of_nat 16) with (blk_addr hb + 16 + 40) by (clear; lia).
                exact C3.
              + cbn [cells_size csize Nat.add]. replace (blk_addr hb + 40 + Z.of_nat 16 + Z.of_nat 8) with (blk_addr hb + 64) by (clear; lia).
                eapply rw_cells_transport; [exact S22c| exact MU3| exact WM3| cbn; clear; lia]. }
          split; [eapply rw_cells_transport; [exact S23| exact MU3| exact WM3| cbn; clear; lia]|].
          eapply rw_cells_transport; [exact S24| exact MU3| exact WM3| cbn; clear; lia]. }
        assert (HBE3 : hbufO m3 (nbk :: pre) ex eb pe).
        { eapply (hbuf_store st' (ac_lb F) (nbk :: pre) LA0 LBL1 m2 m3 ex eb pe hb (blk_addr hb + 16 + 40) (blk_addr hb + 16 + 48));
            [ exact HP2 | right; exact INhb | exact DE | clear; lia | clear - HBS; lia | exact MU3 | exact WM3 | exact HBE2 ]. }
        assert (HBN3 : hbufO m3 (nbk :: pre) (Some bs) nbk (A + 16)).
        { eapply (hbuf_store st' (ac_lb F) (nbk :: pre) LA0 LBL1 m2 m3 (Some bs) nbk (A + 16) hb (blk_addr hb + 16 + 40) (blk_addr hb + 16 + 48));
            [ exact HP2 | right; exact INhb | intros _; exact NHB | clear; lia | clear - HBS; lia | exact MU3 | exact WM3 | exact HBN2 ]. }
        unfold s8_C_stmt, s8_ms in COMM.
        eapply (COMM F d (ZG dt p (16 + zlength bs)) m m3 st' (ZC ct A (16 + zlength bs)) sv LA0 (nbk :: pre) b slot hnv ds1 z1 hn1 rw pv
                  text time os xf hcrc ex (Some bs) hb eb nbk pe (A + 16) FR fc);
          [ exact AOK | exact ROOM | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR | exact HBE3 | exact HBN3 | exact DE
          | | intros l X; injection X as <-; exact NUL2 | exact FRM ].
        intros _. split; [exact NHB|]. intros EX E. apply NIN. rewrite E. revert HBE1. unfold hbufO.
        destruct ex as [l|]; [intros (Hb & _); exact Hb| congruence].
      +  
        destruct CASE as (Ed' & Ea0 & NL2 & LR2). subst d' a0.
        lazymatch type of LR2 with librepPin _ _ _ _ _ (pws ?c) _ _ => set (ct := c) in * end.
        assert (K2 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dt st' m2 ct).
        { split.
          { exists LBL1. apply s8_minvb_of_NL; [exact NL2| exact LR2]. }
          split; [rewrite D_ar; exact PA1|]. split; [rewrite D_h; exact PH1|]. split; [rewrite D_t; exact PT1|].
          split; [rewrite D_bl; exact PB1|].
          split; [exact DIt|]. split; [exact MF2|]. split; [eapply BlkDef.dblk_eqh; [exact BLK1| exact D_h]|].
          split; [exact SLT1|]. split; [rewrite D_h; exact NTH1|]. split; [exact PWSL1|].
          split; [exact PVR1|]. split; [exact HNR1|]. split; [exact USED1|]. split; [exact RWR1|].
          split; [exact INhb|]. split; [exact HBS|].
          split; [exact BD2| exact PRA2]. }
        pose proof NL2 as (_ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
        assert (HBE2 : hbufO m2 pre ex eb pe) by exact (hbuf_keep m1 m2 pre pre ex eb pe HBE1 (fun x H => H) KEEPB2).
        apply PA_fr_lib.implM_prefix'.
        eapply (t8_cs1back _ (blk_addr hb + 16) _ (Z_to_bv 64 0) m2 FR fc);
          [ clear - RH1; lia | clear - RH4 AH; lia | exact MI2 | exact S22b | ].
        intros m3 C3 MU3 WM3 MI3. apply evt_done.
        assert (K3 : s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dt st' m3 ct).
        { eapply (S_A08_lib.s8K_storeH librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st' m2 m3 _ hb
                    (blk_addr hb + 16 + 40) (blk_addr hb + 16 + 48));
            [ exact AOK | exact K2 | exact INhb | clear - HBS; lia | clear; lia | clear; lia | clear - HBS; lia
            | exact MU3 | exact WM3 | exact MI3 ]. }
        assert (STR3 : s8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlen8 ex) (if hcrc then 1 else 0)
                         pe 0 0).
        { split; [eapply rw_cells_transport; [exact S21| exact MU3| exact WM3| cbn; clear; lia]|].
          split.
          { change [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                    CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
              with ([C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlen8 ex)); C4 (Z_to_bv 64 0)] ++ [C8 (Z_to_bv 64 0)]
                    ++ [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]).
            apply (proj2 (rw_cells_app psegsS _ _ _ _)). split.
            - eapply rw_cells_transport; [exact S22a| exact MU3| exact WM3| cbn; clear; lia].
            - apply (proj2 (rw_cells_app psegsS _ _ _ _)). split.
              + cbn [cells_size csize Nat.add]. replace (blk_addr hb + 40 + Z.of_nat 16) with (blk_addr hb + 16 + 40) by (clear; lia).
                exact C3.
              + cbn [cells_size csize Nat.add]. replace (blk_addr hb + 40 + Z.of_nat 16 + Z.of_nat 8) with (blk_addr hb + 64) by (clear; lia).
                eapply rw_cells_transport; [exact S22c| exact MU3| exact WM3| cbn; clear; lia]. }
          split; [eapply rw_cells_transport; [exact S23| exact MU3| exact WM3| cbn; clear; lia]|].
          eapply rw_cells_transport; [exact S24| exact MU3| exact WM3| cbn; clear; lia]. }
        assert (HBE3 : hbufO m3 pre ex eb pe).
        { eapply (hbuf_store st' (ac_lb F) pre LA0 LBL1 m2 m3 ex eb pe hb (blk_addr hb + 16 + 40) (blk_addr hb + 16 + 48));
            [ exact HP2 | exact INhb | exact DE | clear; lia | clear - HBS; lia | exact MU3 | exact WM3 | exact HBE2 ]. }
        unfold s8_C_stmt, s8_ms in COMM.
        eapply (COMM F d dt m m3 st' ct sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex None hb eb hb pe 0 FR fc);
          [ exact AOK | exact ROOM | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR | exact HBE3 | reflexivity | exact DE
          | intros X; exfalso; apply X; reflexivity | intros l X; discriminate X | exact FRM ].
  Qed.
End S8N.
