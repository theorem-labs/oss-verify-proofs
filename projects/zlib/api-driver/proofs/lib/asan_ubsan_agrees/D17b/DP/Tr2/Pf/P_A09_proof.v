(*           (            5.5),             ROW P_A09 = target_run ARM 9 (def_prime) on the r2 PLAIN pin (api r2         ,
              , lps         ). THE TOP,                                          (      , dprime_O): hn := 0 and
   want_def(V, &hn) (P_A09_walk.p9_s0, the shared site want_def_site_stmtO_r2), the model's choice 18 and u16 against the three
   inline byte reads (p9_s1, q9_u8, PA_model.u8_sim, PA_mut.u16_sim / u16_two_u8), then by cases on want_def's result
   P_A09_m.dprime_null_r2 / dprime_merge_r2 (which run through stages R, RS, P, N, X). The closing theorem P_A09_proof has
   EXACTLY the row's statement Tr2/Seg/P_A09.P_A09_stmt, through the shared budget lift ArmBud_r2.arm_stmtPxB_of0 (   ).
   PK_CFG (R6) comes from pactx_ok's 7th conjunct (C1).
   SECTION HYPOTHESES (each a closed Prop over the Variables;              s.2), with the 11-15 source:
     LR_FRAME, LR_VM      arm_machP lr_frame, lr_vm (   )       11-15 srep_def_frame .. trep_fp, P_dprimeO.v l.94-104
     LR_KINDS, LR_HP_SOME arm_machP lr_kinds, lr_hp_some (   )  11-15 LibRepP.lux_slot_rep (P_dprimeO_rs), hpP
     TW                   towrite_stmt (   )                    P_dprimeO.v l.111
     Z9                   zstepD 9 = ZArmsGen.op_def_prime ..   P_dprimeO.v l.119 (R4: dsl.c fa6ddf48 l.1065-1084 same)
     want_def_site_stmtO_r2 (      ,          )                 P_dprimeO.v l.117 WD = A_wantdefO_stmt.v l.142
     note_siteG_r2 (      )                                     A_noteGO.v l.74, used in P_dprimeO_n
     tail_generic_r2, acct_from_tailK_r2 (      )               P_tails.v, P_infO_lib.v l.243, used in P_dprimeO_x
     deflatePending_siteO_r2 (         )                        P_dprimeO.v l.113 ZD (ZdStmtDP.v l.166) + def_slot_low11
     deflateReset_siteO_r2, deflatePrime_siteO_r2 (mine)        P_dprimeO.v l.115 ZD2 (ZdStmt2DP.v l.293, l.346) + PA_refileOG
     LR_DEF_UNUSED, LR_DEF_HN_CLEAR, LR_WORDS_APART (   , mine) P_dprimeO_r.v l.162-166, P_dprimeO_rs (lrx_set_n9, the lux_ lemmas)
     BK9, BKK9            bud_keep / blk_keep at 9 (   )        11-15 ArmBudP lift outside the arm proof *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr Bytes FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A09.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_fr_lib PA_lib PA_model PA_mut PA_sites P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_hnO P_u16_u64.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 note_siteG_r2 LibRepDef_r2
     deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2 want_def_site_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A09_walk P_A09_lib P_A09_x P_A09_n P_A09_fr P_A09_p P_A09_rs P_A09_r P_A09_m.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** one byte read, as the model's operand functions say it (11-15 P_dquery_lib.v l.48,    ) *)
Lemma obyte_u8 : forall (v : vmc) P, obyte (mv_frame_end v) P (mv_pc v) = (P_aflag.u8_val v P, P_aflag.u8_pc v).
Proof. intros v P. unfold P_aflag.u8_val, P_aflag.u8_pc, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

(** the three inline bytes are the model's three u8 steps (11-15 P_dprimeO_lib.q9_u8) *)
Lemma q9_u8 : forall (c : vmc) P,
  q9 (mv_frame_end c) P (mv_pc c)
  = (P_aflag.u8_val c P, P_aflag.u8_val (set_pc c (P_aflag.u8_pc c)) P,
     P_aflag.u8_val (set_pc (set_pc c (P_aflag.u8_pc c)) (P_aflag.u8_pc (set_pc c (P_aflag.u8_pc c)))) P,
     P_aflag.u8_pc (set_pc (set_pc c (P_aflag.u8_pc c)) (P_aflag.u8_pc (set_pc c (P_aflag.u8_pc c))))).
Proof.
  intros c P. unfold q9. rewrite obyte_u8.
  set (c1 := set_pc c (P_aflag.u8_pc c)).
  change (obyte (mv_frame_end c) P (P_aflag.u8_pc c)) with (obyte (mv_frame_end c1) P (mv_pc c1)). rewrite obyte_u8.
  set (c2 := set_pc c1 (P_aflag.u8_pc c1)).
  change (obyte (mv_frame_end c) P (P_aflag.u8_pc c1)) with (obyte (mv_frame_end c2) P (mv_pc c2)). rewrite obyte_u8.
  reflexivity.
Qed.

Ltac kpH X PR :=
  eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
    let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
    intros a Ha Y; unfold hnWinO_r2 in Y; destruct Y as [Y|[_ Y]]; try (unfold winVP, P_V_OFF in Y); cbn in Ha; lia].

Section Arm9Top.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis TW : towrite_stmt.
  Hypothesis Z9 : zstepD 9%N = ZArmsGen.op_def_prime raw_malloc raw_free ps_so set_so_ps.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis deflatePrime_siteO_r2 : deflatePrime_siteO_r2_stmt librep hp.
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp.
  Hypothesis LR_DEF_UNUSED : LR_DEF_UNUSED_stmt librep.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis BK9 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 9%N.
  Hypothesis BKK9 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 9%N.

  Theorem dprime_core_r2 : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 9%N.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME TW Z9 want_def_site_stmtO_r2 note_siteG_r2 tail_generic_r2 acct_from_tailK_r2
              deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2 LR_DEF_UNUSED LR_DEF_HN_CLEAR LR_WORDS_APART.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hnw & SBH) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    (* ---- the model: the accounting split off; the arm's own step is op_def_prime ---- *)
    apply PA_sites.implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 9%N d) with (zstepD 9%N d).
    rewrite Z9. unfold ZArmsGen.op_def_prime.
    unfold arm_regsP. rewrite <- P9_ENTRY_arm. unfold wz in *.
    (* ---- the hn word at SPF + 280: the S band as [C8 | CB 232] ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h0 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w280 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
    clear SBw.
    (* ==== +0x87c: hn := 0 ; want_def(V, &hn) ==== *)
    apply PA_fr_lib.implM_prefix'. eapply (p9_s0 _ (ac_sp F) (Z_to_bv 64 w280) m FR fc); [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact MEMI| exact HN0|].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { destruct BAND as (af & rp & B1 & B2). exists af, rp. unfold PCONSTS. split.
      - eapply rw_cells_transport; [exact B1| exact MU1| exact WM1| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia].
      - eapply rw_cells_transport; [exact B2| exact MU1| exact WM1| unfold P_PRIME_OFF; cbn; lia]. }
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MemInvPc librep hp F d st m1 c).
    { eapply (minvc_step1240 librep hp LR_FRAME LR_VM F d d st m m1 _ c c);
        [ exact AOK | exact MI | exact BAND1 | exact MU1 | exact WM1
        | unfold PA_fr_lib.wbelow, P_SAVES_OFF; repeat constructor; cbn; lia
        | exact MI1 | exact ST1 | exact V1 | exact REL | exact WF
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 (winArmP F) (ac_sp F + 280) (ac_sp F + 288)); [exact HP| exact AOK| lia| exact MU1| exact WM1| ].
      intros a Ha. right; right. unfold P_S_OFF, P_SAVES_OFF. lia. }
    assert (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SB0| exact MU1| exact WM1| cbn; lia]).
    assert (HNW_1 : rw_cells psegs m1 (ac_sp F + 264) [CB 8 hnw]) by (eapply rw_cells_transport; [exact SBH| exact MU1| exact WM1| cbn; lia]).
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB2| exact MU1| exact WM1| cbn; lia]).
    (* ==== want_def(V, &hn = SPF + 280): the shared site ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { unfold P9_WANT_DEF. eapply (want_def_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P9_RET_WD) by (unfold P9_RET_WD; cbn; lia).
    unfold wz in *.
    assert (PR12 : presP F (winArmP F) m1 m2).
    { eapply presP_weakenO; [| exact PR2]. intros a Ha. unfold hnWinO_r2 in Ha. destruct Ha as [Ha|[_ Ha]].
      - apply winVP_arm11. exact Ha.
      - right; right. unfold P_S_OFF, P_SAVES_OFF. lia. }
    assert (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 80 scr]) by kpH S0_1 PR2.
    assert (HNW_2 : rw_cells psegs m2 (ac_sp F + 264) [CB 8 hnw]) by kpH HNW_1 PR2.
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 288) [CB 232 h2]) by kpH SH2_1 PR2.
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 1168) [CB 56 loc]) by kpH SB2_1 PR2.
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    (* ==== b <- dsl_choice 18 ;; value <- dsl_u16 (the model) ==== *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (PA_lib.u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    destruct PRE2 as (_ & _ & _ & _ & PL2 & PCFE2 & FEPL2 & _ & _).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| exact (conj (Z.le_refl 0) ltac:(lia)) || (rewrite WRES; lia)]. }
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_choice 18) (A26D.choiceD 18)); [intros st0; apply A26D.dsl_choice_run|].
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB3 & REL3 & WF3 & K3).
    pose proof (PA_model.u8D_prstep d2) as PS3.
    unfold A26D.choiceD. destruct (A26D.u8D d2) as [b d3] eqn:EU3. cbn [fst snd N.eqb] in UB3, REL3, WF3, K3, PS3 |- *.
    set (c3 := set_pc c2 (P_aflag.u8_pc c2)) in *.
    eapply (PA_lib.implMD_run_bind DslPrimD.dsl_u16 A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    pose proof (PA_mut.u16_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UV4 & REL4 & WF4 & K4).
    pose proof K3 as (K3P & _). rewrite K3P in UV4. rewrite K3P in REL4.
    pose proof (PA_mut.u16D_prstep d3) as PS4.
    destruct (A26D.u16D d3) as [value d4] eqn:EU4. cbn [fst snd] in UV4, REL4, WF4, K4, PS4 |- *.
    pose proof (PA_model.prstep_mf _ _ PS3 PC2) as MF23.
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
    pose proof (PA_model.prstep_mf _ _ PS4 PC3) as MF34.
    assert (MF04 : mf 6 d d4).
    { replace 6 with (6 + 0 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF34| lia| lia]. }
    pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3. pose proof (PA_model.prstep_dinv _ _ PS4 PC3 DI3) as DI4.
    assert (K24 : PA_model.dkeep d2 d4) by (eapply PA_model.dkeep_trans; [exact K3| exact K4]).
    pose proof K24 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    set (c4 := set_pc c3 (PA_mut.u16_pc c3 (to_bytes (d_prog d2)))) in *.
    assert (EHV4 : mv_h c4 = mv_h c2 /\ mv_arena c4 = mv_arena c2 /\ pws c4 = pws c2) by (subst c4 c3; unfold pws; vmcbn; repeat split; reflexivity).
    destruct EHV4 as (EHV4 & EAR4 & PWS4).
    pose proof (P_aflag.u8_val_range c2 (to_bytes (d_prog d2))) as BR. rewrite <- UB3 in BR.
    pose proof (P_aflag.u8_val_range c3 (to_bytes (d_prog d2))) as B1R.
    pose proof (P_aflag.u8_val_range (set_pc c3 (P_aflag.u8_pc c3)) (to_bytes (d_prog d2))) as B2R.
    assert (VAL : value = P_aflag.u8_val c3 (to_bytes (d_prog d2)) + 256 * P_aflag.u8_val (set_pc c3 (P_aflag.u8_pc c3)) (to_bytes (d_prog d2)))
      by (rewrite UV4; exact (proj1 (PA_mut.u16_two_u8 c3 (to_bytes (d_prog d2))))).
    assert (BITSR : 0 <= Z.of_N (Z.to_N b mod 18) < 18) by (rewrite <- (bits18_9 b BR); apply Z.mod_pos_bound; lia).
    (* ==== +0x88c: s0 := the stream word ; the three inline bytes ==== *)
    apply PA_fr_lib.implM_prefix'.
    eapply (p9_s1 _ (ac_sp F) pv c2 (to_bytes (d_prog d2)) m2 FR2 fc2);
      [ lia | lia | exact V2 | exact WFC2 | exact MEMI2
      | rewrite F1; unfold u8ro; exact PAY2
      | exact PL2
      | rewrite PA_fr_lib.to_bytes_length in PL2; unfold zlength in *; clear - F1 PL2 PTOP2 CE ALO AL; lia
      | exact PCFE2 | exact FEPL2 | exact PVR | ].
    rewrite (q9_u8 c2 (to_bytes (d_prog d2))).
    intros m3 z10 z11 z12 z13 z14 V3 MU3 WM3 MI3. apply evt_done.
    (* ---- the machine's three bytes are the model's operands ---- *)
    rewrite <- UB3. rewrite (bits18_9 b BR). rewrite VAL.
    (* ---- the invariant at m3 for the model's state after the reads ---- *)
    assert (ECP : set_pc c2 (P_aflag.u8_pc (set_pc c3 (P_aflag.u8_pc c3))) = c4).
    { subst c4. rewrite (proj2 (PA_mut.u16_two_u8 c3 (to_bytes (d_prog d2)))). subst c3. destruct c2; reflexivity. }
    assert (V3' : VAT psegs m3 (ac_sp F + P_V_OFF) c4) by (rewrite <- ECP; exact V3).
    assert (BAND3 : PCONSTS_any F m3).
    { destruct BAND2 as (af & rp & B1 & B2). exists af, rp. unfold PCONSTS. split.
      - eapply rw_cells_transport; [exact B1| exact MU3| exact WM3| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia].
      - eapply rw_cells_transport; [exact B2| exact MU3| exact WM3| unfold P_PRIME_OFF; cbn; lia]. }
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
    assert (MC3 : MemInvPc librep hp F d4 st2 m3 c4).
    { eapply (minvc_step1240 librep hp LR_FRAME LR_VM F d2 d4 st2 m2 m3 _ c2 c4);
        [ exact AOK | exact MC2 | exact BAND3 | exact MU3 | exact WM3
        | unfold PA_fr_lib.wbelow, P_SAVES_OFF; repeat constructor; cbn; lia
        | exact MI3 | exact ST3 | exact V3' | exact REL4 | exact WF4
        | exact EAR4 | exact EHV4 | exact E4A | exact E4H | exact E4T | exact E4B | exact E4P | exact E4C | exact E4S | exact E4N ]. }
    assert (PR23 : presP F (winArmP F) m2 m3).
    { eapply (presP_storeO F st2 (LA2 ++ LBL2) m2 m3 (winArmP F) (ac_sp F + 536) (ac_sp F + 544)); [exact HP2| exact AOK| lia| exact MU3| exact WM3| ].
      intros a Ha. right; right. unfold P_S_OFF, P_SAVES_OFF. lia. }
    assert (PRA3 : presP F (winArmP F) m m3)
      by (eapply PA_fr_lib.presP_trans; [exact PR01| eapply PA_fr_lib.presP_trans; [exact PR12| exact PR23]]).
    assert (S0_3 : rw_cells psegs m3 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact S0_2| exact MU3| exact WM3| cbn; lia]).
    assert (HNW_3 : rw_cells psegs m3 (ac_sp F + 264) [CB 8 hnw]) by (eapply rw_cells_transport; [exact HNW_2| exact MU3| exact WM3| cbn; lia]).
    assert (SH2_3 : rw_cells psegs m3 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2_2| exact MU3| exact WM3| cbn; lia]).
    assert (SB2_3 : rw_cells psegs m3 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB2_2| exact MU3| exact WM3| cbn; lia]).
    assert (HN3 : rw_cells psegs m3 (ac_sp F + 280) [C8 hw]) by (eapply rw_cells_transport; [exact HN2| exact MU3| exact WM3| cbn; lia]).
    destruct w as [[[[slot hnv] z] ds]|].
    2:{ (* ===== want_def gave NULL: DSL_SKIP (stage M's dprime_null_r2) ===== *)
        assert (PV0 : pv = 0) by exact WRES. subst pv.
        cbv beta iota zeta.
        assert (SHX : exists hl3, rw_cells psegs m3 (ac_sp F + P_S_OFF) [CB 240 hl3]).
        { unfold P_S_OFF. eapply rw_band11; [eapply rw_cat11; [exact HN3| exact SH2_3| cbn; lia]| reflexivity]. }
        destruct SHX as [hl3 SHL3].
        eapply (dprime_null_r2 librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 F d d4 m m3 st2 c4 scr hnw hl3 loc FR2 fc2);
          [ exact AOK | exact PKC | exact NOK | exact NLE | exact NSK | exact MC3 | exact DI4 | exact MF04 | exact S0_3 | exact HNW_3
          | exact SHL3 | exact SB2_3 | exact PRA3 | exact FRM2 ]. }
    (* ===== want_def gave the stream at pv: the model's own destructs, then stage M's dprime_merge_r2 ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
    subst hw.
    cbv beta iota zeta.
    destruct (DeflateApi2.deflatePending14_m ds) as [[prc0 pend0] pb0] eqn:EPD0.
    cbv beta iota zeta.
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
    cbv beta iota zeta.
    lazymatch goal with |- context [if ?cnd then (dsr, zr_strm zr, ?h, zr_rc zr) else (ds, z, hnv, Z_OK)] =>
      destruct (if cnd then (dsr, zr_strm zr, h, zr_rc zr) else (ds, z, hnv, Z_OK)) as [[[ds1 z1] hn1] rrc] eqn:ESEL end.
    cbv beta iota zeta.
    lazymatch goal with |- context [Api14.deflatePrime14_m ds1 ?bb ?vv] =>
      destruct (Api14.deflatePrime14_m ds1 bb vv) as [ds2 prc] eqn:EPR end.
    cbv beta iota zeta.
    destruct (DeflateApi2.deflatePending14_m ds2) as [[prc2 pend2] pb2] eqn:EPD2.
    cbv beta iota zeta.
    lazymatch goal with |- implM _ (?MM d4) _ _ _ =>
      eapply (dprime_merge_r2 librep hp LR_FRAME LR_VM LR_KINDS LR_HP_SOME TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2
                deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2 LR_DEF_UNUSED LR_DEF_HN_CLEAR LR_WORDS_APART
                F d d4 m m3 st2 c4 slot z ds hnv pv (Z.of_N (Z.to_N b mod 18))
                (P_aflag.u8_val c3 (to_bytes (d_prog d2))) (P_aflag.u8_val (set_pc c3 (P_aflag.u8_pc c3)) (to_bytes (d_prog d2)))
                prc0 pend0 pb0 dsr zr ds1 z1 hn1 rrc ds2 prc prc2 pend2 pb2 MM scr hnw h2 loc FR2 fc2)
    end;
      [ exact AOK | exact PKC | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC3 | exact DI4 | exact MF04 | exact SLT
      | rewrite E4H; exact NTH2 | rewrite PWS4; exact PWS2 | exact HNR | exact PVP | exact BITSR | exact B1R | exact B2R
      | exact EPD0 | exact ER | exact ESEL | exact EPR | exact EPD2
      | intros NE; destruct (Z.eqb_spec rrc Z_OK) as [E|_]; [exfalso; exact (NE E)| reflexivity]
      | intros E; destruct (Z.eqb_spec rrc Z_OK) as [_|NE]; [reflexivity| exfalso; exact (NE E)]
      | exact S0_3 | exact HNW_3 | exact HN3 | exact SH2_3 | exact SB2_3 | exact PRA3 | exact FRM2 ].
  Qed.

  (** THE ROW'S STATEMENT, word for word: Tr2/Seg/P_A09.P_A09_stmt (= arm_stmtPxB .. 9), by the shared budget lift (   ) *)
  Theorem P_A09_proof : P_A09.P_A09_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME TW Z9 want_def_site_stmtO_r2 note_siteG_r2 tail_generic_r2 acct_from_tailK_r2
              deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2 LR_DEF_UNUSED LR_DEF_HN_CLEAR LR_WORDS_APART BK9 BKK9.
    unfold P_A09.P_A09_stmt.
    exact (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 9%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 9%N dprime_core_r2) BK9 BKK9).
  Qed.
End Arm9Top.
