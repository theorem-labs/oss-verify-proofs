(*                      (api r2          UBSAN, pin                     , lps         ): ARM 0 (OP_INFO) of the r2 UBSan
   target_run, the CORE (arm_stmtP 0) and the top U_A00_stmt (the xB form, RULING    ). Route: 11-15 D17b/DP/Sp/P_infoO.v
   info_O step for step (the inlined-arm frame), with the r2 UBSan walk (U_A00_walk) and the r2 model op Op0_r2.op_info_r2
   (R4). Hypotheses: see the Section. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD ArmKitP SpinePure BudDef BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A00.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 note_siteG_r2 report_siteGP_r2 minv_reframe_r2 ArmBud_r2 u8_pre_ofA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op0_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A00_walk U_A00_lib.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** compressBound on a 20-bit length (11-15 D17b/DU/Sp/U_zmisc.v:125 compressBound_small, restated by    ) *)
Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= compressBound_m n < 2^21.
Proof.
  intros n Hn. unfold compressBound_m, wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.

Section ArmU0.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the laws of the representation (11-15 D17b/DU/Sp/U_info.v:103 LR_FRAME, :106 LR_VM; RULING      the arm_machP field
      shapes lr_frame, lr_vm over the free librep) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (** U_info.v:127 (RULING    ) *)
  Hypothesis TW : towrite_stmt.
  (** the arm-family equation (U_info.v:129, carried by RULING R4 to the r2 op of sites/ops/Op0_r2.v) *)
  Hypothesis Z0 : zstepD 0%N = op_info_r2 ps_so set_so_ps.
  (** the budget lift (RULING    ) *)
  Hypothesis BK0 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 0%N.
  Hypothesis BKK0 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 0%N.
  (** the shared sites (        R3,    ,                       <name>.v) *)
  Hypothesis zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis strlen_spec_r2 : strlen_spec_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis minv_reframe_r2 : minv_reframe_r2_stmt librep hp.
  Hypothesis u8_pre_ofA_r2 : u8_pre_ofA_r2_stmt hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  Theorem info_U_r2_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 0%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    destruct (u8_pre_ofA_r2 F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
    pose proof BAND as (af & rp & PC).
    assert (C96 : rw_cells psegs m (ac_sp F + 96) [C8 (Z_to_bv 64 0xfffff)]).
    { destruct PC as (_ & PCa & _). unfold P_BAND_OFF, const_cells in PCa.
      exact (proj1 (proj1 (rw_cells_app psegs m (ac_sp F + 96) [_] _) PCa)). }
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 0%N d) with (zstepD 0%N d).
    rewrite Z0. unfold op_info_r2.
    unfold arm_regsP. rewrite <- U0_ENTRY_arm. unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    (* ---- the model: sl <- dsl_u32 ---- *)
    eapply (implMD_run_bind DslPrimD.dsl_u32 u32DO); [intros st0; apply dsl_u32_runO|].
    destruct (u32DO_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (U1 & U2). fold P in U1, U2.
    rewrite U1, U2. cbv zeta.
    pose proof (u32_bounds (mv_frame_end c) P (mv_pc c) ltac:(rewrite E3, E5; lia)) as (UR32 & UP32).
    fold (u32_val c P) in UR32. fold (u32_pc c P) in UP32. rewrite E3, E5 in UP32.
    set (n := Z.land (u32_val c P) 1048575) in *.
    pose proof (land20_range (u32_val c P)) as NR. fold n in NR.
    pose proof (compressBound_small n NR) as [_ CBR].
    assert (FLR : 0 <= zlibCompileFlags_m < 2^32) by (unfold zlibCompileFlags_m; lia).
    (* ==== target_run+0x328 .. the note's call, on the machine ==== *)
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite E1; unfold u8ro; subst P; exact PAY).
    apply implM_prefix.
    eapply (u0_h zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 _ (ac_sp F) c P (ac_lo F) m FR fc);
      [lia| lia| exact V| exact PB| exact MEMI| exact PRE| exact ST| lia| unfold zlength in *; lia| exact C96|].
    intros m1 V1 PB1 MI1 ST1 MU1 WM1.
    apply evt_done. fold n.
    set (c1 := set_pc c (u32_pc c P)) in *.
    set (d1 := sd_pc d (u32_pc c P)) in *.
    assert (EOB1 : d_out_bytes d1 = d_out_bytes d) by reflexivity.
    assert (EPC1 : d_pc d1 = u32_pc c P) by reflexivity.
    assert (EFE1 : d_fe d1 = d_fe d) by reflexivity.
    assert (DI1 : dinv d1) by (apply dinv_sd_pc; [exact DI| lia]).
    assert (MF1 : mf 0 d d1) by (apply mf_sd_pc; lia).
    assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1) by (apply vm_rel_set_pc; exact REL).
    assert (WF1 : vm_wf d1) by (exact (di_wf _ DI1)).
    assert (BAND1 : PCONSTS_any F m1).
    { exists af, rp. destruct PC as (Pa & Pb & Pc). unfold PCONSTS.
      split; [| split]; (eapply rw_cells_transport; [eassumption| exact MU1| exact WM1| cbn; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia]). }
    assert (MC1' : MemInvP librep hp F d1 st m1).
    { eapply (minv_reframe_r2 LR_FRAME LR_VM F d d1 st m m1 _ c c1 LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL1| exact WF1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    destruct MC1' as (c1' & MC1).
    assert (PR01 : presP F (winVP F) m m1).
    { eapply (presP_of_munchV F st (LA ++ LBL) m m1 _); [exact HP| exact CE| lia| exact MU1| exact WM1|].
      repeat constructor; cbn; unfold P_V_OFF; lia. }
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (cbn; lia).
    (* ==== the note ==== *)
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d1 st m1 c1' ZF_info_flags_r2 (info_line_r2 n)
                [PA_lu zlibCompileFlags_m; PA_lu (compressBound_m n)] U0_FMT [] []).
      - (* N1  pactx_ok F *) exact AOK.
      - (* N2  MINVC F d st m c *) exact MC1.
      - (* N3  FRAME: none *) apply rw_cells_nil17; lia.
      - (* N4  FRAME-SIZE *) cbn; lia.
      - (* N5  SP-ALIGN *) exact A16.
      - (* N6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* N7  STW-BYTES: no stack word *) cbn [u64s map app concat]; apply bytes_at_nil; lia.
      - (* N8  FMT *) vm_compute; reflexivity.
      - (* N9  ARGS *)
        cbn [args_static_r2 arg_static_r2 app].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]| exact I].
      - (* N10 RENDERS *) unfold info_line_r2, nl; apply zline_info_r2; lia.
      - (* N11 FP-CALLS *) vm_compute; reflexivity.
      - (* N12 LINE-LEN *) apply info_line_r2_len.
      - (* N13 LINE-BYTES *) apply info_line_r2_bytes.
      - (* N14 STW-TOP *) unfold zlength; cbn [length Z.of_nat]; lia.
      - (* N15 OUT-ROOM *) exact OB1.
      - (* N16 frm0 fc *) exact FRM. }
    cbv beta. intros [] d2' st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & -> & FRM2 & Ed2 & MC2 & FRc2 & PR12 & MU2 & WM2).
    cbn [snd] in Ed2. subst d2'. cbn [snd] in MC2.
    set (l1 := info_line_r2 n) in *.
    pose proof (info_line_r2_len n) as LL1. fold l1 in LL1.
    destruct (vnote_d_r2_facts l1 d1 ltac:(lia) OB1 DI1 ltac:(cbn; lia)) as (DI2 & MF12 & PC2 & FE2 & OBE2).
    set (d2 := vnote_d_r2 true l1 d1) in *.
    match type of MC2 with MemInvPc _ _ _ _ _ _ ?cx => set (c2 := cx) in * end.
    rewrite (ret_pc_even U0_RET_NOTE) by (unfold U0_RET_NOTE; cbn; lia).
    (* ==== target_run+0x364: strlen(version) ; the report ==== *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (zver_rom m2 MEMI2) as (VSTR & VNONUL & VLEN).
    apply implM_prefix.
    eapply (u0_s6 strlen_spec_r2 _ (ac_sp F) (to_bytes zlibVersion_m) (to_bytes zver_slack) m2 FR2 fc2);
      [lia| exact VSTR| exact VNONUL| | exact MEMI2|].
    { rewrite VLEN. change (Z.of_nat (length (to_bytes zver_slack))) with 7.
      match goal with |- ?x mod 8 <= 7 => pose proof (Z.mod_pos_bound x 8 ltac:(lia)) as MB; clear - MB; lia end. }
    intros m3 z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 MU3 WM3 MI3 BY3.
    assert (BAND3 : PCONSTS_any F m3).
    { destruct BAND2 as (af2 & rp2 & (Pa & Pb & Pc)). exists af2, rp2. unfold PCONSTS.
      split; [| split]; (eapply rw_cells_transport; [eassumption| exact MU3| exact WM3| cbn; exact I]). }
    assert (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c2) by (unfold VAT in *; eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| cbn; exact I]).
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; exact I]).
    assert (MC3' : MemInvP librep hp F d2 st2 m3).
    { eapply (minv_reframe_r2 LR_FRAME LR_VM F d2 d2 st2 m2 m3 [] c2 c2 LA2 LBL2 errv2);
        try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                  | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND3| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH2).
      all: try constructor.
      all: unfold zlength in *; lia. }
    destruct MC3' as (c3 & MC3).
    assert (PR23 : presP F (winVP F) m2 m3) by (exact (presP_of_munch_nil F _ m2 m3 MU3 WM3)).
    replace (Z.of_nat (length (to_bytes zlibVersion_m))) with (zlength zlibVersion_m) by (vm_compute; reflexivity).
    apply evt_done.
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by lia.
    eapply implMD_bind.
    { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d2 st2 m3 c3 (s"  version") zlibVersion_m
                U0_STR_VERSION A_ZVERSION 0 []).
      - (* R1  pactx_ok F *) exact AOK.
      - (* R2  MINVC *) exact MC3.
      - (* R3  FRAME: none *) apply rw_cells_nil17; lia.
      - (* R4  FRAME-SIZE *) cbn; lia.
      - (* R5  SP-ALIGN *) exact A16.
      - (* R6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
      - (* R7  WHAT-ROW *) vm_compute; reflexivity.
      - (* R8  WHAT-LEN *) cbn; lia.
      - (* R9  RV-RANGE *) lia.
      - (*     P-BYTES *)
        cbv; repeat first [apply Forall_nil| apply Forall_cons; [split; [discriminate| reflexivity]|]].
      - (*     P-ROM *) exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY3)).
      - (*     P-LOW (UBSan: 0 < P) *) unfold A_ZVERSION; lia.
      - (*     P-HIGH *) unfold A_ZVERSION, zlength; cbn; lia.
      - (*     OUT-ROOM *) exact OB2.
      - (*     frm0 fc *) exact FRM2. }
    cbv beta. intros [] d4' st4 ms4 PO4.
    destruct PO4 as (p0 & p1 & p2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & FR4 & fc4 & m4 & -> & FRM4 & Ed4 & MC4 & FRc4 & PR34 & MU4 & WM4).
    cbn [snd] in Ed4. subst d4'. cbn [snd] in MC4.
    set (l2 := firstn 239 (report_line (s"  version") 0 zlibVersion_m)) in *.
    assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; clear; lia).
    destruct (vnote_d_r2_facts l2 d2 LL2 OB2 DI2 ltac:(lia)) as (DI4 & MF24 & PC4 & FE4 & OBE4).
    set (d4 := vnote_d_r2 true l2 d2) in *.
    match type of MC4 with MemInvPc _ _ _ _ _ _ ?cx => set (c4 := cx) in * end.
    rewrite (ret_pc_even U0_RET_REP) by (unfold U0_RET_REP; cbn; lia).
    (* the window from m to m4: V alone *)
    assert (PR04 : presP F (winVP F) m m4).
    { eapply presP_trans; [exact PR01|]. eapply presP_trans; [exact PR12|]. eapply presP_trans; [exact PR23| exact PR34]. }
    assert (PSCR4 : pscratch F m4) by (exact (pscratch_presV F m m4 AOK PSCR PR04)).
    assert (PRA4 : presP F (winArmP F) m m4) by (eapply presP_mono; [exact (winVP_winArmP F)| exact PR04]).
    assert (MF04 : mf 2 d d4).
    { replace 2 with (0 + 1 + 1) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MF1| exact MF12| lia| lia]| exact MF24| lia| lia]. }
    assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    (* ==== ret DSL_OK ; target_run+0x390: j +0x2528 ; li s10,0 ; j +0x2944 ; the rc 0 tail ; the accounting ==== *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 0%N d d4 m m4 st4 c4 DSL_OK AOK NOK NLE NSK ltac:(unfold DSL_OK; lia) MC4 PSCR4 PRA4 DI4 AF4)
      as (WFC4 & V4 & MEMI4 & SP0 & SPB & PRIME4 & TK).
    eapply (u0_s8 tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c4 m4 FR4 fc4); [exact WFC4| exact V4| exact PRIME4| exact MEMI4|].
    exact (TK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR4 fc4 FRM4).
  Qed.

  (** THE SEGMENT: U_A00_stmt = arm_stmtPxB 0, by the shared budget lift (sites/du/ArmBud_r2, PROVED) *)
  Theorem U_A00_proof : U_A00_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A00_stmt.
    eapply arm_stmtPxB_of0; [apply arm_stmtPx_of; exact info_U_r2_core| exact BK0| exact BKK0].
  Qed.
End ArmU0.
