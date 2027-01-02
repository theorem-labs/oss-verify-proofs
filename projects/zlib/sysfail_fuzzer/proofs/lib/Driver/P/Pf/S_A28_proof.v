(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_plan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model minvc_sysS P_aflag PA_lib TakeModelS P_stage PA_stageS P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require P_take_S P_take_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require report_siteGPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A28_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A28.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma u8_model28 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  P_aflag.u8_val c (to_bytes (d_prog d)) = (if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
Proof.
  intros d c E1 E2 BY P0. unfold P_aflag.u8_val. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE].
  - rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT). apply PA_fr_lib.zbyte_at_to_bytes; assumption.
  - rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE). reflexivity.
Qed.
Lemma u8_pc_model28 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  P_aflag.u8_pc c = (if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
Proof.
  intros d c E1 E2. unfold P_aflag.u8_pc. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE];
    [rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT)| rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE)]; reflexivity.
Qed.
Lemma sd_pc_same28 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc28 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc28 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc28 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. pose proof (vm_wf_sd_pc28 d x (di_wf d DI) R) as W'.
  destruct d. destruct DI. constructor; cbn in *; assumption.
Qed.

 
Lemma presS_of_munch_out28 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

Lemma zt_same28 : forall t : DslZlibS.zt,
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t) = t.
Proof. intros t. destruct t. reflexivity. Qed.

 
Lemma vm_rel_t28 : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_t28 : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma mf_t28 : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma zt_errno_same28 : forall (t : DslZlibS.zt) s',
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t s') (DslZlibS.zt_errno t) = DslZlibS.zt_set_sys t s'.
Proof. intros t s'. destruct t. reflexivity. Qed.

 
Lemma bytes_at_nil28 : forall m A, 0 <= A <= 2^64 -> bytes_at psegsS m A [].
Proof.
  intros m A R. cbn. split; [lia|]. split; [cbn [length Z.of_nat]; lia|].
  intros i Hi. exfalso. cbn [length] in Hi. lia.
Qed.

 
Lemma to_bytes_unsigned28 : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  apply Forall_cons_iff in H as [Hx Hl]. unfold to_bytes in *. cbn [map].
  rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact Hx.
Qed.

Section Arm28S.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis report_siteGPS : report_siteGPS.report_siteGPS_stmt.
  Hypothesis Z28S : zstepS 28%N = SysArmsS.op_sys_plan ps_so set_so_ps.
  Hypothesis BK28S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 28%N.
  Hypothesis BKK28S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 28%N.

  Theorem plan_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 28%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GROOM _.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((28 =? 27)%N) with false. change ((28 <=? 28)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z28S. unfold SysArmsS.op_sys_plan.
    rewrite <- S_P_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof WF as WF0. destruct WF0 as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL _ _ _ _ _].
     
    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (pc1 := if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
    set (d1 := sd_pc d pc1).
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    match goal with |- implM _ _ _ _ ?MS0 => set (ms0 := MS0) end.
    unfold dsl_choice.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 7)%N, d1) /\ s' = st /\ ms' = ms0).
    { eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = st /\ ms' = ms0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b0, d1, pc1. destruct (d_fe d <=? d_pc d); [rewrite sd_pc_same28|]; reflexivity.
      - intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->. subst ms0.
    set (kz := Z.of_N (Z.to_N b0 mod 7)).
    assert (KZ : kz = b0 mod 7) by (unfold kz; rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
    assert (KZR : 0 <= kz < 7) by (rewrite KZ; apply Z.mod_pos_bound; lia).
     
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    pose proof (PA_lib.u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & U8P & PAYP0 & PAYT0).
    apply PA_fr_lib.implM_prefix'.
    eapply (s28_choice _ (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) m FR fc);
      [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact U8P|].
    intros m1 z10 z11 z12 V1 MI1 MU1 WM1.
    assert (UV : P_aflag.u8_val c (to_bytes (d_prog d)) = b0) by (apply u8_model28; [exact E3| exact E5| exact WP| lia]).
    assert (UPC : P_aflag.u8_pc c = pc1) by (apply u8_pc_model28; [exact E3| exact E5]).
    rewrite UV in *. rewrite UPC in V1. rewrite <- KZ.
    assert (PCB : d_op_off d <= pc1 <= d_fe d) by (unfold pc1; destruct (Z.leb_spec (d_fe d) (d_pc d)); lia).
    assert (STV : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact ST| exact MU1| exact WM1| cbn; unfold S_V_OFF; split; [lia| exact I]]. }
    assert (MC1 : MemInvSc librep hp F d1 st m1 (set_pc c pc1)).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d1 st m m1 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c
                (set_pc c pc1));
        first [ exact AOK| exact MC| exact MU1| exact WM1| exact MI1| exact STV| exact V1
              | (apply vm_rel_sd_pc28; exact REL) | (apply vm_wf_sd_pc28; [exact WF| exact PCB])
              | reflexivity | (unfold d1; destruct d; reflexivity) | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF; lia) ]. }
    assert (DI1 : dinv d1) by (apply dinv_sd_pc28; [exact DI| exact PCB]).
    assert (MF1 : mf 0 d d1) by (apply mf_sd_pcG; unfold pc1; destruct (Z.leb_spec (d_fe d) (d_pc d)); lia).
    assert (LOC1 : rw_cells psegsS m1 (ac_sp F - 336) [Cells.CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize]. unfold S_V_OFF. split; [lia| exact I]. }
    assert (SV1 : rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MU1| exact WM1|].
      cbn [disjoint_from]. rewrite cells_size_map_C8G, LSV. unfold S_V_OFF, S_DS_SAVES_OFF. split; [lia| exact I]. }
     
    apply evt_done.
    change (Z.to_N SysState.PLAN_MAX) with 256%N.
    eapply (PA_lib.implMD_run_bind _ (A26D.takeD 256)); [intros st0; apply A26D.dsl_take_run|].
    destruct (proj1 (MemInvSc_NL librep hp F d1 st m1 (set_pc c pc1)) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZ1).
    pose proof (PA_lib.u8_pre_ofA hp F d1 st m1 (set_pc c pc1) LA1 LBL1 AOK V1' REL1 WF1 CH1 HP1 IB11 IB21 IB31)
      as (WFC1 & U8P1 & PAYP & PAYT).
    pose proof (PA_stageS.take_sim hp (ac_pay F) (ac_cfg F) 256 d1 (set_pc c pc1) REL1 WF1 ltac:(lia)) as (SBY & SR & SW & SK).
    set (P := to_bytes (d_prog d1)) in *.
    unfold P_stage.take_src in SBY, SR. cbn [fst snd] in SBY, SR. change (Z.of_N 256) with 256 in SBY, SR.
    pose proof (PA_stageS.takeD_prstep 256 d1) as PS.
    pose proof (PA_stageS.takeD_bytes 256 d1 (vw_prog _ WF1)) as FBI.
    set (e := fst (A26D.takeD 256 d1)) in *. set (d2 := snd (A26D.takeD 256 d1)) in *.
    set (c1 := set_pc c pc1) in *.
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (PA_model.mf_pcfe _ _ _ MF1).
    assert (MF2 : mf 0 d1 d2) by (apply PA_model.prstep_mf; [exact PS| exact PC1]).
    assert (DI2 : dinv d2) by (eapply PA_model.prstep_dinv; [exact PS| exact PC1| exact DI1]).
     
    pose proof (rw_cells_split_CB psegsS m1 (ac_sp F - 336) [] 232 loc [] [112%nat; 8%nat; 112%nat] LOC1
                  ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (Cells.CB _ ?x0 :: Cells.CB _ ?x1 :: Cells.CB _ ?x2 :: _) =>
      set (j0 := x0) in LS; set (j1 := x1) in LS; set (j2 := x2) in LS end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS) as [LB0 LS']. cbn [cells_size csize Nat.add] in LS'.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS') as [LB1 LB2]. cbn [cells_size csize Nat.add] in LB2.
    clear LS LS'.
    change (Z.of_nat 112) with 112 in LB1, LB2. change (Z.of_nat 8) with 8 in LB2.
    replace (ac_sp F - 336 + 112 + 8) with (ac_sp F - 336 + 120) in LB2 by lia.
    apply P_stage.rw_cells_CB8_C8 in LB1.
     
    assert (SPL : AddrPS.img_hi <= ac_sp F - 336) by (clear - AL ALO ARS; lia).
    assert (SPH : ac_sp F - 336 + 336 < 2^64) by (clear - ATR AB47; lia).
    apply PA_fr_lib.implM_prefix'.
    apply (s28_s0 _ (ac_sp F - 336)); [exact SPL| exact SPH|].
    destruct (stk_split psegsS m1 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST1 ltac:(lia)) as [STL1 STH1].
    assert (PGE : mv_prog c1 = ac_pay F) by exact E1.
    assert (PLE : mv_prog_len c1 = zlength (d_prog d1)) by (first [exact E2| (unfold c1, d1; cbn; rewrite E2; reflexivity)]).
    assert (PAYU1 : u8ro psegsS m1 (mv_prog c1) P) by (unfold u8ro; rewrite PGE; exact PAY1).
    assert (OAM : (ac_sp F - 336 + 112) mod 8 = 0) by (clear - SPD16; Z.div_mod_to_equations; lia).
    assert (OAV : ac_sp F - 336 + 112 + 8 <= ac_sp F + S_V_OFF \/ ac_sp F + S_V_OFF + VSIZE <= ac_sp F - 336 + 112)
      by (left; unfold S_V_OFF; clear; lia).
    assert (OAS : ac_sp F - 336 + 112 + 8 <= ac_sp F - 336 - 32 \/ ac_sp F - 336 <= ac_sp F - 336 + 112) by (right; clear; lia).
    assert (OAP : ac_sp F - 336 + 112 + 8 <= mv_prog c1 \/ mv_prog c1 + mv_prog_len c1 <= ac_sp F - 336 + 112).
    { right. rewrite PGE, PLE. clear - PAYT AL ALO ARS. unfold zlength in *. lia. }
    assert (PLO : mv_prog c1 + mv_prog_len c1 <= ac_lo F) by (rewrite PGE, PLE; clear - PAYT ALO; unfold zlength in *; lia).
    assert (LO32 : ac_lo F + 32 <= ac_sp F - 336) by (clear - ARS; lia).
    assert (SP8 : (ac_sp F - 336) mod 8 = 0) by (clear - SPD16; Z.div_mod_to_equations; lia).
    assert (SPV : ac_sp F - 336 <= ac_sp F + S_V_OFF) by (unfold S_V_OFF; clear; lia).
    eapply evt_cut.
    { eapply (P_take_S_proof.P_dsl_take_S (ac_sp F - 336) (ac_sp F + S_V_OFF) (ac_sp F - 336 + 112) c1 P 256 (ac_lo F) _ m1
                FR fc);
        first [ exact V1' | exact PAYU1 | exact MEMI1 | exact U8P1 | exact LB1 | exact OAM | exact OAV | exact OAS | exact OAP
              | exact STL1 | exact LO32 | exact SP8 | exact SPV | exact PLO | (clear; lia)
              | (match goal with |- ?G => idtac "S28_TAKE_LEFT" G end; fail 1) ]. }
    cbv beta. intros ms' PO. unfold P_take_S.P_dsl_take_S_post in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2).
    rewrite (ret_pc_even S_P_RET_TAKE) by (unfold S_P_RET_TAKE; cbn; lia).
    set (c2 := TakeModelS.take_vmc c1 P 256) in *.
    set (w := TakeModelS.take_w c1 P 256) in *.
     
    destruct (stk_split psegsS m1 (ac_sp F - 336) (ac_sp F - 336 + 112) (ac_sp F) STH1 ltac:(lia)) as [STa STbc].
    destruct (stk_split psegsS m1 (ac_sp F - 336 + 112) (ac_sp F - 336 + 120) (ac_sp F) STbc ltac:(lia)) as [_ STc].
    assert (STa2 : stk psegsS m2 (ac_sp F - 336) (ac_sp F - 336 + 112)).
    { eapply (stk_transport_disjoint psegsS); [exact STa| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold S_V_OFF. clear. repeat split; try exact I; lia. }
    assert (STc2 : stk psegsS m2 (ac_sp F - 336 + 120) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STc| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold S_V_OFF. clear. repeat split; try exact I; lia. }
    assert (STb2 : stk psegsS m2 (ac_sp F - 336 + 112) (ac_sp F - 336 + 120)).
    { pose proof (stk_of_rw_cells psegsS m2 _ _ OC2) as X. cbn [cells_size csize Nat.add] in X.
      replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) in X by lia. exact X. }
    assert (ST2F : stk psegsS m2 (ac_lo F) (ac_sp F)).
    { refine (stk_merge psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST2
                (stk_merge psegsS m2 (ac_sp F - 336) (ac_sp F - 336 + 112) (ac_sp F) STa2
                   (stk_merge psegsS m2 (ac_sp F - 336 + 112) (ac_sp F - 336 + 120) (ac_sp F) STb2 STc2 ltac:(lia))
                   ltac:(lia)) ltac:(lia)). }
    pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC2 : MemInvSc librep hp F d2 st m2 c2).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d2 st m1 m2 _ c1 c2);
        first [ exact AOK | exact MC1 | exact MU2 | exact WM2 | exact MI2 | exact ST2F | exact V2 | exact SR | exact SW
              | reflexivity
              | exact KP | exact KC | exact KFE | exact KH | exact KT | exact KA | exact KB | exact KS | exact KN
              | exact KOB | exact KOW | exact KDG | exact KTE
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - ALO ARS; lia)
              | (let pp := fresh "pp" in let rr := fresh "rr" in let EPS := fresh "EPS" in
                 destruct PS as (pp & rr & EPS & _); rewrite EPS; apply Z.le_refl)
              | (match goal with |- ?G => idtac "S28_MC2_LEFT" G end; fail 1) ]. }
     
    pose proof U8P1 as (WFc1 & ALc1 & VPc1 & VBc1 & PLc1 & PCFE1 & FEPL1 & PPc1 & SEPc1).
    pose proof (wf_pc c1 WFc1) as RPC1. unfold zu64 in RPC1.
    pose proof (P_stage.take_w_range c1 P 256 ltac:(lia) PCFE1) as (TW0 & TW1 & TW2). fold w in TW0, TW1, TW2.
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c1) P (mv_pc c1) PCFE1) as [U16R PC1R].
    change (snd (P_u16_u64.u16_fun (mv_frame_end c1) P (mv_pc c1))) with (TakeModelS.u16_pc c1 P) in PC1R.
    assert (LENE : length e = Z.to_nat w).
    { pose proof (f_equal (@length _) SBY) as SL. rewrite PA_fr_lib.to_bytes_length, length_firstn, length_skipn in SL.
      rewrite SL. clear - TW0 TW1 FEPL1 PLc1 PC1R RPC1. unfold zlength in *. lia. }
    assert (LW : Z.of_nat (length e) = w) by (rewrite LENE; clear - TW0; lia).
    set (pt := P_take_S.take_ptrS c1 P) in *.
    pose proof ATOP_hi as AH.
    assert (PTB : 0 < pt < 2^64 /\ (0 < w -> pt = mv_prog c1 + TakeModelS.u16_pc c1 P)).
    { unfold pt, P_take_S.take_ptrS. cbv zeta.
      destruct (Z.ltb_spec (TakeModelS.u16_pc c1 P) (mv_frame_end c1)) as [LT|GE].
      - split; [| intros _; reflexivity]. rewrite PGE. clear - PAYP PAYT PC1R RPC1 LT FEPL1 PLc1 PLE AH. unfold zlength in *. lia.
      - split; [unfold P_take_S.S_EMPTY_STR; clear; lia|]. intros POS. exfalso. clear - POS GE TW1. lia. }
    assert (ENTS : 0 < w -> bytes_at psegsS m2 pt (to_bytes e)).
    { intros POS. rewrite (proj2 PTB POS), PGE, SBY.
      unfold u8ro in PB2. rewrite PGE in PB2.
      pose proof (P_stage.bytes_at_skipnP m2 (ac_pay F) P (Z.to_nat (TakeModelS.u16_pc c1 P)) PB2) as SK1.
      replace (Z.of_nat (Nat.min (Z.to_nat (TakeModelS.u16_pc c1 P)) (length P))) with (TakeModelS.u16_pc c1 P) in SK1
        by (clear - PC1R RPC1 FEPL1 PLc1 TW1 PCFE1; unfold zlength in *; lia).
      apply P_stage.bytes_at_firstnP. exact SK1. }
     
    apply evt_done.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    assert (DT2 : d_t d2 = d_t d) by exact KT.
    rewrite DT2. rewrite LW.
    set (sy := DslZlibS.zt_sys (d_t d)).
    apply PA_fr_lib.implMD_modify_bind.
    set (sPl := SysState.sysm_plan sy kz e w false).
    set (d3 := sd_t d2 (DslZlibS.zt_set_sys (d_t d) sPl)).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s28_s1 _ (ac_sp F - 336) m2 FR fc); [exact SPL| exact SPH| exact OC2|].
    destruct (proj1 (MemInvSc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2' & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2' & AUX2 & GZ2).
    rewrite DT2 in ERR2, SYS2. fold sy in SYS2.
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
      reflexivity. }
    destruct (stk_split psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST2' ltac:(lia)) as [STL2 STH2].
    assert (PTU : bv_unsigned (Z_to_bv 64 pt) = pt) by (apply unsigned_lit; lia).
    pose proof BR as (R1 & R2 & R3 & R4 & R5).
    change (d_prog d1) with (d_prog d) in PLE, PAYT.
    assert (APART : 0 < w -> TrampSysStmt.buf_apart AddrPS.d_fabsent 32 pt w (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 RATP)).
    { intros POS. right. rewrite SPDR, EA, (proj2 PTB POS), PGE.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - R1 R2 R3 R4 R5 IB1 IB2 IB3 PAYT TW1 FEPL1 PLc1 PLE PC1R RPC1 AL ALO ARS. unfold zlength in *.
      first [lia | (repeat match goal with H : ?T |- _ => idtac "HYP" H T; revert H end;
                    match goal with |- ?G => idtac "GOAL" G end; fail)]. }
    eapply evt_cut.
    { pose proof F_tramp_sysm_plan.tramp_sysm_plan_spec as G.
      unfold TrampSysStmt.tramp_sysm_plan_stmt in G.
      specialize (G (Z_to_bv 64 S_P_RET_PLAN) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 kz) (Z_to_bv 64 kz) (Z_to_bv 64 pt) (Z_to_bv 64 w)
                    y13 y14 a5 a6 a7 (Z_to_bv 64 w) (Z_to_bv 64 pt) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m2 sy kz w
                    (ac_lo F) (to_bytes e)).
      apply G; clear G.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS2 (conj STL2 (conj _ (conj MEMI2 (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - reflexivity.
      - clear - KZR. lia.
      - reflexivity.
      - clear - TW0 TW2. lia.
      - intros _. rewrite PTU. destruct (Z.eq_dec w 0) as [W0|WPOS].
        + assert (E0 : to_bytes e = []) by (rewrite SBY, W0; reflexivity).
          rewrite E0. split; [apply bytes_at_nil28; clear - PTB; lia|].
          split; [rewrite W0; reflexivity| left; rewrite W0; reflexivity].
        + split; [apply ENTS; clear - TW0 WPOS; lia|].
          replace (SysState.zmin w SysState.PLAN_MAX) with w
            by (unfold SysState.zmin, SysState.PLAN_MAX; destruct (Z.ltb_spec w 256) as [Hw|Hw]; clear - TW2 Hw; lia).
          split; [rewrite PA_fr_lib.to_bytes_length, LENE; reflexivity| apply APART; clear - TW0 WPOS; lia]. }
    cbv beta. intros ms3 (r3 & u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m3
                          & -> & MU3 & WM3 & MI3 & STK3 & SYS3).
    rewrite (ret_pc_even S_P_RET_PLAN) by (unfold S_P_RET_PLAN; cbn; lia).
    rewrite SPDR in MU3, STK3. rewrite PTU in SYS3.
    rewrite (to_bytes_unsigned28 e FBI) in SYS3.
    replace (pt =? 0) with false in SYS3 by (symmetry; apply Z.eqb_neq; clear - PTB; lia).
    fold sPl in SYS3.
     
    assert (OUTH : forall a, a < ATOP -> (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
              outside ([(ac_sp F - 336 - 32, ac_sp F - 336)] ++ minvc_sysS.sys_winS) a).
    { intros a H1 H2. clear - H1 H2 AL ALO ARS. unfold minvc_sysS.sys_winS. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc3 : munch ([(ac_sp F - 336 - 32, ac_sp F - 336)] ++ minvc_sysS.sys_winS) m2 m3).
    { unfold minvc_sysS.sys_winS. cbn [app] in MU3 |- *. refine (munch_weaken _ _ _ _ _ MU3).
      intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact I]]. }
    assert (ERR3 : rw_cells psegsS m3 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply (rw_cells_transport psegsS); [exact ERR2| exact MU3| exact WM3|].
      cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - AL ALO ARS. split; [lia| split; [lia| exact I]]. }
    assert (STH3 : stk psegsS m3 (ac_sp F - 336) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STH2| exact MU3| exact WM3|].
      cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
      clear - AL ALO ARS. split; [lia| split; [lia| exact I]]. }
    assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsS m3 (ac_lo F) (ac_sp F - 336) (ac_sp F) STK3 STH3 ltac:(lia)).
    assert (V3 : VAT psegsS m3 (ac_sp F + S_V_OFF) c2).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V2'| exact MU3| exact WM3|].
      cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_V_OFF.
      clear - AL ALO ARS. split; [lia| split; [lia| exact I]]. }
    assert (LR3 : librep m3 d3 (pws c2) LA2 LBL2).
    { apply (LR_TSYS m2 m3 d2 d3 (pws c2) LA2 LBL2 sPl (DslZlibS.zt_errno (d_t d)) LR2); try reflexivity;
        try (unfold d3; cbn [d_t sd_t]; rewrite DT2; symmetry; apply zt_errno_same28); try (destruct (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EZ); rewrite <- DT2; exact EZ).
      intros a Ha. apply MUc3.
        assert (AR : 0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
            clear - Hr Q1 Q4 Q5 AL. lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
            clear - Hr Q1 Q4 Q5 AL. lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; clear - AR AH; lia).
        destruct AR as [[A1 A2]|A3]; [apply OUTH; clear - A1 A2; lia|].
        unfold minvc_sysS.sys_winS. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        clear - A3 AL ALO ARS. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MC3 : MemInvSc librep hp F d3 st m3 c2).
    { eapply (minvc_sysS.minvc_sysS librep hp F d2 d3 st m2 m3 [(ac_sp F - 336 - 32, ac_sp F - 336)] c2 c2 LA2 LBL2 sPl
                (DslZlibS.zt_errno (d_t d)) AOK NL2); try reflexivity.
      all: first [ exact MUc3 | exact WM3 | exact MI3 | exact ST3 | exact SYS3 | exact ERR3 | exact V3 | exact LR3
                 | exact (vm_rel_t28 hp _ _ d2 c2 _ REL2) | exact (vm_wf_t28 d2 _ WF2)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - ALO ARS; lia)
                 | (unfold d3; cbn [d_t sd_t]; rewrite DT2; symmetry; apply zt_errno_same28)
                 | (match goal with |- ?G => idtac "S28_MC3_LEFT" G end; fail 1) ]. }
     
    assert (ZLE : zlength e = w) by (unfold zlength; exact LW).
    rewrite <- ZLE.
    apply s28_s2. apply evt_done.
    assert (Z0 : 0 <= 0) by reflexivity. assert (Z1 : 0 <= 1) by (clear; lia).
    assert (PC2 : d_pc d2 <= d_fe d2) by exact (PA_model.mf_pcfe _ _ _ MF2).
    assert (MF03 : mf (0 + 0 + 0) d d3)
      by exact (mf_trans (0 + 0) 0 d d2 d3 (mf_trans 0 0 d d1 d2 MF1 MF2 Z0 Z0) (mf_t28 d2 _ PC2) Z0 Z0).
    assert (OBN3 : d_out_bytes d3 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF03) as X; clear - X RM3; lia).
    assert (SPDB : 0 <= ac_sp F - 336 <= 2^64) by (clear - AL ALO ARS ATR AB47; lia).
    pose proof (rw_cells_nilG m3 _ SPDB) as RWN3.
    assert (FRB : ac_sp F - S_DS_FRAME <= ac_sp F - 336 + Z.of_nat (cells_size []) <= ac_sp F)
      by (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia).
    assert (FRB2 : ac_sp F - 336 <= ac_sp F - S_DS_FRAME) by (unfold S_DS_FRAME; clear; lia).
    assert (DEPN : ac_lo F + S_VNOTE_DEPTH <= ac_sp F - 336) by (clear - ND ARS; lia).
    assert (WL : (length (s"sys_plan") <= 64)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
    assert (RVK : -2^31 <= kz < 2^31) by (clear - KZR; lia).
    assert (PT0 : 0 <= pt) by (clear - PTB; lia).
    assert (PTW : pt + zlength e < 2^64).
    { rewrite ZLE. destruct (Z.eq_dec w 0) as [W0|WPOS]; [rewrite W0; clear - PTB; lia|].
      rewrite (proj2 PTB ltac:(clear - TW0 WPOS; lia)), PGE.
      clear - TW1 FEPL1 PLc1 PLE PAYT PC1R AH. unfold zlength in *. lia. }
    assert (U3 : u8ro psegsS m3 pt (F_fmt_fp_lib.zb e)).
    { unfold u8ro. destruct (Z.eq_dec w 0) as [W0|WPOS].
      - assert (E0 : e = []) by (apply length_zero_iff_nil; rewrite LENE, W0; reflexivity).
        rewrite E0. apply bytes_at_nil28. clear - PTB; lia.
      - change (F_fmt_fp_lib.zb e) with (to_bytes e).
        eapply bytes_at_transport; [exact (ENTS ltac:(clear - TW0 WPOS; lia))| exact MU3|].
        cbn [disjoint_from app]. rewrite PA_fr_lib.to_bytes_length, LENE, Z2Nat.id by (clear - TW0; lia).
        rewrite (proj2 PTB ltac:(clear - TW0 WPOS; lia)), PGE.
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
        clear - R1 R2 R3 R4 R5 IB1 IB2 IB3 PAYT TW1 FEPL1 PLc1 PLE PC1R RPC1 AL ALO ARS. unfold zlength in *.
        split; [lia| split; [lia| exact I]]. }
    eapply implMD_bind.
    { eapply (report_siteGPS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d3 st m3 c2 (s"sys_plan") e S_REP_PLAN pt kz []);
        first [ exact AOK| exact MC3| exact SPD16| exact FRM | exact FBI | exact U3 | exact RWN3 | exact FRB | exact FRB2
              | exact DEPN | exact WL | exact RVK | exact PT0 | exact PTW | exact OBN3
              | (match goal with |- Pf_iface.str_static _ _ = true => vm_compute; reflexivity end)
              | (match goal with |- ?G => idtac "S28_REP_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d4 st4 ms4 PO4.
    destruct PO4 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR4 & fc4 & m4 & -> & FRM4 & Ed4
                     & MC4 & FC4 & PR4 & MU4 & WM4).
    cbn [snd] in Ed4, MC4. subst d4.
    apply implMD_ret.
    rewrite (ret_pc_even S_P_RET_REP) by (unfold S_P_RET_REP; cbn; lia).
    apply s28_s3. apply evt_done.
     
    lazymatch type of MC4 with MemInvSc _ _ _ (PA_model.vnote_d true ?l4 _) _ _ _ => set (line4 := l4) in * end.
    assert (LL4 : zlength line4 <= 239) by (unfold line4, zlength; rewrite length_firstn; clear; lia).
    assert (PC3 : d_pc d3 <= d_fe d3) by exact (PA_model.mf_pcfe _ _ _ MF03).
    assert (MF4 : mf (0 + 0 + 0 + 1) d (PA_model.vnote_d true line4 d3))
      by exact (mf_trans (0 + 0 + 0) 1 d d3 _ MF03 (PA_model.vnote_d_mf true line4 d3 LL4 PC3) ltac:(clear; lia) Z1).
     
    assert (PRA1 : presS F (winArmS F) m m1).
    { apply (presS_of_munch_out28 F _ _ m m1 MU1 WM1). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 H2. unfold winArmS, winVS, winDS, S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *. split; [lia| exact I].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 AL ALO ARS. unfold S_V_OFF. split; [lia| exact I].
      - clear - H1 AL ALO ARS. unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *. split; [lia| exact I]. }
    assert (PRA2 : presS F (winArmS F) m1 m2).
    { apply (presS_of_munch_out28 F _ _ m1 m2 MU2 WM2). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 H2. unfold winArmS, winVS, winDS, S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 AL ALO ARS. unfold S_V_OFF. repeat split; try exact I; lia.
      - clear - H1 AL ALO ARS. unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *. repeat split; try exact I; lia. }
    assert (PRA3 : presS F (winArmS F) m2 m3).
    { apply (presS_of_munch_out28 F _ _ m2 m3 MU3 WM3). intros a Ha HC.
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 AL ALO ARS. cbn [outside app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_DS_FRAME in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        pose proof (OUTH a ltac:(clear - Hr Q1 Q4 Q5; lia) ltac:(clear - Hr Q1 Q4 Q5; lia)) as X.
        unfold minvc_sysS.sys_winS in X. cbn [outside app] in X |- *. destruct X as (X1 & X2 & _). split; [exact X1| split; [exact X2| exact I]].
      - clear - H1 H2 AL ALO ARS. cbn [outside app].
        unfold PRELRO_LO, GLOBALS_TOP in H1.
        repeat split; try exact I;
          first [ lia
                | (intros X; apply H2; unfold plib_wS; left;
                   unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia)
                | (match goal with |- ?G => idtac "S28_PRA3_LEFT" G end; fail 1) ]. }
    assert (PRA : presS F (winArmS F) m m4).
    { eapply PA_fr_lib.presS_trans; [exact PRA1|]. eapply PA_fr_lib.presS_trans; [exact PRA2|].
      eapply PA_fr_lib.presS_trans; [exact PRA3|]. eapply presS_monoG; [exact PR4| intros q X; left; exact X]. }
    assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presSG F (winArmS F)); [exact SV| exact PRA| unfold S_DS_SAVES_OFF, S_DS_FRAME; clear; lia|].
      intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winArmS, winVS, winDS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
      clear - Hq X. lia. }
     
    assert (DJ2 : forall A n, ac_sp F - 336 <= A -> A + n <= ac_sp F - 336 + 112 \/ ac_sp F - 336 + 120 <= A ->
                   A + n <= ac_sp F - 336 + 232 ->
                   disjoint_from [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 112 + 8);
                                  (ac_sp F - 336 - 32, ac_sp F - 336)] A n).
    { intros A n H1 H2 H3. cbn [disjoint_from]. unfold S_V_OFF. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (DJ3 : forall A n, ac_sp F - 336 <= A -> 0 <= n -> A + n <= ac_sp F ->
                   disjoint_from ([(ac_sp F - 336 - 32, ac_sp F - 336);
                                   (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)] ++ []) A n).
    { intros A n H1 H2 H3. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
      clear - H1 H2 H3 AL ALO ARS. repeat split; try exact I; lia. }
    assert (BAND4 : forall A cs, rw_cells psegsS m3 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 232 ->
                     rw_cells psegsS m4 A cs).
    { intros A cs RC H1 H2. eapply (rw_cells_presSG F (winVS F)); [exact RC| exact PR4| unfold S_DS_FRAME; clear - H1; lia|].
      intros q Hq X. unfold winVS, S_V_OFF in *. clear - Hq X H1 H2. lia. }
    assert (LB0' : rw_cells psegsS m4 (ac_sp F - 336) [Cells.CB 112 j0]).
    { apply BAND4; [| clear; lia| cbn [cells_size csize Nat.add]; clear; lia].
      eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3| apply DJ3; cbn [cells_size csize Nat.add]; clear; lia].
      eapply (rw_cells_transport psegsS); [exact LB0| exact MU2| exact WM2| apply DJ2; cbn [cells_size csize Nat.add]; clear; lia]. }
    assert (OC4 : rw_cells psegsS m4 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 w)]).
    { apply BAND4; [| clear; lia| cbn [cells_size csize Nat.add]; clear; lia].
      eapply (rw_cells_transport psegsS); [exact OC2| exact MU3| exact WM3| apply DJ3; cbn [cells_size csize Nat.add]; clear; lia]. }
    assert (LB2' : rw_cells psegsS m4 (ac_sp F - 336 + 120) [Cells.CB 112 j2]).
    { apply BAND4; [| clear; lia| cbn [cells_size csize Nat.add]; clear; lia].
      eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3| apply DJ3; cbn [cells_size csize Nat.add]; clear; lia].
      eapply (rw_cells_transport psegsS); [exact LB2| exact MU2| exact WM2| apply DJ2; cbn [cells_size csize Nat.add]; clear; lia]. }
    assert (BAND : rw_cells psegsS m4 (ac_sp F - 336) [Cells.CB 112 j0; C8 (Z_to_bv 64 w); Cells.CB 112 j2]).
    { change [Cells.CB 112 j0; C8 (Z_to_bv 64 w); Cells.CB 112 j2] with ([Cells.CB 112 j0] ++ ([C8 (Z_to_bv 64 w)] ++ [Cells.CB 112 j2])).
      apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact LB0'|].
      apply (proj2 (rw_cells_app psegsS _ _ _ _)). cbn [cells_size csize Nat.add].
      change (Z.of_nat 112) with 112. split; [exact OC4|].
      cbn [cells_size csize Nat.add]. change (Z.of_nat 8) with 8.
      replace (ac_sp F - 336 + 112 + 8) with (ac_sp F - 336 + 120) by (clear; lia). exact LB2'. }
    assert (LOC4 : exists loc', rw_cells psegsS m4 (ac_sp F - 336) [Cells.CB 232 loc']).
    { pose proof (rw_cells_merge psegsS m4 (ac_sp F - 336) [] _ [] (ltac:(rewrite app_nil_r; exact BAND))) as X.
      cbn [app cells_size csize Nat.add] in X. eexists. exact X. }
    destruct LOC4 as (loc' & LOC4).
    unfold arm_postS.
    do 31 eexists. split; [reflexivity|].
    split; [exact FRM4|]. split; [unfold DSL_OK; clear; lia|].
    split; [eexists; exact MC4|].
    split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA|].
    eapply mf_arm_frame; [exact MF4| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia].
  Qed.

   
  Theorem S_A28_proof : S_A28.S_A28_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A28.S_A28_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 28%N
             plan_S_core BK28S BKK28S).
  Qed.
End Arm28S.
