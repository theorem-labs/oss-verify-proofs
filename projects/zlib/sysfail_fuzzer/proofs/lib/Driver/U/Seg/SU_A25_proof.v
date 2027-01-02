(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model PA_lib PA_minv P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hdrop_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A25_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A25.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).





Lemma rw_cells_nilSU25 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.


Lemma cells_size_map_C8SU25 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.


Definition FMT_endSU : list Z := str "end kind=%s dropped=%d" ++ [10; 0].
Definition end_lineSU (which dropped : bool) : list Z :=
  s"end kind=" ++ (if which then s"def" else s"inf") ++ s" dropped=" ++ sdecZ (if dropped then 1 else 0) ++ nl.

Lemma end_lineSU_renders : forall (which dropped : bool),
  renders FMT_endSU [PA_s (if which then s"def" else s"inf"); PA_i (if dropped then 1 else 0)] (end_lineSU which dropped).
Proof. intros [|] [|]; unfold FMT_endSU, end_lineSU, nl; pp_line. Qed.

Lemma end_lineSU_len : forall w r, 1 <= zlength (end_lineSU w r) <= 239.
Proof. intros [|] [|]; vm_compute; split; discriminate. Qed.

Lemma end_lineSU_bytes : forall w r, Forall (fun ch => 0 <= ch < 256) (end_lineSU w r).
Proof. intros [|] [|]; unfold end_lineSU, nl; repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]]. Qed.

Section Arm25SU.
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
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).


  Variable GZCLOSE_STACK_SU : Z.


  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis KILL_SU : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis FLAG : dsl_flag_spec_r2.dsl_flag_spec_stmt_r2.
  Hypothesis HDROP : hdrop_siteSU.hdrop_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis Z25S : zstepS 25%N = ZArmsGen.op_end raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK25S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 25%N.
  Hypothesis BKK25S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 25%N.

  Theorem end_SU_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 25%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_DS_FRAME in ARS. unfold SU_TR_FRAME in ATR.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 25%N d) with (zstepS 25%N d).
    rewrite Z25S. unfold ZArmsGen.op_end.
    rewrite <- SU_E_ENTRY_arm. unfold wz in *.

    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (PA_lib.u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegsUS m (mv_prog c) P) by (rewrite E1; exact PAY).
    assert (FOK : dsl_flag_spec_r2.flag_ok c).
    { pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. unfold dsl_flag_spec_r2.flag_ok. rewrite EB, ENB. lia. }
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST ltac:(unfold SU_DS_FRAME; lia)) as [STlo SThi].
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (FV & REL1 & WF1 & DK1).
    pose proof (PA_model.flagD_mf d RM1) as MF1. pose proof (PA_model.flagD_dinv d DI) as DI1.

    eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    set (wb := fst (PA_model.flagD d)) in *. set (d1 := snd (PA_model.flagD d)) in *.

    apply PA_fr_lib.implM_prefix'.
    apply su25_s0.
    eapply evt_cut.
    { eapply (FLAG (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c P (ac_lo F) m FR fc);
        [exact V| exact PB| exact MEMI| exact PRE| exact FOK| exact STlo| unfold SU_DS_FRAME; lia| unfold SU_DS_FRAME, SU_V_OFF; lia
        | clear - E1 E2 PTOP ALO; unfold zlength in *; lia]. }
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & STlo1).
    rewrite (ret_pc_even SU_E_RET_FLAG) by (unfold SU_E_RET_FLAG; cbn; lia).
    rewrite <- FV.
    set (c1 := dsl_flag_spec_r2.flag_vmc c P) in *.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo1| eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; unfold SU_V_OFF, SU_DS_FRAME in *; lia]
          | unfold SU_DS_FRAME; lia]).
    assert (DST1 : d_steps d1 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame 0 d d1 MF1 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC1 : MemInvSUc librep hp F d1 st m1 c1).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d1 st m m1 _ c c1 AOK MC MU1 WM1);
        try first [exact MI1| exact ST1| exact V1| exact REL1| exact WF1| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST1| exact (Z.eq_le_incl _ _ (eq_sym DST1))| (subst c1; unfold dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity)].
      unfold PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME in *; lia|].
      apply Forall_nil. }

    assert (SV1 : rw_cells psegsUS m1 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      by (eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| cbn; rewrite cells_size_map_C8SU25, LSV; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, SU_V_OFF in *; lia]).
    assert (LOC1 : rw_cells psegsUS m1 (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      by (eapply rw_cells_transport; [exact LOC| exact MU1| exact WM1| cbn; unfold SU_DS_FRAME, SU_V_OFF in *; lia]).
    assert (PRA1 : presSU F (winArmSU F) m m1).
    { eapply (PA_minv.presSU_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia|].
      apply PA_minv.wpres_nil. }

    eapply (su25_s1 _ (Z.b2z wb) m1 FR fc); [destruct wb; [right| left]; reflexivity|].
    replace (Z_to_bv 64 (kind25U (Z.b2z wb))) with (Z_to_bv 64 (if wb then K_DEF else K_INF)) by (destruct wb; reflexivity).
    apply evt_done.
    assert (HDD : (hdrop_siteSU.HDROP_DEPTH_SU <=? ARM_STACK_SU) = true) by (vm_compute; reflexivity). apply Z.leb_le in HDD. unfold ARM_STACK_SU in HDD.
    assert (ND : (SU_VNOTE_DEPTH <=? ARM_STACK_SU) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND. unfold ARM_STACK_SU in ND.
    assert (SPD16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0) by (unfold SU_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).

    pose proof (LocalePresSU.LOCALE_OK_presSU F (winArmSU F) m m1 PRA1 (proj2 (proj2 XK))) as LOK1.
    assert (TK1 : d_alloc_n d1 + GzCloseM.GZCLOSE_TICKS_S < 2^31)
      by (pose proof (mf_alloc_n _ _ _ MF1) as AN1; unfold GzCloseM.GZCLOSE_TICKS_S; clear - AN1 RM2; lia).
    eapply implMD_bind.
    { eapply (HDROP F d1 st m1 c1 (if wb then K_DEF else K_INF) (ac_sp F - SU_DS_FRAME) []);
        first [ exact LR_KINDS| exact KILL_SU| exact LR_FRAME| exact LR_VM| exact AOK| exact MC1| exact DI1| exact FRM
              | exact LOK1| exact TK1
              | (apply rw_cells_nilSU25; unfold SU_DS_FRAME in *; lia) | (cbn [cells_size Z.of_nat]; unfold SU_DS_FRAME in *; lia)
              | exact SPD16 | (unfold SU_DS_FRAME in *; lia) | (destruct wb; [left| right]; reflexivity)
              | (unfold SU_E_RET_HDROP; vm_compute; reflexivity)
              | (match goal with |- ?G => idtac "S25_HD_LEFT" G end; fail 1) ]. }
    cbv beta. intros b d2 st2 ms2 PO2.
    destruct PO2 as (ra2 & q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2
                     & -> & FC2 & MC2 & FRF2 & PR2 & DI2 & HSL).

    pose proof (PA_model.mf_pcfe _ _ _ MF1) as PF1.
    assert (MF2 : mf 0 d1 d2).
    {
      assert (M1 : mf 0 d1 (snd (u8DS d1))) by (apply PA_model.prstep_mf; [exact (PA_model.u8D_prstep d1)| exact PF1]).
      destruct HSL as [(_ & _ & ->)| (slot & _ & _ & _ & KF)].
      - exact M1.
      - pose proof (PA_model.mf_pcfe _ _ _ M1) as PU.
        assert (M2 : mf 0 (snd (u8DS d1)) (hclr slot (snd (u8DS d1)))) by (unfold hclr; apply PA_model.sd_h_mf; exact PU).
        pose proof (PA_model.mf_pcfe _ _ _ M2) as PH.
        pose proof (PA_model.kill_frame_mf _ _ KF PH) as M3.
        apply (mf_mono (0 + (0 + 0))); [| lia]. eapply mf_trans; [exact M1| eapply mf_trans; [exact M2| exact M3| lia| lia]| lia| lia]. }
    assert (MF02 : mf 0 d d2) by (apply (mf_mono (0 + 0)); [eapply mf_trans; [exact MF1| exact MF2| lia| lia]| lia]).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF02) as OBX; lia).
    assert (PC2 : d_pc d2 <= d_fe d2) by exact (PA_model.mf_pcfe _ _ _ MF02).
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply PA_hnO.rw_cells_presSU_keepO; [exact SV1| exact PR2| unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia| | ].
      - rewrite cells_size_map_C8SU25, LSV. unfold SU_DS_SAVES_OFF, SU_DS_FRAME. lia.
      - intros a Ha X. unfold winVSU, SU_V_OFF in X. rewrite cells_size_map_C8SU25, LSV in Ha. unfold SU_DS_SAVES_OFF, SU_DS_FRAME in *. lia. }
    assert (LOC2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply PA_hnO.rw_cells_presSU_keepO; [exact LOC1| exact PR2| unfold SU_DS_FRAME; lia| cbn; unfold SU_DS_FRAME; lia| ].
      intros a Ha X. unfold winVSU, SU_V_OFF, SU_DS_FRAME in *. cbn in Ha. lia. }
    assert (PRA2 : presSU F (winArmSU F) m m2).
    { eapply PA_fr_lib.presSU_trans; [exact PRA1|].
      eapply P_fr_lib.presSU_mono; [| exact PR2]. intros a X. left. exact X. }

    apply PA_fr_lib.implM_prefix'.
    rewrite (ret_pc_even SU_E_RET_HDROP) by (unfold SU_E_RET_HDROP; cbn; lia).
    eapply (su25_s2 _ (Z.b2z wb) (if b then 1 else 0) m2 FR2 fc2); [destruct wb; auto| destruct b; auto|].
    apply evt_done.
    change (s"end kind=" ++ (if wb then s"def" else s"inf") ++ s" dropped=" ++ sdecZ (if b then 1 else 0) ++ nl) with (end_lineSU wb b).
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - SU_DS_FRAME) d2 st2 m2 c2 FMT_endSU (end_lineSU wb b)
                [PA_s (if wb then s"def" else s"inf"); PA_i (if b then 1 else 0)] SU_FMT_END [] []).
      - exact AOK.
      - exact MC2.
      - apply rw_cells_nilSU25; unfold SU_DS_FRAME in *; lia.
      - unfold SU_DS_FRAME in *; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold SU_DS_FRAME in *; lia.
      - unfold SU_DS_FRAME in *; lia.
      - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilSU25; unfold SU_DS_FRAME in *; lia.
      - vm_compute; reflexivity.
      - destruct wb, b; cbn [Pf_iface.args_static Pf_iface.arg_static app str25SU];
          repeat split; try lia; try (vm_compute; reflexivity); try (rewrite Z_to_bv_unsigned; reflexivity).
      - apply end_lineSU_renders.
      - unfold FMT_endSU; vm_compute; reflexivity.
      - apply end_lineSU_len.
      - apply end_lineSU_bytes.
      - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold SU_V_OFF, SU_DS_FRAME; lia.
      - exact OB2.
      - exact FC2. }
    cbv beta. intros [] d4 st4 ms4 PO4.
    destruct PO4 as (o0 & o1 & o2 & y0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & o3 & o4 & o5 & o6 & FR4 & fc4 & m4 & -> & FC4 & Ed4 & MC4 & FRF4 & PR4 & MU4 & WM4).
    cbn [snd] in Ed4, MC4. subst d4.
    apply implMD_ret.
    rewrite (ret_pc_even SU_E_RET_NOTE) by (unfold SU_E_RET_NOTE; cbn; lia).
    eapply (su25_s3 _ (if b then 1 else 0) m4 FR4 fc4); [destruct b; auto|].

    assert (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply PA_hnO.rw_cells_presSU_keepO; [exact SV2| exact PR4| unfold SU_DS_FRAME, SU_DS_SAVES_OFF; lia| | ].
      - rewrite cells_size_map_C8SU25, LSV. unfold SU_DS_SAVES_OFF, SU_DS_FRAME. lia.
      - intros a Ha X. unfold winVSU, SU_V_OFF in X. rewrite cells_size_map_C8SU25, LSV in Ha. unfold SU_DS_SAVES_OFF, SU_DS_FRAME in *. lia. }
    assert (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply PA_hnO.rw_cells_presSU_keepO; [exact LOC2| exact PR4| unfold SU_DS_FRAME; lia| cbn; unfold SU_DS_FRAME; lia| ].
      intros a Ha X. unfold winVSU, SU_V_OFF, SU_DS_FRAME in *. cbn in Ha. lia. }
    assert (PRA4 : presSU F (winArmSU F) m m4).
    { eapply PA_fr_lib.presSU_trans; [exact PRA2|].
      eapply P_fr_lib.presSU_mono; [| exact PR4]. intros a X. left. exact X. }
    assert (MF4 : mf 1 d (PA_model.vnote_d true (end_lineSU wb b) d2)).
    { apply (mf_mono (0 + 1)); [| lia]. eapply mf_trans; [exact MF02| apply PA_model.vnote_d_mf; [pose proof (end_lineSU_len wb b); lia| exact PC2]| lia| lia]. }
    apply evt_done. unfold arm_postSU.
    do 31 eexists. split; [destruct b; reflexivity|].
    split; [exact FC4|]. split; [destruct b; unfold DSL_OK, DSL_SKIP; lia|].
    split; [eexists; exact MC4|].
    split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA4|].
    eapply mf_arm_frame; [exact MF4| first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]].
  Qed.


  Theorem SU_A25_proof : SU_A25.SU_A25_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold SU_A25.SU_A25_stmt.
    exact (arm_stmtSUxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 25%N
             end_SU_core BK25S BKK25S).
  Qed.
End Arm25SU.
