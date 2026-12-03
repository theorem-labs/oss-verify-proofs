(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS stage_siteS_stmt ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A24.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require U_zlines_IB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_sites PA_model PA_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_infO_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A24_lbl S_A24_pts S_A24_walk S_A24_aux S_A24_cl.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma fmt_ib_init_okS : note_siteGS.fmt_static_S S_FMT_IB_INIT Printf_zfmts.ZF_inf_back_init_wb = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_ib_init_okS : forall a b, fp_calls (length Printf_zfmts.ZF_inf_back_init_wb) Printf_zfmts.ZF_inf_back_init_wb [PA_i a; PA_i b] = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma cells_size_mapC8_24 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. Qed.

Section Arm24F.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.towrite_stmt.

  Lemma inf_back_failS : forall (F : actxS) (d d5 : DS) (st5 : PState) (m m5 : mem) (c5 : vmc) (sv : list word)
      (b0 b3 cj : list byte) (zs : list cell) (k wb rc0 inn pre Din Dwin : Z)
      (y1 y2 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR5 : bvmap 5 word) (fc5 : bv 32),
    sactx_ok F -> MemInvSc librep hp F d5 st5 m5 c5 -> mem_inv psegsS m5 ->
    rw_cells psegsS m5 AddrPS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) -> length sv = 13%nat ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) [CB 64 b0] -> rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + 64) [CB 48 cj] ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + 112) zs -> cells_size zs = 112%nat ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + 224) [CB 8 b3] ->
    -2^31 <= rc0 < 2^31 -> rc0 <> 0 -> 8 <= wb <= 15 -> 0 <= inn < 2^32 -> (pre = 0 \/ pre = 1) -> 0 <= Din < 2^64 ->
    ArmKitP.mf k d d5 -> 0 <= k -> 239 * (k + 1) <= ARM_OUT_MAX -> d_pc d5 <= d_fe d5 -> d_out_bytes d5 + 239 < 2^63 ->
    presS F (winArmS F) m m5 -> frm0 fc5 ->
    implM psegsS ((znote ps_so set_so_ps (ib_init_line wb rc0) ;;; ret DSL_LIBERR) d5) st5
      (arm_postS librep hp F 24%N d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + S_V_OFF)) (Z_to_bv 64 inn)
               (Z_to_bv 64 rc0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 wb) (Z_to_bv 64 pre) (Z_to_bv 64 PDSL_STATICS)
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR5 (Z_to_bv 64 S_IB_RET_INIT) fc5 None m5 (seg_rom psegsS)).
  Proof.
    intros F d d5 st5 m m5 c5 sv b0 b3 cj zs k wb rc0 inn pre Din Dwin y1 y2 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17
           x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR5 fc5
           AOK MC5 MI5 SPC5 SAV5 LSV L05 L15 L25 ZS5 L35 RCR RNZ WBR INR PRE DIN MF5 K0 KB PC5 OB5 PRA5 FRM5.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    apply implM_prefix'.
    eapply (sw_init_ret _ (ac_sp F - S_DS_FRAME) wb inn pre rc0 Din Dwin 0 y1 y2 [] (repeat (Z_to_bv 8 0) 56) [] m5 FR5 fc5);
      [ | | exact INR | exact PRE | exact RCR | lia | exact DIN | apply repeat_length | exact MI5 | exact SPC5
      | | intros E; exfalso; exact (RNZ E) | intros E; exfalso; exact (RNZ E) | intros E; exfalso; exact (RNZ E) ].
    1-2: unfold S_DS_FRAME, ARM_STACK_S, S_V_OFF, S_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia.
    intros _. apply evt_done.
    assert (WBR' : -2^31 <= wb < 2^31) by lia.
     
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) d5 st5 m5 c5 Printf_zfmts.ZF_inf_back_init_wb (ib_init_line wb rc0)
                [PA_i wb; PA_i rc0] S_FMT_IB_INIT [] []);
        [ exact AOK | exact MC5
        | apply P_infO_lib.rw_cells_nil17; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | cbn [cells_size]; unfold S_DS_FRAME, ARM_STACK_S in *; lia
        | unfold S_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia
        | lia
        | unfold S_VNOTE_DEPTH, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | cbn [u64s map app]; apply bytes_at_nil; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | exact fmt_ib_init_okS
        | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [P_infO_lib.li17 WBR'|]; split; [P_infO_lib.li17 RCR| exact I]
        | unfold ib_init_line; apply U_zlines_IB.zline_ib_init; lia
        | apply fp_ib_init_okS
        | apply ib_init_line_len
        | apply ib_init_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold S_DS_FRAME, S_V_OFF, ARM_STACK_S in *; lia
        | exact OB5
        | exact FRM5 ]. }
    intros [] d7 st7 ms7 PO7.
    destruct PO7 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7
                     & FRc7 & PR7 & MU7 & WM7).
    cbn [snd] in Ed7, MC7. subst d7.
    rewrite (ret_pc_even S_IB_RET_NOTE0) by (unfold S_IB_RET_NOTE0; vm_compute; first [split; congruence| reflexivity]).
    apply implMD_ret.
    apply sw_note0_ret.
    first [rewrite S_IB_EXIT_depi | rewrite <- S_IB_EXIT_depi].
    unfold arm_postS. cbv beta iota zeta. apply evt_done.
     
    assert (KEEP : forall A cs, rw_cells psegsS m5 A cs -> ac_sp F - S_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                     rw_cells psegsS m7 A cs).
    { intros A cs H HA HB. eapply (rw_cells_presS_keep24 F (winVS F) m5 m7 A cs H PR7 HA).
      - unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; clear - AL AH CE ALO AAB AB47 HB; unfold ATOP in *; lia.
      - intros a Ha W. unfold winVS, S_V_OFF in W. lia. }
    assert (SVS : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cells_size_mapC8_24, LSV; reflexivity).
    assert (SAV7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv))
      by (apply KEEP; [exact SAV5| unfold S_DS_SAVES_OFF; lia| rewrite SVS; unfold S_DS_SAVES_OFF, S_DS_FRAME; lia]).
    assert (L07 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME) [CB 64 b0]) by (apply KEEP; [exact L05| lia| cbn; unfold S_DS_FRAME; lia]).
    assert (L17 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME + 64) [CB 48 cj]) by (apply KEEP; [exact L15| lia| cbn; unfold S_DS_FRAME; lia]).
    assert (L27 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME + 112) zs) by (apply KEEP; [exact L25| lia| rewrite ZS5; cbn; unfold S_DS_FRAME; lia]).
    assert (L37 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME + 224) [CB 8 b3]) by (apply KEEP; [exact L35| lia| cbn; unfold S_DS_FRAME; lia]).
    destruct (locals_merge24 psegsS m7 (ac_sp F - S_DS_FRAME) b0 b3 [CB 48 cj] zs L07 L17 eq_refl L27 ZS5 L37) as (loc' & LOC7).
     
    assert (PRA7 : presS F (winArmS F) m m7)
      by (eapply presS_trans24; [exact PRA5| eapply presS_weaken24; [intros a W; left; exact W| exact PR7]]).
    assert (AF7 : arm_frame d (vnote_d true (ib_init_line wb rc0) d5)).
    { eapply (ArmKitP.mf_arm_frame (k + 1)); [| exact KB].
      eapply ArmKitP.mf_trans; [exact MF5| | exact K0| lia].
      apply PA_model.vnote_d_mf; [exact (proj2 (ib_init_line_len wb rc0))| exact PC5]. }
    do 27 eexists. exists FR7, fc7, m7, loc'.
    split; [unfold wz, DSL_LIBERR; reflexivity|].
    split; [exact FRM7|].
    split; [unfold DSL_LIBERR; lia|].
    split; [eexists; exact MC7|].
    split; [exact SAV7|].
    split; [exact LOC7|].
    split; [exact PRA7| exact AF7].
  Qed.
End Arm24F.
