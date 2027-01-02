(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A24.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_aflag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require U_zlines_IB.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_sites PA_model PA_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A24_lbl SU_A24_pts SU_A24_walk SU_A24_aux SU_A24_cl SU_A24_fail.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).




 
Lemma fmt_ib_wb_okSU : note_siteGSU.fmt_static_SU SU_FMT_IB_WB Printf_zfmts.ZF_inf_back_wb = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fmt_ib_outn_okSU : note_siteGSU.fmt_static_SU SU_FMT_IB_OUTN Printf_zfmts.ZF_outn = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_ib_wb_okSU : forall a b c e f,
  fp_calls (length Printf_zfmts.ZF_inf_back_wb) Printf_zfmts.ZF_inf_back_wb [PA_i a; PA_lu b; PA_i c; PA_i e; PA_i f] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fp_ib_outn_okSU : forall a b c e, fp_calls (length Printf_zfmts.ZF_outn) Printf_zfmts.ZF_outn [PA_lu a; PA_lu b; PA_i c; PA_lu e] = [].
Proof. intros. vm_compute. reflexivity. Qed.

Ltac lu64SU H := split; [exact H| apply unsigned_lit; exact H].    

Lemma vnote_d_out_bytes24SU : forall fold l d, d_out_bytes (PA_model.vnote_d fold l d) = d_out_bytes d + zlength l.
Proof. intros fold l d. unfold PA_model.vnote_d. repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. Qed.

Lemma cells_size_mapC8_24SUT : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. Qed.

Section Arm24TU.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.

  Lemma inf_back_tailSU : forall (F : actxSU) (d d8 : DS) (st8 : PState) (m m8 : mem) (c8 : vmc) (sv : list word)
      (b0 b3 : list byte) (zs : list cell) (k wb inn pre rcb rce c0 c1 c2 tot cal sto h : Z) (pad : word)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR8 : bvmap 5 word) (fc8 : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d8 st8 m8 c8 -> mem_inv psegsUS m8 ->
    rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) -> length sv = 13%nat ->
    rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME) [CB 80 b0] ->
    rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + 80) [C8 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C8 (Z_to_bv 64 tot);
                                                   C8 (Z_to_bv 64 cal); C4 (Z_to_bv 64 sto); C4 pad; C8 (Z_to_bv 64 h)] ->
    rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + 128) zs -> cells_size zs = 112%nat ->
    rw_cells psegsUS m8 (ac_sp F - SU_DS_FRAME + 240) [CB 8 b3] ->
    8 <= wb <= 15 -> 0 <= inn < 2^64 -> (pre = 0 \/ pre = 1) -> -2^31 <= rcb < 2^31 -> -2^31 <= rce < 2^31 ->
    0 <= tot < 2^64 -> 0 <= cal < 2^64 -> -2^31 <= sto < 2^31 -> 0 <= h < 2^64 ->
    ArmKitP.mf k d d8 -> 0 <= k -> 239 * (k + 2) <= ARM_OUT_MAX -> d_pc d8 <= d_fe d8 -> d_out_bytes d8 + 478 < 2^63 ->
    presSU F (winArmSU F) m m8 -> frm0 fc8 ->
    implM psegsUS ((znote ps_so set_so_ps (ib_wb_line wb inn pre rcb rce) ;;;
                   znote ps_so set_so_ps (ib_outn_line tot cal sto h) ;;;
                   ret (if rcb =? Z_STREAM_END then DSL_OK else DSL_LIBERR)) d8) st8
      (arm_postSU librep hp F 24%N d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + SU_V_OFF)) (Z_to_bv 64 wb)
               (Z_to_bv 64 rce) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pre) (Z_to_bv 64 inn) (Z_to_bv 64 rcb)
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR8 (Z_to_bv 64 SU_IB_RET_END) fc8 None m8 (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM NOTE TW.
    intros F d d8 st8 m m8 c8 sv b0 b3 zs k wb inn pre rcb rce c0 c1 c2 tot cal sto h pad
           x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR8 fc8
           AOK MC8 MI8 SAV8 LSV L08 CTX8 L28 ZS8 L38 WBR INR PRE RCB RCE TOT CAL STO HR MF8 K0 KB PC8 OB8 PRA8 FRM8.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (WBR' : -2^31 <= wb < 2^31) by lia. assert (PRE' : -2^31 <= pre < 2^31) by lia.
    apply implM_prefix'.
    eapply (sw_end_ret _ (ac_sp F - SU_DS_FRAME) m8 FR8 fc8);
      [ unfold SU_DS_FRAME, ARM_STACK_SU, SU_V_OFF, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
      | unfold SU_DS_FRAME, ARM_STACK_SU, SU_V_OFF, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia |].
    apply evt_done.
     
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - SU_DS_FRAME) d8 st8 m8 c8 Printf_zfmts.ZF_inf_back_wb
                (ib_wb_line wb inn pre rcb rce) [PA_i wb; PA_lu inn; PA_i pre; PA_i rcb; PA_i rce] SU_FMT_IB_WB [] []);
        [ exact AOK | exact MC8 | apply rw_cells_nil24SU; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | cbn [cells_size]; unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia | lia
        | unfold SU_VNOTE_DEPTH, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | cbn [u64s map app]; apply bytes_at_nil; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | exact fmt_ib_wb_okSU
        | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static app];
          split; [li24SU WBR'|]; split; [lu64SU INR|]; split; [li24SU PRE'|];
          split; [li24SU RCB|]; split; [li24SU RCE| exact I]
        | unfold ib_wb_line; apply U_zlines_IB.zline_ib_wb; lia
        | apply fp_ib_wb_okSU | apply ib_wb_line_len | apply ib_wb_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia
        | lia | exact FRM8 ]. }
    intros [] d9 st9 ms9 PO9.
    destruct PO9 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9
                     & FRc9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9, MC9. subst d9.
    rewrite (ret_pc_even SU_IB_RET_NOTE1) by (unfold SU_IB_RET_NOTE1; vm_compute; first [split; congruence| reflexivity]).
    assert (KEEP9 : forall A cs, rw_cells psegsUS m8 A cs -> ac_sp F - SU_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                      rw_cells psegsUS m9 A cs).
    { intros A cs H HA HB. eapply (rw_cells_presSU_keep24 F (winVSU F) m8 m9 A cs H PR9 HA).
      - unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47 HB; unfold ATOP in *; lia.
      - intros a Ha W. unfold winVSU, SU_V_OFF in W. lia. }
    assert (CTX9 := KEEP9 _ _ CTX8 ltac:(lia) ltac:(cbn; unfold SU_DS_FRAME; lia)).
    apply implM_prefix'.
    eapply (sw_note1_ret _ (ac_sp F - SU_DS_FRAME) c0 c1 c2 tot cal sto h pad m9 FR9 fc9); [unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia | unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia | exact STO | exact CTX9 |].
    apply evt_done.
     
    pose proof (PA_model.vnote_d_mf true (ib_wb_line wb inn pre rcb rce) d8 (proj2 (ib_wb_line_len wb inn pre rcb rce)) PC8) as MF89.
    pose proof (ArmKitP.mf_pc _ _ _ MF89) as PC9a. pose proof (ArmKitP.mf_fe _ _ _ MF89) as FE9a.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - SU_DS_FRAME) _ st9 m9 _ Printf_zfmts.ZF_outn
                (ib_outn_line tot cal sto h) [PA_lu tot; PA_lu cal; PA_i sto; PA_lu h] SU_FMT_IB_OUTN [] []);
        [ exact AOK | exact MC9 | apply rw_cells_nil24SU; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | cbn [cells_size]; unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia | lia
        | unfold SU_VNOTE_DEPTH, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | cbn [u64s map app]; apply bytes_at_nil; unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47; unfold ATOP in *; lia
        | exact fmt_ib_outn_okSU
        | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static app];
          split; [lu64SU TOT|]; split; [lu64SU CAL|]; split; [li24SU STO|]; split; [lu64SU HR| exact I]
        | unfold ib_outn_line; apply U_zlines_IB.zline_ib_outn; lia
        | apply fp_ib_outn_okSU | apply ib_outn_line_len | apply ib_outn_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia
        | rewrite vnote_d_out_bytes24SU; pose proof (ib_wb_line_len wb inn pre rcb rce); lia
        | exact FRM9 ]. }
    intros [] d10 st10 ms10 PO10.
    destruct PO10 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR10 & fc10 & m10 & -> & FRM10
                      & Ed10 & MC10 & FRc10 & PR10 & MU10 & WM10).
    cbn [snd] in Ed10, MC10. subst d10.
    rewrite (ret_pc_even SU_IB_RET_NOTE2) by (unfold SU_IB_RET_NOTE2; vm_compute; first [split; congruence| reflexivity]).
    apply implMD_ret.
    eapply sw_note2_ret; [exact RCB|]. intros s4'.
    first [rewrite SU_IB_EXIT_depi | rewrite <- SU_IB_EXIT_depi].
    unfold arm_postSU. cbv beta iota zeta. apply evt_done.
     
    assert (PR810 : presSU F (winVSU F) m8 m10) by (eapply presSU_trans24; [exact PR9| exact PR10]).
    assert (KEEP : forall A cs, rw_cells psegsUS m8 A cs -> ac_sp F - SU_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                     rw_cells psegsUS m10 A cs).
    { intros A cs H HA HB. eapply (rw_cells_presSU_keep24 F (winVSU F) m8 m10 A cs H PR810 HA).
      - unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - AL AH CE ALO AAB AB47 HB; unfold ATOP in *; lia.
      - intros a Ha W. unfold winVSU, SU_V_OFF in W. lia. }
    assert (SVS : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cells_size_mapC8_24SUT, LSV; reflexivity).
    assert (SAV10 : rw_cells psegsUS m10 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
      by (apply KEEP; [exact SAV8| unfold SU_DS_SAVES_OFF; lia| rewrite SVS; unfold SU_DS_SAVES_OFF, SU_DS_FRAME; lia]).
    assert (L010 : rw_cells psegsUS m10 (ac_sp F - SU_DS_FRAME) [CB 80 b0]) by (apply KEEP; [exact L08| lia| cbn; unfold SU_DS_FRAME; lia]).
    assert (CTX10 := KEEP _ _ CTX8 ltac:(lia) ltac:(cbn; unfold SU_DS_FRAME; lia)).
    assert (L210 : rw_cells psegsUS m10 (ac_sp F - SU_DS_FRAME + 128) zs) by (apply KEEP; [exact L28| lia| rewrite ZS8; cbn; unfold SU_DS_FRAME; lia]).
    assert (L310 : rw_cells psegsUS m10 (ac_sp F - SU_DS_FRAME + 240) [CB 8 b3]) by (apply KEEP; [exact L38| lia| cbn; unfold SU_DS_FRAME; lia]).
    destruct (locals_merge24 psegsUS m10 (ac_sp F - SU_DS_FRAME) b0 b3 _ zs L010 CTX10 eq_refl L210 ZS8 L310) as (loc' & LOC10).
     
    assert (PRA10 : presSU F (winArmSU F) m m10)
      by (eapply presSU_trans24; [exact PRA8| eapply presSU_weaken24; [intros a W; left; exact W| exact PR810]]).
    assert (PC9 : d_pc (vnote_d true (ib_wb_line wb inn pre rcb rce) d8) <= d_fe (vnote_d true (ib_wb_line wb inn pre rcb rce) d8)) by lia.
    assert (AF10 : arm_frame d (vnote_d true (ib_outn_line tot cal sto h) (vnote_d true (ib_wb_line wb inn pre rcb rce) d8))).
    { eapply (ArmKitP.mf_arm_frame (k + 1 + 1)); [| lia].
      eapply ArmKitP.mf_trans; [eapply ArmKitP.mf_trans; [exact MF8| exact MF89| exact K0| lia]| | lia| lia].
      apply PA_model.vnote_d_mf; [exact (proj2 (ib_outn_line_len tot cal sto h))| exact PC9]. }
    do 27 eexists. exists FR10, fc10, m10, loc'.
    split; [unfold wz, Z_STREAM_END, DSL_OK, DSL_LIBERR; destruct (rcb =? 1); reflexivity|].
    split; [exact FRM10|].
    split; [unfold Z_STREAM_END, DSL_OK, DSL_LIBERR; destruct (rcb =? 1); lia|].
    split; [eexists; exact MC10|].
    split; [exact SAV10|].
    split; [exact LOC10|].
    split; [exact PRA10| exact AF10].
  Qed.
End Arm24TU.
