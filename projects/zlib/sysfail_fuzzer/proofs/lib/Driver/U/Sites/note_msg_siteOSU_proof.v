(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv U_notemsgSU U_zmsgstrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_noteGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_reportGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU report_siteGPSU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section NoteMsgSiteOSUProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis TW : towrite_stmt.
  Let NOTE : note_siteGSU_stmt := A_noteGOU.note_siteGSU_proof.
  Let REPORT : report_siteGPSU_stmt := A_reportGOU.report_siteGPSU_proof.
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).

  Lemma nm_presS_stk : forall F st LA LBL m m' lo hi,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
    ac_lo F <= lo -> hi <= ac_sp F - SU_DS_FRAME -> presSU F (winVSU F) m m'.
  Proof.
    intros F st LA LBL m m' lo hi HP AOK MU WM LO HI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, SU_V_OFF, SU_DS_FRAME in *.
    cbn [outside]. split; [| exact I].
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5). lia.
    - lia.
  Qed.

  Lemma noteG_post_preS : forall F sp d c l m m1 frame (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) r s' ms',
    noteG_postSU librep hp F sp d c l m1 frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms' ->
    munch [(ac_lo F, sp)] m m1 -> wmono psegsUS m m1 -> presSU F (winVSU F) m m1 ->
    noteG_postSU librep hp F sp d c l m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms'.
  Proof.
    intros F sp d c l m m1 frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' ms' PO MU WM PR.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & E & FRM & ES & MC & FRC & PR' & MU' & WM').
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [exact E|]. split; [exact FRM|]. split; [exact ES|]. split; [exact MC|]. split; [exact FRC|].
    split; [eapply presSU_trans; [exact PR| exact PR']|].
    split; [| eapply wmono_trans; [exact WM| exact WM']].
    eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU']. unfold sub_fp, noteW_GSU; cbn [outside]; intros; lia.
  Qed.

  Lemma note_msg_siteOSU_proof_body : note_msg_siteOSU_body librep hp.
  Proof.
    unfold note_msg_siteOSU_body.
    intros F sp d st m c z pv ma frame x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MI FRM FSZ SP16 SPV3 SPLO ZM MC PV8 PV0 PVLO OBR FRM0.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME, SU_VNOTE_DEPTH in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    unfold wz in *.
    change AddrUS.o_z_stream__msg with 48 in MC.

    assert (PACK : forall m1, munch [(sp - 32, sp)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 -> stk psegsUS m1 (ac_lo F) sp ->
                   MINVC F d st m1 c /\ presSU F (winVSU F) m m1 /\ munch [(ac_lo F, sp)] m m1 /\ rw_cells psegsUS m1 sp frame).
    { intros m1 MU1 WM1 MI1 ST1.
      assert (SH1 : stk psegsUS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]).
      pose proof (stk_merge _ _ _ _ _ ST1 SH1 ltac:(lia)) as STF1.
      assert (V1 : VAT psegsUS m1 (ac_sp F + 432) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. cbn. lia. }
      split.
      { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 [(sp - 32, sp)] c c LA LBL);
          try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact CBK| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                    | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact GZ| exact AOK| exact MU1| exact WM1
                    | exact MI1| exact STF1| exact V1| reflexivity].
        all: try (eapply arena_chain_blocks_of; exact CH).
        all: try (unfold wbelow, SU_V_OFF; apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]).
        all: unfold zlength in *; lia. }
      split; [exact (nm_presS_stk F st LA LBL m m1 (sp - 32) sp HP AOK MU1 WM1 ltac:(lia) ltac:(unfold SU_DS_FRAME; lia))|].
      split; [eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia|].
      eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]. }
    destruct (Z.eq_dec ma 0) as [EM|NM].
    -
      pose proof (proj1 (zmsgU_nullSU _ _ ZM) EM) as EN.
      subst ma. unfold ZArmsGen.note_msg, nm_linePSU. rewrite EN, Z.eqb_refl.
      apply implM_prefix'.
      eapply (U_notemsgSU.u_nm_seg FR fc sp (ac_lo F) (ac_sp F + 432) pv 0 [] []);
        [lia| lia| exact PV8| lia| lia| exact STlo| exact MEMI| exact MC| intros X; exfalso; apply X; reflexivity| | intros X; exfalso; apply X; reflexivity].
      intros _ m1 z12 MU1 WM1 MI1 ST1. apply evt_done.
      destruct (PACK m1 MU1 WM1 MI1 ST1) as (MC1 & PR1 & MUL1 & FRM1).
      eapply implM_mono.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F sp d st m1 c ZF_msg_none (s"  msg none" ++ nl) [] A_FMT_msg_noneU [] frame).
        17: exact FRM0.
        16: exact OBR.
        15: unfold zlength, SU_V_OFF; cbn [length Z.of_nat]; lia.
        14: unfold nl; repeat first [apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
        13: unfold nl, zlength; cbn; lia.
        12: vm_compute; reflexivity.
        11: unfold nl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.U_zlinesD.zline_msg_none.
        10: cbn; exact I.
        9: vm_compute; reflexivity.
        8: cbn [u64s map app]; apply bytes_at_nil; lia.
        7: unfold SU_VNOTE_DEPTH; lia.
        6: unfold SU_DS_FRAME; lia.
        5: exact SP16.
        4: exact FSZ.
        3: exact FRM1.
        2: exact MC1.
        1: exact AOK. }
      intros r s' ms' PO. eapply noteG_post_preS; [exact PO| exact MUL1| exact WM1| exact PR1].
    -
      assert (EN : (zs_msg z =? MSG_NULL) = false) by (apply Z.eqb_neq; intros X; exact (NM (proj2 (zmsgU_nullSU _ _ ZM) X))).
      unfold ZArmsGen.note_msg, nm_linePSU. rewrite EN.
      pose proof (zmsgU_strSU m (zs_msg z) ma MEMI ZM NM) as (ESTR & ENONUL & ESL & ELEN & EPR & EFB).
      apply implM_prefix'.
      eapply (U_notemsgSU.u_nm_seg FR fc sp (ac_lo F) (ac_sp F + 432) pv ma (to_bytes (zmsg (zs_msg z))) (to_bytes (zmsg_slackSU (zs_msg z))));
        [lia| lia| exact PV8| lia| lia| exact STlo| exact MEMI| exact MC| | intros X; exfalso; lia| ].
      { intros _. split; [exact ESTR|]. split; [exact ENONUL|]. rewrite ESL.
        split; [pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length (to_bytes (zmsg (zs_msg z)))) + 1)) 8 ltac:(lia)); cbn; lia|].
        split; [lia|]. clear - ELEN EPR AL CE ALO. cbn [Z.of_nat Pos.of_succ_nat]. lia. }
      intros _ m1 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 MU1 WM1 MI1 ST1 BY1. apply evt_done.
      destruct (PACK m1 MU1 WM1 MI1 ST1) as (MC1 & PR1 & MUL1 & FRM1).
      rewrite to_bytes_length.
      eapply implM_mono.
      { eapply (REPORT librep hp LR_FRAME LR_VM TW F sp d st m1 c (s"  msg") (zmsg (zs_msg z)) A_STR_msgU ma 0 frame).
        16: exact FRM0.
        15: exact OBR.
        14: clear -EPR ELEN; rewrite to_bytes_length in ELEN; unfold zlength; lia.
        13: lia.
        12: apply (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY1)).
        11: exact EFB.
        10: lia.
        9: cbn; lia.
        8: vm_compute; reflexivity.
        7: unfold SU_VNOTE_DEPTH; lia.
        6: unfold SU_DS_FRAME; lia.
        5: exact SP16.
        4: exact FSZ.
        3: exact FRM1.
        2: exact MC1.
        1: exact AOK. }
      intros r s' ms' PO. eapply noteG_post_preS; [exact PO| exact MUL1| exact WM1| exact PR1].
  Qed.
End NoteMsgSiteOSUProof.

Theorem note_msg_siteOSU_proof {rc : runConstT} : note_msg_siteOSU_stmt.
Proof.
  intros librep hp LRF LRV TW. exact (note_msg_siteOSU_proof_body librep hp LRF LRV TW).
Qed.
