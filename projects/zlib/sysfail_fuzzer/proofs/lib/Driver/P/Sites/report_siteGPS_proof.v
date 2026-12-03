(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model PA_note P_mut_lib PA_report.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ReportSiteGPSProof.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvSc librep hp).

  

  Lemma rgp_presS_noteW : forall F st LA LBL m m' sp,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> sactx_ok F -> munch (noteW_GS F sp) m m' -> wmono psegsS m m' ->
    sp <= ac_sp F - S_DS_FRAME -> presS F (winVS F) m m'.
  Proof.
    intros F st LA LBL m m' sp HP AOK MU WM SPV a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold S_TR_FRAME, ARM_STACK_S in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold noteW_GS, pclientS, winVS, plib_wS, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, S_V_OFF, S_DS_FRAME in *.
    cbn [outside].
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - repeat split; try exact I; lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      repeat split; try exact I; lia.
    - repeat split; try exact I; lia.
  Qed.

  Lemma report_siteGPS_proof_body : report_siteGPS_body librep hp.
  Proof.
    unfold report_siteGPS_body.
    intros F sp d st m c what p W P rv frame x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MI FRM FSZ SP16 SPV3 SPLO WS WL RC FB PB P0 PE OBR FRM0.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB. unfold S_VNOTE_DEPTH in SPLO.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_out_written _ WF) as ROW. pose proof (vw_out_bytes _ WF) as ROB.
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    assert (SPC : stdout_ptr_cells m) by exact UP.
    pose proof (zlength_nonneg' p) as LP0.
    pose proof (str_static_bytes _ _ WS) as WB.
    pose proof (fnv_fold_range p fnv_basis ltac:(unfold fnv_basis; lia)) as Rh. fold (fnv64 p) in Rh.
    assert (LN : lengthN p = Z.to_N (zlength p)) by (unfold zlength; rewrite lengthN_length; lia).
    destruct (stk_split _ _ _ sp _ ST ltac:(Lia.lia)) as [STlo SThi].
    set (line := report_line what rv p).
     
    destruct (renders_elim _ _ _ (line_report what rv (lengthN p) (fnv64 p) ltac:(unfold zlength; lia) RC
                ltac:(rewrite LN, Z2N.id by lia; lia) Rh)) as (ps & r & PP & CC & ER).
    assert (CL : concat ps = line) by (rewrite CC; reflexivity).
     
    unfold zreport, DslPrimD.dsl_report, DslPrimD.dsl_note. fold line.
    eapply (implM_dsl_vnote_v Lz eq_refl eq_refl true line d st (vnote_emitted c (zlength (firstn 239 line)))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX. rewrite E9, E23. destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    eapply P_vnote.implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 line))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
       
      eapply (implM_evt psegsS). 2:{ intros ms' H; exact H. } cbv beta.
      unfold wz.
      replace (Z_to_bv 64 rv) with (Z_to_bv 64 (rv mod 2^64)) by (apply Z_to_bv_mod64').
      eapply (tr_report _ (ac_sp F + 480) W (rv mod 2^64) P p m FR fc); [exact PB| exact FB| lia| lia| apply Z.mod_pos_bound; lia| exact MEMI|].
      intros y5 y17. apply evt_done.
      replace (Z_to_bv 64 (rv mod 2^64)) with (Z_to_bv 64 rv) by (symmetry; apply Z_to_bv_mod64').
      change (DslBytes.fnv64 p) with (fnv64 p). unfold P_DSL_NOTE', P_FMT_REPORT.
      rewrite <- CL. change (Z.to_nat DSL_LINE_CLIP) with 239%nat.
      eapply (P_dsl_note_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                sp (ac_sp F + 480) (ac_lo F) AddrPS.a_dsl_report_2 c st CAN FMT_report
                [PA_s what; PA_i rv; PA_lu (Z.of_N (lengthN p)); PA_lu (fnv64 p)] ps r [] m FR fc);
        [ Lia.lia | unfold P_VNOTE_DEPTH; Lia.lia | unfold zlength; cbn [length Z.of_nat]; Lia.lia | Lia.lia
        | exact SP16
        | exact V | exact WFC | rewrite E22; Lia.lia | rewrite E23; Lia.lia
        | vm_compute; reflexivity
        | | exact PP | vm_compute; reflexivity | rewrite CL; apply report_line_length; exact WL
        | rewrite CL; apply report_line_bytes; exact WB
        | cbn [u64s]; split; [Lia.lia|]; split; [cbn [length]; Lia.lia|]; intros i Hi; cbn [length] in Hi; Lia.lia
        | exact STlo | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM0 ].
      pose proof (str_static_range _ _ WS) as [WR1 WR2]. unfold STATIC_SPLIT in WR2. pose proof (zlength_nonneg' what) as WL0.
      cbn [args_static arg_static app].
      split; [rewrite unsigned_lit by lia; exact WS|].
      split; [split; [exact RC| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32]|].
      split; [rewrite LN, Z2N.id by lia; split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
      split; [split; [exact Rh| rewrite unsigned_lit by lia; reflexivity]| exact I]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'. rewrite CL in V'.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [reflexivity|]. cbn [snd].
    assert (FRM2 : rw_cells psegsS m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; Lia.lia]. }
    pose proof (vnote_d_same true (firstn 239 line) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    assert (LL : 0 <= zlength (firstn 239 line) <= 239) by (unfold zlength; rewrite length_firstn; Lia.lia).
     
    assert (ESV : d_steps (vnote_d true (firstn 239 line) d) = d_steps d).
    { unfold vnote_d. repeat match goal with |- context [if ?b then _ else _] => destruct b end; dvcbn; reflexivity. }
    split; [| split; [exact FRM2| split; [| split; [exact MU| exact WM]]]].
    - eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d (vnote_d true (firstn 239 line) d) st st2 m m'
                (noteW_GS F sp) [] c _ LA LBL);
        try first [exact V| exact REL| exact WF| exact CH| exact HP| exact CBK| exact LR| exact AEF| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8| exact G23| exact ESV].
      + unfold noteW_GS. apply warm_cons_stk; [Lia.lia| unfold S_V_OFF; Lia.lia|]. apply warm_cons_stk; [unfold S_V_OFF; Lia.lia| unfold S_V_OFF; Lia.lia|].
        apply warm_cons_file. apply warm_cons_buf. apply warm_nil.
      + intros iv [].
      +  
        pose proof (stk_release psegsS m' (ac_lo F) sp frame ST' FRM2 ltac:(Lia.lia)) as STF.
        assert (SH' : stk psegsS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F)).
        { destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ SThi ltac:(Lia.lia)) as [_ X].
          eapply stk_transport_disjoint; [exact X| exact MU| exact WM|]. unfold noteW_GS. cbn [disjoint_from]. unfold S_V_OFF.
          repeat split; try exact I; Lia.lia. }
        exact (stk_merge _ _ _ _ _ STF SH' ltac:(Lia.lia)).
      + eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact Q3| exact HP| | exact MU| exact WM|].
        * intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
        * unfold noteW_GS. constructor; [left; cbn; Lia.lia|]. constructor; [left; cbn; Lia.lia|]. constructor; [right; left; cbn; Lia.lia|].
          constructor; [right; right; cbn; Lia.lia| constructor].
      + apply vnote_rel. exact REL.
      + apply vnote_wf; [exact WF| exact LL| exact OBR].
      + unfold vnote_vmc_f. vmcbn. reflexivity.
      + unfold vnote_vmc_f. vmcbn. reflexivity.
    - exact (rgp_presS_noteW F st LA LBL m m' sp HP AOK MU WM SPV3).
  Qed.
End ReportSiteGPSProof.

 
Theorem report_siteGPS_proof {rc : runConstT} : report_siteGPS_stmt.
Proof.
  intros librep hp LRF LRV TW. exact (report_siteGPS_proof_body librep hp LRF LRV TW).
Qed.
