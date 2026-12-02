(*                   (api r2          UBSAN pin         , lps         ):                            , the UBSan (DU) twin (   )
   of       's D17b/DP/Tr2/Sp/A_reportGO.v (md5         , published, pre-C1); its lemma report_siteGP proves                                    's
   body. Changes: (1) names: D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg, Sp/PSpPres -> Sp/USpPres; (2) the dsl_report walk
   tr_report comes from       's D17b/DU/Tr2/Sp/H_report_tr (the r2 UBSan dsl_report) instead of the plain P_mut_lib; on UBSan it
   needs 0 < P (du/report_siteGP_r2.v's premise; plain 0 <= P) and leaves x6 x7 x28 free too (intros y5 y6 y7 y17 y28);
   (3) DU P_vnote.P_dsl_note_spec's extra premise vA mod 8 = 0, from ac_sp F mod 16 = 0 and P_V_OFF = 504; (4)       's DU
   pconsts_transport takes the three DU band facts (P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF). *)
(*                   (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/A_reportGO.v = w2 D17b/DP/Sp/A_reportGO.v (md5         )
   retargeted to the r2 vocabulary (    path, same names). Changes: imports (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/Sp helpers incl.
   P_mut_lib's tr_report);       's Tr2 pconsts_transport takes two disjointness facts (   ). The statement is
                                   's body (proved there by report_siteGP_r2_proof). *)
(*                    (G2 ORIG_S, INLINED-FRAME EDITION of a GENERIC site, DRAFT r0, NOT COMPILED): made from the     
   tree's patched text below by                       and the rules file of the same stem under orig/drafts/rules/ (every
   rule's count checked). The site takes ANY call sp with the caller's frame cells from sp up to SPF as a parameter, so an
   inlined arm calls it at sp = SPF with frame = []. Edits: the Orig/ imports; V's offset (the literal 496 -> P_V_OFF =
   536). OPEN for the compile: the Orig/ MemInvPc carries PCONSTS_any, which the Orig/ editions of the PA_ helpers
   (minvc_close_arm and the like) must pass through. *)
(*         (Part D,           ): A_reportG.report_siteG on the {02,13,14} PLAIN image: dsl_report(&V, what, rc, p, n) at ANY
   stack pointer sp below dsl_step's frame (sp + |frame| = SPF), under the packaged relation: PA_report.report_siteP's proof
   with the arm frame's sp (SPF - 304) made a parameter [sp] and s0 left free, post = A_noteGP.noteG_post. For a callee of
   dsl_step that reports from its own frame: report_ihdr (arm 20) calls dsl_report from sp = SPF - 352 with its saved
   ra / s0 / s1 in the frame cells. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model PA_note H_report_tr
     PA_report A_noteGO.                     (* Orig/ editions: PA_* inlined (        drafts r0); P_mut_lib =           's port (tr_report) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section AReportGO.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  Lemma report_siteGP : forall F (sp : Z) (d : DS) st m c (what p : list Z) (W P rv : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINVC F d st m c ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 -> ac_lo F + P_VNOTE_DEPTH <= sp ->
    str_static W what = true -> (length what <= 64)%nat -> -2^31 <= rv < 2^31 ->
    Forall (fun b => 0 <= b < 256) p -> u8ro psegs m P (F_fmt_fp_lib.zb p) -> 0 < P -> P + zlength p < 2^64 ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (zreport ps_so set_so_ps what rv p d) st
      (noteG_post librep hp F sp d c (firstn 239 (report_line what rv p)) m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz W) (wz rv) (wz P) (wz (zlength p))
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_REPORT) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI FRM FSZ SP16 SPLO WS WL RC FB PB P0 PE OBR FRM0.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB. unfold P_VNOTE_DEPTH in SPLO.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.   (* r2: V's offset and V's end are names in later goals *)
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_out_written _ WF) as ROW. pose proof (vw_out_bytes _ WF) as ROB.
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    assert (SPC : stdout_ptr_cells m) by (destruct UP as [U1 U2]; split; [exact U1| exact U2]).
    pose proof (zlength_nonneg' p) as LP0.
    pose proof (str_static_bytes _ _ WS) as WB.
    pose proof (fnv_fold_range p fnv_basis ltac:(unfold fnv_basis; lia)) as Rh. fold (fnv64 p) in Rh.
    assert (LN : lengthN p = Z.to_N (zlength p)) by (unfold zlength; rewrite lengthN_length; lia).
    destruct (stk_split _ _ _ sp _ ST ltac:(Lia.lia)) as [STlo SThi].
    set (line := report_line what rv p).
    (* the printf pieces of the line *)
    destruct (renders_elim _ _ _ (line_report what rv (lengthN p) (fnv64 p) ltac:(unfold zlength; lia) RC
                ltac:(rewrite LN, Z2N.id by lia; lia) Rh)) as (ps & r & PP & CC & ER).
    assert (CL : concat ps = line) by (rewrite CC; reflexivity).
    (* the model: zreport = dsl_report Lz = dsl_note Lz (report_line ..) = dsl_vnote_v true *)
    unfold zreport, DslPrimD.dsl_report, DslPrimD.dsl_note. fold line.
    eapply (implM_dsl_vnote_v Lz eq_refl eq_refl true line d st (vnote_emitted c (zlength (firstn 239 line)))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX. rewrite E9, E23. destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    eapply implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 line))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
      (* dsl_report's FNV walk, then the dsl_note shim *)
      eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
      unfold wz.
      replace (Z_to_bv 64 rv) with (Z_to_bv 64 (rv mod 2^64)) by (apply Z_to_bv_mod64').
      eapply (tr_report _ (ac_sp F + P_V_OFF) W (rv mod 2^64) P p m FR fc); [exact PB| exact FB| lia| lia| apply Z.mod_pos_bound; lia| exact MEMI|].
      intros y5 y6 y7 y17 y28. apply evt_done.
      replace (Z_to_bv 64 (rv mod 2^64)) with (Z_to_bv 64 rv) by (symmetry; apply Z_to_bv_mod64').
      change (DslBytes.fnv64 p) with (fnv64 p). unfold P_DSL_NOTE', P_FMT_REPORT.
      rewrite <- CL. change (Z.to_nat DSL_LINE_CLIP) with 239%nat.
      eapply (P_dsl_note_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                sp (ac_sp F + P_V_OFF) (ac_lo F) AddrU.a_dsl_report_2 c st CAN FMT_report   (* r2: the format's r2 address (Printf_fmts.A_FMT_report is the 11-15 literal) *)
                [PA_s what; PA_i rv; PA_lu (Z.of_N (lengthN p)); PA_lu (fnv64 p)] ps r [] m FR fc);
        [ Lia.lia | unfold P_VNOTE_DEPTH; Lia.lia | unfold zlength; cbn [length Z.of_nat]; Lia.lia | Lia.lia
        | exact SP16 | unfold P_V_OFF; Lia.lia   (*        DU: vA mod 8 = 0 *)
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
    assert (FRM2 : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; Lia.lia]. }
    pose proof (vnote_d_same true (firstn 239 line) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    assert (LL : 0 <= zlength (firstn 239 line) <= 239) by (unfold zlength; rewrite length_firstn; Lia.lia).
    assert (BAND' : PCONSTS_any F m').   (* Orig/: the band through the report's footprint (noteW_G F sp: below sp, V's out words, the stdout FILE and buffer) *)
    { eapply pconsts_transport; [exact BAND| exact MU| exact WM| | |]; unfold noteW_G; cbn [disjoint_from]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *; repeat split; try exact I; Lia.lia. }
    split; [| split; [exact FRM2| split; [| split; [exact MU| exact WM]]]].
    - eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d (vnote_d true (firstn 239 line) d) st st2 m m'
                (noteW_G F sp) [] c _ LA LBL errv);
        try first [exact BAND'| exact V| exact REL| exact WF| exact CH| exact HP| exact LR| exact ALLOCINJ| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8].
      + unfold noteW_G. apply warm_cons_stk; [Lia.lia| Lia.lia|]. apply warm_cons_stk; [Lia.lia| Lia.lia|]. apply warm_cons_file. apply warm_cons_buf. apply warm_nil.
      + intros iv [].
      + pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM2 ltac:(Lia.lia)) as STF.
        rewrite FSZ in STF. exact STF.
      + eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact Q3| exact HP| | exact MU| exact WM|].
        * intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
        * unfold noteW_G. constructor; [left; cbn; Lia.lia|]. constructor; [left; cbn; Lia.lia|]. constructor; [right; left; cbn; Lia.lia|]. constructor; [right; right; cbn; Lia.lia| constructor].
      + apply vnote_rel. exact REL.
      + apply vnote_wf; [exact WF| exact LL| exact OBR].
      + unfold vnote_vmc_f. vmcbn. reflexivity.
      + unfold vnote_vmc_f. vmcbn. reflexivity.
    - eapply (presP_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
      unfold noteW_G. apply wpres_cons_stk; [Lia.lia| Lia.lia|]. apply wpres_cons_V; [Lia.lia| Lia.lia|]. apply wpres_cons_file. apply wpres_cons_buf. apply wpres_nil.
  Qed.
End AReportGO.
