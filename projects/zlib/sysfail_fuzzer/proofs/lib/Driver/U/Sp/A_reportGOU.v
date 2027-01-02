(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fold H_report H_report_tr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU report_siteGPSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma rmod64_mod32 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. rewrite (Z.mod_eq x (2^64)) by lia.
  replace (x - 2^64 * (x / 2^64)) with (x + (- (x / 2^64) * 2^32) * 2^32) by lia. apply Z.mod_add. lia.
Qed.

 
Definition rwpresV (splo sp : Z) (S : list (Z * Z)) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (splo <= fst iv /\ snd iv <= sp - SU_DS_FRAME) \/ (sp + SU_V_OFF <= fst iv /\ snd iv <= sp + SU_V_OFF + 648)
                          \/ (fst iv = AddrUS.d___stdout_FILE /\ snd iv = AddrUS.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrUS.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.
Lemma rwpresV_nil : forall splo sp S, rwpresV splo sp S [].  Proof. intros. constructor. Qed.
Lemma rwpresV_cons_stk : forall l h splo sp S W, splo <= l -> h <= sp - SU_DS_FRAME -> rwpresV splo sp S W -> rwpresV splo sp S ((l, h) :: W).
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma rwpresV_cons_V : forall l h splo sp S W, sp + SU_V_OFF <= l -> h <= sp + SU_V_OFF + 648 -> rwpresV splo sp S W -> rwpresV splo sp S ((l, h) :: W).
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma rwpresV_cons_file : forall splo sp S W, rwpresV splo sp S W -> rwpresV splo sp S ((AddrUS.d___stdout_FILE, AddrUS.d___stdout_FILE + 232) :: W).
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma rwpresV_cons_buf : forall splo sp S W, rwpresV splo sp S W -> rwpresV splo sp S (((addr! (AddrUS.d_stdout__buf + 0x8)), (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) :: W).
Proof. intros. constructor; [right; right; right; left; cbn; Lia.lia| assumption]. Qed.

Lemma rpresSU_armV {rc : runConstT} : forall F st LA LBL m m' W S,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch W m m' -> wmono psegsUS m m' ->
  rwpresV (ac_lo F) (ac_sp F) S W -> scr_ivs LA S ->
  presSU F (winVSU F) m m'.
Proof.
  intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
  pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by Lia.lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F - SU_DS_FRAME <= x /\ ~ (ac_sp F + SU_V_OFF <= x < ac_sp F + SU_V_OFF + 648))) ->
                ~ (AddrUS.d___stdout_FILE <= x < AddrUS.d___stdout_FILE + 232) -> ~ ((addr! (AddrUS.d_stdout__buf + 0x8)) <= x < (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
  { intros x H1 H2 H3 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|[F1|F1]]]]; try (unfold SU_V_OFF, SU_DS_FRAME in *; Lia.lia). pose proof (H4 _ F1). cbn in *. Lia.lia. }
  unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, rwpresV, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI,
    SU_V_OFF, SU_DS_FRAME in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT; [Lia.lia| Lia.lia| Lia.lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT; [Lia.lia| Lia.lia| Lia.lia|]. intros iv Hiv.
    destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
  - unfold ralloc_static in NU. apply OUT; [Lia.lia| Lia.lia| Lia.lia|].
    intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
Qed.

Section AReportGOU.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).

  Lemma rvnote_rel : forall PAY CFG (d : DS) c (fold : bool) l,
    vm_rel hp PAY CFG d c ->
    vm_rel hp PAY CFG (vnote_d fold l d) (vnote_vmc_f fold l c (zlength l) (vnote_emitted c (zlength l))).
  Proof.
    intros PAY CFG d c fold l REL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    unfold vnote_d, vnote_vmc_f, vnote_emitted, P_vnote.DSL_OUT_MAX. rewrite E9, E23.
    pose proof REL as RR. unfold vm_rel in RR |- *.
    destruct (d_terse d) eqn:TE; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRep.zb Z.eqb andb negb].
    - destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
    - destruct (Z.leb_spec (d_out_written d + zlength l) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength l) with false by (symmetry; apply Z.ltb_ge; Lia.lia).
        destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
      + replace (262144 <? d_out_written d + zlength l) with true by (symmetry; apply Z.ltb_lt; Lia.lia).
        destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
  Qed.

  Lemma rvnote_wf : forall (d : DS) fold l, vm_wf d -> 0 <= zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> vm_wf (vnote_d fold l d).
  Proof.
    intros d fold l WF LL OBR. pose proof (fnv_fold_range l _ (vw_digest _ WF)) as FG.
    unfold vnote_d. destruct (d_terse d) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))];
      destruct WF; constructor; dvcbn; rewrite ?TE; try assumption; try Lia.lia; destruct fold; cbn -[fnv_fold Z.add zlength]; try assumption; Lia.lia.
  Qed.

  Lemma report_siteGU : report_siteGPSU_body librep hp.
  Proof.
    unfold report_siteGPSU_body.
    intros F sp d st m c what p W P rv frame x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MI FRM FSZ SP16 SPV3 SPLO WS WL RC FB PB P0 PE OBR FRM0.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB. unfold SU_VNOTE_DEPTH in SPLO.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    pose proof SU_V_OFF_val as EVO.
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
     
    destruct (renders_elim _ _ _ (line_report what rv (lengthN p) (fnv64 p) ltac:(unfold zlength; lia) RC
                ltac:(rewrite LN, Z2N.id by lia; lia) Rh)) as (ps & r & PP & CC & ER).
    assert (CL : concat ps = line) by (rewrite CC; reflexivity).
     
    unfold zreport, DslPrimD.dsl_report, DslPrimD.dsl_note. fold line.
    eapply (implM_dsl_vnote_v Lz eq_refl eq_refl true line d st (vnote_emitted c (zlength (firstn 239 line)))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX. rewrite E9, E23. destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    eapply P_vnote.implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 line))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
       
      eapply (implM_evt psegsUS). 2:{ intros ms' H; exact H. } cbv beta.
      unfold wz.
      replace (Z_to_bv 64 rv) with (Z_to_bv 64 (rv mod 2^64)) by (apply Z_to_bv_mod64').
      eapply (tr_report _ (ac_sp F + SU_V_OFF) W (rv mod 2^64) P p m FR fc);
        [exact PB| exact FB| lia| lia| apply Z.mod_pos_bound; lia| exact MEMI|].
      intros y5 y6 y7 y17 y28. apply evt_done.
      replace (Z_to_bv 64 (rv mod 2^64)) with (Z_to_bv 64 rv) by (symmetry; apply Z_to_bv_mod64').
      change (DslBytes.fnv64 p) with (fnv64 p). unfold P_DSL_NOTE', P_FMT_REPORT.
      rewrite <- CL. change (Z.to_nat DSL_LINE_CLIP) with 239%nat.
      eapply (P_dsl_note_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                sp (ac_sp F + SU_V_OFF) (ac_lo F) AddrUS.a_dsl_report_2 c st CAN FMT_report
                [PA_s what; PA_i rv; PA_lu (Z.of_N (lengthN p)); PA_lu (fnv64 p)] ps r [] m FR fc);
        [ Lia.lia | unfold P_VNOTE_DEPTH; Lia.lia | unfold zlength; cbn [length Z.of_nat]; try unfold SU_V_OFF; Lia.lia
        | try unfold SU_V_OFF; Lia.lia
        | exact SP16
        | try unfold SU_V_OFF; Lia.lia
        | exact V | exact WFC | rewrite E22; Lia.lia | rewrite E23; Lia.lia
        | vm_compute; reflexivity
        | | exact PP | vm_compute; reflexivity | rewrite CL; apply report_line_length; exact WL
        | rewrite CL; apply report_line_bytes; exact WB
        | cbn [u64s]; split; [Lia.lia|]; split; [cbn [length]; Lia.lia|]; intros i Hi; cbn [length] in Hi; Lia.lia
        | exact STlo | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM0 ].
      pose proof (str_static_range _ _ WS) as [WR1 WR2]. unfold STATIC_SPLIT in WR2. pose proof (zlength_nonneg' what) as WL0.
      cbn [args_static arg_static app].
      split; [rewrite unsigned_lit by lia; exact WS|].
      split; [split; [exact RC| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply rmod64_mod32]|].
      split; [rewrite LN, Z2N.id by lia; split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
      split; [split; [exact Rh| rewrite unsigned_lit by lia; reflexivity]| exact I]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'. rewrite CL in V'.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [reflexivity|]. cbn [snd].
    assert (FRM2 : rw_cells psegsUS m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; Lia.lia]. }
    pose proof (vnote_d_same true (firstn 239 line) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    assert (LL : 0 <= zlength (firstn 239 line) <= 239) by (unfold zlength; rewrite length_firstn; Lia.lia).
     
    assert (ESV : d_steps (vnote_d true (firstn 239 line) d) = d_steps d).
    { unfold vnote_d. repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbn; reflexivity. }
    split; [| split; [exact FRM2| split; [| split; [exact MU| exact WM]]]].
    - eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d (vnote_d true (firstn 239 line) d) st st2 m m'
                (noteW_GSU F sp) [] c _ LA LBL);
        try first [exact V| exact REL| exact WF| exact CH| exact HP| exact CBK| exact LR| exact AEF| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8| exact G23| exact ESV].
      + unfold noteW_GSU. apply warm_cons_stk; [Lia.lia| try unfold SU_V_OFF; Lia.lia|].
        apply warm_cons_stk; [try unfold SU_V_OFF; Lia.lia| try unfold SU_V_OFF; Lia.lia|].
        apply warm_cons_file. apply warm_cons_buf. apply warm_nil.
      + intros iv [].
      +  
        pose proof (stk_release psegsUS m' (ac_lo F) sp frame ST' FRM2 ltac:(Lia.lia)) as STF.
        destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ ST ltac:(Lia.lia)) as [_ STH].
        assert (STH' : stk psegsUS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F)).
        { eapply stk_transport; [exact STH| exact MU| exact WM|]. intros x Hx. left. unfold noteW_GSU. cbn.
          repeat split; try unfold SU_V_OFF; Lia.lia. }
        eapply stk_merge; [exact STF| exact STH'| Lia.lia].
      + eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact Q3| exact HP| | exact MU| exact WM|].
        * intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
        * unfold noteW_GSU. constructor; [left; cbn; Lia.lia|]. constructor; [left; cbn; try unfold SU_V_OFF; Lia.lia|].
          constructor; [right; left; cbn; Lia.lia|]. constructor; [right; right; cbn; Lia.lia| constructor].
      + apply rvnote_rel. exact REL.
      + apply rvnote_wf; [exact WF| exact LL| exact OBR].
      + unfold vnote_vmc_f. vmcbn. reflexivity.
      + unfold vnote_vmc_f. vmcbn. reflexivity.
    - eapply (rpresSU_armV F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
      unfold noteW_GSU.
      apply rwpresV_cons_stk; [Lia.lia| unfold SU_DS_FRAME; Lia.lia|]. apply rwpresV_cons_V; [unfold SU_V_OFF; Lia.lia| unfold SU_V_OFF; Lia.lia|].
      apply rwpresV_cons_file. apply rwpresV_cons_buf. apply rwpresV_nil.
  Qed.
End AReportGOU.

 
Theorem report_siteGPSU_proof {rc : runConstT} : report_siteGPSU_stmt.
Proof. intros librep hp LRF LRV TW. exact (report_siteGU librep hp LRF LRV TW). Qed.
