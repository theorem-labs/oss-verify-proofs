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
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition wpresV (splo sp : Z) (S : list (Z * Z)) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (splo <= fst iv /\ snd iv <= sp - SU_DS_FRAME) \/ (sp + SU_V_OFF <= fst iv /\ snd iv <= sp + SU_V_OFF + 648)
                          \/ (fst iv = AddrUS.d___stdout_FILE /\ snd iv = AddrUS.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrUS.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.
Lemma wpresV_nil : forall splo sp S, wpresV splo sp S [].  Proof. intros. constructor. Qed.
Lemma wpresV_cons_stk : forall l h splo sp S W, splo <= l -> h <= sp - SU_DS_FRAME -> wpresV splo sp S W -> wpresV splo sp S ((l, h) :: W).
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma wpresV_cons_V : forall l h splo sp S W, sp + SU_V_OFF <= l -> h <= sp + SU_V_OFF + 648 -> wpresV splo sp S W -> wpresV splo sp S ((l, h) :: W).
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpresV_cons_file : forall splo sp S W, wpresV splo sp S W -> wpresV splo sp S ((AddrUS.d___stdout_FILE, AddrUS.d___stdout_FILE + 232) :: W).
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpresV_cons_buf : forall splo sp S W, wpresV splo sp S W -> wpresV splo sp S (((addr! (AddrUS.d_stdout__buf + 0x8)), (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) :: W).
Proof. intros. constructor; [right; right; right; left; cbn; Lia.lia| assumption]. Qed.

Lemma presSU_armV {rc : runConstT} : forall F st LA LBL m m' W S,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch W m m' -> wmono psegsUS m m' ->
  wpresV (ac_lo F) (ac_sp F) S W -> scr_ivs LA S ->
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
  unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, wpresV, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI,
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

Section ANoteGOU.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).

  Lemma vnote_rel : forall PAY CFG (d : DS) c (fold : bool) l,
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

  Lemma vnote_wf : forall (d : DS) fold l, vm_wf d -> 0 <= zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> vm_wf (vnote_d fold l d).
  Proof.
    intros d fold l WF LL OBR. pose proof (fnv_fold_range l _ (vw_digest _ WF)) as FG.
    unfold vnote_d. destruct (d_terse d) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))];
      destruct WF; constructor; dvcbn; rewrite ?TE; try assumption; try Lia.lia; destruct fold; cbn -[fnv_fold Z.add zlength]; try assumption; Lia.lia.
  Qed.

  Lemma note_siteGU : note_siteGSU_body librep hp.
  Proof.
    unfold note_siteGSU_body.
    intros until fc. intros AOK MI FRM FSZ SP16 SPD SPLO STWB FS AS REN FPC LLR BY STWL OBR FRM0.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB. unfold SU_VNOTE_DEPTH in SPLO.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    pose proof SU_V_OFF_val as EVO.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_out_written _ WF) as ROW. pose proof (vw_out_bytes _ WF) as ROB.
    unfold wz in *.
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    assert (SPC : stdout_ptr_cells m) by (destruct UP as [U1 U2]; split; [exact U1| exact U2]).

    destruct REN as (ps & PP & CAT). subst line.
    assert (LEN239 : firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) = concat ps).
    { apply firstn_all2. unfold zlength in LLR. change (Z.to_nat DSL_LINE_CLIP) with 239%nat. Lia.lia. }
    destruct (stk_split _ _ _ sp _ ST ltac:(Lia.lia)) as [STlo SThi].

    unfold znote, DslPrimD.dsl_note.
    eapply (implM_dsl_vnote_v Lz eq_refl eq_refl true (concat ps) d st (vnote_emitted c (zlength (firstn 239 (concat ps))))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX. rewrite E9, E23. destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in *.
    eapply implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 (concat ps)))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
      eapply (P_dsl_note_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                sp (ac_sp F + SU_V_OFF) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc);
        [ Lia.lia | unfold P_VNOTE_DEPTH; Lia.lia | Lia.lia | Lia.lia
        | exact SP16
        | try unfold SU_V_OFF; Lia.lia
        | exact V | exact WFC | rewrite E22; Lia.lia | rewrite E23; Lia.lia
        | exact FS | exact AS | exact PP | exact FPC | Lia.lia | exact BY | exact STWB
        | exact STlo | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM0 ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'.
    rewrite LEN239 in *.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [reflexivity|]. cbn [snd].
    assert (FRM2 : rw_cells psegsUS m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; Lia.lia]. }
    pose proof (vnote_d_same true (concat ps) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).

    assert (ESV : d_steps (vnote_d true (concat ps) d) = d_steps d).
    { unfold vnote_d. repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbn; reflexivity. }
    split; [| split; [exact FRM2| split; [| split; [exact MU| exact WM]]]].
    - eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d (vnote_d true (concat ps) d) st st2 m m'
                [(ac_lo F, sp); (ac_sp F + SU_V_OFF + 144, ac_sp F + SU_V_OFF + 168); (AddrUS.d___stdout_FILE, AddrUS.d___stdout_FILE + 232); ((addr! (AddrUS.d_stdout__buf + 0x8)), (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024)] []
                c _ LA LBL);
        try first [exact V| exact REL| exact WF| exact CH| exact HP| exact CB| exact LR| exact AEF| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8
                  | exact GZ| exact ESV].
      + apply warm_cons_stk; [Lia.lia| unfold SU_V_OFF; Lia.lia|]. apply warm_cons_stk; [Lia.lia| Lia.lia|]. apply warm_cons_file. apply warm_cons_buf. apply warm_nil.
      + intros iv [].
      +

        pose proof (stk_release psegsUS m' (ac_lo F) sp frame ST' FRM2 ltac:(Lia.lia)) as STF.
        destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ ST ltac:(Lia.lia)) as [_ STH].
        assert (STH' : stk psegsUS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F)).
        { eapply stk_transport; [exact STH| exact MU| exact WM|]. intros x Hx. left. cbn. repeat split; Lia.lia. }
        eapply stk_merge; [exact STF| exact STH'| Lia.lia].
      +
        eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact Q3| exact HP| | exact MU| exact WM|].
        * intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
        * constructor; [left; cbn; Lia.lia|]. constructor; [left; cbn; Lia.lia|]. constructor; [right; left; cbn; Lia.lia|]. constructor; [right; right; cbn; Lia.lia| constructor].
      + apply vnote_rel. exact REL.
      + apply vnote_wf; [exact WF| Lia.lia| exact OBR].
      + unfold vnote_vmc_f. vmcbn. reflexivity.
      + unfold vnote_vmc_f. vmcbn. reflexivity.
    -
      eapply (presSU_armV F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
      apply wpresV_cons_stk; [Lia.lia| unfold SU_DS_FRAME; Lia.lia|]. apply wpresV_cons_V; [unfold SU_V_OFF; Lia.lia| unfold SU_V_OFF; Lia.lia|].
      apply wpresV_cons_file. apply wpresV_cons_buf. apply wpresV_nil.
  Qed.
End ANoteGOU.

Theorem note_siteGSU_proof {rc : runConstT} : note_siteGSU_stmt.
Proof. intros librep hp LRF LRV TW. exact (note_siteGU librep hp LRF LRV TW). Qed.
