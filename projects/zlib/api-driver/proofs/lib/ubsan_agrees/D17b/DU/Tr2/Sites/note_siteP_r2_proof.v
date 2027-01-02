(*                    PROOF of the UBSan site du/note_siteP_r2 (             's statement), RULING R3.4 /      Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteP_r2_proof (   ). The text is       's plain proof
                                       (md5         ) with D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg, Sp/PSpPres -> Sp/USpPres,
   P_fr_lib at D17b/DU/Tr2/Sp, V 520 -> 504, the stack words' bound 80 -> 48 (DU P_BANDC_OFF, du/note_siteP_r2.v), and the one
   more bullet per note call for DU P_vnote's vA mod 8 = 0 (lia from ac_sp F mod 16 = 0); over       's DU twins P_fr_note /
   P_arm_note on the r2 UBSan walks. *)
(*              for        (RULING    ; claim                                 ),             the PROOF of the site
                                 (7ac12b6a). Tree path D17b/DP/Tr2/Sites/note_siteP_r2_proof.v.
   Route (      ,       ): re-prove 11-15 D17b/DP/Sp/P_fr_note.v note_site_gen / note_siteP (:329-438) word for word over       's r2
   port D17b/DP/Tr2/Sp/P_fr_note (transports, vnote_d, vnote_d_same, implM_dsl_vnote_v) and Tr2/Sp/P_vnote (P_dsl_vnote_spec,
   P_dsl_note_spec), in a Section whose hypotheses are the site's premises (librep, hp, LR_FRAME, LR_VM, TW, L, LLINE, LOUT), with
   minv_reframe_note (which needs AMP) replaced by Tr2/Sp/P_arm_note.minv_reframe_noteL librep hp LR_FRAME LR_VM (11-15
   P_arm_lib.v:211, the laws version). r2 change beyond       's port: the pactx_ok destruct takes the In fact by tauto, so the
   text builds before and after            C1. Closing theorem: note_siteP_r2_proof : note_siteP_r2_stmt. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_note P_arm_note.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_note.   (* vnote_wf, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section NoteSitePProof.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis TW : towrite_stmt.
  Variable L : dsl_limits.
  Hypothesis LLINE : DslState.DSL_LINE_MAX L = 240%N.
  Hypothesis LOUT : DslState.DSL_OUT_MAX L = 262144%N.

  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (** 11-15 P_fr_note.v:329 note_site_gen (      's r2 text, Tr2/Sp/P_fr_note.v:338), over the laws *)
  Lemma note_site_genL : forall (fold : bool) F K (d : DS) st m s sv (fmt line : list Z) (args : list parg) (A : Z) (stw : list word)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_ok F K -> MINV F d st m -> spriv F s sv m -> dconst K d ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m (ac_sp F) (u64s stw) -> 8 * zlength stw <= 48 ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_vnote_v ps_so set_so_ps L fold line d) st
      (fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
           ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                    FR' (ret_pc x1) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'
           /\ snd r = vnote_d fold (firstn 239 line) d)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 504)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (if fold then P_DSL_NOTE else P_DSL_VNOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros fold. intros until fc. intros SP MI SPR DC FS AS [ps [PP CAT]] FPC LLR BY STWB KLE OBR FRM.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BAND0 & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    (* the 6th conjunct of pactx_ok is [In (ac_buf F) (ac_lb F)], followed since            C1 (R6) by [pk_cfg (ac_k F) = ac_cfg F] *)
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB0) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM). pose proof (proj1 SP) as AOK.
    assert (INB : In (ac_buf F) (ac_lb F)) by (clear -INB0; tauto).
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_out_written _ WF) as ROW. pose proof (vw_out_bytes _ WF) as ROB.
    unfold wz in *.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    (* the heap gives the canary; the invariant's relro cells *)
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    assert (SPC : stdout_ptr_cells m) by (destruct UP as [U1 U2]; split; [exact U1| exact U2]).
    subst line.
    (* the model *)
    eapply (implM_dsl_vnote_v L LLINE LOUT fold (concat ps) d st (vnote_emitted c (zlength (firstn (Z.to_nat DSL_LINE_CLIP) (concat ps))))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX, DSL_LINE_CLIP. rewrite E9, E23. change (Z.to_nat 239) with 239%nat.
      destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat.
    eapply implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 (concat ps)))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
      (*             the two note calls as two sentences (one 2.1 s sentence before) *)
      destruct fold.
      + eapply (P_dsl_note_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                (ac_sp F) (ac_sp F + 504) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc);
        [ lia | unfold P_VNOTE_DEPTH; lia | lia | lia | exact A16 | lia
        | exact V | exact WFC | rewrite E22; lia | rewrite E23; lia
        | exact FS | exact AS | exact PP | exact FPC | exact LLR | exact BY | exact STWB
        | exact ST | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM ].
      + eapply (P_dsl_vnote_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                (ac_sp F) (ac_sp F + 504) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc);
        [ lia | unfold P_VNOTE_DEPTH; lia | lia | lia | exact A16 | lia
        | exact V | exact WFC | rewrite E22; lia | rewrite E23; lia
        | exact FS | exact AS | exact PP | exact FPC | exact LLR | exact BY | exact STWB
        | exact ST | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. cbn [snd].
    assert (SPR' : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; lia| cbn; unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; lia]).
    pose proof (spriv_band _ _ _ _ SPR') as BAND'.
    pose proof (vnote_d_same fold (firstn 239 (concat ps)) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    split; [| split; [| split; [| reflexivity]]].
    - eapply (minv_reframe_noteL librep hp LR_FRAME LR_VM F d (vnote_d fold (firstn 239 (concat ps)) d) st st2 m m'
                [(ac_lo F, ac_sp F); (ac_sp F + 504 + 144, ac_sp F + 504 + 168)] c _ LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact BAND'| exact AOK| exact MU| exact WM| exact MI'| exact ST'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8].
      + rewrite DCF. unfold zlength in *. lia.
      + eapply arena_chain_blocks_of. exact CH.
      + unfold wbelow. repeat constructor; cbn; lia.
      + (* vm_rel of the two updated states *)
        unfold vnote_d, vnote_vmc_f, vnote_vmc, vnote_emitted, P_vnote.DSL_OUT_MAX. rewrite E9, E23, E24. cbn [zb].
        pose proof REL as RR. unfold vm_rel in RR |- *.
        destruct (d_terse d) eqn:TE; cbn [zb Z.eqb andb negb].
        * dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
        * destruct (Z.leb_spec (d_out_written d + zlength (firstn 239 (concat ps))) 262144) as [LE|GT].
          -- replace (262144 <? d_out_written d + zlength (firstn 239 (concat ps))) with false by (symmetry; apply Z.ltb_ge; lia).
             dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
          -- replace (262144 <? d_out_written d + zlength (firstn 239 (concat ps))) with true by (symmetry; apply Z.ltb_lt; lia).
             dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
      + (* vm_wf:       's Tr2/Sp/PA_note.vnote_wf in one step (     the 11-15 field-by-field split costs seconds on r2) *)
        apply PA_note.vnote_wf; [exact WF| unfold zlength; rewrite length_firstn; lia| exact OBR].
      + unfold vnote_vmc_f, vnote_vmc. dvcbn. reflexivity.
      + unfold vnote_vmc_f, vnote_vmc. dvcbn. reflexivity.
    - exact SPR'.
    - eapply (presP_of_munch_note F st (LA ++ LBL)); [exact HP| exact CE| lia| exact MU| exact WM|].
      (*      the 11-15 [unfold wnote. repeat constructor; cbn; lia] took over 2 s here; the same facts, element by element,
         lia over the one stack fact it needs *)
      unfold wnote. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
        first [ left; split; clear - ALO; lia | right; left; split; reflexivity | right; right; split; reflexivity ].
  Qed.
End NoteSitePProof.

(** THE SITE:                               (7ac12b6a) *)
Theorem note_siteP_r2_proof {rc : runConstT} : note_siteP_r2_stmt.
Proof.
  intros librep hp LRF LRV TW L LLINE LOUT. unfold note_siteP_r2_body.
  intros F K d st m s sv fmt line args A stw x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
    SP MI SPR DC FS AS RD FPC LLR BY STWB KLE OBR FRM.
  unfold DslPrimD.dsl_vnote.
  exact (note_site_genL librep hp LRF LRV TW L LLINE LOUT false F K d st m s sv fmt line args A stw
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           SP MI SPR DC FS AS RD FPC LLR BY STWB KLE OBR FRM).
Qed.
