(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_vnote. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_fr_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_note.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_fr_core.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require anote_siteLS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import anote_sitePxS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ArmNotePx.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis TW : towrite_stmt.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvS librep hp).
  #[local] Abbreviation MINVc := (MemInvSc librep hp).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation AINV := (P_fr_core.AINV librep hp).

  Lemma ainv_reframe_noteL : forall F (d d' : DS) st st' m m' W (c c' : vmc) LA LBL,
    AINV F d st m c LA LBL -> sactx_ok F ->
    munch (W ++ [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]) m m' -> wmono psegsS m m' -> wbelow W (ac_lo F) (ac_sp F + S_V_OFF + 648) ->
    mem_inv psegsS m' -> stk psegsS m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->    
    AINV F d' st' m' c' LA LBL.
  Proof.
    intros F d d' st st' m m' W c c' LA LBL AI AOK MU WM WB MI' ST' SO' HEQ V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN EST.
    destruct AI as (V & REL & WF & CH & SC & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRm] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME in *.
    pose proof (wnote_of_wbelow_app _ _ _ WB) as WN.
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    unfold P_fr_core.AINV.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame_note st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WN| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame_note st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WN| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
             eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             apply Forall_app. split.
             - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia.
             - unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    split. { unfold ps_heap in HEQ. replace (ps_m st') with (ps_m st) by congruence. exact CB. }    
    split. { unfold pws. rewrite EHC. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : (0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a)) \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wnote_outside; [exact WN| lia| cbn; lia| cbn; lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame_note; [exact AEF| exact MU| exact WM| exact WN| lia]. }
    split; [exact SO'|].
    split. { rewrite EP. eapply (bytes_at_block_frame_note st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame_note st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| lia]|].
    split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| lia]|].
    split. { rewrite ET. eapply sys_cells_frame_note; [exact SYS| exact MU| exact WM| exact WN| lia]. }
    split; [eapply sbufs_cellsS_frame_note; [exact SB| exact MU| exact WM| exact WN| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split.
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      apply Forall_app. split.
      - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
      - unfold RAUXV_CELL. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor]. }
     
    first [ intros i g Hi Hg; rewrite EST; rewrite EH in Hg; exact (GZ i g Hi Hg)
          | split; [ intros i g Hi Hg; rewrite EST; rewrite EH in Hg; exact (GZ i g Hi Hg)
                   |  
                     destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                     eapply rw_cells_transport; [exact CK| exact MU| exact WM|];
                     replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                     eapply wnote_disjoint; [exact WN| unfold S_SC_ASTR; cbn; lia| unfold S_SC_ASTR; cbn; lia| unfold S_SC_ASTR; cbn; lia] ] ].
  Qed.

   
  Lemma anote_sitePx : anote_sitePxS_body zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold anote_sitePxS_body.
    intros fold. intros until fc. intros AOK MI FS AS [ps [PP CAT]] FPC LLR BY STWB KLE OBR FRM.
    pose proof MI as MI0. destruct MI as (V & REL & WF & CH & SC & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof ATOP_lo as AL.
    assert (SPD16 : (ac_sp F - S_DS_FRAME) mod 16 = 0) by (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    assert (SPDB : ac_lo F <= ac_sp F - S_DS_FRAME <= ac_sp F) by (unfold S_DS_FRAME, ARM_STACK_S in *; Lia.lia).
    destruct (stk_split _ _ _ (ac_sp F - S_DS_FRAME) _ ST SPDB) as [STD STH].
    unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_out_written _ WF) as ROW. pose proof (vw_out_bytes _ WF) as ROB.
    unfold wz in *.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    assert (SPC : stdout_ptr_cells m) by (destruct UP as [U1 U2]; split; [exact U1| exact U2]).
    subst line.
    eapply (implM_dsl_vnote_v (dtD_limits TGT) eq_refl eq_refl fold (concat ps) d st
              (vnote_emitted c (zlength (firstn (Z.to_nat DSL_LINE_CLIP) (concat ps))))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX, DSL_LINE_CLIP. rewrite E9, E23. change (Z.to_nat 239) with 239%nat.
      destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat.
    eapply implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 (concat ps)))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
      destruct fold;
      [ eapply (P_dsl_note_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                (ac_sp F - 336) (ac_sp F + 480) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc)
      | eapply (P_dsl_vnote_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                (ac_sp F - 336) (ac_sp F + 480) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc) ];
        [ lia | unfold P_VNOTE_DEPTH; lia | lia | lia | exact SPD16
        | exact V | exact WFC | rewrite E22; lia | rewrite E23; lia
        | exact FS | exact AS | exact PP | exact FPC | exact LLR | exact BY | exact STWB
        | exact STD | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM
        | lia | unfold P_VNOTE_DEPTH; lia | lia | lia | exact SPD16
        | exact V | exact WFC | rewrite E22; lia | rewrite E23; lia
        | exact FS | exact AS | exact PP | exact FPC | exact LLR | exact BY | exact STWB
        | exact STD | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. cbn [snd].
     
    assert (STF : stk psegsS m' (ac_lo F) (ac_sp F)).
    { assert (STH' : stk psegsS m' (ac_sp F - 336) (ac_sp F)).
      { eapply stk_transport; [exact STH| exact MU| exact WM|]. intros x Hx. left. cbn. repeat split; lia. }
      eapply stk_merge; [exact ST'| exact STH'| lia]. }
    pose proof (vnote_d_same fold (firstn 239 (concat ps)) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
     
    assert (ESV : d_steps (vnote_d fold (firstn 239 (concat ps)) d) = d_steps d).
    { unfold vnote_d. repeat (match goal with |- context [if ?b then _ else _] => destruct b end); dvcbn; reflexivity. }
    split; [| split; [exact MU| split; [exact WM| split; [exact HEQ| reflexivity]]]].
    eapply (ainv_reframe_noteL F d (vnote_d fold (firstn 239 (concat ps)) d) st st2 m m' [(ac_lo F, ac_sp F - 336); (ac_sp F + 480 + 144, ac_sp F + 480 + 168)] c _ LA LBL);
      try first [exact MI0| exact AOK| exact MI'| exact STF| exact SO'| exact HEQ| exact V'
                | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8
                | exact ESV].
    - exact MU.
    - exact WM.
    - unfold wbelow, S_V_OFF. repeat constructor; cbn; lia.
    -  
      unfold vnote_d, vnote_vmc_f, vnote_vmc, vnote_emitted, P_vnote.DSL_OUT_MAX. rewrite E9, E23, E24. cbn [zb].
      pose proof REL as RR. unfold vm_rel in RR |- *.
      destruct (d_terse d) eqn:TE; cbn [zb Z.eqb andb negb].
      + dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
      + destruct (Z.leb_spec (d_out_written d + zlength (firstn 239 (concat ps))) 262144) as [LE|GT].
        * replace (262144 <? d_out_written d + zlength (firstn 239 (concat ps))) with false by (symmetry; apply Z.ltb_ge; lia).
          dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
        * replace (262144 <? d_out_written d + zlength (firstn 239 (concat ps))) with true by (symmetry; apply Z.ltb_lt; lia).
          dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
    -  
      assert (LLn : 0 <= zlength (firstn 239 (concat ps)) <= 239) by (unfold zlength; rewrite length_firstn; lia).
      pose proof (KitFacts.fnv_fold_range (firstn 239 (concat ps)) (d_digest d) (vw_digest _ WF)) as FFR.
       
      exact (PA_note.vnote_wf d fold (firstn 239 (concat ps)) WF LLn OBR).
    - unfold vnote_vmc_f, vnote_vmc. dvcbn. reflexivity.
    - unfold vnote_vmc_f, vnote_vmc. dvcbn. reflexivity.
  Qed.

   
   
   
End ArmNotePx.
