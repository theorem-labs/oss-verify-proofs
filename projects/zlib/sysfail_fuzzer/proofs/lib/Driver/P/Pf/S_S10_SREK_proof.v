(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Frame Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib SFModel Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_fmts Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_kit RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg F_snfile F_vsnprintf F_snprintf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DriverD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib P_fr_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S10_SRE S_S10_SRE_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S10_SREK.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FragsSKProof.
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
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

  Theorem frag_S0_keep_proofS : frag_S0_keep_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
  Proof.
    unfold frag_S0_keep_stmtS. intros F K d st m s sv rep x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x26 x28 x29 x30 x31 FR fc
      SP FP SPR SL PSR DC DI RR FRM.
    subst rep.
    destruct FP as (c & V & REL & WF & ARR & HP & S0 & BASE).
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in AAB, ALO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    unfold S_S_OFF, S_SAVES_OFF in SAV, LINE.
    unfold lregsS.
    unfold summaryD. apply implMD_modify_bind. apply implM_getD. unfold emit_raw. apply implMD_modify_bind. unfold emitD.
    set (d2 := sd_live (sd_arena d []) 0).
    pose proof (s0_boundsS d WF) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    assert (B0 : 0 <= ps_rep s < 2^32) by (clear - RR KR; lia).
    pose proof (line_summary (DslBytes.s "zlib-sysfail"%string) (ps_rep s) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_n_chk d) (d_n_fail d) (d_out_bytes d) (d_digest d)
                  ltac:(cbn; discriminate) B0 B1 B2 B3 B4 B5 B6 B7 B8) as [ps [PP CAT]].
    assert (SLD : summary_lineD TGT (ps_rep s) d2 = firstn 239 (concat ps)).
    { unfold summary_lineD. subst d2. dvcbn. rewrite KitFacts.ltakeN_firstn. rewrite CAT. reflexivity. }
    rewrite SLD.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER. rewrite CAT in ER.
    assert (LNZ : 1 <= zlength (concat ps) < 2^31).
    { rewrite CAT. pose proof (udecZ_length (ps_rep s)). pose proof (udecZ_length (d_steps d)). pose proof (udecZ_length (d_n_ok d)). pose proof (udecZ_length (d_n_liberr d)).
      pose proof (udecZ_length (d_n_skip d)). pose proof (udecZ_length (d_n_chk d)). pose proof (udecZ_length (d_n_fail d)). pose proof (udecZ_length (d_out_bytes d)).
      pose proof (hex16_length (d_digest d)). unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia. }
    assert (BYc : Forall (fun c => 0 <= c < 256) (concat ps)).
    { rewrite CAT. repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]. }
    eapply implMD_liftP.
    { eapply implM_keeps with (f := ps_heap); [| apply stdout_fwritex_k; intros; reflexivity].
      eapply (tr_S0S ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) (ac_sp F) (ac_lo F) (ps_af s) (ps_rep s) (ac_k F) c st CAN scr line ps _ m FR fc);
        [ lia | lia | unfold S_TR_FRAME; lia | exact A16 | exact V | exact WFC | lia
        | exact SCR | exact BD | exact LINE
        | unfold s0_argsS; rewrite E12, E13, E14, E15, E18, E19, E22, E24; exact PP
        | exact LNZ | exact BYc | exact ST | exact SO | exact SSP | exact UP | exact MEMI | exact FRM ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (y1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & scr' & line' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SCR' & BD' & LINE' & SO' & SSP' & UP').
    apply evt_done.
    exists y1, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|].
    assert (WN : wnote [(ac_lo F, ac_sp F); (ac_sp F, ac_sp F + 40); (ac_sp F + 240, ac_sp F + 480); (ac_sp F + 656, ac_sp F + 672); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]
                        (ac_lo F) (ac_sp F + 1128)) by (apply wnote_s0S; clear - ALO; lia).
    split; [| split; [| split]].
    -  
      split; [| subst d2; dvcbn; split; reflexivity].
      eapply (freed_reframe_noteS hp F d _ st st2 m m' _ c (s0_vmc c));
        try first [exact V| exact REL| exact WF| exact HP| exact S0| exact BASE| exact AOK| exact MU| exact WM| exact WN| exact MI'| exact ST'| exact SO'| exact HEQ| exact V'].
      + subst d2. pose proof REL as RL. unfold vm_rel, s0_vmc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity.
      + subst d2. destruct WF; constructor; dvcbn; try assumption; try lia.
      + unfold s0_vmc. dvcbn. lia.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
      + subst d2. reflexivity.
    -  
      unfold sprivS, S_S_OFF, S_SAVES_OFF.
      split; [exists scr'; exact SCR'|].
      split; [exact BD'|].
      split; [exists line'; exact LINE'|].
      eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
    - refine (presS_of_munch_note F st [] m m' _ _ CE _ MU WM _); [rewrite app_nil_r; exact HP| clear - ALO; lia|].
      apply wnote_s0S; unfold S_TR_FRAME; clear - ALO; lia.
    -  
      intros (saK & B3K & AOKK). exists saK. split; [| exact AOKK].
      unfold S_SC_ASTR in *. eapply rw_cells_transport; [exact B3K| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 40001 saK])) with 40001 by (vm_compute; reflexivity).
      eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia].
  Qed.

  Theorem frag_RE_keep_proofS : frag_RE_keep_stmtS hp.
  Proof.
    unfold frag_RE_keep_stmtS. intros F K d st m s sv rep any_failed x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc
      SP SU SPR SL FL PSR DC RR.
    subst rep.
    destruct SU as ((c & V & REL & WF & ARR & HP & S0 &
                     (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX)) & DA & DL).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9). pose proof FL as AF0. unfold flags_slotsS in AF0.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & Erest).
    unfold S_V_OFF, S_S_OFF, S_SAVES_OFF in *.
    assert (AFR : 0 <= ps_af s <= 1) by (rewrite AF0; destruct any_failed; cbn; lia).
    lazymatch goal with |- evt _ ?Q _ =>
    assert (KK : forall (m' : mem) (pcx : Z),
      SCONSTS m' (ac_sp F) (ac_k F) (flag_or (mv_failed c) (ps_af s)) (ps_rep s) ->
      munch [(ac_sp F + 72, ac_sp F + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      pcx = (if ps_rep s + 1 =? k_repeats K then S_X else S_REPEAT_HEAD) ->
      Q (MS (hregsS F (ps_rep s + 1) x1 x5 x6 x7 (Z_to_bv 64 (k_repeats K - 1)) (Z_to_bv 64 (ps_rep s)) x13 x14 x15 x16 x17 x26
                    x28 x29 x30 x31)
            FR (Z_to_bv 64 pcx) fc None m' (seg_rom psegsS)))
    end.
    { intros m' pcx BD' MU WM MI' EP. cbv beta.
      exists m', (PSLS (flag_or (mv_failed c) (ps_af s)) (ps_rep s)).
      split; [rewrite EP; reflexivity|].
      unfold RepHeadPS, BasePS, sprivS, S_V_OFF, S_S_OFF, S_SAVES_OFF.
      assert (WB : wbelow [(ac_sp F + 72, ac_sp F + 80)] (ac_lo F) (ac_sp F + 1232)) by (unfold wbelow; repeat constructor; cbn; lia).
      split; [| split; [| split; [| split; [| split; [| split]]]]].
      - split; [| split; [| split]].
        + exists (vcells c). split; [| apply Nat2Z.inj; rewrite vcells_size; reflexivity].
          unfold VAT in V. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold VSIZE; cbn; lia].
        + destruct S0 as (armed & far & pad1 & pad2 & AR & FAR & L1 & L2 & STC). exists armed, far, pad1, pad2.
          repeat (split; [assumption|]). unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact STC| exact MU| exact WM| cbn; lia].
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor].
        + split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]|].
          split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
          split; [eapply (bytes_at_block_frame st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| exact INB| rewrite DP; unfold zlength in *; rewrite to_bytes_length; lia| exact MU| exact WB| exact CE]|].
          split; [eapply (bytes_at_block_frame st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| lia| exact INB| rewrite DCF; unfold zlength in *; rewrite to_bytes_length; lia| exact MU| exact WB| exact CE]|].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [unfold RERRNO in *; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn; lia]|].
          split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
          split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
          split; [eapply sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]|].
          split; [eapply sbufs_cellsS_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
          split; [exact BRK|].
          split; [exact MI'|]. split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]|].
          eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
      - split; [| split; [| split]].
        + exists scr. eapply rw_cells_transport; [exact SCR| exact MU| exact WM| cbn; lia].
        + cbn [ps_af ps_rep]. exact BD'.
        + exists line. eapply rw_cells_transport; [exact LINE| exact MU| exact WM| cbn; lia].
        + eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
      - exact SL.
      - reflexivity.
      - unfold flags_slotsS, flag_or in *. cbn [ps_af]. rewrite E20, AF0.
        destruct (d_failed d); destruct any_failed; reflexivity.
      - eapply (presS_of_munch F st []); [rewrite app_nil_r; exact HP| lia| exact MU| exact WM| unfold wbelow, S_TR_FRAME; repeat constructor; cbn; lia].
      -  
        intros (saK & B3K & AOKK). exists saK. split; [| exact AOKK].
        unfold S_SC_ASTR in *. eapply rw_cells_transport; [exact B3K| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 40001 saK])) with 40001 by (vm_compute; reflexivity). cbn. lia. }
    unfold lregsS.
    eapply (tr_RES _ (ac_sp F) (ps_af s) (ps_rep s) (ac_k F) c m FR fc); [lia| unfold S_TR_FRAME; lia| lia| exact N1| exact V| exact WFC| exact BD| exact MEMI| exact AFR| |].
    - intros m' NE BD' MU WM MI'. apply evt_done.
      replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by (rewrite <- N6; unfold cfg_repeats; lia).
      eapply (KK m' S_REPEAT_HEAD BD' MU WM MI').
      rewrite <- N6. unfold cfg_repeats. destruct (Z.eqb_spec (ps_rep s + 1) (Z.land (pk_c0 (ac_k F)) 3 + 1)); [lia| reflexivity].
    - intros m' EQ BD' MU WM MI'. apply evt_done.
      replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by (rewrite <- N6; unfold cfg_repeats; lia).
      eapply (KK m' S_X BD' MU WM MI').
      rewrite <- N6. unfold cfg_repeats. destruct (Z.eqb_spec (ps_rep s + 1) (Z.land (pk_c0 (ac_k F)) 3 + 1)); [reflexivity| lia].
  Qed.
End FragsSKProof.
