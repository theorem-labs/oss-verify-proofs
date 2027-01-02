(*                       STAGE N of arm 9 (def_prime) on the r2 plain pin,                                            (      ):
   from target_run+0x15a4 (back from the second deflatePending): the two results, dsl_note(V, fmt, bits, value, rc, pend,
   pbits) through       's shared site note_siteG_r2 (11-15: A_noteGO.note_siteG), s11 := (rc != 0), the exit (stage X).
   The model: note line ;;; ret (rc_okZ rc).
   SECTION HYPOTHESES: LR_FRAME, LR_VM (   ; 11-15 srep_def_frame .. trep_fp, P_dprimeO_n.v l.64-74), TW (P_dprimeO_n.v l.75,
      ), note_siteG_r2 (R3,       ), tail_generic_r2, acct_from_tailK_r2 (R3,       ; for stage X). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_hnO.   (*      presP_weakenO from its r2 twin *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A09_walk P_A09_lib P_A09_x.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Arm9N.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.

  (** + 0x15a4: the two results, the note, s11 := (rc != 0), the exit; the model's  note line ;;; ret (rc_okZ rc) *)
  Lemma dprime_note_r2 : forall (F : actxP) (d d8 : DS) (m m8 : mem) (st8 : PState) (c8 : vmc) (bits value prc pend pbits : Z)
      (FR8 : bvmap 5 word) (fc8 : bv 32)
      (y1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> pk_cfg (ac_k F) = ac_cfg F ->
    arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F d8 st8 m8 c8 -> pscratch F m8 -> presP F (winArmP F) m m8 -> dinv d8 -> mf 6 d d8 ->
    -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= prc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
    rw_cells psegs m8 (ac_sp F + 1168) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m8 (ac_sp F + 1220) [C4 (Z_to_bv 64 pbits)] ->
    frm0 fc8 ->
    implM psegs ((znote ps_so set_so_ps (dprime_line9 bits value prc pend pbits) ;;; ret (rc_okZ prc)) d8) st8
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 9%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 9%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 bits)
               x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 value) (Z_to_bv 64 prc)
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 9) x27 x28 x29 x30 x31)
          FR8 (Z_to_bv 64 P9_RET_PEND2) fc8 None m8 (seg_rom psegs)).
  Proof using LR_FRAME LR_VM TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2.
    intros F d d8 m m8 st8 c8 bits value prc pend pbits FR8 fc8 y1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31
           AOK PKC ROOM NOK NLE NSK MC8 PSCR8 PRA8 DI8 MF8 BTR VLR RCR PDR PBR PC8 BC8 FRM8.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & _). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    assert (PCF8 : d_pc d8 <= d_fe d8) by (pose proof (mf_pc _ _ _ MF8); pose proof (mf_fe _ _ _ MF8); lia).
    assert (OB8 : d_out_bytes d8 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF8) as OBX; clear - OBX RM3; lia).
    (* ==== +0x15a4: a5 := pend ; a6 := pbits ; the note's arguments ; jal dsl_note ==== *)
    apply PA_fr_lib.implM_prefix'.
    eapply (p9_s7 _ (ac_sp F) pend pbits (Z_to_bv 64 bits) (Z_to_bv 64 value) (Z_to_bv 64 prc) m8 FR8 fc8);
      [lia| lia| exact PDR| exact PBR| exact PC8| exact BC8|].
    apply evt_done.
    unfold P9_NOTE, P9_FMT.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st8 m8 c8 ZF_def_prime_bits _
                [PA_i bits; PA_i value; PA_i prc; PA_u pend; PA_i pbits] AddrP.a_target_run_25 [] []);
        [ exact AOK | exact MC8 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
        | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
        | vm_compute; reflexivity
        | cbn [args_static_r2 arg_static_r2 app];
          split; [li17 BTR|]; split; [li17 VLR|]; split; [li17 RCR|];
          split; [split; [exact PDR| apply sx32_u32_low11; exact PDR]|];
          split; [split; [exact PBR| apply sx32_i32_low11; exact PBR]| exact I]
        | apply dprime_line9_renders; assumption
        | vm_compute; reflexivity
        | apply dprime_line9_len
        | apply dprime_line9_bytes
        | unfold zlength; cbn [length Z.of_nat]; lia
        | exact OB8
        | exact FRM8 ]. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
    set (l9 := dprime_line9 bits value prc pend pbits) in *.
    change (vnote_d_r2 true l9 d8) with (PA_model.vnote_d true l9 d8) in *.
    assert (LL9 : 1 <= zlength l9 <= 239) by (subst l9; apply dprime_line9_len).
    assert (DI9 : dinv (PA_model.vnote_d true l9 d8)) by (apply PA_model.vnote_d_dinv; [clear - LL9; lia| exact OB8| exact DI8]).
    assert (MF9 : mf 7 d (PA_model.vnote_d true l9 d8)).
    { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF8| apply PA_model.vnote_d_mf; [clear - LL9; lia| exact PCF8]| lia| lia]. }
    set (d9 := PA_model.vnote_d true l9 d8) in *.
    set (c9 := vnote_vmc_f_r2 true l9 c8 (zlength l9) (vnote_emitted_r2 c8 (zlength l9))) in *.
    rewrite (ret_pc_even P9_RET_NOTE) by (unfold P9_RET_NOTE; cbn; lia).
    (* ---- the four scratch bands at m9 (the note writes below SPF, in V's out words and in stdout) ---- *)
    destruct PSCR8 as ((scr & SB0) & (hn & SB1) & (hl & SB2) & (loc & SB3)).
    assert (PSCR9 : pscratch F m9).
    { unfold pscratch. split; [| split; [| split]].
      - exists scr. eapply rw_cells_transport; [exact SB0| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia].
      - exists hn. eapply rw_cells_transport; [exact SB1| exact MU9| exact WM9| unfold noteW_G_r2, P_HN_OFF; cbn; unfold P_V_OFF; clear - CE AL ALO; lia].
      - exists hl. eapply rw_cells_transport; [exact SB2| exact MU9| exact WM9| unfold noteW_G_r2, P_S_OFF; cbn; unfold P_V_OFF; clear - CE AL ALO; lia].
      - exists loc. eapply rw_cells_transport; [exact SB3| exact MU9| exact WM9| unfold noteW_G_r2, P_LOCALS_OFF; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (PR89 : presP F (winArmP F) m8 m9) by (eapply presP_weakenO; [exact (winVP_arm11 F)| exact PR9]).
    assert (PRA9 : presP F (winArmP F) m m9) by (eapply PA_fr_lib.presP_trans; [exact PRA8| exact PR89]).
    assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (RCB : 0 <= rc_okZ prc <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (prc =? 0); lia).
    (* ==== ret (rc_okZ rc): the accounting; +0x15c8: s11 := (rc != 0), the exit ==== *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    eapply (p9_s8 _ prc m9 FR9 fc9); [exact RCR|].
    rewrite (rc_ok9 prc).
    eapply (dprime_exit_r2 librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 F d d9 m m9 st9 c9 (rc_okZ prc) FR9 fc9);
      [exact AOK| exact PKC| exact NOK| exact NLE| exact NSK| exact RCB| exact MC9| exact PSCR9| exact PRA9| exact DI9| exact AF9| exact FRM9].
  Qed.
End Arm9N.
