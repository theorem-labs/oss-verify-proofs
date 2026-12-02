(*                   (api r2          UBSAN pin         , lps         ):                            , the UBSan (DU) twin (   )
   of       's D17b/DP/Tr2/Sp/P_arm_note.v (md5         ); its anote_siteL proves                                  's body.
   Changes: (1) names: D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg,            ->           ; the DU P_fr_lib twin sits at
   D17b/DU/Tr2/Sp/P_fr_lib (                      ); (2) C1's 7th pactx_ok name PKC is plain-only: the DU pactx_ok has six
   conjuncts, so the two destructs drop PKC; (3) the r2 UBSan frame literals: V ac_sp F + 520 -> + 504, locals 1168 -> 1152,
   the outgoing stack words' bound 80 -> 96 (DU P_BAND_OFF, as du/anote_siteL_r2.v); (4) DU P_vnote's note specs take vA mod 8
   = 0 (lia from ac_sp F mod 16 = 0); (5)       's DU pconsts_transport takes the three DU band facts. *)
(*                   (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_arm_note.v = the note part of w2
   D17b/DP/Sp/P_arm_lib.v (md5         ): its imports (l.14-45), Section ArmLib's head (l.46-71: the five model parameters,
   librep, hp, LR_FRAME, LR_VM, LR_KINDS, LR_HP_NONE, TW) and the two note lemmas minv_reframe_noteL (l.211) and anote_siteL
   (l.272), same names. Agreed with         its Tr2 P_arm_lib imports this module and never redefines these two lemmas.
   r2 changes: imports to the Tr2 vocabulary (Tr2/PSpFrame, Tr2/PSpInv, Tr2/ArmStmtP, Tr2/Sp/{P_vnote, P_fr_note}, Tr2/Pf/P_fr_lib,
   Tr2/Seg/SegBase); V 536 -> 520, locals 1184 -> 1168, the arms' outgoing-args band 96 -> 80 (P_BAND_OFF); C1's 7th pactx_ok
   name PKC; the image low bound by name AddrU.img_lo; the r2 two-flag band (PSpFrame.PCONSTS) through       's
   PA_minv.pconsts_transport; the note footprint P_fr_mut.noteW as the site's anote_siteL_r2.noteW_r2 (same text, r2 literal).
   anote_siteL's statement =                               's body. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_vnote. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_note.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_minv PA_note.   (*        r2: pconsts_transport, vnote_wf, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require anote_siteL_r2.   (*        r2: noteW_r2, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section ArmLib.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the law texts (fields of ArmStmtP.arm_machP) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis TW : towrite_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation MINVc := (MemInvPc librep hp).
  #[local] Abbreviation mem := (word -> option byte).
  Lemma minv_reframe_noteL : forall F (d d' : DS) st st' m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    rauxv_ok m (ac_ab F) ->
    PCONSTS_any F m' ->
    pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    (* the note *)
    munch (W ++ [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]) m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1152) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F d' st' m'.
  Proof.
    intros F d d' st st' m m' W c c' LA LBL errv V REL WF CH SC HP LR ALLOCINJ PAY CFG IB1 IB2 IB3 ERR UP UR AUX BAND
           AOK PEND CEND ABO MU WM WB MI' ST' SO' HEQ V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (wnote_of_wbelow_app _ _ _ WB) as WN.
    exists c', LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame_note st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WN| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame_note st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WN| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
             eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             apply Forall_app. split.
             - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia.
             - unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    split. { unfold pws. rewrite EHC. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : (0 <= a < ATOP /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a)) \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wnote_outside; [exact WN| lia| lia| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame_note; [exact ALLOCINJ| exact MU| exact WM| exact WN| lia]. }
    split; [exact SO'|].
    split. { rewrite EP. eapply (bytes_at_block_frame_note st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame_note st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| lia]|].
    split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    apply Forall_app. split.
    - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
    - unfold RAUXV_CELL. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor].
  Qed.

  Lemma anote_siteL : forall (fold : bool) F (d : DS) st m (fmt line : list Z) (args : list parg) (A : Z) (stw : list word)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINV F d st m ->
    fmt_static A fmt = true -> args_static ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m (ac_sp F) (u64s stw) -> 8 * zlength stw <= 96 ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_vnote_v ps_so set_so_ps (dtD_limits TGT) fold line d) st
      (fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
           ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                    FR' (ret_pc x1) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ munch (anote_siteL_r2.noteW_r2 F) m m' /\ wmono psegs m m' /\ ps_heap st' = ps_heap st
           /\ snd r = vnote_d fold (firstn 239 line) d)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 504)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (if fold then P_DSL_NOTE else P_DSL_VNOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros fold. intros until fc. intros AOK MI FS AS [ps [PP CAT]] FPC LLR BY STWB KLE OBR FRM.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BAND0 & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB).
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
                (ac_sp F) (ac_sp F + 504) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc)
      | eapply (P_dsl_vnote_spec ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_c_proof
                (ac_sp F) (ac_sp F + 504) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc) ];
        [ lia | unfold P_VNOTE_DEPTH; lia | lia | lia | exact A16 | lia
        | exact V | exact WFC | rewrite E22; lia | rewrite E23; lia
        | exact FS | exact AS | exact PP | exact FPC | exact LLR | exact BY | exact STWB
        | exact ST | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM
        | lia | unfold P_VNOTE_DEPTH; lia | lia | lia | exact A16 | lia
        | exact V | exact WFC | rewrite E22; lia | rewrite E23; lia
        | exact FS | exact AS | exact PP | exact FPC | exact LLR | exact BY | exact STWB
        | exact ST | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. cbn [snd].
    assert (BAND' : PCONSTS_any F m').
    { (* r2: the two-flag band in two pieces (      's pconsts_transport,    ) *)
      eapply PA_minv.pconsts_transport; [exact BAND0| exact MU| exact WM| | |]; cbn [disjoint_from]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *;
        repeat split; try exact I; lia. }
    pose proof (vnote_d_same fold (firstn 239 (concat ps)) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    split; [| split; [exact MU| split; [exact WM| split; [exact HEQ| reflexivity]]]].
    eapply (minv_reframe_noteL F d (vnote_d fold (firstn 239 (concat ps)) d) st st2 m m'
              [(ac_lo F, ac_sp F); (ac_sp F + 504 + 144, ac_sp F + 504 + 168)] c _ LA LBL errv);
      try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                | exact ERR| exact UP| exact UR| exact AUX| exact BAND'| exact AOK| exact MI'| exact ST'| exact SO'| exact HEQ| exact V'
                | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8].
    - unfold zlength in *. lia.
    - eapply arena_chain_blocks_of. exact CH.
    - exact MU.
    - exact WM.
    - unfold wbelow. repeat constructor; cbn; lia.
    - (* vm_rel of the two updated states *)
      unfold vnote_d, vnote_vmc_f, vnote_vmc, vnote_emitted, P_vnote.DSL_OUT_MAX. rewrite E9, E23, E24. cbn [zb].
      pose proof REL as RR. unfold vm_rel in RR |- *.
      destruct (d_terse d) eqn:TE; cbn [zb Z.eqb andb negb].
      + dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
      + destruct (Z.leb_spec (d_out_written d + zlength (firstn 239 (concat ps))) 262144) as [LE|GT].
        * replace (262144 <? d_out_written d + zlength (firstn 239 (concat ps))) with false by (symmetry; apply Z.ltb_ge; lia).
          dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
        * replace (262144 <? d_out_written d + zlength (firstn 239 (concat ps))) with true by (symmetry; apply Z.ltb_lt; lia).
          dvcbn_in RR. dvcbn. rewrite ?TE. repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence.
    - (* vm_wf *)
      assert (LLn : 0 <= zlength (firstn 239 (concat ps)) <= 239) by (unfold zlength; rewrite length_firstn; lia).
      pose proof (KitFacts.fnv_fold_range (firstn 239 (concat ps)) (d_digest d) (vw_digest _ WF)) as FFR.
      (* r2      the 11-15 field-by-field case split took 4 s; PA_note.vnote_wf is the same fact *)
      exact (PA_note.vnote_wf d fold (firstn 239 (concat ps)) WF LLn OBR).
    - unfold vnote_vmc_f, vnote_vmc. dvcbn. reflexivity.
    - unfold vnote_vmc_f, vnote_vmc. dvcbn. reflexivity.
  Qed.
End ArmLib.
