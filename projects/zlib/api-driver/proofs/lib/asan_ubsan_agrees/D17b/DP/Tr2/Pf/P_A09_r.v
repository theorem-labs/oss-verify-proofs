(*                       STAGE R of arm 9 (def_prime) on the r2 plain pin,                                            (      ):
   from target_run+0x1560 (back from the first deflatePending; hn in the frame word SPF+280, the pending count in the local
   SPF+1168, s11 = 2): (hn & DEF_USED) != 0 || pend != 0 ?
     no : the join, stage P over the model's own state (deflatePrime's two state premises: A9_lem.pend_check14 and the
          shared fact LibRepDef_r2.LR_DEF_UNUSED = 11-15 LibRepP.lux_ztinv / ztinv_slot / zt_slot_ok_defhdr);
     yes: deflateReset through the shared site deflateReset_siteO_r2 (11-15: zd2_reset + PA_refileOG.refile_def_out0G);
          rc != 0: the exit with s11 = 2 (stage X), the model's hstore slot (reset stream) hn ;;; ret DSL_SKIP;
          rc == 0: stage RS (A9_lem.reset14_pending0, A_deffU.reset_m_init give deflatePrime's premises).
   The model computation is a variable [M] with the two equations of the 11-15 text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require A9_lem.   (* image-free; requested from        for       (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 note_siteG_r2 LibRepDef_r2
     deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A09_walk P_A09_lib P_A09_x P_A09_n P_A09_fr P_A09_p P_A09_rs.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Ltac kpV' X PR :=
  eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
    let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
    intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; lia].

Section Arm9R.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis deflatePrime_siteO_r2 : deflatePrime_siteO_r2_stmt librep hp.
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp.
  Hypothesis LR_DEF_UNUSED : LR_DEF_UNUSED_stmt librep.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.

  (** + 0x1560: (hn & DEF_USED) != 0 || pend != 0: deflateReset and its two ways | straight to the join *)
  Lemma dprime_ways_r2 : forall (F : actxP) (d dM : DS) (m m5 : mem) (st : PState) (c5 : vmc)
      (slot : N) (z : zstrm) (ds : deflate_state) (hnv pv bits b1 b2 prc0 pend0 pb0 : Z)
      (dsr : deflate_state) (zr : ZRet) (ds1 : deflate_state) (z1 : zstrm) (hn1 rrc : Z)
      (ds2 : deflate_state) (prc prc2 pend2 pb2 : Z)
      (M : MD PState bptr DslZlib.zt DslZlib.zobj Z)
      (scr hnw h2 lm : list byte) (jb : word) (FR5 : bvmap 5 word) (fc5 : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    pactx_ok F -> pk_cfg (ac_k F) = ac_cfg F ->
    arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dM st m5 c5 -> dinv dM -> mf 6 d dM ->
    (slot < 16)%N ->
    nthN slot (d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} -> nthN slot (pws c5) 0 = pv ->
    0 <= hnv < 2^64 -> 0 < pv < 2^64 -> 0 <= bits < 18 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    DeflateApi2.deflatePending14_m ds = (prc0, pend0, pb0) -> 0 <= pend0 < 2^32 ->
    Api14.deflateReset14_m ds (mkZCall [] 0 z) = (dsr, zr) ->
    (if negb (Z.land hnv DEF_USED =? 0) || negb (pend0 =? 0)
     then (dsr, zr_strm zr, Z.land hnv (Z.lnot DEF_USED), zr_rc zr) else (ds, z, hnv, Z_OK)) = (ds1, z1, hn1, rrc) ->
    Api14.deflatePrime14_m ds1 bits (b1 + 256 * b2) = (ds2, prc) ->
    DeflateApi2.deflatePending14_m ds2 = (prc2, pend2, pb2) ->
    (rrc <> Z_OK -> M = (ZArmsGen.hstore slot K_DEF (ZO_def z1 ds1) hnv ;;; ret DSL_SKIP)) ->
    (rrc = Z_OK -> M = (ZArmsGen.hstore slot K_DEF (ZO_def z1 ds2) hn1 ;;;
                        znote ps_so set_so_ps (dprime_line9 bits (b1 + 256 * b2) prc pend2 pb2) ;;; ret (rc_okZ prc))) ->
    rw_cells psegs m5 (ac_sp F) [CB 80 scr] -> rw_cells psegs m5 (ac_sp F + P_HN_OFF) [CB 8 hnw] ->
    rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs m5 (ac_sp F + 288) [CB 232 h2] ->
    rw_cells psegs m5 (ac_sp F + 1168) [C4 (Z_to_bv 64 pend0)] -> rw_cells psegs m5 (ac_sp F + 1172) [CB 48 lm] ->
    rw_cells psegs m5 (ac_sp F + 1220) [C4 jb] ->
    presP F (winArmP F) m m5 -> frm0 fc5 ->
    implM psegs (M dM) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 9%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 9%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 bits)
               x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 b1) (Z_to_bv 64 (256 * b2))
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 9) (Z_to_bv 64 2) x28 x29 x30 x31)
          FR5 (Z_to_bv 64 P9_RET_PEND) fc5 None m5 (seg_rom psegs)).
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2 deflatePrime_siteO_r2
              deflatePending_siteO_r2 deflateReset_siteO_r2 LR_DEF_UNUSED LR_DEF_HN_CLEAR LR_WORDS_APART.
    intros F d dM m m5 st c5 slot z ds hnv pv bits b1 b2 prc0 pend0 pb0 dsr zr ds1 z1 hn1 rrc ds2 prc prc2 pend2 pb2 M
           scr hnw h2 lm jb FR5 fc5 y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
           AOK PKC ROOM NOK NLE NSK MC5 DIM MFM SLT NTH PWSL HNR PVP BTR B1R B2R EPD0 PDR0 ER ESEL EPR EPD2 EQF EQS
           S0 HNW HN5 SH2 PC5 LM5 BC5 PRA5 FRM5.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC'). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. unfold P_HN_OFF in *.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof MC5 as (LA5 & LBL5 & errv5 & V5 & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
    change (Z.land hnv DEF_USED) with (Z.land hnv 256) in ESEL.
    (* ==== +0x1560: the test ==== *)
    apply PA_fr_lib.implM_prefix'.
    eapply (p9_s3 _ (ac_sp F) pv hnv pend0 m5 FR5 fc5); [lia| lia| exact HNR| exact PDR0| apply rw_cells_C8_CB11; exact HN5| exact PC5| |].
    2:{ (* ===== neither: straight to the join; nothing was stored, the current state is the model's ===== *)
        intros NF y10.
        pose proof NF as NF2. rewrite NF in ESEL.
        assert (E4 : (ds1, z1, hn1, rrc) = (ds, z, hnv, Z_OK)) by (rewrite <- ESEL; reflexivity).
        injection E4 as -> -> -> ->.
        apply orb_false_iff in NF2 as [UZ PZ0]. apply negb_false_iff in UZ. apply negb_false_iff in PZ0.
        apply Z.eqb_eq in UZ. apply Z.eqb_eq in PZ0.
        (* the slot's DEF facts: no DEF_USED means INIT or GZIP (LR_DEF_UNUSED) *)
        assert (PST0 : ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE)
          by (apply (LR_DEF_UNUSED m5 dM (pws c5) LA5 LBL5 slot z ds hnv LR5 SLT NTH); unfold DEF_USED; exact UZ).
        assert (SHX : exists hl, rw_cells psegs m5 (ac_sp F + P_S_OFF) [CB 240 hl]).
        { unfold P_S_OFF. eapply rw_band11; [eapply rw_cat11; [exact HN5| exact SH2| cbn; lia]| reflexivity]. }
        destruct SHX as [hl SHL].
        apply evt_done. rewrite (EQS eq_refl).
        eapply (dprime_prime_r2 librep hp LR_FRAME LR_VM TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2 deflatePrime_siteO_r2
                  deflatePending_siteO_r2 F d dM dM m m5 st c5 slot z ds ds2 hnv pv bits b1 b2 prc prc2 pend2 pb2
                  scr hnw hl lm (Z_to_bv 64 pend0) jb FR5 fc5);
          [ exact AOK | exact PKC | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC5 | exact DIM | exact MFM | exact SLT
          | exact NTH | exact PWSL | intros e; reflexivity | exact HNR | lia | exact BTR | exact B1R | exact B2R
          | intros CHK; exact (A9_lem.pend_check14 ds prc0 pend0 pb0 EPD0 CHK PZ0)
          | intros _; exact PST0
          | exact EPR | exact EPD2 | exact S0 | exact HNW | exact SHL | exact PC5 | exact LM5 | exact BC5 | exact PRA5 | exact FRM5 ]. }
    (* ===== DEF_USED or pending output: deflateReset ===== *)
    intros NT. rewrite NT in ESEL.
    assert (E4 : (ds1, z1, hn1, rrc) = (dsr, zr_strm zr, Z.land hnv (Z.lnot DEF_USED), zr_rc zr)) by (rewrite <- ESEL; reflexivity).
    injection E4 as -> -> -> ->.
    rewrite <- PWSL.
    eapply evt_cut.
    { unfold P9_RESET. eapply (deflateReset_siteO_r2 F dM st m5 c5 slot z ds hnv);
        [ exact AOK | exact MC5 | exact DIM | exact SLT | exact NTH
        | unfold P9_RET_RESET; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity | exact FRM5 ]. }
    intros ms6 PO6. unfold dreset_postO in PO6. rewrite ER in PO6. cbv beta iota in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR & MC6 & DI6 & PR56).
    rewrite PWSL in *.
    set (D6 := def_slot_set dM slot (zr_strm zr) dsr hnv) in *.
    assert (INIT : zr_rc zr = Z_OK -> ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
    { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as X. rewrite ER in X. cbn [fst snd] in X. exact X. }
    assert (S0_6 : rw_cells psegs m6 (ac_sp F) [CB 80 scr]) by kpV' S0 PR56.
    assert (HNW6 : rw_cells psegs m6 (ac_sp F + 264) [CB 8 hnw]) by kpV' HNW PR56.
    assert (HN6 : rw_cells psegs m6 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by kpV' HN5 PR56.
    assert (SH2_6 : rw_cells psegs m6 (ac_sp F + 288) [CB 232 h2]) by kpV' SH2 PR56.
    assert (PC6 : rw_cells psegs m6 (ac_sp F + 1168) [C4 (Z_to_bv 64 pend0)]) by kpV' PC5 PR56.
    assert (LM6 : rw_cells psegs m6 (ac_sp F + 1172) [CB 48 lm]) by kpV' LM5 PR56.
    assert (BC6 : rw_cells psegs m6 (ac_sp F + 1220) [C4 jb]) by kpV' BC5 PR56.
    assert (SHX : exists hl, rw_cells psegs m6 (ac_sp F + P_S_OFF) [CB 240 hl]).
    { unfold P_S_OFF. eapply rw_band11; [eapply rw_cat11; [exact HN6| exact SH2_6| cbn; lia]| reflexivity]. }
    destruct SHX as [hl SHL6].
    assert (PRA6 : presP F (winArmP F) m m6).
    { eapply PA_fr_lib.presP_trans; [exact PRA5|]. eapply presP_weakenO; [exact (winVP_arm11 F)| exact PR56]. }
    (* ==== +0x1c14: rc != 0 -> the exit | the K_DEF scan ==== *)
    rewrite (ret_pc_even P9_RET_RESET) by (unfold P9_RET_RESET; cbn; lia).
    rewrite <- (Z_to_bv_mod64 (zr_rc zr)).
    assert (RC6R : 0 <= zr_rc zr mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    eapply (p9_s4 _ (ac_sp F) pv (zr_rc zr mod 2^64) hnv m6 FR5 fc6); [lia| lia| exact RC6R| exact HNR| exact HN6| |].
    - (* ===== rc != 0: the model's hstore keeps the OLD n ; DSL_SKIP ; the exit with s11 = 2 ===== *)
      intros RC1.
      assert (RCN : zr_rc zr <> Z_OK) by (unfold Z_OK; intros E0; rewrite E0 in RC1; cbn in RC1; lia).
      assert (PSCR6 : pscratch F m6).
      { unfold pscratch, P_HN_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_6|]. split; [exists hnw; exact HNW6|].
        split; [exists hl; exact SHL6|].
        eapply rw_band11; [eapply rw_cat11; [exact PC6| eapply rw_cat11; [exact LM6| exact BC6| cbn; lia]| cbn; lia]| reflexivity]. }
      assert (AF6 : arm_frame d D6).
      { eapply (mf_arm_frame 6); [subst D6; apply mf_def_slot_set; exact MFM| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
      apply evt_done. rewrite (EQF RCN).
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      change (sd_h dM (set_nthN slot (d_h dM) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hnv |})) with D6.
      eapply (dprime_exit_r2 librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 F d D6 m m6 st c5 DSL_SKIP FR5 fc6);
        [ exact AOK | exact PKC | exact NOK | exact NLE | exact NSK | unfold DSL_SKIP; lia | exact MC6 | exact PSCR6 | exact PRA6
        | exact DI6 | exact AF6 | exact FRM6 ].
    - (* ===== rc == 0: the K_DEF scan stage ===== *)
      intros RC0.
      assert (RCZ : zr_rc zr = 0) by (clear -RC0 RCR; Z.div_mod_to_equations; lia).
      apply evt_done. rewrite (EQS RCZ).
      eapply (dprime_scan_r2 librep hp LR_FRAME LR_VM LR_KINDS LR_HP_SOME TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2
                deflatePrime_siteO_r2 deflatePending_siteO_r2 LR_DEF_HN_CLEAR LR_WORDS_APART
                F d dM m m6 st c5 slot (zr_strm zr) dsr ds2 hnv pv bits b1 b2 prc prc2 pend2 pb2 scr hnw hl lm (Z_to_bv 64 pend0) jb FR5 fc6);
        [ exact AOK | exact PKC | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC6 | exact DIM | exact MFM | exact SLT | exact PWSL
        | exact HNR | exact PVP | exact BTR | exact B1R | exact B2R
        | exact (A9_lem.reset14_pending0 _ _ _ _ ER RCZ) | exact (INIT RCZ) | exact EPR | exact EPD2
        | exact S0_6 | exact HNW6 | exact SHL6 | exact PC6 | exact LM6 | exact BC6 | exact PRA6 | exact FRM6 ].
  Qed.
End Arm9R.
