(*                       STAGE P of arm 9 (def_prime) on the r2 plain pin,                                            (      ):
   from the join target_run+0x1574: value := s3 | s2, the two outputs zeroed, deflatePrime (shared site deflatePrime_siteO_r2),
   s3 := rc, the second deflatePending (shared site deflatePending_siteO_r2), the model's hstore, then stage N.
   The 11-15 representation steps (PA_defslotO.def_slot_lowO, zd2_prime, PA_refileOG.refile_def_outG, zd_pending,
   minvc_step1240) are, with librep free (R7), the two sites' posts plus my local minvc_step1240 (P_A09_fr).
   SECTION HYPOTHESES: LR_FRAME, LR_VM (   ), TW, note_siteG_r2, tail_generic_r2, acct_from_tailK_r2 (stages N, X),
   deflatePrime_siteO_r2, deflatePending_siteO_r2 (R3; 11-15 ZD2, ZD: P_dprimeO_p.v l.94-95). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_fr_lib A_sitesHP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 note_siteG_r2 LibRepDef_r2
     deflatePrime_siteO_r2 deflatePending_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A09_walk P_A09_lib P_A09_x P_A09_n P_A09_fr.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the model frame survives a re-file of one slot (the 11-15 ArmGrowP.hstore_mf0 at k, for def_slot_set: it changes d_h only) *)
Lemma mf_def_slot_set : forall k (d d' : DS) slot z ds n, mf k d d' -> mf k d (def_slot_set d' slot z ds n).
Proof. intros k d d' slot z ds n H. destruct H. unfold def_slot_set. destruct d'; constructor; cbn in *; assumption. Qed.

(** keep a frame cell outside V across a V-window step *)
Ltac kpV X PR :=
  eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
    let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
    intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; lia].

Section Arm9P.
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
  Hypothesis deflatePrime_siteO_r2 : deflatePrime_siteO_r2_stmt librep hp.
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.

  (** + 0x1574, the join: deflatePrime, the second deflatePending, the model's hstore, then the note stage *)
  Lemma dprime_prime_r2 : forall (F : actxP) (d dM Dcur : DS) (m mJ : mem) (st : PState) (cJ : vmc)
      (slot : N) (z1 : zstrm) (ds1 ds2 : deflate_state) (hn1 pv bits b1 b2 prc prc2 pend2 pb2 : Z)
      (scr hnw hl lm : list byte) (jp jb : word) (FRJ : bvmap 5 word) (fcJ : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> pk_cfg (ac_k F) = ac_cfg F ->
    arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F Dcur st mJ cJ -> dinv Dcur -> mf 6 d dM ->
    (slot < 16)%N ->
    nthN slot (d_h Dcur) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} -> nthN slot (pws cJ) 0 = pv ->
    (forall e, sd_h Dcur (set_nthN slot (d_h Dcur) e) = sd_h dM (set_nthN slot (d_h dM) e)) ->
    0 <= hn1 < 2^64 -> 0 <= pv < 2^64 -> 0 <= bits < 18 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    (Deflate.deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
    (Deflate.deflateStateCheck ds1 = false -> ds_status ds1 = INIT_STATE \/ ds_status ds1 = GZIP_STATE) ->
    Api14.deflatePrime14_m ds1 bits (b1 + 256 * b2) = (ds2, prc) ->
    DeflateApi2.deflatePending14_m ds2 = (prc2, pend2, pb2) ->
    rw_cells psegs mJ (ac_sp F) [CB 80 scr] -> rw_cells psegs mJ (ac_sp F + P_HN_OFF) [CB 8 hnw] ->
    rw_cells psegs mJ (ac_sp F + P_S_OFF) [CB 240 hl] ->
    rw_cells psegs mJ (ac_sp F + 1168) [C4 jp] -> rw_cells psegs mJ (ac_sp F + 1172) [CB 48 lm] ->
    rw_cells psegs mJ (ac_sp F + 1220) [C4 jb] ->
    presP F (winArmP F) m mJ -> frm0 fcJ ->
    implM psegs ((ZArmsGen.hstore slot K_DEF (ZO_def z1 ds2) hn1 ;;;
                  znote ps_so set_so_ps (dprime_line9 bits (b1 + 256 * b2) prc pend2 pb2) ;;; ret (rc_okZ prc)) dM) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 9%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 9%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 bits)
               x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 b1) (Z_to_bv 64 (256 * b2))
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 9) x27 x28 x29 x30 x31)
          FRJ (Z_to_bv 64 P9_JOIN) fcJ None mJ (seg_rom psegs)).
  Proof using LR_FRAME LR_VM TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2 deflatePrime_siteO_r2 deflatePending_siteO_r2.
    intros F d dM Dcur m mJ st cJ slot z1 ds1 ds2 hn1 pv bits b1 b2 prc prc2 pend2 pb2 scr hnw hl lm jp jb FRJ fcJ
           y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31
           AOK PKC ROOM NOK NLE NSK MCJ DIJ MFM SLT NTHJ PWSJ EQD HN1R PVR BTR B1R B2R PND1 PST1 EPR EPD2
           S0J HNJ SHJ L0J LMJ L3J PRAJ FRMJ.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC'). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. unfold P_HN_OFF, P_S_OFF in *.
    assert (H16 : length (d_h Dcur) = 16%nat) by exact (vw_h_len _ (di_wf _ DIJ)).
    pose proof MCJ as (LAJ & LBLJ & errvJ & VJ & RELJ & WFJ & BANDJ & CHJ & SCRJ & HPJ & LRJ & AEFJ & SOJ & PAYJ & CFGJ & IB1J & IB2J & IB3J & ERRJ & UPJ & URJ & MEMIJ & STJ & AUXJ).
    (* ==== +0x1574: value := s3 | s2 ; pend := 0 ; bits := 0 ; deflatePrime(s, bits, value) ==== *)
    apply PA_fr_lib.implM_prefix'.
    eapply (p9_s5 _ (ac_sp F) pv bits b1 b2 jp jb mJ FRJ fcJ);
      [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact B1R| exact B2R| exact MEMIJ| exact L0J| exact L3J|].
    intros m6 MUJ6 WMJ6 MI6 L0_6 L3_6.
    assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) cJ).
    { unfold VAT in *. eapply rw_cells_transport; [exact VJ| exact MUJ6| exact WMJ6| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (BAND6 : PCONSTS_any F m6).
    { destruct BANDJ as (af & rp & B1 & B2). exists af, rp. unfold PCONSTS. split.
      - eapply rw_cells_transport; [exact B1| exact MUJ6| exact WMJ6| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia].
      - eapply rw_cells_transport; [exact B2| exact MUJ6| exact WMJ6| unfold P_PRIME_OFF; cbn; lia]. }
    assert (ST6 : stk psegs m6 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact STJ| exact MUJ6| exact WMJ6| cbn; lia]).
    assert (MC6 : MemInvPc librep hp F Dcur st m6 cJ).
    { eapply (minvc_step1240 librep hp LR_FRAME LR_VM F Dcur Dcur st mJ m6 _ cJ cJ);
        [ exact AOK | exact MCJ | exact BAND6 | exact MUJ6 | exact WMJ6
        | unfold PA_fr_lib.wbelow, P_SAVES_OFF; repeat constructor; cbn; lia
        | exact MI6 | exact ST6 | exact V6 | exact RELJ | exact WFJ
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    assert (PRJ6 : presP F (winArmP F) mJ m6).
    { eapply (presP_storeO F st (LAJ ++ LBLJ) mJ m6 (winArmP F) (ac_sp F + 1168) (ac_sp F + 1224)); [exact HPJ| exact AOK| lia| | exact WMJ6| ].
      - eapply munch_weaken; [| exact MUJ6]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia.
      - intros a Ha. right; right. unfold P_S_OFF, P_SAVES_OFF. lia. }
    assert (S0_6 : rw_cells psegs m6 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact S0J| exact MUJ6| exact WMJ6| cbn; lia]).
    assert (HN_6 : rw_cells psegs m6 (ac_sp F + 264) [CB 8 hnw]) by (eapply rw_cells_transport; [exact HNJ| exact MUJ6| exact WMJ6| cbn; lia]).
    assert (SH_6 : rw_cells psegs m6 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SHJ| exact MUJ6| exact WMJ6| cbn; lia]).
    assert (LM_6 : rw_cells psegs m6 (ac_sp F + 1172) [CB 48 lm]) by (eapply rw_cells_transport; [exact LMJ| exact MUJ6| exact WMJ6| cbn; lia]).
    (* ==== deflatePrime: the shared site ==== *)
    rewrite <- PWSJ.
    eapply evt_cut.
    { unfold P9_PRIME. eapply (deflatePrime_siteO_r2 F Dcur st m6 cJ slot z1 ds1 hn1 bits (b1 + 256 * b2));
        [ exact AOK | exact MC6 | exact DIJ | exact SLT | exact NTHJ | lia | lia | exact PND1 | exact PST1
        | unfold P9_RET_PRIME; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity | exact FRMJ ]. }
    intros ms7 PO7. unfold dprime_postO in PO7. rewrite EPR in PO7. cbv beta iota in PO7.
    destruct PO7 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc7 & m7 & -> & FRM7 & RCR & MC7 & DI7 & PR67).
    rewrite PWSJ in *.
    set (D7 := def_slot_set Dcur slot z1 ds2 hn1) in *.
    assert (S0_7 : rw_cells psegs m7 (ac_sp F) [CB 80 scr]) by kpV S0_6 PR67.
    assert (HN_7 : rw_cells psegs m7 (ac_sp F + 264) [CB 8 hnw]) by kpV HN_6 PR67.
    assert (SH_7 : rw_cells psegs m7 (ac_sp F + 280) [CB 240 hl]) by kpV SH_6 PR67.
    assert (L0_7 : rw_cells psegs m7 (ac_sp F + 1168) [C4 (Z_to_bv 64 0)]) by kpV L0_6 PR67.
    assert (LM_7 : rw_cells psegs m7 (ac_sp F + 1172) [CB 48 lm]) by kpV LM_6 PR67.
    assert (L3_7 : rw_cells psegs m7 (ac_sp F + 1220) [C4 (Z_to_bv 64 0)]) by kpV L3_6 PR67.
    (* ==== +0x1590: s3 := rc ; deflatePending(s, &pend, &bits) ==== *)
    rewrite (ret_pc_even P9_RET_PRIME) by (unfold P9_RET_PRIME; cbn; lia).
    eapply (p9_s6 _ (ac_sp F) pv (Z_to_bv 64 prc) m7 FRJ fc7).
    assert (NTH7 : nthN slot (d_h D7) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    { subst D7. unfold def_slot_set. rewrite A_sitesHP.d_h_sd_h. apply A_sitesHP.nthN_set_nthN_same. rewrite H16. lia. }
    rewrite <- PWSJ.
    eapply evt_cut.
    { unfold P9_PENDING. eapply (deflatePending_siteO_r2 F D7 st m7 cJ slot z1 ds2 hn1 (Z_to_bv 64 0) (Z_to_bv 64 0));
        [ exact AOK | exact MC7 | exact SLT | exact NTH7 | unfold P_PEND_OFF_r2; exact L0_7 | unfold P_BITS_OFF_r2; exact L3_7
        | unfold P9_RET_PEND2; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity | exact FRM7 ]. }
    intros ms8 PO8. unfold dpd_postO in PO8. rewrite EPD2 in PO8. cbv beta iota in PO8.
    destruct PO8 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc8 & m8 & -> & FRM8 & RCR2 & PDR2 & PBR2 & MC8 & PC8 & BC8 & PR78 & _ & _).
    rewrite PWSJ in *.
    unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in PC8, BC8, PR78.
    pose proof (pend_cells11 ds2 prc2 pend2 pb2 EPD2) as [PCe2 BCe2]. rewrite PCe2 in PC8. rewrite BCe2 in BC8.
    rewrite (ret_pc_even P9_RET_PEND2) by (unfold P9_RET_PEND2; cbn; lia).
    (* ---- the frame at m8 ---- *)
    assert (PR78' : presP F (winArmP F) m7 m8).
    { eapply presP_weakenO; [| exact PR78]. intros a Ha. cbv beta in Ha. unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in Ha.
      right; right. unfold P_S_OFF, P_SAVES_OFF. lia. }
    assert (KP : forall A cs, rw_cells psegs m7 A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                 (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ (ac_sp F + 1168 <= a < ac_sp F + 1168 + 4 \/ ac_sp F + 1220 <= a < ac_sp F + 1220 + 4)) ->
                 rw_cells psegs m8 A cs).
    { intros A cs R HA HB HN. eapply rw_cells_presP_keepO; [exact R| exact PR78| exact HA| exact HB| exact HN]. }
    assert (S0_8 : rw_cells psegs m8 (ac_sp F) [CB 80 scr]) by (apply KP; [exact S0_7| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (HN_8 : rw_cells psegs m8 (ac_sp F + 264) [CB 8 hnw]) by (apply KP; [exact HN_7| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (SH_8 : rw_cells psegs m8 (ac_sp F + 280) [CB 240 hl]) by (apply KP; [exact SH_7| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (LM_8 : rw_cells psegs m8 (ac_sp F + 1172) [CB 48 lm]) by (apply KP; [exact LM_7| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (PSCR8 : pscratch F m8).
    { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_8|]. split; [exists hnw; exact HN_8|].
      split; [exists hl; exact SH_8|].
      eapply rw_band11; [eapply rw_cat11; [exact PC8| eapply rw_cat11; [exact LM_8| exact BC8| cbn; lia]| cbn; lia]| reflexivity]. }
    assert (PRA8 : presP F (winArmP F) m m8).
    { eapply PA_fr_lib.presP_trans; [exact PRAJ|]. eapply PA_fr_lib.presP_trans; [exact PRJ6|].
      eapply PA_fr_lib.presP_trans; [eapply presP_weakenO; [exact (winVP_arm11 F)| exact PR67]| exact PR78']. }
    (* ---- the model's state after the hstore ---- *)
    assert (ED : D7 = def_slot_set dM slot z1 ds2 hn1) by (subst D7; unfold def_slot_set; apply EQD).
    rewrite ED in MC8, DI7.
    assert (MF8 : mf 6 d (def_slot_set dM slot z1 ds2 hn1)) by (apply mf_def_slot_set; exact MFM).
    (* ==== the model's hstore (no machine step), then the note stage ==== *)
    apply evt_done.
    apply PA_fr_lib.implMD_modify_bind. cbv beta.
    change (sd_h dM (set_nthN slot (d_h dM) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}))
      with (def_slot_set dM slot z1 ds2 hn1).
    eapply (dprime_note_r2 librep hp LR_FRAME LR_VM TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2
              F d (def_slot_set dM slot z1 ds2 hn1) m m8 st cJ bits (b1 + 256 * b2) prc pend2 pb2 FRJ fc8);
      [ exact AOK | exact PKC | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC8 | exact PSCR8 | exact PRA8 | exact DI7 | exact MF8
      | lia | lia | exact RCR | exact PDR2 | exact PBR2 | exact PC8 | exact BC8 | exact FRM8 ].
  Qed.
End Arm9P.
