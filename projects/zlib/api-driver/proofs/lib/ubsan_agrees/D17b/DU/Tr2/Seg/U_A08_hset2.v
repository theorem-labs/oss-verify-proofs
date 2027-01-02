(*                       u8_hset_of_grant : a8_grant_stmt -> a8_hset_stmt (r2 UBSan arm 8, target_run+0x1698 .. +0x16b8:
   dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED), li s4,1, on to the grant). 11-15 P_dhdrO_r.v l.230-262. See U_A08_hset.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep VmCells DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require hset_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_model U_A08_head U_A08_reset U_A08_hset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section U8Hset2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis hset_siteA_r2 : hset_siteA_r2.hset_siteA_r2_stmt hp.

  Theorem u8_hset_of_grant : a8_grant_stmt (rc:=rc) librep hp -> a8_hset_stmt (rc:=rc) librep hp.
  Proof.
    intros GRANT. unfold a8_hset_stmt.
    intros F d dM m m6 st c slot z' dsr hnv pv FR fc x5 x6 x7 x8 x9 x15 x16 x17 x18 x20 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK MC6 DI6 MF NB SLT PWSL INIT HNR PVP BD6 PRA6 FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof MC6 as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (SL' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (vw_h_len _ (di_wf _ DI6)) as L6. unfold def_slot_set in L6. cbn in L6. rewrite set_nthN_length8 in L6.
    assert (NTH6 : nthN slot (d_h (def_slot_set dM slot z' dsr hnv)) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z' dsr); h_n := hnv |}).
    { unfold def_slot_set. cbn. apply nthN_set_same8. lia. }
    assert (HNR' : 0 <= Z.land hnv (Z.lnot DEF_USED) < 2^64).
    { unfold DEF_USED. rewrite <- (land_not256 hnv HNR).
      assert (E : 18446744073709551359 = Z.land 18446744073709551359 (Z.ones 64)) by reflexivity.
      rewrite E, Z.land_assoc, Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
    assert (LRN : librep m6 (def_slot_set (def_slot_set dM slot z' dsr hnv) slot z' dsr (Z.land hnv (Z.lnot DEF_USED))) (pws c) LA LBL).
    { eapply LR_DEF_HN_CLEAR; [exact LR| exact SLT| exact NTH6| exact HNR| exact INIT]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
    pose proof (arena_head_range st (ac_lb F ++ LA ++ LBL) m6 _ _ LA CH HP
                  ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as AHR.
    pose proof (VAT_lengths _ _ _ V) as (SLN & HLN).
    unfold zlength in *.
    (* ==== + 0x16b0: dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) ==== *)
    eapply evt_cut.
    { pose proof hset_siteA_r2 as HS. unfold hset_siteA_r2.hset_siteA_r2_stmt in HS.
      eapply (HS (ac_pay F) (ac_cfg F) (def_slot_set dM slot z' dsr hnv) c slot
                 {| h_kind := K_DEF; h_p := Some (ZO_def z' dsr); h_n := Z.land hnv (Z.lnot DEF_USED) |}
                 (ac_sp F + 504) pv (Z.land hnv (Z.lnot DEF_USED)) m6 FR fc).
      - unfold P_V_OFF in V. exact V.
      - exact REL.
      - exact WF.
      - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) _ c REL WF); unfold zlength; lia.
      - lia.
      - lia.
      - unfold VSIZE. lia.
      - exact MEMI.
      - exact SLT.
      - exact PWSL.
      - rewrite NTH6. reflexivity.
      - intros j Hj Hk. rewrite <- PWSL. cbn in Hk.
        assert (INj : In (nthN j (d_h (def_slot_set dM slot z' dsr hnv)) h_empty) (d_h (def_slot_set dM slot z' dsr hnv))).
        { rewrite nthN_nth. apply nth_In. unfold def_slot_set. cbn. rewrite set_nthN_length8. lia. }
        destruct (proj1 (proj1 (LR_KINDS _ _ _ _ _ _ LR INj)) Hk) as (zj & dj & Ej).
        eapply (LR_WORDS_APART m6 _ (pws c) LA LBL j slot LR); [lia| exact SLT| lia| rewrite Ej; discriminate| rewrite NTH6; discriminate].
      - reflexivity.
      - cbn. apply LR_HP_SOME. lia.
      - lia.
      - exact HNR'.
      - cbn. unfold K_DEF. lia. }
    intros ms' (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m' & -> & MU & WM & MI' & V' & REL' & WFC' & PWS').
    rewrite (ret_pc_even U8_RET_HS) by (unfold U8_RET_HS; cbn; lia).
    apply us3.
    set (c' := VmCells.set_h c (set_nth (N.to_nat slot) (mv_h c) (h_kind {| h_kind := K_DEF; h_p := Some (ZO_def z' dsr); h_n := Z.land hnv (Z.lnot DEF_USED) |}, pv, Z.land hnv (Z.lnot DEF_USED)))) in *.
    assert (WB : wbelow [(ac_sp F + 504 + 192, ac_sp F + 504 + 576)] (ac_lo F) (ac_sp F + P_LOCALS_OFF)).
    { unfold wbelow, P_LOCALS_OFF. repeat constructor; cbn; lia. }
    assert (BAND' : PCONSTS_any F m').
    { eapply pconsts_transport; [exact BAND| exact MU| exact WM| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
    assert (DI' : dinv (def_slot_set dM slot z' dsr (Z.land hnv (Z.lnot DEF_USED)))).
    { rewrite <- (def_slot_set_twice8 dM slot z' dsr hnv). apply dinv_def_slot_set8; [exact DI6| exact SL'| exact HNR']. }
    assert (MC' : MemInvPc librep hp F (def_slot_set dM slot z' dsr (Z.land hnv (Z.lnot DEF_USED))) st m' c').
    { rewrite <- (def_slot_set_twice8 dM slot z' dsr hnv (Z.land hnv (Z.lnot DEF_USED))).
      eapply (minvc_reframeH librep hp LR_FRAME F (def_slot_set dM slot z' dsr hnv) _ st m6 m' _ c c' LA LBL errv);
        first [ exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
              | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND'| exact MU| exact WM| exact WB| exact MI'| exact ST'
              | (eapply arena_chain_blocks_of; exact CH)
              | (unfold P_V_OFF; exact V')
              | exact REL'
              | (rewrite (def_slot_set_twice8 dM slot z' dsr hnv); exact (di_wf _ DI'))
              | (rewrite PWS'; exact LRN)
              | reflexivity ]. }
    assert (BD' : a8_bands F m' hnv).
    { destruct BD6 as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SLc)).
      Local Ltac trU X MU WM := eapply rw_cells_transport; [exact X| exact MU| exact WM| cbn; lia].
      split; [exists scr; trU S0 MU WM|]. split; [exists sc2; trU S1 MU WM|]. split; [exists sc3; trU S2 MU WM|].
      split; [trU HNb MU WM|]. split; [exists h2; trU SH MU WM|]. exists loc. trU SLc MU WM. }
    assert (PRA' : presP F (winArmP F) m m').
    { eapply presP_trans; [exact PRA6|]. eapply presP_weakenO; [| eapply (presP_arm F st LA LBL m6 m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []]].
      - intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia.
      - apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia| apply wpres_nil]. }
    apply evt_done.
    eapply (GRANT F d (def_slot_set dM slot z' dsr (Z.land hnv (Z.lnot DEF_USED))) m m' st c' slot z' dsr hnv
              (Z.land hnv (Z.lnot DEF_USED)) 1 pv FR fc);
      [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC' | exact DI'
      | exact (mf_def_slot_set d dM slot z' dsr _ MF) | unfold def_slot_set; cbn; exact NB | exact SLT
      | unfold def_slot_set; cbn; apply nthN_set_same8; lia
      | rewrite PWS'; exact PWSL | exact HNR | exact PVP | right; reflexivity
      | left; unfold DEF_USED; rewrite <- Z.land_assoc; change (Z.land (Z.lnot 256) 256) with 0; apply Z.land_0_r
      | exact BD' | exact PRA' | exact FRM ].
  Qed.
End U8Hset2.
