(*                       STAGE G of r2 UBSan arm 8: u8_grant_of_fields : a8_fields_stmt -> a8_grant_stmt. The grant
   (target_run+0x16b8: dsl_zalloc(V, 80), du/zalloc_siteA_r2; 11-15 P_dhdrO_f.v dhdr_body / P_dhdrO_grant.v dh_s3 / dh_s4):
   NULL -> DSL_SKIP, the exit; a block -> a8K pinned at the pre-grant list with pre = [the struct's 96-byte block] and the struct
   all zero (a8_struct ... 0), then stage R from the text flag's call. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep VmCells DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require acct_tailK_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_core U_A08_model U_A08_head U_A08_reset U_A08_stages.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** a cell list read as another cell list of the same bytes *)
Lemma rw_cells_retype8 : forall m A cs cs', rw_cells psegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells psegs m A cs'.
Proof.
  intros m A cs cs' [[WF B] W] WF' E. split; [split; [exact WF'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' WF'), E, (cells_bytes_length cs WF). exact W.
Qed.

(** dsl_zalloc(80)'s zeroed payload as the all-zero struct *)
Lemma zero_struct8 : forall m A, rw_cells psegs m (A + 16) [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
  a8_struct m A 0 0 0 0 0 0 0 0 0.
Proof.
  intros m A H.
  assert (H' : rw_cells psegs m (A + 16)
                 ([C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
                  ++ midT 0 0 0 0 ++ [C4 (Z_to_bv 64 0)] ++ [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)])).
  { eapply rw_cells_retype8; [exact H| unfold midT; cbn; tauto| vm_compute; reflexivity]. }
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H' as [S1 H'].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H' as [S2 H'].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H' as [S3 S4].
  unfold midT in S3, S4. cbn [cells_size csize Nat.add] in S2, S3, S4.
  split; [exact S1|]. split; [replace (A + 40) with (A + 16 + Z.of_nat 24) by lia; exact S2|].
  split; [replace (A + 84) with (A + 16 + Z.of_nat 24 + Z.of_nat 44) by lia; exact S3|].
  replace (A + 88) with (A + 16 + Z.of_nat 24 + Z.of_nat 44 + Z.of_nat 4) by lia. exact S4.
Qed.

Section U8Grant.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2.zalloc_siteA_r2_stmt librep hp.
  Hypothesis tail_generic_r2 : acct_tailK_r2.tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.

  Lemma mf_zgrant8 : forall (d dG : DS) p t, ArmKitP.mf 6 d dG -> d_pc dG <= d_fe dG ->
    ArmKitP.mf 6 d (dsl_zalloc_spec_r2.zgrant dG p t).
  Proof.
    intros d dG p t MF PCF. eapply ArmKitP.mf_mono; [eapply (ArmKitP.mf_trans 6 0); [exact MF| | lia| lia]| lia].
    unfold dsl_zalloc_spec_r2.zgrant. constructor; cbn; try reflexivity; try lia.
    - exists []. reflexivity.
    - exists [(p, t)]. reflexivity.
  Qed.

  Lemma dinv_zgrant8 : forall (dG : DS) p t, dinv dG -> 16 <= t <= 16 + 65536 ->
    vm_wf (dsl_zalloc_spec_r2.zgrant dG p t) -> dinv (dsl_zalloc_spec_r2.zgrant dG p t).
  Proof.
    intros dG p t [WF LV AR H0 BY IDS] TR WF'. unfold dsl_zalloc_spec_r2.zgrant in *.
    constructor; cbn; try assumption.
    - unfold arena_total in *. cbn [fold_right fst snd] in *. lia.
    - constructor; [cbn; lia| exact AR].
  Qed.

  Theorem u8_grant_of_fields : a8_fields_stmt (rc:=rc) librep hp -> a8_grant_stmt (rc:=rc) librep hp.
  Proof.
    intros RSTAGE. unfold a8_grant_stmt.
    intros F d dG m mG st cG slot z1 ds1 hnv hn1 rw pv FR fc y1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK MC DI MF NB SLT NTH PWSL HNR PVP RWR USED BD PRA FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (vw_cur _ WF) as CUR.
    apply implM_prefix'. eapply (us4 _ (ac_sp F) mG FR fc); [lia| lia|]. apply evt_done.
    unfold a8_bodyMO.
    eapply implMD_bind.
    { pose proof (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW) as ZS. unfold zalloc_siteA_r2.zalloc_siteA_r2_body in ZS.
      eapply (ZS F dG st mG cG LA LBL errv (ac_sp F) 80 FR fc);
        first [ exact AOK| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact FRM
              | (unfold dsl_zalloc_spec_r2.ZALLOC_STACK; try unfold RMALLOC_STACK; lia)
              | lia ]. }
    cbv beta. intros ok d' st' ms' POST.
    destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & -> & ZC & BR).
    destruct ZC as (MI' & ST' & ERR' & AUX' & SOE & ALLOCINJ' & SO' & PAY' & CFG' & UP' & UR' & KEEP & PRV & RPR).
    rewrite (ret_pc_even U8_RET_Z1) by (unfold U8_RET_Z1; cbn; lia).
    assert (BAND' : PCONSTS_any F m').
    { destruct BAND as (af & rp & B1 & B2 & B3). exists af, rp. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_V_OFF in *.
      Local Ltac liaB := unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_V_OFF in *; cbn; lia.
      split; [eapply KEEP; [exact B1| liaB| liaB]|]. split; [eapply KEEP; [exact B2| liaB| liaB]|]. eapply KEEP; [exact B3| liaB| liaB]. }
    assert (BD' : a8_bands F m' hnv).
    { destruct BD as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SLc)). unfold P_V_OFF in KEEP.
      split; [exists scr; eapply KEEP; [exact S0| lia| cbn; lia]|]. split; [exists sc2; eapply KEEP; [exact S1| lia| cbn; lia]|].
      split; [exists sc3; eapply KEEP; [exact S2| lia| cbn; lia]|]. split; [eapply KEEP; [exact HNb| lia| cbn; lia]|].
      split; [exists h2; eapply KEEP; [exact SH| lia| cbn; lia]|].
      exists loc. eapply rw_cells_presP_keepO; [exact SLc| exact PRV| lia| cbn; lia|].
      intros a Ha Y. unfold winVP, P_V_OFF in Y. cbn in Ha. lia. }
    assert (PRA' : presP F (winArmP F) m m').
    { eapply presP_trans; [exact PRA| eapply presP_weakenO; [| exact PRV]]. intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
    destruct ok.
    - (* ===== granted: the struct's block; a8K pinned with pre = [hb] ===== *)
      destruct BR as (p & A & -> & -> & RBR & LIVE & V' & REL' & WF' & CH' & SCR' & HP' & LR' & ZB).
      unfold rblock_range in RBR.
      cbv beta iota. cbn [negb].
      apply implM_prefix'.
      eapply (us5 _ (ac_sp F) (A + 16) m' FR fc); [lia| lia| lia| intros X; lia|].
      intros HNZ. apply evt_done.
      pose proof (zero_struct8 m' A ZB) as STR.
      eapply (RSTAGE F d (dsl_zalloc_spec_r2.zgrant dG p (16 + 80)) m m' st' (zalloc_siteA_r2.zgrow_c cG A (16 + 80)) LA [(p, A, 16 + 80)] dG
                slot hnv ds1 z1 hn1 rw pv (p, A, 16 + 80) FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | | exact STR | exact FRM ].
      split.
      { exists LBL, errv'.
        split; [unfold P_V_OFF in *; exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
        split; [exact CH'|]. split; [exact SCR'|]. split; [exact HP'|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact LR'|].
        split; [unfold allocinj_cells in *; cbn; exact ALLOCINJ'|]. split; [exact SO'|].
        split; [exact PAY'|]. split; [exact CFG'|]. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
        split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|]. split; [exact MI'|]. split; [exact ST'|]. exact AUX'. }
      split; [apply dinv_zgrant8; [exact DI| lia| exact WF']|].
      split; [exact (mf_zgrant8 d dG p (16 + 80) MF ltac:(lia))|].
      split; [exact SLT|]. split; [exact NTH|]. split; [exact PWSL|]. split; [exact USED|]. split; [exact RWR|].
      split; [left; reflexivity|]. split; [reflexivity|]. split; [exact BD'|]. exact PRA'.
    - (* ===== refused: DSL_SKIP, the exit ===== *)
      destruct BR as (-> & -> & V' & CH' & SCR' & HP' & LR').
      cbv beta iota. cbn [negb].
      assert (AF : arm_frame d dG) by (eapply (ArmKitP.mf_arm_frame 6); [exact MF| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (MC' : MemInvPc librep hp F dG st' m' cG).
      { exists LA, LBL, errv'.
        split; [exact V'|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND'|]. split; [exact CH'|]. split; [exact SCR'|].
        split; [exact HP'|]. split; [exact LR'|]. split; [exact ALLOCINJ'|]. split; [exact SO'|]. split; [exact PAY'|]. split; [exact CFG'|].
        split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|].
        split; [exact MI'|]. split; [exact ST'|]. exact AUX'. }
      apply implM_prefix'.
      eapply (us5 _ (ac_sp F) 0 m' FR fc); [lia| lia| lia| | intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (u8_exit librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 F d dG m m' st' cG DSL_SKIP FR fc);
        [ exact AOK | exact NOK | exact NLE | exact NSK | unfold DSL_SKIP; lia | exact MC'
        | exact (a8_bands_pscratch F m' hnv BD') | exact PRA' | exact DI | exact AF | exact FRM ].
  Qed.
End U8Grant.
