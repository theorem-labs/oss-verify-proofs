(*                      (api r2          UBSAN, pin                     , lps         ): THE HEAD of r2 UBSan arm 8
   [def_header] at the arm_stmtP shape: hn := 0 at SPF+264, want_def(V, &hn) (du/want_def_site_stmtO_r2), the model's
   "want_def keeps d_nbits" joined by BudLift.implM_tall_and (PA_wdnbO.KN_want_def), then
   - NULL stream: DSL_SKIP, the exit (U_A08_core.u8_exit);
   - a live K_DEF stream: the body premise [a8_body_stmt] (11-15 P_dhdrO_r.v dhdr_ways' statement, at the r2 UBSan frame).
                                          dhdr_O (      ), the same steps. Small lemmas copied under their 11-15 names (   ):
   rw_cells_presP_keepO (11-15 D17b/DP/Sp/PA_hnO.v:67), presP_weakenO (11-15 D17b/DP/Sp/PA_fr_lib.v). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep VmCells DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require BudLift ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require PA_wdnbO.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_tail U_A08_seg U_A08_core U_A08_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 D17b/DP/Sp/PA_hnO.v:67 (   ): a cell list above SPF and outside the window survives a presP step *)
Lemma rw_cells_presP_keepO {rc : runConstT} : forall F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
Proof.
  intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.

(** 11-15 D17b/DP/Sp/PA_fr_lib.v presP_weakenO (   ): a smaller window gives the larger one *)
Lemma presP_weakenO {rc : runConstT} : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|]. unfold pclient in *.
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; exact HC].
Qed.

(** any cell list, read as one CB cell of its bytes *)
Lemma rw_cells_as_CB : forall m A cs, rw_cells psegs m A cs -> rw_cells psegs m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros m A cs [[WF B] W]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [apply cells_bytes_length; exact WF| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

Lemma hn264_arm {rc : runConstT} : forall F a, want_def_site_stmtO_r2.hnWinO_r2 F (ac_sp F + 264) a -> winArmP F a.
Proof.
  intros F a H. unfold want_def_site_stmtO_r2.hnWinO_r2, winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia.
Qed.

(** the arm's frame bands while the hn word is live: [SPF, +48), [SPF+64, +96), [SPF+144, +152) as junk, the hn word at
    SPF+264 holding [hnv], the rest of the line band [SPF+272, +504) and the locals [SPF+1152, +1208) as junk
    (11-15 P_dhdrO_site.v:67 a8_bands, at the r2 UBSan offsets) *)
Definition a8_bands {rc : runConstT} (F : actxP) (m : mem) (hnv : Z) : Prop :=
  (exists scr : list byte, rw_cells psegs m (ac_sp F) [CB 48 scr])
  /\ (exists sc2 : list byte, rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
  /\ (exists sc3 : list byte, rw_cells psegs m (ac_sp F + 144) [CB 8 sc3])
  /\ rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]
  /\ (exists h2 : list byte, rw_cells psegs m (ac_sp F + 272) [CB 232 h2])
  /\ (exists loc : list byte, rw_cells psegs m (ac_sp F + 1152) [CB 56 loc]).

Section U8Head.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis tail_generic_r2 : acct_tailK_r2.tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps.

  (** the live-stream body from want_def's return (11-15 P_dhdrO_r.v l.266 dhdr_ways, at the r2 UBSan frame and registers:
      s5 = 8, s3 / s6 / s8 / s9 / s11 the loop's, a0 = the stream word) *)
  Definition a8_body_stmt : Prop :=
    forall (F : actxP) (d dM : DS) (m mM : mem) (st : PState) (cM : vmc)
      (slot : N) (z : zstrm) (ds : deflate_state) (hnv pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x23 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dM st mM cM -> dinv dM -> ArmKitP.mf 6 d dM -> d_nbits dM = 0 ->
    (slot < 16)%N ->
    nthN slot (d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} -> nthN slot (pws cM) 0 = pv ->
    0 <= hnv < 2^64 -> 0 < pv < 2^64 ->
    a8_bands F mM hnv -> presP F (winArmP F) m mM -> frm0 fc ->
    implM psegs ((pre <- a8_preMO slot hnv z ds ;;
                  match pre with
                  | None => OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP
                  | Some (ds1, z1, hn1, rewound) => a8_bodyMO slot hnv ds1 z1 hn1 rewound
                  end) dM) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
               (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS)
               x20 (Z_to_bv 64 8) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) x23 (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END))
               x26 (Z_to_bv 64 1) x28 x29 x30 x31)
          FR (Z_to_bv 64 U8_RET_WD) fc None mM (seg_rom psegs)).

  Lemma a8_bands_pscratch : forall F m hnv, a8_bands F m hnv -> pscratch F m.
  Proof.
    intros F m hnv ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HN & (h2 & SH) & (loc & SL)).
    split; [exists scr; exact S0|]. split; [exists sc2; exact S1|]. split; [exists sc3; exact S2|].
    split; [| exists loc; unfold P_LOCALS_OFF; exact SL].
    assert (J : rw_cells psegs m (ac_sp F + 264) ([C8 (Z_to_bv 64 hnv)] ++ [CB 232 h2])).
    { apply (proj2 (rw_cells_app psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)] [CB 232 h2])). split; [exact HN|].
      cbn [cells_size csize Nat.add]. replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) by lia. exact SH. }
    pose proof (rw_cells_as_CB _ _ _ J) as K. cbn [app cells_size csize Nat.add] in K.
    exists (cells_bytes ([C8 (Z_to_bv 64 hnv)] ++ [CB 232 h2])). unfold P_S_OFF. exact K.
  Qed.

  Theorem u8_core_of_body : a8_body_stmt -> @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 8%N.
  Proof.
    intros BODY. unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (vw_cur _ WF) as CUR.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)).
    unfold P_S_OFF, P_LOCALS_OFF in SB3, SB4.
    (* ---- the model: the accounting split off; the arm's own step is op_def_header, in its named pieces ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 8%N d) with (zstepD 8%N d).
    rewrite Z8. rewrite op_def_header_splitO.
    unfold arm_regsP. rewrite <- U8_ENTRY_arm. unfold wz in *.
    (* ---- the hn word at SPF + 264: the line band as [C8 | CB 232] ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB3 eq_refl) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h0 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SBw.
    (* ==== + 0x164c: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (us0 _ (ac_sp F) _ m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MemInvPc librep hp F d st m1 c).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d st m m1 _ c c);
        [ exact AOK | exact MI | exact BAND1 | exact MU1 | exact WM1
        | unfold wbelow; repeat constructor; unfold P_LOCALS_OFF; cbn; lia
        | exact MI1 | exact ST1 | exact V1 | exact REL | exact WF
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_armA F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
      constructor; [cbn; right; right; left; lia| constructor]. }
    assert (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 48 scr]) by (eapply rw_cells_transport; [exact SB0| exact MU1| exact WM1| cbn; lia]).
    assert (S1_1 : rw_cells psegs m1 (ac_sp F + 64) [CB 32 sc2]) by (eapply rw_cells_transport; [exact SB1| exact MU1| exact WM1| cbn; lia]).
    assert (S2_1 : rw_cells psegs m1 (ac_sp F + 144) [CB 8 sc3]) by (eapply rw_cells_transport; [exact SB2| exact MU1| exact WM1| cbn; lia]).
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (SB4_1 : rw_cells psegs m1 (ac_sp F + 1152) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB4| exact MU1| exact WM1| cbn; lia]).
    (* ==== want_def(V, &hn = SPF + 264): the site, with the model's "d_nbits is kept" joined to its post ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { eapply BudLift.implM_tall_and.
      - pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt in WDs.
        eapply (WDs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
          first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
                | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI
                | (unfold want_def_site_stmtO_r2.ZD_TICKS_P_r2; lia)| lia
                | (right; split; [unfold want_def_site_stmtO_r2.P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac].
      - exact (PA_wdnbO.KN_want_def raw_malloc raw_free ps_so set_so_ps 0 d st NB0). }
    cbv beta. intros w d2 st2 ms2 [PO2 NB2]. cbn [fst snd] in NB2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U8_RET_WD) by (unfold U8_RET_WD; cbn; lia).
    unfold wz in *.
    assert (PR12 : presP F (winArmP F) m1 m2) by (eapply presP_weakenO; [exact (hn264_arm F)| exact PR2]).
    assert (PRA2 : presP F (winArmP F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    Local Ltac kpU X PR :=
      eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
        let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
        intros a Ha Y; unfold want_def_site_stmtO_r2.hnWinO_r2 in Y; destruct Y as [Y|[_ Y]]; try (unfold winVP, P_V_OFF in Y); cbn in Ha; lia].
    assert (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 48 scr]) by kpU S0_1 PR2.
    assert (S1_2 : rw_cells psegs m2 (ac_sp F + 64) [CB 32 sc2]) by kpU S1_1 PR2.
    assert (S2_2 : rw_cells psegs m2 (ac_sp F + 144) [CB 8 sc3]) by kpU S2_1 PR2.
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]) by kpU SH2_1 PR2.
    assert (SB4_2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]) by kpU SB4_1 PR2.
    destruct w as [[[[slot hnv] z] ds]|].
    - (* ===== a live K_DEF slot: the body ===== *)
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). subst hw.
      assert (BD2 : a8_bands F m2 hnv).
      { split; [exists scr; exact S0_2|]. split; [exists sc2; exact S1_2|]. split; [exists sc3; exact S2_2|].
        split; [exact HN2|]. split; [exists h2; exact SH2_2|]. exists loc. exact SB4_2. }
      cbv beta iota.
      eapply (BODY F d d2 m m2 st2 c2 slot z ds hnv pv FR2 fc2);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC2 | exact DI2 | exact MF2 | exact NB2 | exact SLT
        | exact NTH | exact PWSL | exact HNR | exact PVP | exact BD2 | exact PRA2 | exact FRM2 ].
    - (* ===== no stream: DSL_SKIP, the exit with s10 = 2 ===== *)
      subst pv.
      destruct (HNC ltac:(lia)) as (hw & HN2 & _).
      assert (HNW : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (rewrite Z_to_bv_bv_unsigned; exact HN2).
      assert (BD2 : a8_bands F m2 (bv_unsigned hw)).
      { split; [exists scr; exact S0_2|]. split; [exists sc2; exact S1_2|]. split; [exists sc3; exact S2_2|].
        split; [exact HNW|]. split; [exists h2; exact SH2_2|]. exists loc. exact SB4_2. }
      assert (AF2 : arm_frame d d2) by (eapply (ArmKitP.mf_arm_frame 6); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      pose proof MC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & _ & _).
      apply implM_prefix'.
      eapply (us1 _ (ac_sp F) 0 (bv_unsigned hw) m2 FR2 fc2); [lia| lia| lia| exact (zr_word hw)| exact MEMI2| exact HNW| | |].
      + intros _. apply evt_done. cbv beta iota.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (u8_exit librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 F d d2 m m2 st2 c2 DSL_SKIP FR2 fc2);
          [ exact AOK | exact NOK | exact NLE | exact NSK | unfold DSL_SKIP; lia | exact MC2
          | exact (a8_bands_pscratch F m2 (bv_unsigned hw) BD2) | exact PRA2 | exact DI2 | exact AF2 | exact FRM2 ].
      + intros z10 z11 X. exfalso. apply X. reflexivity.
      + intros z11 X. exfalso. apply X. reflexivity.
  Qed.
End U8Head.
