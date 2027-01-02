(*                      (api r2          UBSAN, pin                     , lps         ): the DISPATCH after want_def of r2
   UBSan arm 8 (11-15 P_dhdrO_r.v dhdr_ways): the DEF_USED / gzip test (U_A08_seg.us1), and
   - no reset: the grant stage [a8_grant_stmt] with rewound = 0;
   - DEF_USED and a gzip window: deflateReset (du/deflateReset_siteO_r2,          ; 11-15 ZD2.zd2_reset + the re-file at the
     OLD n), then (U_A08_seg.us2) rc <> 0: DSL_SKIP, the exit (U_A08_core.u8_exit); rc = 0: the dsl_hset call and on to the
     grant with rewound = 1, the premise [a8_hset_stmt] (proved separately from du/hset_siteA_r2).
   Proved here: u8_body_of_parts : a8_grant_stmt -> a8_hset_stmt -> a8_body_stmt. Copied under their 11-15 names (   ):
   nib_allO, wb_nibO (11-15 D17b/DP/Sp/P_dhdrO_r.v l.76, l.80). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep VmCells DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require BudLift ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU.   (* reset_m_init *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2 acct_tailK_r2 deflateReset_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_tail U_A08_seg U_A08_core U_A08_model U_A08_head.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 D17b/DP/Sp/P_dhdrO_r.v l.76 (   ) *)
Lemma nib_allO : forallb (fun b => Bool.eqb (Z.land b 240 <? 80) (b <? 80)) (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute. reflexivity. Qed.

(** 11-15 D17b/DP/Sp/P_dhdrO_r.v l.80 (   ) *)
Lemma wb_nibO : forall h, Z.land h 240 < 80 <-> WB_OF h <= 15.
Proof.
  intros h. unfold WB_OF, WB_BIAS.
  assert (R : 0 <= Z.land h 255 < 256).
  { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound h (2^8) ltac:(lia)) as X.
    change (2^8) with 256 in *. exact X. }
  assert (E : Z.land (Z.land h 255) 240 = Z.land h 240) by (rewrite <- Z.land_assoc; change (Z.land 255 240) with 240; reflexivity).
  rewrite <- E. set (b := Z.land h 255) in *.
  assert (IN : In b (map Z.of_nat (seq 0 256))) by (apply in_map_iff; exists (Z.to_nat b); split; [lia| apply in_seq; lia]).
  pose proof (proj1 (forallb_forall _ _) nib_allO b IN) as X. cbv beta in X. apply eqb_prop in X.
  split; intros H.
  - assert (Y : (Z.land b 240 <? 80) = true) by (apply Z.ltb_lt; exact H). rewrite X in Y. apply Z.ltb_lt in Y. lia.
  - assert (Y : (b <? 80) = true) by (apply Z.ltb_lt; lia). rewrite <- X in Y. apply Z.ltb_lt in Y. exact Y.
Qed.

Section U8Reset.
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
  Hypothesis tail_generic_r2 : acct_tailK_r2.tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2.deflateReset_siteO_r2_stmt librep hp.

  #[local] Abbreviation QACC F d m :=
    (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
       implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
         (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms').

  (** the grant stage: from +0x16b8 with the stream in s7, rewound in s4 (11-15 P_dhdrO_f.v dhdr_body's statement) *)
  Definition a8_grant_stmt : Prop :=
    forall (F : actxP) (d dG : DS) (m mG : mem) (st : PState) (cG : vmc)
      (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hnv hn1 rw pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dG st mG cG -> dinv dG -> ArmKitP.mf 6 d dG -> d_nbits dG = 0 ->
    (slot < 16)%N ->
    nthN slot (d_h dG) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} -> nthN slot (pws cG) 0 = pv ->
    0 <= hnv < 2^64 -> 0 < pv < 2^64 -> (rw = 0 \/ rw = 1) -> (Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15) ->
    a8_bands F mG hnv -> presP F (winArmP F) m mG -> frm0 fc ->
    implM psegs (a8_bodyMO slot hnv ds1 z1 hn1 rw dG) st (QACC F d m)
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
               x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS)
               (Z_to_bv 64 rw) (Z_to_bv 64 8) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 PDSL_STATICS)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) x28 x29 x30 x31)
          FR (Z_to_bv 64 U8_GRANT) fc None mG (seg_rom psegs)).

  (** after a successful deflateReset: the dsl_hset call (V, K_DEF, s, s, hn & ~DEF_USED) and on to the grant with
      rewound = 1; the machine relation is still at the OLD n, the model has re-filed the slot at the new n
      (11-15 P_dhdrO_r.v l.230-262: the slot's n update and dhdr_scan's entry) *)
  Definition a8_hset_stmt : Prop :=
    forall (F : actxP) (d dM : DS) (m m6 : mem) (st : PState) (c : vmc)
      (slot : N) (z' : zstrm) (dsr : deflate_state) (hnv pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x9 x15 x16 x17 x18 x20 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F (def_slot_set dM slot z' dsr hnv) st m6 c -> dinv (def_slot_set dM slot z' dsr hnv) ->
    ArmKitP.mf 6 d dM -> d_nbits dM = 0 ->
    (slot < 16)%N -> nthN slot (pws c) 0 = pv -> (ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE) ->
    0 <= hnv < 2^64 -> 0 < pv < 2^64 ->
    a8_bands F m6 hnv -> presP F (winArmP F) m m6 -> frm0 fc ->
    evt psegs (fun ms' => implM psegs (a8_bodyMO slot hnv dsr z' (Z.land hnv (Z.lnot DEF_USED)) 1
                                         (def_slot_set dM slot z' dsr (Z.land hnv (Z.lnot DEF_USED)))) st (QACC F d m) ms')
      (MS (mkR (Z_to_bv 64 U8_RET_HS) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
               (Z_to_bv 64 (ac_sp F + 504)) (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 pv)
               (Z_to_bv 64 (Z.land hnv (Z.lnot 256))) x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS)
               x20 (Z_to_bv 64 8) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 PDSL_STATICS)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) x28 x29 x30 x31)
          FR (Z_to_bv 64 AddrU.f_dsl_hset) fc None m6 (seg_rom psegs)).

  Lemma mf_def_slot_set : forall (d dM : DS) slot z ds n, ArmKitP.mf 6 d dM -> ArmKitP.mf 6 d (def_slot_set dM slot z ds n).
  Proof.
    intros d dM slot z ds n MF. unfold def_slot_set.
    eapply ArmKitP.mf_mono; [eapply ArmKitP.mf_trans; [exact MF| eapply ArmGrowP.hstore_mf0; exact MF| lia| lia]| lia].
  Qed.

  Theorem u8_body_of_parts : a8_grant_stmt -> a8_hset_stmt ->
    a8_body_stmt (rc:=rc) librep hp.
  Proof.
    intros GRANT HSET. unfold a8_body_stmt.
    intros F d dM m mM st cM slot z ds hnv pv FR fc y1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x23 x26 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK MC DI MF NB SLT NTH PWSL HNR PVP BD PRA FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof BD as (_ & _ & _ & HN & _ & _).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    apply implM_prefix'.
    eapply (us1 _ (ac_sp F) pv hnv mM FR fc); [lia| lia| lia| exact HNR| exact MEMI| exact HN| | |].
    - (* the stream word of a live slot is not NULL *)
      intros PZ. exfalso. clear - PZ PVP. lia.
    - (* ===== no reset: the grant with rewound = 0 over the model's own state ===== *)
      intros z10 z11 _ NRS.
      assert (CF : (negb (Z.land hnv DEF_USED =? 0) && (15 <? WB_OF hnv))%bool = false).
      { apply andb_false_iff. destruct NRS as [U|W]; [left; apply negb_false_iff; apply Z.eqb_eq; exact U|].
        right. apply Z.ltb_ge. apply wb_nibO. exact W. }
      apply evt_done. unfold a8_preMO. rewrite CF.
      apply PSpMD.implMD_ret_bind. cbv beta iota.
      eapply (GRANT F d dM m mM st cM slot z ds hnv hnv 0 pv FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC | exact DI | exact MF | exact NB | exact SLT
        | exact NTH | exact PWSL | exact HNR | exact PVP | left; reflexivity
        | destruct NRS as [U|W]; [left; exact U| right; apply wb_nibO; exact W]
        | exact BD | exact PRA | exact FRM ].
    - (* ===== DEF_USED and a gzip window: deflateReset ===== *)
      intros z11 _ U1 W1.
      assert (CT : (negb (Z.land hnv DEF_USED =? 0) && (15 <? WB_OF hnv))%bool = true).
      { apply andb_true_iff. split; [apply negb_true_iff; apply Z.eqb_neq; exact U1|]. apply Z.ltb_lt.
        destruct (Z_le_gt_dec (WB_OF hnv) 15) as [L|G]; [apply wb_nibO in L; clear - L W1; lia| clear - G; lia]. }
      destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
      rewrite <- PWSL.
      eapply evt_cut.
      { pose proof deflateReset_siteO_r2 as DR. unfold deflateReset_siteO_r2.deflateReset_siteO_r2_stmt in DR.
        eapply (DR F dM st mM cM slot z ds hnv);
          [ exact AOK | exact MC | exact DI | exact SLT | exact NTH | vm_compute; reflexivity
          | exact FRM ]. }
      intros ms6 PO6. unfold deflateReset_siteO_r2.dreset_postO in PO6. rewrite ER in PO6. cbv beta iota in PO6.
      destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR & MC6 & DI6 & PR6).
      rewrite PWSL. rewrite (ret_pc_even U8_RET_RS) by (unfold U8_RET_RS; cbn; lia).
      assert (BD6 : a8_bands F m6 hnv).
      { destruct BD as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SL)).
        Local Ltac kpV X PR := eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
          let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
          intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; lia].
        split; [exists scr; kpV S0 PR6|]. split; [exists sc2; kpV S1 PR6|]. split; [exists sc3; kpV S2 PR6|].
        split; [kpV HNb PR6|]. split; [exists h2; kpV SH PR6|]. exists loc. kpV SL PR6. }
      pose proof BD6 as (_ & _ & _ & HN6 & _ & _).
      assert (PRA6 : presP F (winArmP F) m m6).
      { eapply presP_trans; [exact PRA| eapply presP_weakenO; [| exact PR6]].
        intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
      pose proof MC6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & _ & _).
      eapply (us2 _ (ac_sp F) (zr_rc zr) hnv m6 FR fc6); [lia| lia| exact RCR| exact HNR| exact MEMI6| exact HN6| |].
      + (* ===== rc <> 0: the model re-files the slot at the OLD n ; DSL_SKIP ; the exit with s10 = 2 ===== *)
        intros RCN.
        assert (RCF : (zr_rc zr =? Z_OK) = false) by (apply Z.eqb_neq; exact RCN).
        assert (AF6 : arm_frame d (def_slot_set dM slot (zr_strm zr) dsr hnv)).
        { eapply (ArmKitP.mf_arm_frame 6); [exact (mf_def_slot_set d dM slot (zr_strm zr) dsr hnv MF)| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
        apply evt_done. unfold a8_preMO. rewrite CT, ER. cbv beta iota zeta. rewrite RCF.
        eapply implMD_bind with (Q1 := fun r s' ms' => r = (@None (deflate_state * zstrm * Z * Z), def_slot_set dM slot (zr_strm zr) dsr hnv)
                                                     /\ s' = st /\ ms' = _).
        { unfold hstore. apply PSpMD.implMD_modify_bind. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
        intros a d' s' ms' (E1 & -> & ->). inversion E1; subst a d'. cbv beta iota.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (u8_exit librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 F d (def_slot_set dM slot (zr_strm zr) dsr hnv)
                  m m6 st cM DSL_SKIP FR fc6);
          [ exact AOK | exact NOK | exact NLE | exact NSK | unfold DSL_SKIP; lia | exact MC6
          | exact (a8_bands_pscratch F m6 hnv BD6) | exact PRA6 | exact DI6 | exact AF6 | exact FRM6 ].
      + (* ===== rc = 0: the model re-files the slot at the new n ; the dsl_hset call and the grant ===== *)
        intros RCZ.
        assert (RCT : (zr_rc zr =? Z_OK) = true) by (apply Z.eqb_eq; exact RCZ).
        assert (INIT : ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
        { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as X. rewrite ER in X. cbn [fst snd] in X. exact (X RCZ). }
        eapply evt_cut.
        { eapply (HSET F d dM m m6 st cM slot (zr_strm zr) dsr hnv pv FR fc6);
            [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC6 | exact DI6 | exact MF | exact NB | exact SLT
            | exact PWSL | exact INIT | exact HNR | exact PVP | exact BD6 | exact PRA6 | exact FRM6 ]. }
        intros ms' K. apply evt_done. unfold a8_preMO. rewrite CT, ER. cbv beta iota zeta. rewrite RCT.
        eapply implMD_bind with (Q1 := fun r s' ms'' => r = (Some (dsr, zr_strm zr, Z.land hnv (Z.lnot DEF_USED), 1),
                                                          def_slot_set dM slot (zr_strm zr) dsr (Z.land hnv (Z.lnot DEF_USED)))
                                                     /\ s' = st /\ ms'' = ms').
        { unfold hstore. apply PSpMD.implMD_modify_bind. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
        intros a d' s' ms'' (E1 & -> & ->). inversion E1; subst a d'. cbv beta iota. exact K.
  Qed.
End U8Reset.
