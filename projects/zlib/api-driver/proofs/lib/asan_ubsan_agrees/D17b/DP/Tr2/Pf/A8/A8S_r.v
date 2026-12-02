(*                       r2 PLAIN ARM 8, STAGE R, THE DISPATCH AFTER want_def AND THE DEF_USED / gzip RESET,                
   11-15 text D17b/DP/Sp/P_dhdrO_r.v (dhdr_scan l.162, dhdr_ways l.266;       ). From target_run+0xf40 (back from want_def
   with the stream word in a0) to the arm's post:
     the dispatch (A8M_head.dh_s1): no reset (DEF_USED clear, or a window below 16): the body with rw = 0;
     the reset: deflateReset(pv) by the shared site deflateReset_siteO_r2 (r2 form of ZD2's zd2_reset + the re-file at the
       OLD n, 11-15 l.322-357), then (A8M_head.dh_s2) rc <> 0: DSL_SKIP, the exit; rc = 0: the K_DEF scan (A8M_scan.hsetP_f94,
       A8_hrel.hsetP_rel, LibRepDef_r2.LR_DEF_HN_CLEAR for the n re-file, the c-keeping re-pack minvc_reframe_h), then the
       body with rw = 1.
   SECTION HYPOTHESES (11-15 sources):
     LR_FRAME, LR_VM, LR_HP_NONE   arm_machP fields lr_frame, lr_vm, lr_hp_none (   ) <- P_dhdrO_r.v l.101-111 (librepP laws;
                                   LR_HP_NONE replaces the concrete hpP's "None <-> 0", l.209 (lux_slot_rep) and l.213)
     acct_post_generic_r2          sites/acct_post_r2.v      <- P_dhdrO_x.v l.79 (acct_from_tailK)
     deflateReset_siteO_r2         sites/deflateReset_siteO_r2.v <- l.113 ZD2 (zd2_reset) + PA_refileOG.refile_def_out0G l.352
     LR_DEF_HN_CLEAR, LR_WORDS_APART  sites/LibRepDef_r2.v  <- P_dprimeO_rs.lrx_set_n9 (l.231), LibRepP.lux_words_apart (l.207)
     minvc_reframe_h_r2            sites/minvc_reframe_h_r2.v <- A_sitesHP.minvc_reframe_h (l.239)
   Stage F (dhdr_body) is the Section hypothesis STAGE_F : A8_defs.dhdr_body_stmt, proved by A8S_f.dhdr_body_proof; the top
   (P_A08_proof) passes that proof. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO A_sitesHP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 note_siteG_r2 deflateReset_siteO_r2
     LibRepDef_r2 minvc_reframe_h_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8_pure A8_hrel A8M_head A8M_scan A8_model A8_defs A8S_x.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** (11-15 P_dhdrO_r.v l.76-93) the machine's window test against the model's *)
Lemma nib_allO : forallb (fun b => Bool.eqb (Z.land b 240 <? 80) (b <? 80)) (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute. reflexivity. Qed.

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

(** (the instance of 11-15 ZArmsDef2.land_lnot_u64 used here) the DEF_USED-cleared n is a 64-bit word *)
Lemma land_m257_range : forall h, 0 <= h < 2^64 -> 0 <= Z.land h (-257) < 2^64.
Proof.
  intros h H. split; [apply Z.land_nonneg; lia|].
  assert (E : Z.land (Z.land h (-257)) (Z.ones 64) = Z.land h (-257)).
  { rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
    rewrite (Z.land_ones h 64) by lia. rewrite Z.mod_small by lia. reflexivity. }
  rewrite <- E. rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

Lemma lnot_def_used : Z.lnot DEF_USED = -257.
Proof. reflexivity. Qed.

Section Arm8R.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  (** stage F, the stage this one continues into (A8_defs.dhdr_body_stmt; proved by A8S_f.dhdr_body_proof, discharged in the top) *)
  Hypothesis STAGE_F : dhdr_body_stmt librep hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (* ------------------------------------------------------------------- *)
  (** *** the K_DEF scan after a reset that gave Z_OK                     *)
  (* ------------------------------------------------------------------- *)
  (** + 0xf94: the scan stores n = hn & ~DEF_USED into the K_DEF slot that holds the stream's word; then the body with
      rw = 1. The invariant came re-filed for the reset stream at the OLD n; the model's state is already at the new n. *)
  Lemma dhdr_scan : forall (F : actxP) (d dM : DS) (m m6 : mem) (st : PState) (c5 : vmc)
      (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hnv pv : Z) (FR6 : bvmap 5 word) (fc6 : bv 32)
      (y1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x24 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MINVC F (def_slot_set dM slot z1 ds1 hnv) st m6 c5 ->
    dinv dM -> mf 6 d dM -> d_nbits dM = 0 ->
    (slot < 16)%N -> nthN slot (pws c5) 0 = pv ->
    0 <= hnv < 2^64 -> 0 < pv < 2^64 ->
    (ds_status ds1 = INIT_STATE \/ ds_status ds1 = GZIP_STATE) ->
    a8_bands F m6 hnv -> presP F (winArmP F) m m6 -> frm0 fc6 ->
    implM psegs (a8_bodyMO slot hnv ds1 z1 (Z.land hnv (Z.lnot DEF_USED)) 1 (def_slot_set dM slot z1 ds1 (Z.land hnv (Z.lnot DEF_USED)))) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
               (Z_to_bv 64 (Z.land hnv (-257))) (Z_to_bv 64 (ac_sp F + 728)) (Z_to_bv 64 16) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               (Z_to_bv 64 pv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) x24
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 2) x28 x29 x30 x31)
          FR6 (Z_to_bv 64 P8_LOOP) fc6 None m6 (seg_rom psegs)).
  Proof using LR_FRAME LR_VM LR_HP_NONE LR_DEF_HN_CLEAR LR_WORDS_APART minvc_reframe_h_r2 STAGE_F.
    intros F d dM m m6 st c5 slot z1 ds1 hnv pv FR6 fc6
           y1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x24 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK MC5a DIM MFM NB0 SLT PWSL HNR PVP PST BD PRA6 FRM6.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (e1 := {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hnv |}) in *.
    set (d5a := def_slot_set dM slot z1 ds1 hnv) in *.
    set (n' := Z.land hnv (-257)) in *.
    set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := n' |}).
    set (Dh := def_slot_set dM slot z1 ds1 (Z.land hnv (Z.lnot DEF_USED))).
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof PWSL as PWSLn. rewrite nthN_nth in PWSLn.
    assert (NR : 0 <= n' < 2^64) by exact (land_m257_range hnv HNR).
    assert (H16 : length (d_h dM) = 16%nat) by exact (vw_h_len _ (di_wf _ DIM)).
    assert (DIh : dinv Dh) by (subst Dh; unfold def_slot_set; apply hstore_dinv; [exact DIM| reflexivity| unfold K_DEF; lia| rewrite lnot_def_used; exact NR]).
    pose proof MC5a as (LA5 & LBL5 & errv5 & V5 & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
    pose proof (u8_pre_ofA hp F d5a st m6 c5 LA5 LBL5 AOK V5 REL5 WF5 CH5 HP5 IB15 IB25 IB35) as (WFC5 & _ & _ & _).
    assert (NTHN5a : nthN slot (d_h d5a) h_empty = e1) by (subst d5a; unfold def_slot_set; rewrite d_h_sd_h; apply nthN_set_nthN_same; rewrite H16; exact SLT').
    assert (NTH5a : nth (N.to_nat slot) (d_h d5a) h_empty = e1) by (rewrite <- nthN_nth; exact NTHN5a).
    pose proof REL5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR5 & _).
    assert (H16a : length (d_h d5a) = 16%nat) by (subst d5a; unfold def_slot_set; rewrite d_h_sd_h, length_set_nthN; exact H16).
    (* the slot's own pointer cell is what hp says of its payload (V's relation) *)
    assert (HPS : hp (h_p e1) pv).
    { pose proof (hs_rel_nth hp _ _ (N.to_nat slot) h_empty (0, 0, 0) HSR5 ltac:(rewrite H16a; lia)) as R.
      rewrite NTH5a in R. rewrite pws_nthP in PWSLn.
      destruct (nth (N.to_nat slot) (mv_h c5) (0, 0, 0)) as [[ks ps0] ns] eqn:EC. cbn in R, PWSLn. destruct R as (_ & R2 & _).
      rewrite <- PWSLn. exact R2. }
    (* the relation step first (A8_hrel.hsetP_rel): no earlier K_DEF slot holds the word pv *)
    assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5a) h_empty) = h_kind e2 -> nthN j (pws c5) 0 <> pv).
    { intros j Hj Ek.
      destruct (h_p (nthN j (d_h d5a) h_empty)) as [oj|] eqn:EPJ.
      - rewrite <- PWSL. apply (LR_WORDS_APART m6 d5a (pws c5) LA5 LBL5 j slot LR5 ltac:(lia) SLT ltac:(lia)).
        + rewrite EPJ. discriminate.
        + rewrite NTHN5a. discriminate.
      - pose proof (hs_rel_nth hp _ _ (N.to_nat j) h_empty (0, 0, 0) HSR5 ltac:(rewrite H16a; lia)) as R.
        rewrite nthN_nth in EPJ. rewrite nthN_nth, pws_nthP.
        destruct (nth (N.to_nat j) (mv_h c5) (0, 0, 0)) as [[kj pj] nj] eqn:EC. cbn in R |- *. rewrite EPJ in R. destruct R as (_ & R2 & _).
        apply LR_HP_NONE in R2. lia. }
    destruct (hsetP_rel hp (ac_pay F) (ac_cfg F) d5a c5 slot e2 pv n' REL5 WF5 WFC5 SLT
                PWSL ltac:(rewrite NTHN5a; reflexivity) FIRST
                ltac:(reflexivity) ltac:(subst e2; cbn; exact HPS) ltac:(lia) ltac:(exact NR)
                ltac:(subst e2; cbn; unfold K_DEF; lia)) as (EH & REL6 & WFC6 & PWS6).
    change (h_kind e2) with 3 in EH, REL6, WFC6, PWS6.
    (* ==== + 0xf94: the inlined K_DEF copy (A8M_scan.hsetP_f94), to the grant ==== *)
    apply implM_prefix'.
    replace (ac_sp F + 728) with (ac_sp F + 520 + 208) by lia.
    eapply (hsetP_f94 _ (ac_sp F + 520) c5 pv n' m6 FR6 fc6);
      [ exact V5 | exact WFC5 | exact MEMI5 | lia | exact NR | lia | unfold VSIZE; clear -AAB AB47 CE; unfold P_TR_FRAME in *; lia | ].
    intros y11' y12' y13' y14' m7 MU7 WM7 MI7 V7. rewrite EH in V7.
    set (c7 := hset_cP c5 slot 3 pv n') in *.
    assert (ED : sd_h d5a (set_nthN slot (d_h d5a) e2) = Dh).
    { subst Dh d5a e2 n'. unfold def_slot_set. rewrite d_h_sd_h, sd_h_sd_h, set_nthN_twice. rewrite lnot_def_used. reflexivity. }
    rewrite ED in REL6.
    (* ---- the invariant at m7 for Dh (n re-filed at the same word) ---- *)
    assert (LRXh : librep m6 Dh (pws c7) LA5 LBL5).
    { pose proof (LR_DEF_HN_CLEAR m6 d5a (pws c5) LA5 LBL5 slot z1 ds1 hnv LR5 SLT NTHN5a HNR PST) as X.
      replace (def_slot_set d5a slot z1 ds1 (Z.land hnv (Z.lnot DEF_USED))) with Dh in X
        by (rewrite <- ED; reflexivity).
      replace (pws c7) with (pws c5) by (symmetry; exact PWS6). exact X. }
    assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST5| exact MU7| exact WM7| cbn; lia]).
    assert (BAND7 : PCONSTS_any F m7) by (eapply pconsts_transport; [exact BAND5| exact MU7| exact WM7| cbn; unfold P_BAND_OFF; lia| cbn; unfold P_PRIME_OFF; lia]).
    assert (MC7 : MINVC F Dh st m7 c7).
    { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d5a Dh st m6 m7 _ c5 c7 LA5 LBL5 errv5);
        [ exact V5 | exact REL5 | exact WF5 | exact CH5 | exact SCR5 | exact HP5 | exact LRXh | exact AEF5 | exact SO5 | exact PAY5 | exact CFG5
        | exact IB15 | exact IB25 | exact IB35 | exact ERR5 | exact UP5 | exact UR5 | exact AUX5 | exact AOK | exact BAND7 | exact MU7 | exact WM7
        | repeat constructor; cbn; unfold P_LOCALS_OFF; lia
        | exact MI7 | exact ST7 | exact V7 | exact REL6 | exact (di_wf _ DIh)
        | subst c7; unfold hset_cP; vmcbn; reflexivity
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    assert (PR67 : presP F (winArmP F) m6 m7).
    { eapply (presP_storeO F st (LA5 ++ LBL5) m6 m7 (winArmP F) (ac_sp F + 520 + 192) (ac_sp F + 520 + 576)); [exact HP5| exact AOK| lia| exact MU7| exact WM7|].
      intros a Ha. unfold winArmP, P_S_OFF, P_SAVES_OFF. right; right. lia. }
    assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_trans; [exact PRA6| exact PR67]).
    assert (BD7 : a8_bands F m7 hnv) by exact (a8_bands_hsetO F m6 m7 hnv AOK BD MU7 WM7).
    (* ==== + 0x3278: the body over the model's state Dh, rw = 1 ==== *)
    apply evt_done.
    eapply (STAGE_F F d Dh m m7 st c7 slot hnv ds1 z1 (Z.land hnv (Z.lnot DEF_USED)) 1 pv FR6 fc6);
      [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC7 | exact DIh
      | exact (mf_trans 6 0 _ _ _ MFM (hstore_mf0 6 d dM _ MFM) ltac:(lia) ltac:(lia)) | exact NB0 | exact SLT
      | subst Dh; unfold def_slot_set; rewrite d_h_sd_h; apply nthN_set_nthN_same; rewrite H16; exact SLT'
      | replace (pws c7) with (pws c5) by (symmetry; exact PWS6); exact PWSL
      | left; unfold DEF_USED; rewrite <- Z.land_assoc; change (Z.land (Z.lnot 256) 256) with 0; apply Z.land_0_r
      | lia | exact BD7 | exact PRA7 | exact FRM6 ].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the dispatch after want_def and the reset                       *)
  (* ------------------------------------------------------------------- *)
  Lemma dhdr_ways : dhdr_ways_stmt librep hp.
  Proof using LR_FRAME LR_VM LR_HP_NONE acct_post_generic_r2 deflateReset_siteO_r2 LR_DEF_HN_CLEAR LR_WORDS_APART minvc_reframe_h_r2 STAGE_F.
    unfold dhdr_ways_stmt.
    intros F d dM m mM st cM slot z ds hnv pv FR fc
           y1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x24 x27 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK MC5 DIM MFM NB0 SLT NTH PWSL HNR PVP BD PRA5 FRM5.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (H16 : length (d_h dM) = 16%nat) by exact (vw_h_len _ (di_wf _ DIM)).
    pose proof MC5 as (LA5 & LBL5 & errv5 & V5 & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
    pose proof BD as (_ & _ & HN5 & _ & _).
    (* ==== + 0xf40: the NULL test, the DEF_USED bit, the window nibble ==== *)
    apply implM_prefix'.
    eapply (dh_s1 _ (ac_sp F) pv hnv mM FR fc); [lia| lia| lia| exact HNR| exact MEMI5| exact HN5| | |].
    - (* the stream word of a live slot is not NULL *)
      intros PZ. exfalso. clear - PZ PVP. lia.
    - (* ===== no reset: the body with rw = 0 over the model's own state ===== *)
      intros z10 z11 _ NRS.
      assert (CF : (negb (Z.land hnv DEF_USED =? 0) && (15 <? WB_OF hnv))%bool = false).
      { apply andb_false_iff. destruct NRS as [U|W]; [left; apply negb_false_iff; apply Z.eqb_eq; exact U|].
        right. apply Z.ltb_ge. apply wb_nibO. exact W. }
      apply evt_done. unfold a8_preMO. rewrite CF.
      eapply (implMD_run_bind _ (fun d0 : DS => (Some (ds, z, hnv, 0), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd]. cbv beta iota.
      eapply (STAGE_F F d dM m mM st cM slot hnv ds z hnv 0 pv FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC5 | exact DIM | exact MFM | exact NB0 | exact SLT
        | exact NTH | exact PWSL
        | destruct NRS as [U|W]; [left; exact U| right; apply wb_nibO; exact W]
        | lia | exact BD | exact PRA5 | exact FRM5 ].
    - (* ===== DEF_USED and a gzip window: deflateReset ===== *)
      intros z11 _ U1 W1.
      assert (CT : (negb (Z.land hnv DEF_USED =? 0) && (15 <? WB_OF hnv))%bool = true).
      { apply andb_true_iff. split; [apply negb_true_iff; apply Z.eqb_neq; exact U1|]. apply Z.ltb_lt.
        destruct (Z_le_gt_dec (WB_OF hnv) 15) as [L|G]; [apply wb_nibO in L; clear - L W1; lia| clear - G; lia]. }
      destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
      eapply evt_cut.
      { pose proof (deflateReset_siteO_r2 F dM st mM cM slot z ds hnv
                  (Z_to_bv 64 P8_RET_RS) x5 x6 x7 x8 x9 z11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8) (Z_to_bv 64 pv) (Z_to_bv 64 1)
                  (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 0) (Z_to_bv 64 P_FNV_BASIS)
                  (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 2) x28 x29 x30 x31 FR fc
                  AOK MC5 DIM SLT NTH ltac:(vm_compute; reflexivity) FRM5) as SITE.
        rewrite PWSL in SITE. unfold wz, P_DEFLATERESET_r2 in SITE. exact SITE. }
      intros ms6 PO6. unfold dreset_postO in PO6. rewrite ER in PO6. cbv beta iota in PO6.
      destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR & MC6 & DI6 & PR56).
      rewrite (ret_pc_even P8_RET_RS) by (unfold P8_RET_RS; cbn; lia).
      assert (INIT : zr_rc zr = Z_OK -> ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
      { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as X. rewrite ER in X. cbn [fst snd] in X. exact X. }
      assert (BD6 : a8_bands F m6 hnv) by exact (a8_bands_keepVO F mM m6 hnv AOK BD PR56).
      pose proof BD6 as (_ & _ & HN6 & _ & _).
      pose proof MC6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & _ & _).
      assert (PRA6 : presP F (winArmP F) m m6).
      { eapply presP_trans; [exact PRA5|]. eapply presP_weakenO; [| exact PR56].
        intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right; right. lia. }
      (* ==== + 0xf7c: rc <> 0 -> the landing | the K_DEF scan ==== *)
      eapply (dh_s2 _ (ac_sp F) (zr_rc zr) hnv m6 FR fc6); [lia| lia| exact RCR| exact HNR| exact MEMI6| exact HN6| |].
      + (* ===== rc <> 0: the model's hstore keeps the OLD n ; DSL_SKIP ; the exit with s11 = 2 ===== *)
        intros RCN.
        assert (RCF : (zr_rc zr =? Z_OK) = false) by (apply Z.eqb_neq; exact RCN).
        assert (AF6 : arm_frame d (def_slot_set dM slot (zr_strm zr) dsr hnv)).
        { eapply (mf_arm_frame 6); [| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
          exact (mf_trans 6 0 _ _ _ MFM (hstore_mf0 6 d dM _ MFM) ltac:(lia) ltac:(lia)). }
        apply evt_done. unfold a8_preMO. rewrite CT, ER. cbv beta iota zeta. rewrite RCF.
        eapply (implMD_run_bind _ (fun d0 : DS => (@None (deflate_state * zstrm * Z * Z), def_slot_set d0 slot (zr_strm zr) dsr hnv)));
          [intros st0; reflexivity|]. cbv beta. cbn [fst snd]. cbv beta iota.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (dhdr_exit librep hp LR_FRAME LR_VM acct_post_generic_r2 F d (def_slot_set dM slot (zr_strm zr) dsr hnv) m m6 st cM DSL_SKIP FR fc6);
          [ exact AOK | exact NOK | exact NLE | exact NSK | unfold DSL_SKIP; lia | exact MC6 | exact (a8_bands_pscratchO F m6 hnv BD6)
          | exact PRA6 | exact DI6 | exact AF6 | exact FRM6 ].
      + (* ===== rc = 0: the model files the slot at the new n ; the K_DEF scan stage ===== *)
        intros RCZ.
        assert (RCT : (zr_rc zr =? Z_OK) = true) by (apply Z.eqb_eq; exact RCZ).
        apply evt_done. unfold a8_preMO. rewrite CT, ER. cbv beta iota zeta. rewrite RCT.
        eapply (implMD_run_bind _ (fun d0 : DS => (Some (dsr, zr_strm zr, Z.land hnv (Z.lnot DEF_USED), 1),
                                                   def_slot_set d0 slot (zr_strm zr) dsr (Z.land hnv (Z.lnot DEF_USED)))));
          [intros st0; reflexivity|]. cbv beta. cbn [fst snd]. cbv beta iota.
        eapply (dhdr_scan F d dM m m6 st cM slot (zr_strm zr) dsr hnv pv FR fc6);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC6 | exact DIM | exact MFM | exact NB0 | exact SLT | exact PWSL
          | exact HNR | exact PVP | exact (INIT RCZ) | exact BD6 | exact PRA6 | exact FRM6 ].
  Qed.
End Arm8R.
