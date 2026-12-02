(*                       STAGE RS of arm 9 (def_prime) on the r2 plain pin,                                             (      ):
   after a Z_OK deflateReset, the inlined K_DEF scan (target_run+0x1c2c, P_A09_walk.p9_hset) stores n = hn & ~DEF_USED in the
   slot holding the stream's word, then the join and stage P.
   With librep free (R7) the 11-15 lrx_set_n9 (LibRepP.lu_same / lux_* / A_deffU.dho_set_n) is the shared fact
   LibRepDef_r2.LR_DEF_HN_CLEAR, and the scan's "no earlier slot holds the word" (LibRepP.lux_words_apart / lux_slot_rep) is
   LibRepDef_r2.LR_WORDS_APART with the arm_machP field lr_kinds (     LR_KINDS); hp (Some o) pv is the field lr_hp_some
   (LR_HP_SOME). The V re-frame is      's A_sitesHP.minvc_reframe_h, the relation step      's H_hsetP.hsetP_rel, dinv of the
   new state ArmGrowP.hstore_dinv (     ); ZArmsDef2.land_lnot_u64 (image-free, requested from        for      ;    ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ArmGrowP ZArmsDef2.   (* ZArmsDef2: requested from       ,        *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_fr_lib PA_lib A_sitesHP H_hsetP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 note_siteG_r2 LibRepDef_r2
     deflatePrime_siteO_r2 deflatePending_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A09_walk P_A09_lib P_A09_x P_A09_n P_A09_fr P_A09_p.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma def_slot_set_twice : forall (d : DS) slot z ds n z' ds' n',
  def_slot_set (def_slot_set d slot z ds n) slot z' ds' n' = def_slot_set d slot z' ds' n'.
Proof. intros. unfold def_slot_set. rewrite A_sitesHP.d_h_sd_h, A_sitesHP.sd_h_sd_h, A_sitesHP.set_nthN_twice. reflexivity. Qed.

Section Arm9RS.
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
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.

  (** + 0x1c2c: the K_DEF scan stores n = hn & ~DEF_USED, the join, then the deflatePrime stage *)
  Lemma dprime_scan_r2 : forall (F : actxP) (d dM : DS) (m m6 : mem) (st : PState) (c5 : vmc)
      (slot : N) (z1 : zstrm) (ds1 ds2 : deflate_state) (hnv pv bits b1 b2 prc prc2 pend2 pb2 : Z)
      (scr hnw hl lm : list byte) (jp jb : word) (FR6 : bvmap 5 word) (fc6 : bv 32)
      (y1 x5 x6 x7 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> pk_cfg (ac_k F) = ac_cfg F ->
    arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F (def_slot_set dM slot z1 ds1 hnv) st m6 c5 ->
    dinv dM -> mf 6 d dM ->
    (slot < 16)%N -> nthN slot (pws c5) 0 = pv ->
    0 <= hnv < 2^64 -> 0 < pv < 2^64 -> 0 <= bits < 18 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    ds_pending ds1 = 0 -> (ds_status ds1 = INIT_STATE \/ ds_status ds1 = GZIP_STATE) ->
    Api14.deflatePrime14_m ds1 bits (b1 + 256 * b2) = (ds2, prc) ->
    DeflateApi2.deflatePending14_m ds2 = (prc2, pend2, pb2) ->
    rw_cells psegs m6 (ac_sp F) [CB 80 scr] -> rw_cells psegs m6 (ac_sp F + P_HN_OFF) [CB 8 hnw] ->
    rw_cells psegs m6 (ac_sp F + P_S_OFF) [CB 240 hl] ->
    rw_cells psegs m6 (ac_sp F + 1168) [C4 jp] -> rw_cells psegs m6 (ac_sp F + 1172) [CB 48 lm] ->
    rw_cells psegs m6 (ac_sp F + 1220) [C4 jb] ->
    presP F (winArmP F) m m6 -> frm0 fc6 ->
    implM psegs ((ZArmsGen.hstore slot K_DEF (ZO_def z1 ds2) (Z.land hnv (Z.lnot DEF_USED)) ;;;
                  znote ps_so set_so_ps (dprime_line9 bits (b1 + 256 * b2) prc pend2 pb2) ;;; ret (rc_okZ prc)) dM) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 9%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 9%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 bits)
               (Z_to_bv 64 (Z.land hnv (-257))) (Z_to_bv 64 (ac_sp F + 728)) (Z_to_bv 64 16) x13 x14 x15 x16 x17
               (Z_to_bv 64 b1) (Z_to_bv 64 (256 * b2))
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 9) x27 x28 x29 x30 x31)
          FR6 (Z_to_bv 64 P9_HS_LOOP) fc6 None m6 (seg_rom psegs)).
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2 deflatePrime_siteO_r2
              deflatePending_siteO_r2 LR_DEF_HN_CLEAR LR_WORDS_APART.
    intros F d dM m m6 st c5 slot z1 ds1 ds2 hnv pv bits b1 b2 prc prc2 pend2 pb2 scr hnw hl lm jp jb FR6 fc6
           y1 x5 x6 x7 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31
           AOK PKC ROOM NOK NLE NSK MC5a DIM MFM SLT PWSL HNR PVP BTR B1R B2R PND PST EPR EPD2 S0 HN SH L0 LM L3 PRA6 FRM6.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC'). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. unfold P_HN_OFF, P_S_OFF in *.
    assert (EN2 : Z.land hnv (Z.lnot DEF_USED) = Z.land hnv (-257)) by reflexivity.
    rewrite EN2.
    set (n2 := Z.land hnv (-257)) in *.
    set (e1 := {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hnv |}).
    set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := n2 |}).
    set (d5a := def_slot_set dM slot z1 ds1 hnv) in *.
    set (Dh := def_slot_set dM slot z1 ds1 n2).
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NR : 0 <= n2 < 2^64) by (subst n2; rewrite <- EN2; apply ZArmsDef2.land_lnot_u64; [exact HNR| unfold DEF_USED; lia]).
    assert (H16 : length (d_h dM) = 16%nat) by exact (vw_h_len _ (di_wf _ DIM)).
    assert (DIh : dinv Dh) by (subst Dh; unfold def_slot_set; apply ArmGrowP.hstore_dinv; [exact DIM| reflexivity| unfold K_DEF; lia| exact NR]).
    pose proof MC5a as (LA5 & LBL5 & errv5 & V5 & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
    pose proof (PA_lib.u8_pre_ofA hp F d5a st m6 c5 LA5 LBL5 AOK V5 REL5 WF5 CH5 HP5 IB15 IB25 IB35) as (WFC5 & _ & _ & _).
    assert (L5 : length (d_h d5a) = 16%nat) by (subst d5a; unfold def_slot_set; rewrite A_sitesHP.d_h_sd_h, length_set_nthN; exact H16).
    assert (NTHN5a : nthN slot (d_h d5a) h_empty = e1).
    { subst d5a; unfold def_slot_set; rewrite A_sitesHP.d_h_sd_h. apply A_sitesHP.nthN_set_nthN_same. rewrite H16. exact SLT'. }
    (* no earlier K_DEF slot holds the word pv (LR_KINDS + LR_WORDS_APART) *)
    assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5a) h_empty) = h_kind e2 -> nthN j (pws c5) 0 <> pv).
    { intros j Hj Ek. rewrite <- PWSL.
      apply (LR_WORDS_APART m6 d5a (pws c5) LA5 LBL5 j slot LR5 ltac:(lia) SLT ltac:(lia)).
      - assert (INj : In (nthN j (d_h d5a) h_empty) (d_h d5a)) by (rewrite nthN_nth; apply nth_In; rewrite L5; lia).
        destruct (LR_KINDS m6 d5a (pws c5) LA5 LBL5 _ LR5 INj) as ((KD & _) & _).
        destruct (KD Ek) as (z' & ds' & E). rewrite E. discriminate.
      - rewrite NTHN5a. subst e1. cbn. discriminate. }
    destruct (H_hsetP.hsetP_rel hp (ac_pay F) (ac_cfg F) d5a c5 slot e2 pv n2 REL5 WF5 WFC5 SLT
                PWSL ltac:(rewrite NTHN5a; reflexivity) FIRST eq_refl (LR_HP_SOME _ _ PVP) ltac:(lia) NR
                ltac:(subst e2; cbn; unfold K_DEF; lia)) as (EH & REL6 & WFC6 & PWS6).
    change (h_kind e2) with 3 in EH, REL6, WFC6, PWS6.
    (* ==== +0x1c2c: the inlined K_DEF copy (P_A09_walk.p9_hset), to the join ==== *)
    apply PA_fr_lib.implM_prefix'.
    replace (ac_sp F + 728) with (ac_sp F + 520 + 208) by lia.
    eapply (p9_hset _ (ac_sp F + 520) c5 pv n2 m6 FR6 fc6);
      [ exact V5 | exact WFC5 | exact MEMI5 | lia | exact NR | lia | unfold VSIZE; clear -AAB AB47; lia | ].
    intros y11' y12' y13' y14' m7 MU7 WM7 MI7 V7. rewrite EH in V7.
    set (c7 := H_hsetP.hset_cP c5 slot 3 pv n2) in *.
    assert (ED : sd_h d5a (set_nthN slot (d_h d5a) e2) = Dh) by (subst Dh d5a; exact (def_slot_set_twice dM slot z1 ds1 hnv z1 ds1 n2)).
    rewrite ED in REL6.
    (* ---- the invariant at m7 for Dh (n re-filed at the same word) ---- *)
    assert (LRh : librep m6 Dh (pws c7) LA5 LBL5).
    { pose proof (LR_DEF_HN_CLEAR m6 d5a (pws c5) LA5 LBL5 slot z1 ds1 hnv LR5 SLT NTHN5a HNR PST) as X.
      rewrite EN2 in X. fold n2 in X. subst d5a. rewrite def_slot_set_twice in X. rewrite PWS6. exact X. }
    assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST5| exact MU7| exact WM7| cbn; lia]).
    assert (BAND7 : PCONSTS_any F m7).
    { destruct BAND5 as (af & rp & B1 & B2). exists af, rp. unfold PCONSTS. split.
      - eapply rw_cells_transport; [exact B1| exact MU7| exact WM7| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia].
      - eapply rw_cells_transport; [exact B2| exact MU7| exact WM7| unfold P_PRIME_OFF; cbn; lia]. }
    assert (MC7 : MemInvPc librep hp F Dh st m7 c7).
    { eapply (A_sitesHP.minvc_reframe_h librep hp LR_FRAME F d5a Dh st m6 m7 _ c5 c7 LA5 LBL5 errv5);
        [ exact V5 | exact REL5 | exact WF5 | exact CH5 | exact SCR5 | exact HP5 | exact LRh | exact AEF5 | exact SO5 | exact PAY5 | exact CFG5
        | exact IB15 | exact IB25 | exact IB35 | exact ERR5 | exact UP5 | exact UR5 | exact AUX5 | exact AOK | exact BAND7 | exact MU7 | exact WM7
        | unfold PA_fr_lib.wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia
        | exact MI7 | exact ST7 | exact V7 | exact REL6 | exact (di_wf _ DIh)
        | subst c7; unfold H_hsetP.hset_cP; vmcbn; reflexivity
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    assert (PR67 : presP F (winArmP F) m6 m7).
    { eapply (presP_storeO F st (LA5 ++ LBL5) m6 m7 (winArmP F) (ac_sp F + 520 + 192) (ac_sp F + 520 + 576)); [exact HP5| exact AOK| lia| exact MU7| exact WM7| ].
      intros a Ha. right; right. unfold P_S_OFF, P_SAVES_OFF. lia. }
    assert (PRA7 : presP F (winArmP F) m m7) by (eapply PA_fr_lib.presP_trans; [exact PRA6| exact PR67]).
    assert (S0_7 : rw_cells psegs m7 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact S0| exact MU7| exact WM7| cbn; lia]).
    assert (HN_7 : rw_cells psegs m7 (ac_sp F + 264) [CB 8 hnw]) by (eapply rw_cells_transport; [exact HN| exact MU7| exact WM7| cbn; lia]).
    assert (SH_7 : rw_cells psegs m7 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SH| exact MU7| exact WM7| cbn; lia]).
    assert (L0_7 : rw_cells psegs m7 (ac_sp F + 1168) [C4 jp]) by (eapply rw_cells_transport; [exact L0| exact MU7| exact WM7| cbn; lia]).
    assert (LM_7 : rw_cells psegs m7 (ac_sp F + 1172) [CB 48 lm]) by (eapply rw_cells_transport; [exact LM| exact MU7| exact WM7| cbn; lia]).
    assert (L3_7 : rw_cells psegs m7 (ac_sp F + 1220) [C4 jb]) by (eapply rw_cells_transport; [exact L3| exact MU7| exact WM7| cbn; lia]).
    (* ==== the join: the deflatePrime stage over the current state Dh ==== *)
    apply evt_done.
    eapply (dprime_prime_r2 librep hp LR_FRAME LR_VM TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2 deflatePrime_siteO_r2
              deflatePending_siteO_r2 F d dM Dh m m7 st c7 slot z1 ds1 ds2 n2 pv bits b1 b2 prc prc2 pend2 pb2 scr hnw hl lm jp jb FR6 fc6);
      [ exact AOK | exact PKC | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC7 | exact DIh | exact MFM | exact SLT
      | subst Dh; unfold def_slot_set; rewrite A_sitesHP.d_h_sd_h; apply A_sitesHP.nthN_set_nthN_same; rewrite H16; exact SLT'
      | rewrite PWS6; exact PWSL
      | intros e; subst Dh; unfold def_slot_set; rewrite A_sitesHP.d_h_sd_h, A_sitesHP.sd_h_sd_h, A_sitesHP.set_nthN_twice; reflexivity
      | exact NR | lia | exact BTR | exact B1R | exact B2R | intros _; exact PND | intros _; exact PST | exact EPR | exact EPD2
      | exact S0_7 | exact HN_7 | exact SH_7 | exact L0_7 | exact LM_7 | exact L3_7 | exact PRA7 | exact FRM6 ].
  Qed.
End Arm9RS.
