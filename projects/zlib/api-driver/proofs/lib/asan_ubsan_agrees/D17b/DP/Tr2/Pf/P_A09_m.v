(*                       STAGE M of arm 9 (def_prime) on the r2 plain pin,                                            (      ):
   THE MERGE at target_run+0x153c (after want_def and the three inline byte reads): pend := 0 ; bits := 0 (the two u32 locals at
   SPF+1168 / SPF+1220) ; s11 := 2 ; s == NULL ?
     yes: the exit (stage X) with s11 = 2; the model: ret DSL_SKIP                          -> [dprime_null_r2]
     no : deflatePending(s, &pend, &bits) (shared site deflatePending_siteO_r2), then stage R -> [dprime_merge_r2]
   [locals_split9]: the 56 local bytes [SPF+1168, SPF+1224) as u32 | 48 bytes | u32 (the 11-15 lemma, same offsets inside the band).
   Small 11-15 helpers proved locally under their names (   ; P_infO_lib.v l.55-82: zjunk4_rangeO, junk4_le4O, rw_cells_c8_c4O;
        's P_infO_lib twin does not carry them). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr Bytes FP RunConst InitMem.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 note_siteG_r2 LibRepDef_r2
     deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A09_walk P_A09_lib P_A09_x P_A09_n P_A09_fr P_A09_p P_A09_rs P_A09_r.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** small facts (11-15 P_infO_lib.v l.55-82,    ) *)
Lemma zjunk4_rangeO : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.
Lemma junk4_le4O : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_rangeO bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma rw_cells_c8_c4O : forall m A pre (w : word) post,
  rw_cells psegs m A (pre ++ C8 w :: post) ->
  rw_cells psegs m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
Proof.
  intros m A pre w post H.
  assert (L8 : length (le8 w) = 8%nat) by apply length_le8.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. f_equal.
    rewrite (junk4_le4O (firstn 4 (le8 w))) by (rewrite length_firstn; lia).
    rewrite (junk4_le4O (skipn 4 (le8 w))) by (rewrite length_skipn; lia).
    rewrite app_assoc, firstn_skipn. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.

(** the 56 local bytes as  u32 | 48 bytes | u32  (deflatePending's two outputs sit at + 0 and + 52) (P_dprimeO_m.v l.64-84) *)
Lemma locals_split9 : forall (m : word -> option byte) (A : Z) (loc : list byte), rw_cells psegs m A [CB 56 loc] ->
  exists (j0 j3 : word) (lm : list byte),
    rw_cells psegs m A [C4 j0] /\ rw_cells psegs m (A + 4) [CB 48 lm] /\ rw_cells psegs m (A + 52) [C4 j3].
Proof.
  intros m A loc SB2.
  pose proof (rw_cells_split_CB psegs m A [] 56 loc [] [8; 40; 8]%nat SB2 ltac:(reflexivity)) as LS.
  cbn [mk_CB_cells app] in LS.
  lazymatch type of LS with rw_cells _ _ _ (CB 8 ?a :: CB 40 ?b :: CB 8 ?cc :: _) => set (lo0 := a) in LS; set (lo1 := b) in LS; set (lo2 := cc) in LS end.
  pose proof (rw_cells_cb_words m A [] 1 lo0 [CB 40 lo1; CB 8 lo2] LS) as LS1.
  cbn [zcells zjunks app map firstn skipn] in LS1. clear LS.
  pose proof (rw_cells_cb_words m A [C8 _; CB 40 lo1] 1 lo2 [] LS1) as LS2.
  cbn [zcells zjunks app map firstn skipn] in LS2. clear LS1.
  pose proof (rw_cells_c8_c4O m A [] _ _ LS2) as LS3. cbn [app] in LS3. clear LS2.
  pose proof (rw_cells_c8_c4O m A [_; _; CB 40 lo1] _ [] LS3) as LS4. cbn [app] in LS4. clear LS3.
  lazymatch type of LS4 with rw_cells _ _ _ [C4 ?a; C4 ?b; CB 40 _; C4 ?cc; C4 ?dd] =>
    set (j0 := a) in LS4; set (j1 := b) in LS4; set (j2 := cc) in LS4; set (j3 := dd) in LS4 end.
  pose proof (proj1 (rw_cells_app psegs m _ [C4 j0] _) LS4) as [L0 Lr]. cbn [cells_size csize Nat.add] in Lr. change (Z.of_nat 4) with 4 in Lr.
  pose proof (proj1 (rw_cells_app psegs m _ [C4 j1; CB 40 lo1; C4 j2] [C4 j3]) Lr) as [LM L3]. cbn [cells_size csize Nat.add] in L3. change (Z.of_nat 48) with 48 in L3.
  destruct (rw_band11 m (A + 4) [C4 j1; CB 40 lo1; C4 j2] 48%nat LM eq_refl) as [lm LMB].
  exists j0, j3, lm. split; [exact L0|]. split; [exact LMB|]. replace (A + 52) with (A + 4 + 48) by lia. exact L3.
Qed.

Section Arm9M.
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

  (** the two zero stores at + 0x153c keep the relation, the frame bands, and stay inside the arm's window *)
  Lemma merge_stores9 : forall F (d3 : DS) st (m3 m4 : mem) (c3 : vmc),
    pactx_ok F -> MemInvPc librep hp F d3 st m3 c3 ->
    munch [(ac_sp F + 1168, ac_sp F + 1172); (ac_sp F + 1220, ac_sp F + 1224)] m3 m4 -> wmono psegs m3 m4 -> mem_inv psegs m4 ->
    MemInvPc librep hp F d3 st m4 c3 /\ presP F (winArmP F) m3 m4.
  Proof using LR_FRAME LR_VM.
    intros F d3 st m3 m4 c3 AOK MC3 MU4 WM4 MI4.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
    assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (BAND4 : PCONSTS_any F m4).
    { destruct BAND3 as (af & rp & B1 & B2). exists af, rp. unfold PCONSTS. split.
      - eapply rw_cells_transport; [exact B1| exact MU4| exact WM4| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia].
      - eapply rw_cells_transport; [exact B2| exact MU4| exact WM4| unfold P_PRIME_OFF; cbn; lia]. }
    assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]).
    split.
    - eapply (minvc_step1240 librep hp LR_FRAME LR_VM F d3 d3 st m3 m4 _ c3 c3);
        [ exact AOK | exact MC3 | exact BAND4 | exact MU4 | exact WM4
        | unfold PA_fr_lib.wbelow, P_SAVES_OFF; repeat constructor; cbn; lia
        | exact MI4 | exact ST4 | exact V4 | exact REL3 | exact WF3
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ].
    - eapply (presP_storeO F st (LA3 ++ LBL3) m3 m4 (winArmP F) (ac_sp F + 1168) (ac_sp F + 1224)); [exact HP3| exact AOK| lia| | exact WM4| ].
      + eapply munch_weaken; [| exact MU4]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia.
      + intros a Ha. right; right. unfold P_S_OFF, P_SAVES_OFF. lia.
  Qed.

  (** + 0x153c with s == NULL (want_def gave no stream): the exit with s11 = 2; the model: ret DSL_SKIP *)
  Lemma dprime_null_r2 : forall (F : actxP) (d d3 : DS) (m m3 : mem) (st : PState) (c3 : vmc)
      (scr hnw hl loc : list byte) (FR3 : bvmap 5 word) (fc3 : bv 32)
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> pk_cfg (ac_k F) = ac_cfg F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F d3 st m3 c3 -> dinv d3 -> mf 6 d d3 ->
    rw_cells psegs m3 (ac_sp F) [CB 80 scr] -> rw_cells psegs m3 (ac_sp F + P_HN_OFF) [CB 8 hnw] ->
    rw_cells psegs m3 (ac_sp F + P_S_OFF) [CB 240 hl] -> rw_cells psegs m3 (ac_sp F + 1168) [CB 56 loc] ->
    presP F (winArmP F) m m3 -> frm0 fc3 ->
    implM psegs (ret DSL_SKIP d3) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 9%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 9%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 0) x9
               x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 9) x27 x28 x29 x30 x31)
          FR3 (Z_to_bv 64 P9_MERGE) fc3 None m3 (seg_rom psegs)).
  Proof using LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2.
    intros F d d3 m m3 st c3 scr hnw hl loc FR3 fc3 x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31
           AOK PKC NOK NLE NSK MC3 DI3 MF3 S0 HNW SH SB2 PRA3 FRM3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC'). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. unfold P_HN_OFF, P_S_OFF in *.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
    destruct (locals_split9 m3 (ac_sp F + 1168) loc SB2) as (j0 & j3 & lm & L0 & LMB & L3).
    replace (ac_sp F + 1168 + 4) with (ac_sp F + 1172) in LMB by lia.
    replace (ac_sp F + 1168 + 52) with (ac_sp F + 1220) in L3 by lia.
    (* ==== +0x153c: pend := 0 ; bits := 0 ; s11 := 2 ; s == NULL -> the exit ==== *)
    apply PA_fr_lib.implM_prefix'.
    eapply (p9_s2 _ (ac_sp F) 0 j0 j3 m3 FR3 fc3);
      [lia| lia| clear -A16; Z.div_mod_to_equations; lia| lia| exact MEMI3| exact L0| exact L3| | intros m4 PNZ; exfalso; exact (PNZ eq_refl)].
    intros m4 _ MU4 WM4 MI4 L0' L3'. apply evt_done.
    destruct (merge_stores9 F d3 st m3 m4 c3 AOK MC3 MU4 WM4 MI4) as (MC4 & PR34).
    assert (PRA4 : presP F (winArmP F) m m4) by (eapply PA_fr_lib.presP_trans; [exact PRA3| exact PR34]).
    assert (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact S0| exact MU4| exact WM4| cbn; lia]).
    assert (HN_4 : rw_cells psegs m4 (ac_sp F + 264) [CB 8 hnw]) by (eapply rw_cells_transport; [exact HNW| exact MU4| exact WM4| cbn; lia]).
    assert (SH_4 : rw_cells psegs m4 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SH| exact MU4| exact WM4| cbn; lia]).
    assert (LM_4 : rw_cells psegs m4 (ac_sp F + 1172) [CB 48 lm]) by (eapply rw_cells_transport; [exact LMB| exact MU4| exact WM4| cbn; lia]).
    assert (PSCR4 : pscratch F m4).
    { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_4|]. split; [exists hnw; exact HN_4|].
      split; [exists hl; exact SH_4|].
      eapply rw_band11; [eapply rw_cat11; [exact L0'| eapply rw_cat11; [exact LM_4| exact L3'| cbn; lia]| cbn; lia]| reflexivity]. }
    assert (AF3 : arm_frame d d3) by (eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    eapply (dprime_exit_r2 librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2 F d d3 m m4 st c3 DSL_SKIP FR3 fc3);
      [ exact AOK | exact PKC | exact NOK | exact NLE | exact NSK | unfold DSL_SKIP; lia | exact MC4 | exact PSCR4 | exact PRA4
      | exact DI3 | exact AF3 | exact FRM3 ].
  Qed.

  (** + 0x153c with s != NULL: pend := 0 ; bits := 0 ; s11 := 2 ; deflatePending(s, &pend, &bits) ; then stage R *)
  Lemma dprime_merge_r2 : forall (F : actxP) (d dM : DS) (m m3 : mem) (st : PState) (c3 : vmc)
      (slot : N) (z : zstrm) (ds : deflate_state) (hnv pv bits b1 b2 prc0 pend0 pb0 : Z)
      (dsr : deflate_state) (zr : ZRet) (ds1 : deflate_state) (z1 : zstrm) (hn1 rrc : Z)
      (ds2 : deflate_state) (prc prc2 pend2 pb2 : Z)
      (M : MD PState bptr DslZlib.zt DslZlib.zobj Z)
      (scr hnw h2 loc : list byte) (FR3 : bvmap 5 word) (fc3 : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> pk_cfg (ac_k F) = ac_cfg F ->
    arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dM st m3 c3 -> dinv dM -> mf 6 d dM ->
    (slot < 16)%N ->
    nthN slot (d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} -> nthN slot (pws c3) 0 = pv ->
    0 <= hnv < 2^64 -> 0 < pv < 2^64 -> 0 <= bits < 18 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    DeflateApi2.deflatePending14_m ds = (prc0, pend0, pb0) ->
    Api14.deflateReset14_m ds (mkZCall [] 0 z) = (dsr, zr) ->
    (if negb (Z.land hnv DEF_USED =? 0) || negb (pend0 =? 0)
     then (dsr, zr_strm zr, Z.land hnv (Z.lnot DEF_USED), zr_rc zr) else (ds, z, hnv, Z_OK)) = (ds1, z1, hn1, rrc) ->
    Api14.deflatePrime14_m ds1 bits (b1 + 256 * b2) = (ds2, prc) ->
    DeflateApi2.deflatePending14_m ds2 = (prc2, pend2, pb2) ->
    (rrc <> Z_OK -> M = (ZArmsGen.hstore slot K_DEF (ZO_def z1 ds1) hnv ;;; ret DSL_SKIP)) ->
    (rrc = Z_OK -> M = (ZArmsGen.hstore slot K_DEF (ZO_def z1 ds2) hn1 ;;;
                        znote ps_so set_so_ps (dprime_line9 bits (b1 + 256 * b2) prc pend2 pb2) ;;; ret (rc_okZ prc))) ->
    rw_cells psegs m3 (ac_sp F) [CB 80 scr] -> rw_cells psegs m3 (ac_sp F + P_HN_OFF) [CB 8 hnw] ->
    rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs m3 (ac_sp F + 288) [CB 232 h2] ->
    rw_cells psegs m3 (ac_sp F + 1168) [CB 56 loc] ->
    presP F (winArmP F) m m3 -> frm0 fc3 ->
    implM psegs (M dM) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 9%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 9%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 bits)
               x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 b1) (Z_to_bv 64 (256 * b2))
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 9) x27 x28 x29 x30 x31)
          FR3 (Z_to_bv 64 P9_MERGE) fc3 None m3 (seg_rom psegs)).
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_SOME TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2 deflatePrime_siteO_r2
              deflatePending_siteO_r2 deflateReset_siteO_r2 LR_DEF_UNUSED LR_DEF_HN_CLEAR LR_WORDS_APART.
    intros F d dM m m3 st c3 slot z ds hnv pv bits b1 b2 prc0 pend0 pb0 dsr zr ds1 z1 hn1 rrc ds2 prc prc2 pend2 pb2 M
           scr hnw h2 loc FR3 fc3 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31
           AOK PKC ROOM NOK NLE NSK MC3 DIM MFM SLT NTH PWSL HNR PVP BTR B1R B2R EPD0 ER ESEL EPR EPD2 EQF EQS
           S0 HNW HN3 SH2 SB2 PRA3 FRM3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC'). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. unfold P_HN_OFF in *.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
    destruct (locals_split9 m3 (ac_sp F + 1168) loc SB2) as (j0 & j3 & lm & L0 & LMB & L3).
    replace (ac_sp F + 1168 + 4) with (ac_sp F + 1172) in LMB by lia.
    replace (ac_sp F + 1168 + 52) with (ac_sp F + 1220) in L3 by lia.
    (* ==== +0x153c: pend := 0 ; bits := 0 ; s11 := 2 ; s != NULL ; deflatePending(s, SPF + 1168, SPF + 1220) ==== *)
    apply PA_fr_lib.implM_prefix'.
    eapply (p9_s2 _ (ac_sp F) pv j0 j3 m3 FR3 fc3);
      [lia| lia| clear -A16; Z.div_mod_to_equations; lia| lia| exact MEMI3| exact L0| exact L3| intros m4 PZ; exfalso; lia| ].
    intros m4 _ MU4 WM4 MI4 L0' L3'.
    destruct (merge_stores9 F dM st m3 m4 c3 AOK MC3 MU4 WM4 MI4) as (MC4 & PR34).
    assert (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact S0| exact MU4| exact WM4| cbn; lia]).
    assert (HNW4 : rw_cells psegs m4 (ac_sp F + 264) [CB 8 hnw]) by (eapply rw_cells_transport; [exact HNW| exact MU4| exact WM4| cbn; lia]).
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact HN3| exact MU4| exact WM4| cbn; lia]).
    assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU4| exact WM4| cbn; lia]).
    assert (LM_4 : rw_cells psegs m4 (ac_sp F + 1172) [CB 48 lm]) by (eapply rw_cells_transport; [exact LMB| exact MU4| exact WM4| cbn; lia]).
    (* ==== deflatePending: the shared site ==== *)
    rewrite <- PWSL.
    eapply evt_cut.
    { unfold P9_PENDING. eapply (deflatePending_siteO_r2 F dM st m4 c3 slot z ds hnv (Z_to_bv 64 0) (Z_to_bv 64 0));
        [ exact AOK | exact MC4 | exact SLT | exact NTH | unfold P_PEND_OFF_r2; exact L0' | unfold P_BITS_OFF_r2; exact L3'
        | unfold P9_RET_PEND; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity | exact FRM3 ]. }
    intros ms5 PO5. unfold dpd_postO in PO5. rewrite EPD0 in PO5. cbv beta iota in PO5.
    destruct PO5 as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & fc5 & m5 & -> & FRM5 & RCR0 & PDR0 & PBR0 & MC5 & PC5 & BC5 & PR45 & _ & _).
    rewrite PWSL in *.
    unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in PC5, BC5, PR45.
    pose proof (pend_cells11 ds prc0 pend0 pb0 EPD0) as [PCe BCe]. rewrite PCe in PC5. rewrite BCe in BC5.
    rewrite (ret_pc_even P9_RET_PEND) by (unfold P9_RET_PEND; cbn; lia).
    assert (PR45' : presP F (winArmP F) m4 m5).
    { eapply presP_weakenO; [| exact PR45]. intros a Ha. cbv beta in Ha. right; right. unfold P_S_OFF, P_SAVES_OFF. lia. }
    assert (KP : forall A cs, rw_cells psegs m4 A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                 (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ (ac_sp F + 1168 <= a < ac_sp F + 1168 + 4 \/ ac_sp F + 1220 <= a < ac_sp F + 1220 + 4)) ->
                 rw_cells psegs m5 A cs).
    { intros A cs R HA HB HN. eapply rw_cells_presP_keepO; [exact R| exact PR45| exact HA| exact HB| exact HN]. }
    assert (S0_5 : rw_cells psegs m5 (ac_sp F) [CB 80 scr]) by (apply KP; [exact S0_4| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (HNW5 : rw_cells psegs m5 (ac_sp F + 264) [CB 8 hnw]) by (apply KP; [exact HNW4| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply KP; [exact HN4| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (SH2_5 : rw_cells psegs m5 (ac_sp F + 288) [CB 232 h2]) by (apply KP; [exact SH2_4| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (LM_5 : rw_cells psegs m5 (ac_sp F + 1172) [CB 48 lm]) by (apply KP; [exact LM_4| lia| cbn; lia| intros a Ha; cbn in Ha; lia]).
    assert (PRA5 : presP F (winArmP F) m m5).
    { eapply PA_fr_lib.presP_trans; [exact PRA3|]. eapply PA_fr_lib.presP_trans; [exact PR34| exact PR45']. }
    (* ==== +0x1560: the reset decision stage ==== *)
    apply evt_done.
    eapply (dprime_ways_r2 librep hp LR_FRAME LR_VM LR_KINDS LR_HP_SOME TW note_siteG_r2 tail_generic_r2 acct_from_tailK_r2
              deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2 LR_DEF_UNUSED LR_DEF_HN_CLEAR LR_WORDS_APART
              F d dM m m5 st c3 slot z ds hnv pv bits b1 b2 prc0 pend0 pb0 dsr zr ds1 z1 hn1 rrc ds2 prc prc2 pend2 pb2 M
              scr hnw h2 lm (Z_to_bv 64 pb0) FR3 fc5);
      [ exact AOK | exact PKC | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC5 | exact DIM | exact MFM | exact SLT | exact NTH | exact PWSL
      | exact HNR | exact PVP | exact BTR | exact B1R | exact B2R | exact EPD0 | exact PDR0 | exact ER | exact ESEL | exact EPR | exact EPD2
      | exact EQF | exact EQS | exact S0_5 | exact HNW5 | exact HN5 | exact SH2_5 | exact PC5 | exact LM_5 | exact BC5 | exact PRA5 | exact FRM5 ].
  Qed.
End Arm9M.
