(*                      (api r2          PLAIN, pin                     , lps         ): PROOF of row P_A08 = ARM 8 (def_header)
   on r2. The port of 11-15 D17b/DP/Sp/P_dhdrO.v (dhdr_O; w2's plain-tactic source,       ) to the r2 vocabulary: the r2 frame
   (V = SPF + 520, hn at SPF + 280, the line band [SPF + 280, + 520)), the r2 loop registers (s4 = &V.h[0], s5 = 1, s6 = cfg,
   s7 = &V.h[16], s8 = statics, s9 = basis, s10 = cfg_len), the r2 pactx_ok (7 conjuncts,            C1), the free librep / hp
   (R1,    , R7), the shared sites as Section hypotheses (R3), the 11-15 model of op 8 (R4: unchanged, dsl.c         
   l.1004-1044 = ZArmsGen.op_def_header). The machine walk of arm 8's own instructions: D17b.DP.Tr2.Pf.A8.A8M_head / _scan / _rd / _mem /
   _xn; the pinned relation and the phase's bundle: A8P_pin, A8P_site; the stages: A8S_x (the exit), A8S_r (stage R:
   dispatch, reset, hset), A8S_f (stage F: the struct's grant, the five readers), A8S_e (the extra field), A8S_n (the name),
   A8S_c (the comment), A8S_t (deflateSetHeader, the note, the exit).
   THIS TEXT IS THE ENTRY AND THE COMPOSITION: hn := 0 and want_def(V, &hn) (A8M_head.dh_s0; the site want_def_site_stmtO_r2),
   the model's "want_def keeps d_nbits" (PA_wdnbO.KN_want_def,       image-free) joined by BudLift.implM_tall_and, then by cases:
   no stream: the landing with DSL_SKIP (A8M_head.dh_s1 + A8S_x.dhdr_exit); a stream: stage R (A8S_r.dhdr_ways).
   SECTION HYPOTHESES, with 11-15 sources (P_dhdrO.v l.95-124 unless said):
     LR_FRAME, LR_VM, LR_HP_NONE  arm_machP.lr_frame / lr_vm / lr_hp_none (   ) <- srep_def_frame .. trep_fp (l.98-108) and hpP
     Z8                          zstepD 8 = ZArmsGen.op_def_header ..       <- l.124 (Z8), unchanged (R4)
     want_def_site_stmtO_r2      sites/want_def_site_stmtO_r2.v              <- l.118 (WD: A_wantdefO_stmt.want_def_site_stmtO)
     acct_post_generic_r2        sites/acct_post_r2.v                        <- P_dhdrO_x.v l.79 (P_infO_lib.acct_from_tailK)
     deflateReset_siteO_r2       sites/deflateReset_siteO_r2.v               <- l.116 ZD2 (zd2_reset) + P_dhdrO_r.v l.352 re-file
     LR_DEF_HN_CLEAR, LR_WORDS_APART  sites/LibRepDef_r2.v                  <- P_dhdrO_r.v l.231 lrx_set_n9, l.207 lux_words_apart
     minvc_reframe_h_r2          sites/minvc_reframe_h_r2.v                  <- P_dhdrO_r.v l.239 A_sitesHP.minvc_reframe_h
     dsethdr_siteO_r2            sites/dsethdr_siteO_r2.v                    <- l.116 ZD2 (zd2_setheader) + l.120 HDNEW + P_dhdrO_tail.v
                                                                                 l.361 the re-file (refile_def_out_zG): ONE site on r2
     note_siteG_r2, TW           sites/note_siteG_r2.v ; towrite_stmt       <- l.114 TW + P_dhdrO_tail.v l.420 A_noteGO.note_siteG
     cstr_siteG_r2 (forall R)    sites/cstr_siteG_r2.v                       <- l.122 MALLOC + P_dhdrO_site.v l.280 A_cstrGO.cstr_siteG
     take_siteG_r2 (forall R)    sites/take_siteG_r2.v                       <- P_dhdrO_e.v l.296 A_takeGO.take_siteG
     zinl_mallocO_r2, MALLOC     sites/zinl_mallocO_r2.v ; rmalloc_stmt     <- l.122 MALLOC + P_dhdrO_f.v l.386 P_zinlO.zinl_mallocO
     zinl_grantO_r2 (forall R)   sites/zinl_grantO_r2.v                      <- P_dhdrO_f.v l.402 P_zinlO.zinl_grantO
     BK8, BKK8                       (budget lift, sites/ArmBud_r2.v)
   The generic sites (forall R) are used at the arm's pinned relations A8P_pin.rpinE / LibRepPin_r2.librepPin (lead's word
          (2)). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require PA_wdnbO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2 acct_tailK_r2 acct_post_r2 note_siteG_r2 ArmBud_r2
     deflateReset_siteO_r2 LibRepDef_r2 minvc_reframe_h_r2 LibRepPin_r2 HdNew_r2 dsethdr_siteO_r2 dsl_zalloc_spec_r2 zinl_mallocO_r2
     zinl_grantO_r2 cstr_siteG_r2 take_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A08.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8M_head A8_model A8_defs A8S_x A8S_r A8S_f.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Arm8R2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  Hypothesis dsethdr_siteO_r2 : dsethdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis cstr_siteG_r2 : forall R, cstr_siteG_r2_stmt R hp.
  Hypothesis take_siteG_r2 : forall R, take_siteG_r2_stmt R hp.
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis zinl_grantO_r2 : forall R, zinl_grantO_r2_stmt R hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  (** stage F (A8S_f.dhdr_body_proof) and stage R over it *)
  #[local] Abbreviation DHDR_BODY := (dhdr_body_proof librep hp LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW
                                       cstr_siteG_r2 take_siteG_r2 zinl_mallocO_r2 MALLOC zinl_grantO_r2).
  #[local] Abbreviation DHDR_WAYS := (dhdr_ways librep hp LR_FRAME LR_VM LR_HP_NONE acct_post_generic_r2 deflateReset_siteO_r2
                                       LR_DEF_HN_CLEAR LR_WORDS_APART minvc_reframe_h_r2 DHDR_BODY).

  Theorem dhdr_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 8%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hn0 & SB1) & (hl & SB2) & (loc & SB3)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SB1, SB2, SB3.
    (* ---- the model: the accounting split off; the arm's own step is op_def_header, in its named pieces ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 8%N d) with (zstepD 8%N d).
    rewrite Z8. rewrite op_def_header_splitO.
    unfold arm_regsP. rewrite <- P8_ENTRY_arm. unfold wz in *.
    (* ---- the line band at SPF + 280 as [C8 | CB 232]: the hn word first ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB2 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w280 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    clear SBw.
    (* ==== + 0xf30: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (dh_s0 _ (ac_sp F) (Z_to_bv 64 w280) m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1) by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| cbn; unfold P_BAND_OFF; lia| cbn; unfold P_PRIME_OFF; lia]).
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d st m m1 _ c c);
        [ exact AOK | exact MI | exact BAND1 | exact MU1 | exact WM1
        | unfold wbelow; repeat constructor; cbn; unfold P_LOCALS_OFF; lia
        | exact MI1 | exact ST1 | exact V1 | exact REL | exact WF
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 (winArmP F) (ac_sp F + 280) (ac_sp F + 288)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. unfold winArmP, P_S_OFF, P_SAVES_OFF. right; right. lia. }
    assert (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by (eapply rw_cells_transport; [exact SB0| exact MU1| exact WM1| cbn; lia]).
    assert (SH1_1 : rw_cells psegs m1 (ac_sp F + 264) [CB 8 hn0]) by (eapply rw_cells_transport; [exact SB1| exact MU1| exact WM1| cbn; lia]).
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 280 + 8) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (SB3_1 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by (eapply rw_cells_transport; [exact SB3| exact MU1| exact WM1| cbn; lia]).
    (* ==== want_def(V, &hn = SPF + 280): the site, with the model's "d_nbits is kept" joined to its post ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { eapply BudLift.implM_tall_and.
      - eapply (want_def_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 280));
          first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
                | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
                | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac].
      - exact (PA_wdnbO.KN_want_def raw_malloc raw_free ps_so set_so_ps 0 d st NB0). }
    cbv beta. intros w d2 st2 ms2 [PO2 NB2]. cbn [fst snd] in NB2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P8_RET_WD) by (unfold P8_RET_WD; cbn; lia).
    unfold wz in *.
    assert (PR12 : presP F (winArmP F) m1 m2).
    { eapply presP_weakenO; [| exact PR2]. intros a [Ha|[_ Ha]]; unfold winArmP, winVP, P_S_OFF, P_SAVES_OFF, P_V_OFF in *; right; right; lia. }
    assert (PRA2 : presP F (winArmP F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    assert (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 80 scr]).
    { eapply (rw_cells_presP_keepO F _ m1 m2); [exact S0_1| exact PR2| lia| cbn; lia| intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; cbn in Ha; lia]. }
    assert (SH1_2 : rw_cells psegs m2 (ac_sp F + 264) [CB 8 hn0]).
    { eapply (rw_cells_presP_keepO F _ m1 m2); [exact SH1_1| exact PR2| lia| cbn; lia| intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; cbn in Ha; lia]. }
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 288) [CB 232 h2]).
    { replace (ac_sp F + 288) with (ac_sp F + 280 + 8) by lia.
      eapply (rw_cells_presP_keepO F _ m1 m2); [exact SH2_1| exact PR2| lia| cbn; lia| intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; cbn in Ha; lia]. }
    assert (SB3_2 : rw_cells psegs m2 (ac_sp F + 1168) [CB 56 loc]).
    { eapply (rw_cells_presP_keepO F _ m1 m2); [exact SB3_1| exact PR2| lia| cbn; lia| intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; cbn in Ha; lia]. }
    pose proof MC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & _ & _).
    destruct w as [[[[slot hnv] z] ds]|].
    - (* ===== a live K_DEF slot: stage R (the dispatch, the reset, the body) ===== *)
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). subst hw.
      assert (BD2 : a8_bands F m2 hnv).
      { split; [exists scr; exact S0_2|]. split; [exists hn0; exact SH1_2|]. split; [exact HN2|]. split; [exists h2; exact SH2_2|].
        exists loc. exact SB3_2. }
      cbv beta iota.
      eapply (DHDR_WAYS F d d2 m m2 st2 c2 slot z ds hnv pv FR2 fc2);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact MC2 | exact DI2 | exact MF2 | exact NB2 | exact SLT
        | exact NTH | exact PWSL | exact HNR | exact PVP | exact BD2 | exact PRA2 | exact FRM2 ].
    - (* ===== no stream: DSL_SKIP, the landing with s11 = 2 ===== *)
      subst pv.
      destruct (HNC ltac:(lia)) as (hw & HN2 & _).
      assert (HNW : rw_cells psegs m2 (ac_sp F + 280) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (rewrite Z_to_bv_bv_unsigned; exact HN2).
      assert (BD2 : a8_bands F m2 (bv_unsigned hw)).
      { split; [exists scr; exact S0_2|]. split; [exists hn0; exact SH1_2|]. split; [exact HNW|]. split; [exists h2; exact SH2_2|].
        exists loc. exact SB3_2. }
      assert (AF2 : arm_frame d d2) by (eapply (mf_arm_frame 6); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      apply implM_prefix'.
      eapply (dh_s1 _ (ac_sp F) 0 (bv_unsigned hw) m2 FR2 fc2); [lia| lia| lia| exact (zr_word hw)| exact MEMI2| exact HNW| | |].
      + intros _. apply evt_done. cbv beta iota.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (dhdr_exit librep hp LR_FRAME LR_VM acct_post_generic_r2 F d d2 m m2 st2 c2 DSL_SKIP FR2 fc2);
          [ exact AOK | exact NOK | exact NLE | exact NSK | unfold DSL_SKIP; lia | exact MC2
          | exact (a8_bands_pscratchO F m2 (bv_unsigned hw) BD2) | exact PRA2 | exact DI2 | exact AF2 | exact FRM2 ].
      + intros z10 z11 X. exfalso. apply X. reflexivity.
      + intros z11 X. exfalso. apply X. reflexivity.
  Qed.

  (** the budget lift (   ): the shared sites/ArmBud_r2.v at k = 8 *)
  Hypothesis BK8 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 8%N.
  Hypothesis BKK8 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 8%N.

  (** THE ROW'S THEOREM: the fixed statement Tr2/Seg/P_A08.P_A08_stmt at the Section Variables *)
  Theorem P_A08_proof_lemma : P_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A08_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 8%N);
      [apply arm_stmtPx_of; exact dhdr_core| exact BK8| exact BKK8].
  Qed.
End Arm8R2.
