(*           (               ),             segment P_A04 = ARM 4 (OP_DEF_PARAMS) of target_run on the FROZEN r2 plain pin
   (api r2         ,            , lps         ): the proof of Tr2/Seg/P_A04.P_A04_stmt (= Tr2/ArmStmtP.arm_stmtPxB ... 4).
                   11-15                        (      , edition t15; Theorem dparams_O, Section Arm4O): the same steps over
   the r2 vocabulary, with the machine pieces of Tr2/Pf/P_A04_head (the r2 offsets: entry target_run+0x750, exits to the
   accounting tail target_run+0x3acc) and the small helpers of Tr2/Pf/P_A04_kit. Changes from 11-15 (              ):
   - librep / hp FREE (R7): every 11-15 step that opened the concrete librepP is a Section hypothesis: an arm_machP field (    
     LR_FRAME, LR_VM, LR_KINDS, LR_HP_SOME, LR_ZSTRM), an     theme fact (LibRepCurDef_r2, LibRepDef_r2, LibRepDef2_r2) or a
     shared site (R3: want_def_site_stmtO_r2, deflateParams_siteO_r2, deflatePending_siteO_r2, note_msg_siteO_r2);
   - proved r2 texts used directly (   ,    ): note_siteG_r2_proof, report_siteGP_r2_proof (      ), P_infO_lib.acct_from_tailK
     and P_tails.tail_generic (      ),       's Tr2/Sp PA_fr_lib, PA_minv, PA_lib, PA_model, PA_hnO;
   - the r2 code: hn @ SPF+280, pend / bits @ SPF+1168 / +1220, V @ SPF+520, the statics in s8, s6 reloaded from band word 16
     (PK_CFG = pactx_ok's 7th conjunct,            C1), s4 := SPF+712 at the end;
   - the xB form (   ): the core lemma is arm_stmtP 4; the top (P_A04_proof.v) lifts it by ArmBud_r2.arm_stmtPxB_of at
     BudKeepC.PSd with LR_PSD, BK4, BKK4 (    );
   -     size gate: the proof is cut into minvc_cur4, end_from_msg4 (note_msg .. the arm exit), tail_note4 (+0x2638 .. end:
     the note, the report branch), params_tail4 (+0x2620 .. +0x2638: deflateParams, deflatePending) and dparams_core.
   Hypotheses (name : statement : 11-15 source, w2 D17b/DP/Sp/P_dparams.v line numbers unless named):
     LR_FRAME, LR_VM : arm_machP lr_frame / lr_vm : l.345-346 (Let LR_FRAME / LR_VM from srep_*_frame, trep_frame, trep_fp);
     LR_KINDS, LR_HP_SOME, LR_ZSTRM : arm_machP lr_kinds / lr_hp_some / lr_zstrm : l.677 LibRepP.lux_slot_rep, l.700 hpP,
       l.728 PA_defslotO.def_slot_lowO (the slot's block);
     TW : towrite_stmt : l.311 (TW);
     want_def_site_stmtO_r2 : l.316 (WD : A_wantdefO_stmt.want_def_site_stmtO);
     deflateParams_siteO_r2 : l.887-979 (ZD2's deflateParams_stmtP with def_slot_lowO, lux_trep, lux_slot_ok, blk_params_pm,
       refile_def_outG);
     deflatePending_siteO_r2 : l.1007-1019 (ZD's deflatePending_stmtP; l.313 ZD);
     note_msg_siteO_r2 : l.1153 (PA_notemsg.note_msg_siteO);
     LibRepCur_def_cells_r2, LibRepCur_def_frame_r2 : l.323-326 SDC / SDCF (with l.728 def_slot_lowO, l.395 minvc_cur4O);
     LibRepCur_def_rdi_r2 : l.320 SREP_DEF_RDI_P;
     LR_WORDS_APART : l.350 LUX_WORDS4 (LibRepP.slot_words_apart);
     LR_DEF_HN_SET : l.357 lrx_set_n4; LR_DEF_BLK : l.830 LibRepP.lux_slot_blk; LR_DEF_MSG : l.1150-1151 SREP_DEF_ZS_P (l.329);
     Z4 : l.343 (Z4); BK4, BKK4 :     (11-15 ArmBudP / ZdBudLiftP.LIFT_P outside the arm proof).
   The 11-15 laws SREP_DEF_R4Z_P (l.333) and TREP_BYX_P (l.338) served only the deflateParams step (blk_params_pm), now inside
   deflateParams_siteO_r2; srep_*_map (l.301-304) only PA_refileOG, likewise. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP ZArmsGen BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU ZdNoGuardU ZdRdiDefU ZdHdrpApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_fr_lib PA_minv PA_lib PA_model PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_infO_lib P_tails.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 want_def_site_stmtO_r2 note_siteG_r2 report_siteGP_r2
     note_msg_siteO_r2 deflatePending_siteO_r2 deflateParams_siteO_r2 LibRepCurDef_r2 LibRepDef_r2 LibRepDef2_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require note_siteG_r2_proof report_siteGP_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A04_head P_A04_kit.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen4 := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(** transports: along a store list, across an arm window (11-15 P_dquery.v:222-226 tr11 / kp11, the r2 windows) *)
Ltac tr4 X MU WM := eapply rw_cells_transport; [exact X| exact MU| exact WM| cbn; lia].
Ltac kpH X PR :=
  eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
    let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
    intros a Ha Y; unfold hnWinO_r2 in Y; destruct Y as [Y|[_ Y]]; try (unfold winVP, P_V_OFF in Y); cbn in Ha; lia].
Ltac kpV X PR :=
  eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
    let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
    intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; lia].

Section Arm4r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      the arm_machP fields the proof uses (Tr2/ArmStmtP.arm_machP's lr_frame, lr_vm, lr_kinds, lr_hp_some, lr_zstrm) *)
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
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis TW : towrite_stmt.
  (** R3 sites *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateParams_siteO_r2 : deflateParams_siteO_r2_stmt librep hp.
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  (**     theme facts *)
  Hypothesis LibRepCur_def_cells_r2 : LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_def_frame_r2 : LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_def_rdi_r2 : LibRepCur_def_rdi_r2_stmt librep hp.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis LR_DEF_HN_SET : LR_DEF_HN_SET_stmt librep.
  Hypothesis LR_DEF_BLK : LR_DEF_BLK_stmt librep.
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.
  (** R4 (the xB lift's BK4 / BKK4 at BudKeepC.PSd and LR_PSD (   ,     ) join the top once BudKeepC is built in      ) *)
  Hypothesis Z4 : zstepD 4%N = ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps.   (*      the r2 op *)

  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  Let NOTE := note_siteG_r2_proof.note_siteG_r2_proof librep hp LR_FRAME LR_VM TW.
  Let REPORT := report_siteGP_r2_proof.report_siteGP_r2_proof librep hp LR_FRAME LR_VM TW.
  Let NMSG := note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW.
  Let ACCT := P_infO_lib.acct_from_tailK librep hp LR_FRAME LR_VM.

  (** the cursor stores keep the relation, and touch nothing the caller owns (11-15 l.395 minvc_cur4O, over the free librep:
      LibRepCur_def_frame_r2 + presP_zstrm4 at the slot's block from LR_ZSTRM) *)
  Lemma minvc_cur4 : forall F (d : DS) st m m' c slot z ds hn ni ai no ao W,
    pactx_ok F -> MINVC F d st m c ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    W = [(nthN slot (pws c) 0, nthN slot (pws c) 0 + 12); (nthN slot (pws c) 0 + 24, nthN slot (pws c) 0 + 36)] ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    zs_curwR m' (nthN slot (pws c) 0) ni ai no ao ->
    MINVC F d st m' c /\ presP F (winArmP F) m m'.
  Proof.
    intros F d st m m' c slot z ds hn ni ai no ao W AOK MC SLT NTH -> MU WM MI CUR.
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
    split.
    - eapply (LibRepCur_def_frame_r2 F d st m m' c slot z ds ni ai no ao AOK MC SLT HPS); [| exact WM| exact MI| exact CUR].
      unfold cur_ivlsR. eapply munch_weaken; [| exact MU]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia.
    - pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & _).
      destruct (LR_ZSTRM m d (pws c) LA LBL slot (ZO_def z ds) LR SLT HPS eq_refl) as (p & A & t & INB & L1 & L2).
      assert (MU2 : munch [(nthN slot (pws c) 0, nthN slot (pws c) 0 + 36)] m m').
      { eapply munch_weaken; [| exact MU]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia. }
      exact (presP_zstrm4 F st LA LBL m m' (winArmP F) (p, A, t) (nthN slot (pws c) 0) (nthN slot (pws c) 0 + 36) HP AOK INB ltac:(unfold blk_addr, blk_size; cbn; lia) ltac:(unfold blk_addr, blk_size; cbn; lia) MU2 WM).
  Qed.

  (** the end of the arm from note_msg's entry (target_run+0x2680) to the arm's exit, shared by the two report branches
      (11-15 l.1145-1215 = l.1264-1335, written once here;     size gate) *)
  Lemma end_from_msg4 : forall F (d : DS) (m : mem) (slot : N) (z' : zstrm) (ds' : deflate_state) (hn' rcv pv hnv pend pbits : Z)
      (scr hb h2 lmid : list byte) (dR : DS) stR mR (cR : vmc) (k : nat) FRR fcR
      (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y27 y28 y29 y30 y31 : word),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    -2^31 <= rcv < 2^31 -> (slot < 16)%N ->
    MINVC F dR stR mR cR -> dinv dR -> mf (Z.of_nat k) d dR -> (k <= 9)%nat -> d_pc dR <= d_fe dR ->
    d_out_bytes dR + 239 < 2^63 ->
    nthN slot (d_h dR) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |} -> nthN slot (pws cR) 0 = pv ->
    rw_cells psegs mR (ac_sp F) [CB 80 scr] -> rw_cells psegs mR (ac_sp F + 264) [CB 8 hb] ->
    rw_cells psegs mR (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs mR (ac_sp F + 288) [CB 232 h2] ->
    rw_cells psegs mR (ac_sp F + 1168) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs mR (ac_sp F + 1172) [CB 48 lmid] ->
    rw_cells psegs mR (ac_sp F + 1220) [C4 (Z_to_bv 64 pbits)] -> presP F (winArmP F) m mR -> frm0 fcR ->
    evt psegs (fun ms' => implM psegs (bindD (note_msg ps_so set_so_ps z') (fun _ => ret (rc_okZ rcv)) dR) stR
                             (fun r st' ms'1 => implM psegs (accountD (Z.of_N 4) (fst r) (snd r)) st'
                                                  (arm_postP librep hp F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'1) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 pv) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 rcv) y20 (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (Z.of_N 4)) y27 y28 y29 y30 y31)
          FRR (Z_to_bv 64 P_DP_MSG) fcR None mR (seg_rom psegs)).
  Proof.
    intros F d m slot z' ds' hn' rcv pv hnv pend pbits scr hb h2 lmid dR stR mR cR k FRR fcR
           y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y27 y28 y29 y30 y31
           AOK NOK NLE NSK RCR SLT MCR DIR MFR KR PCR OBR NTHNR PWSNR S0r SBhr HNr SH2r PCr LMr BCr PRAR FRMR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
    (* ==== +0x2680: note_msg(V, s) ==== *)
    eapply (dp_s7 _ (ac_sp F) pv mR FRR fcR); [lia| lia|].
    apply evt_done.
    pose proof MCR as (LAr & LBLr & errvr & Vr & RELr & WFr & BANDr & CHr & SCRr & HPr & LRr & AEFr & SOr & PAYr & CFGr & IB1r & IB2r & IB3r & ERRr & UPr & URr & MEMIr & STr & AUXr).
    destruct (LR_DEF_MSG mR dR (pws cR) LAr LBLr slot z' ds' hn' LRr SLT NTHNR) as (ma & ZM & MSGX & PV8X).
    rewrite PWSNR in MSGX, PV8X.
    assert (HPSR : h_p (nthN slot (d_h dR) h_empty) = Some (ZO_def z' ds')) by (rewrite NTHNR; reflexivity).
    destruct (LibRepCur_def_cells_r2 F dR stR mR cR slot z' ds' AOK MCR SLT HPSR) as (PV0R & PVAR & _).
    rewrite PWSNR in PV0R, PVAR.
    eapply implMD_bind.
    { eapply (NMSG F dR stR mR cR z' pv ma);
        [ exact AOK | exact MCR | exact ZM | exact MSGX | exact PV8X | lia | lia | exact OBR | exact FRMR ]. }
    cbv beta. intros [] dY stY msY POY.
    destruct POY as (y0 & yy1 & yy2 & yy3 & yy4 & yy5 & yy6 & yy7 & yy8 & yy9 & yy10 & yy11 & yy12 & yy13 & yy14 & FRY & fcY & mY & -> & FRMY & EdY & MCY & FRcY & PRY & MUY & WMY).
    cbn [snd] in EdY. subst dY. cbn [snd] in MCY.
    rewrite (ret_pc_even P_DP_RET_MSG) by (unfold P_DP_RET_MSG; cbn; lia).
    unfold wz.
    set (lZ := note_msg_siteO_r2.nm_lineP_r2 z') in *.
    change (vnote_d_r2 true lZ dR) with (vnote_d true lZ dR) in *.
    set (dZ := vnote_d true lZ dR) in *.
    set (cZ := vnote_vmc_f_r2 true lZ cR (zlength lZ) (vnote_emitted_r2 cR (zlength lZ))) in *.
    assert (LLZ : zlength lZ <= 239) by apply nm_line_len4.
    assert (EHZ : d_h dZ = d_h dR) by exact (proj1 (proj2 (vnote_d_same true lZ dR))).
    assert (PWSZ : pws cZ = pws cR) by (first [ (unfold cZ, pws, vnote_vmc_f_r2; reflexivity) | (subst cZ; unfold pws, vnote_vmc_f_r2; cbn; reflexivity) ]).
    assert (DIZ : dinv dZ) by (apply vnote_d_dinv; [exact LLZ| clear - OBR; lia| exact DIR]).
    assert (NTHNZ : nthN slot (d_h dZ) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |}) by (rewrite EHZ; exact NTHNR).
    assert (PWSNZ : nthN slot (pws cZ) 0 = pv) by (rewrite PWSZ; exact PWSNR).
    assert (MF0Z : mf (Z.of_nat k + 1) d dZ) by (eapply mf_trans; [exact MFR| apply vnote_d_mf; [exact LLZ| exact PCR]| lia| lia]).
    assert (AFZ : arm_frame d dZ) by (eapply mf_arm_frame; [exact MF0Z| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    (* ---- ret (rc_okZ rc): the accounting ---- *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    (* ==== +0x268c: next_out := 0 ; avail_out := 0 ; s11 := (rc != 0) ; s4 := SPF + 712 ; s3, s10, s6 put back ==== *)
    pose proof MCY as (LAY & LBLY & errvY & VY & RELY & WFY & BANDY & CHY & SCRY & HPY & LRY & AEFY & SOY & PAYY & CFGY & IB1Y & IB2Y & IB3Y & ERRY & UPY & URY & MEMIY & STY & AUXY).
    assert (HPSZ : h_p (nthN slot (d_h dZ) h_empty) = Some (ZO_def z' ds')) by (rewrite NTHNZ; reflexivity).
    destruct (LibRepCur_def_cells_r2 F dZ stY mY cZ slot z' ds' AOK MCY SLT HPSZ) as (_ & PVAY & (niY & aiY & noY & aoY & CNY & CAY & COY & CAOY)).
    rewrite PWSNZ in PVAY, CNY, CAY, COY, CAOY.
    destruct BANDY as (afY & rpY & PCY).
    pose proof (pconsts_cfg4 mY (ac_sp F) (ac_k F) afY rpY PCY) as C208Y. rewrite PKC in C208Y.
    eapply (dp_s8 _ (ac_sp F) pv rcv noY aoY _ _ _ mY FRY fcY);
      [ lia | lia | clear -A16; Z.div_mod_to_equations; lia | exact RCR | lia | lia | exact MEMIY | exact COY | exact CAOY | exact C208Y | ].
    intros mZ MUZ WMZ MIZ C24Z C32Z.
    assert (CNZ : rw_cells psegs mZ (pv + 0) [C8 niY]) by (eapply rw_cells_transport; [exact CNY| exact MUZ| exact WMZ| cbn; lia]).
    assert (CAZ : rw_cells psegs mZ (pv + 8) [C4 aiY]) by (eapply rw_cells_transport; [exact CAY| exact MUZ| exact WMZ| cbn; lia]).
    destruct (minvc_cur4 F dZ stY mY mZ cZ slot z' ds' hn' niY aiY (Z_to_bv 64 0) (Z_to_bv 64 0) _
                AOK MCY SLT NTHNZ eq_refl
                ltac:(eapply munch_weaken; [| exact MUZ]; unfold sub_fp; rewrite PWSNZ; intros a Ha; cbn [outside] in Ha |- *; lia)
                WMZ MIZ
                ltac:(rewrite PWSNZ; unfold zs_curwR; split; [exact CNZ| split; [exact CAZ| split; [exact C24Z| exact C32Z]]]))
      as (MCZ & PRYZ).
    (* ---- the four scratch bands at mZ ---- *)
    assert (RIDEZ : forall Ax csx, rw_cells psegs mR Ax csx -> ac_sp F <= Ax -> Ax + Z.of_nat (cells_size csx) <= ac_sp F + 1328 ->
              (Ax + Z.of_nat (cells_size csx) <= ac_sp F + 520 \/ ac_sp F + 1168 <= Ax) -> rw_cells psegs mZ Ax csx).
    { intros Ax csx X R1 R3 R2.
      assert (XY : rw_cells psegs mY Ax csx) by (eapply rw_cells_transport; [exact X| exact MUY| exact WMY| unfold noteW_G_r2, P_V_OFF; cbn; lia]).
      eapply rw_cells_transport; [exact XY| exact MUZ| exact WMZ| cbn; lia]. }
    assert (S0Z : rw_cells psegs mZ (ac_sp F) [CB 80 scr]) by (apply (RIDEZ _ _ S0r); [lia| cbn; lia| cbn; lia]).
    assert (SBhZ : rw_cells psegs mZ (ac_sp F + 264) [CB 8 hb]) by (apply (RIDEZ _ _ SBhr); [lia| cbn; lia| cbn; lia]).
    assert (HNZ : rw_cells psegs mZ (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (RIDEZ _ _ HNr); [lia| cbn; lia| cbn; lia]).
    assert (SH2Z : rw_cells psegs mZ (ac_sp F + 288) [CB 232 h2]) by (apply (RIDEZ _ _ SH2r); [lia| cbn; lia| cbn; lia]).
    assert (PCZ : rw_cells psegs mZ (ac_sp F + 1168) [C4 (Z_to_bv 64 pend)]) by (apply (RIDEZ _ _ PCr); [lia| cbn; lia| cbn; lia]).
    assert (LMZ : rw_cells psegs mZ (ac_sp F + 1172) [CB 48 lmid]) by (apply (RIDEZ _ _ LMr); [lia| cbn; lia| cbn; lia]).
    assert (BCZ : rw_cells psegs mZ (ac_sp F + 1220) [C4 (Z_to_bv 64 pbits)]) by (apply (RIDEZ _ _ BCr); [lia| cbn; lia| cbn; lia]).
    assert (PSCRZ : pscratch F mZ).
    { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0Z|]. split; [exists hb; exact SBhZ|]. split.
      - eapply rw_band4; [eapply rw_cat4; [exact HNZ| exact SH2Z| cbn; lia]| reflexivity].
      - eapply rw_band4; [eapply rw_cat4; [exact PCZ| eapply rw_cat4; [exact LMZ| exact BCZ| cbn; lia]| cbn; lia]| reflexivity]. }
    assert (PRAZ : presP F (winArmP F) m mZ).
    { eapply presP_trans; [exact PRAR|]. eapply presP_trans; [eapply presP_weakenO; [exact (winVP_arm F)| exact PRY]|]. exact PRYZ. }
    destruct (ACCT F 4 d dZ m mZ stY cZ (rc_okZ rcv) AOK NOK NLE NSK RCB MCZ PSCRZ PRAZ DIZ AFZ)
      as (WFCZ & VZ' & MEMIZ' & SP0 & SPB & PRIMEZ & TK).
    rewrite (rc_ok4 rcv).
    eapply (P_tails.tail_generic _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) cZ FRY fcY WFCZ mZ 4 (rc_okZ rcv));
      [lia| exact RCB| exact VZ'| exact PRIMEZ| exact MEMIZ'|].
    eapply TK. exact FRMY.
  Qed.

  (** the arm from deflatePending's return (target_run+0x2638) on: the note, the report if deflateParams wrote output, and
      end_from_msg4 (11-15 l.1020-1335; written as its own lemma for the     size gate: the main theorem's Qed) *)
  Lemma tail_note4 : forall F (d : DS) (m : mem) (slot : N) (z2 : zstrm) (ds' : deflate_state) (rcv : Z) (out : list Z)
      (hn' pv hnv pend pbits prc lvl strat oc A2' : Z) (scr hb h2 lmid : list byte) (d8 : DS) st2 mP (c7 : vmc) FR2 fcP
      (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 : word),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    -2^31 <= rcv < 2^31 -> (slot < 16)%N ->
    MINVC F d8 st2 mP c7 -> dinv d8 -> mf 6 d d8 -> d_pc d8 <= d_fe d8 -> d_out_bytes d8 + 239 * 3 < 2^63 ->
    nthN slot (d_h d8) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z2 ds'); h_n := hn' |} -> nthN slot (pws c7) 0 = pv ->
    -1 <= lvl <= 9 -> 0 <= strat <= 4 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
    rw_cells psegs mP (ac_sp F + P_PEND_OFF_r2) [C4 (Z_to_bv 64 pend)] ->
    rw_cells psegs mP (ac_sp F + P_BITS_OFF_r2) [C4 (Z_to_bv 64 pbits)] ->
    rw_cells psegs mP (pv + 32) [C4 (Z_to_bv 64 (oc - zlength out))] ->
    rw_cells psegs mP (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))] ->
    bytes_at psegs mP (A2' + 16) (to_bytes out) -> zlength out <= oc -> Forall (fun b => 0 <= b < 256) out -> 0 <= oc <= 16384 ->
    0 < A2' -> A2' mod 16 = 0 -> A2' + 16400 <= ATOP -> (A2' + 16400 <= AddrP.img_lo \/ AddrP.img_hi <= A2') ->
    16 <= pv -> pv + 112 <= ATOP -> (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
    rw_cells psegs mP (ac_sp F) [CB 80 scr] -> rw_cells psegs mP (ac_sp F + 264) [CB 8 hb] ->
    rw_cells psegs mP (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs mP (ac_sp F + 288) [CB 232 h2] ->
    rw_cells psegs mP (ac_sp F + 1172) [CB 48 lmid] -> presP F (winArmP F) m mP -> frm0 fcP ->
    evt psegs (fun ms' => implM psegs
                 ((znote ps_so set_so_ps (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ strat ++ s" rc=" ++ sdecZ rcv
                                          ++ s" pend=" ++ udecZ pend ++ s" bits=" ++ sdecZ pbits ++ nl);;;
                   match out with [] => ret tt | z0 :: l => zreport ps_so set_so_ps (s"  out") rcv (z0 :: l) end;;;
                   note_msg ps_so set_so_ps z2;;; ret (rc_okZ rcv)) d8) st2
                 (fun r st' ms'1 => implM psegs (accountD (Z.of_N 4) (fst r) (snd r)) st'
                                      (arm_postP librep hp F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'1) ms')
      (MS (mkR (Z_to_bv 64 P_DP_RET_PEND) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) g0 g1 g2
               (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 prc) g3 g4 g5 g6 g7 g8 g9 (Z_to_bv 64 strat) (Z_to_bv 64 rcv)
               (Z_to_bv 64 oc) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (Z.of_N 4)) (Z_to_bv 64 2) g10 g11 g12 g13)
          FR2 (Z_to_bv 64 P_DP_RET_PEND) fcP None mP (seg_rom psegs)).
  Proof.
    intros F d m slot z2 ds' rcv out hn' pv hnv pend pbits prc lvl strat oc A2' scr hb h2 lmid d8 st2 mP c7 FR2 fcP
           g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
           AOK NOK NLE NSK RCR SLT MCP DIQ MF08 PC8 OB8 NTHN8 PWSN7 LVR' STR' PENDR PBR PC10 BC10 C32P SOP OBAP OLEN OBY OCR
           Y1 Y2 Y4 Y5 PVL PVH PVI S0P SBhP HNP SH2P LMP PRAP FRMP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* ==== +0x2638: back from deflatePending: the note's six register arguments ; jal dsl_note ==== *)
    pose proof MCP as (LAP & LBLP & errvP & VP & RELP & WFP & BANDP & CHP & SCRP & HPP & LRP & AEFP & SOPx & PAYP & CFGP & IB1P & IB2P & IB3P & ERRP & UPP & URP & MEMIP & STP & AUXP).
    eapply (dp_s5 _ (ac_sp F) pend pbits (Z_to_bv 64 lvl) (Z_to_bv 64 strat) (Z_to_bv 64 rcv) mP FR2 fcP);
      [lia| lia| exact PENDR| exact PBR| exact MEMIP | exact PC10| exact BC10|].
    apply evt_done. cbv beta.
    set (ln1 := params_line4 lvl strat rcv pend pbits).
    change (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ strat ++ s" rc=" ++ sdecZ rcv ++ s" pend=" ++ udecZ pend
            ++ s" bits=" ++ sdecZ pbits ++ nl) with ln1.
    eapply implMD_bind.
    { eapply (NOTE F (ac_sp F) d8 st2 mP c7 ZF_def_params_lvl ln1
                [PA_i lvl; PA_i strat; PA_i rcv; PA_u pend; PA_i pbits] P_FMT_DEF_PARAMS [] []).
      - exact AOK.
      - exact MCP.
      - apply rw_cells_nil4; clear - CE ALO AL AAB AB47; lia.
      - cbn; lia.
      - exact A16.
      - unfold P_VNOTE_DEPTH_r2; clear - ALO; lia.
      - cbn [u64s map app]; apply bytes_at_nil; clear - CE ALO AL AAB AB47; lia.
      - vm_compute; reflexivity.
      - cbn [args_static_r2 arg_static_r2 app]. clear - LVR' STR' RCR PENDR PBR.
        repeat split; try lia;
          first [ rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32_gd4
                | apply unsigned_lit; lia
                | apply sx32_u32_low4; lia
                | apply sx32_i32_low4; lia ].
      - apply zline_def_params4; clear - LVR' STR' RCR PENDR PBR; lia.
      - vm_compute; reflexivity.
      - apply params_line4_len.
      - apply params_line4_bytes.
      - unfold zlength; cbn [length Z.of_nat]; lia.
      - clear - OB8; lia.
      - exact FRMP. }
    cbv beta. intros [] dN stN msN PON.
    destruct PON as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FRN & fcN & mN & -> & FRMN & EdN & MCN & FRcN & PRN & MUN & WMN).
    cbn [snd] in EdN. subst dN. cbn [snd] in MCN.
    change (vnote_d_r2 true ln1 d8) with (vnote_d true ln1 d8) in *.
    set (d9 := vnote_d true ln1 d8) in *.
    set (c9 := vnote_vmc_f_r2 true ln1 c7 (zlength ln1) (vnote_emitted_r2 c7 (zlength ln1))) in *.
    rewrite (ret_pc_even P_DP_RET_NOTE) by (unfold P_DP_RET_NOTE; cbn; lia).
    assert (LL1 : 1 <= zlength ln1 <= 239) by apply params_line4_len.
    pose proof (vnote_d_pcfe4 true ln1 d8) as (P9 & F9 & O9). fold d9 in P9, F9, O9.
    assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF08| apply vnote_d_mf; [lia| exact PC8]| lia| lia]).
    assert (DI9 : dinv d9) by (apply vnote_d_dinv; [lia| clear - OB8; lia| exact DIQ]).
    assert (PC9 : d_pc d9 <= d_fe d9) by (rewrite P9, F9; exact PC8).
    assert (OB9 : d_out_bytes d9 + 239 * 2 < 2^63) by (rewrite O9; clear - OB8 LL1; lia).
    assert (EH9 : d_h d9 = d_h d8) by exact (proj1 (proj2 (vnote_d_same true ln1 d8))).
    assert (PWS9 : pws c9 = pws c7) by (first [ (unfold c9, pws, vnote_vmc_f_r2; reflexivity) | (subst c9; unfold pws, vnote_vmc_f_r2; cbn; reflexivity) ]).
    assert (NTHN9 : nthN slot (d_h d9) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z2 ds'); h_n := hn' |}) by (rewrite EH9; exact NTHN8).
    assert (PWSN9 : nthN slot (pws c9) 0 = pv) by (rewrite PWS9; exact PWSN7).
    (* ---- the cells at mN: the stream's avail_out, the statics' sc_out, the frame's pieces (the note writes the stack below
       SPF, V's notes window and stdout: noteW_G_r2) ---- *)
    assert (C32N : rw_cells psegs mN (pv + 32) [C4 (Z_to_bv 64 (oc - zlength out))])
      by (eapply rw_cells_transport; [exact C32P| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF; cbn; lia]).
    assert (SON : rw_cells psegs mN (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))])
      by (eapply rw_cells_transport; [exact SOP| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF, PDSL_STATICS; cbn; lia]).
    assert (S0N : rw_cells psegs mN (ac_sp F) [CB 80 scr])
      by (eapply rw_cells_transport; [exact S0P| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF; cbn; lia]).
    assert (SBhN : rw_cells psegs mN (ac_sp F + 264) [CB 8 hb])
      by (eapply rw_cells_transport; [exact SBhP| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF; cbn; lia]).
    assert (HNN : rw_cells psegs mN (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)])
      by (eapply rw_cells_transport; [exact HNP| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF; cbn; lia]).
    assert (SH2N : rw_cells psegs mN (ac_sp F + 288) [CB 232 h2])
      by (eapply rw_cells_transport; [exact SH2P| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF; cbn; lia]).
    assert (LMN : rw_cells psegs mN (ac_sp F + 1172) [CB 48 lmid])
      by (eapply rw_cells_transport; [exact LMP| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF; cbn; lia]).
    assert (PCN : rw_cells psegs mN (ac_sp F + 1168) [C4 (Z_to_bv 64 pend)])
      by (eapply rw_cells_transport; [exact PC10| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF, P_PEND_OFF_r2; cbn; lia]).
    assert (BCN : rw_cells psegs mN (ac_sp F + 1220) [C4 (Z_to_bv 64 pbits)])
      by (eapply rw_cells_transport; [exact BC10| exact MUN| exact WMN| unfold noteW_G_r2, P_V_OFF, P_BITS_OFF_r2; cbn; lia]).
    assert (PRAN : presP F (winArmP F) m mN)
      by (eapply presP_trans; [exact PRAP| eapply presP_weakenO; [exact (winVP_arm F)| exact PRN]]).
    (* ==== the report, if the call wrote output ==== *)
    assert (OLN : 0 <= Z.of_nat (length out) <= oc) by (clear - OLEN; cbv beta delta [ZIface.zlength Prelim.zlength] in OLEN; lia).
    assert (C32L : rw_cells psegs mN (pv + 32) [C4 (Z_to_bv 64 (oc - Z.of_nat (length out)))]) by exact C32N.
    assert (OBAN : bytes_at psegs mN (A2' + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OBAP| exact MUN|].
      unfold to_bytes; rewrite length_map; unfold noteW_G_r2, P_V_OFF; cbn.
      clear - Y1 Y2 Y4 Y5 OLN OCR CE ALO AL AH; lia. }
    clear C32N.
    revert C32L OLN OBY OBAN.
    destruct out as [|ob obs]; intros C32L OLN OBY OBAN.
    + (* ===== no output: no report ; +0x265c falls to the note_msg call ===== *)
      assert (C32N : rw_cells psegs mN (pv + 32) [C4 (Z_to_bv 64 (oc - 0))]) by exact C32L.
      rewrite Z.sub_0_r in C32N.
      cbv iota. apply implMD_ret_bind4. cbv beta.
      apply implM_prefix'.
      eapply (dp_s6 _ (ac_sp F) pv oc oc (A2' + 16) (Z_to_bv 64 rcv) mN FRN fcN);
        [ lia | lia | lia | lia | clear - Y1 Y4 AH; lia | lia | lia | pose proof MCN as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMIN & _); exact MEMIN
        | exact C32N | exact SON | intros _ | intros X; exfalso; lia ].
      assert (OB9' : d_out_bytes d9 + 239 < 2^63) by (clear - OB9; lia).
      unfold wz.
      exact (end_from_msg4 F d m slot z2 ds' hn' rcv pv hnv pend pbits scr hb h2 lmid d9 stN mN c9 7%nat FRN fcN
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               AOK NOK NLE NSK RCR SLT MCN DI9 MF09 ltac:(repeat constructor) PC9 OB9' NTHN9 PWSN9
               S0N SBhN HNN SH2N PCN LMN BCN PRAN FRMN).
    + (* ===== the call wrote output: dsl_report(V, "  out", rc, sc_out, |out|) ===== *)
      assert (OPOS : 0 < Z.of_nat (length (ob :: obs))) by (cbn [length]; lia).
      cbv iota.
      apply implM_prefix'.
      eapply (dp_s6 _ (ac_sp F) pv oc (oc - Z.of_nat (length (ob :: obs))) (A2' + 16) (Z_to_bv 64 rcv) mN FRN fcN);
        [ lia | lia | lia | lia | clear - Y1 Y4 AH; lia | lia | lia | pose proof MCN as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMIN & _); exact MEMIN
        | exact C32L | exact SON | intros X; exfalso; lia | intros _ ].
      replace (oc - (oc - Z.of_nat (length (ob :: obs)))) with (Z.of_nat (length (ob :: obs))) by lia.
      apply evt_done.
      eapply implMD_bind.
      { eapply (REPORT F (ac_sp F) d9 stN mN c9 (s"  out") (ob :: obs) P_STR_OUT4 (A2' + 16) rcv []);
          [ exact AOK | exact MCN | apply rw_cells_nil4; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | vm_compute; reflexivity
          | cbn; lia
          | exact RCR
          | exact OBY | exact OBAN | clear - Y1; lia
          | cbv beta delta [ZIface.zlength Prelim.zlength]; clear - Y1 Y4 AH OLN OCR; lia
          | clear - OB9; lia
          | exact FRMN ]. }
      cbv beta. intros [] dR0 stR msR POR.
      destruct POR as (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & FRR & fcR & mR & -> & FRMR & EdR & MCR & FRcR & PRR & MUR & WMR).
      cbn [snd] in EdR. subst dR0. cbn [snd] in MCR.
      rewrite (ret_pc_even P_DP_MSG) by (unfold P_DP_MSG; cbn; lia).
      set (lR := firstn 239 (report_line (s"  out") rcv (ob :: obs))) in *.
      assert (LLR : zlength lR <= 239) by (subst lR; unfold zlength; rewrite length_firstn; clear; lia).
      change (vnote_d_r2 true lR d9) with (vnote_d true lR d9) in *.
      set (dR := vnote_d true lR d9) in *.
      set (cR := vnote_vmc_f_r2 true lR c9 (zlength lR) (vnote_emitted_r2 c9 (zlength lR))) in *.
      pose proof (vnote_d_pcfe4 true lR d9) as (PdR & FdR & OdR). fold dR in PdR, FdR, OdR.
      assert (EHR : d_h dR = d_h d9) by exact (proj1 (proj2 (vnote_d_same true lR d9))).
      assert (PWSR : pws cR = pws c9) by (first [ (unfold cR, pws, vnote_vmc_f_r2; reflexivity) | (subst cR; unfold pws, vnote_vmc_f_r2; cbn; reflexivity) ]).
      assert (DIR : dinv dR) by (apply vnote_d_dinv; [exact LLR| clear - OB9; lia| exact DI9]).
      assert (MF0R : mf 8 d dR) by (replace 8 with (7 + 1) by reflexivity; eapply mf_trans; [exact MF09| apply vnote_d_mf; [exact LLR| exact PC9]| lia| lia]).
      assert (PCR : d_pc dR <= d_fe dR) by (rewrite PdR, FdR; exact PC9).
      assert (OBR : d_out_bytes dR + 239 < 2^63) by (rewrite OdR; clear - OB9 LLR; cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte] in *; lia).
      assert (NTHNR : nthN slot (d_h dR) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z2 ds'); h_n := hn' |}) by (rewrite EHR; exact NTHN9).
      assert (PWSNR : nthN slot (pws cR) 0 = pv) by (rewrite PWSR; exact PWSN9).
      assert (RIDER : forall Ax csx, rw_cells psegs mN Ax csx -> ac_sp F <= Ax -> Ax + Z.of_nat (cells_size csx) <= ac_sp F + 1328 ->
                (Ax + Z.of_nat (cells_size csx) <= ac_sp F + 520 \/ ac_sp F + 1168 <= Ax) -> rw_cells psegs mR Ax csx).
      { intros Ax csx X R1 R3 R2. eapply rw_cells_transport; [exact X| exact MUR| exact WMR| unfold noteW_G_r2, P_V_OFF; cbn; lia]. }
      assert (PRAR : presP F (winArmP F) m mR) by (eapply presP_trans; [exact PRAN| eapply presP_weakenO; [exact (winVP_arm F)| exact PRR]]).
      assert (S0R : rw_cells psegs mR (ac_sp F) [CB 80 scr]) by (apply (RIDER _ _ S0N); [lia| cbn; lia| cbn; lia]).
      assert (SBhR : rw_cells psegs mR (ac_sp F + 264) [CB 8 hb]) by (apply (RIDER _ _ SBhN); [lia| cbn; lia| cbn; lia]).
      assert (HNR' : rw_cells psegs mR (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (RIDER _ _ HNN); [lia| cbn; lia| cbn; lia]).
      assert (SH2R : rw_cells psegs mR (ac_sp F + 288) [CB 232 h2]) by (apply (RIDER _ _ SH2N); [lia| cbn; lia| cbn; lia]).
      assert (PCR' : rw_cells psegs mR (ac_sp F + 1168) [C4 (Z_to_bv 64 pend)]) by (apply (RIDER _ _ PCN); [lia| cbn; lia| cbn; lia]).
      assert (LMR : rw_cells psegs mR (ac_sp F + 1172) [CB 48 lmid]) by (apply (RIDER _ _ LMN); [lia| cbn; lia| cbn; lia]).
      assert (BCR : rw_cells psegs mR (ac_sp F + 1220) [C4 (Z_to_bv 64 pbits)]) by (apply (RIDER _ _ BCN); [lia| cbn; lia| cbn; lia]).
      apply implM_prefix'. unfold wz.
      exact (end_from_msg4 F d m slot z2 ds' hn' rcv pv hnv pend pbits scr hb h2 lmid dR stR mR cR 8%nat FRR fcR
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               AOK NOK NLE NSK RCR SLT MCR DIR MF0R ltac:(repeat constructor) PCR OBR NTHNR PWSNR
               S0R SBhR HNR' SH2R PCR' LMR BCR PRAR FRMR).
  Qed.

  (** the arm from the deflateParams call (target_run+0x2620) through deflatePending's return, then tail_note4 (11-15
      l.887-1019; its own lemma for the     size gate: the main theorem's Qed). The facts come at m8, after the cursor stores. *)
  Lemma params_tail4 : forall F (d : DS) (m : mem) (slot : N) (z : zstrm) (ds : deflate_state) (hnv pv lvl strat oc A2' : Z)
      (ds' : deflate_state) (zr : ZRet) (prc pend pbits : Z) (scr hb h2 lmid : list byte) (d7 : DS) st2 m8 (c7 : vmc) FR2 fc2
      (o0 o1 o2 z13 h14 h15 h16 h17 o3 o4 o5 o6 : word),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> (slot < 16)%N ->
    MINVC F d7 st2 m8 c7 -> dinv d7 ->
    nthN slot (d_h d7) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |} ->
    nthN slot (pws c7) 0 = pv ->
    rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))] ->
    rw_cells psegs m8 pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m8 (pv + 8) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegs m8 (pv + 24) [C8 (Z_to_bv 64 (A2' + 16))] -> rw_cells psegs m8 (pv + 32) [C4 (Z_to_bv 64 oc)] ->
    -1 <= lvl <= 9 -> 0 <= strat <= 4 -> 0 <= oc <= 16384 ->
    ZArmsD.dslp_params_d2 ds lvl strat = false ->
    ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d7)) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false ->
    ZArmsD.dslp_params_c1 ds lvl strat = false ->
    DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d7)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat = (ds', zr) ->
    DeflateApi2.deflatePending14_m ds' = (prc, pend, pbits) ->
    let d8 := sd_h d7 (set_nthN slot (d_h d7) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) in
    nthN slot (d_h d8) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} ->
    mf 6 d d8 -> d_pc d8 <= d_fe d8 -> d_out_bytes d8 + 239 * 3 < 2^63 ->
    rw_cells psegs m8 (ac_sp F + 1168) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m8 (ac_sp F + 1220) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegs m8 (ac_sp F) [CB 80 scr] -> rw_cells psegs m8 (ac_sp F + 264) [CB 8 hb] ->
    rw_cells psegs m8 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs m8 (ac_sp F + 288) [CB 232 h2] ->
    rw_cells psegs m8 (ac_sp F + 1172) [CB 48 lmid] -> presP F (winArmP F) m m8 ->
    0 < A2' -> A2' mod 16 = 0 -> A2' + 16400 <= ATOP -> (A2' + 16400 <= AddrP.img_lo \/ AddrP.img_hi <= A2') ->
    16 <= pv -> pv + 112 <= ATOP -> (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
    frm0 fc2 ->
    evt psegs (fun ms' => implM psegs
                 ((znote ps_so set_so_ps (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ strat ++ s" rc=" ++ sdecZ (zr_rc zr)
                                          ++ s" pend=" ++ udecZ pend ++ s" bits=" ++ sdecZ pbits ++ nl);;;
                   match zr_output zr with [] => ret tt | z0 :: l => zreport ps_so set_so_ps (s"  out") (zr_rc zr) (z0 :: l) end;;;
                   note_msg ps_so set_so_ps (zr_strm zr);;; ret (rc_okZ (zr_rc zr))) d8) st2
                 (fun r st' ms'1 => implM psegs (accountD (Z.of_N 4) (fst r) (snd r)) st'
                                      (arm_postP librep hp F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'1) ms')
      (MS (mkR (Z_to_bv 64 P_DP_RET_PARAMS) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) o0 o1 o2
               (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 strat) z13 h14 h15 h16 h17
               (Z_to_bv 64 strat) (Z_to_bv 64 (Z.of_N 4)) (Z_to_bv 64 oc) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F)))
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (Z.of_N 4))
               (Z_to_bv 64 2) o3 o4 o5 o6)
          FR2 (Z_to_bv 64 P_DP_PARAMSF) fc2 None m8 (seg_rom psegs)).
  Proof.
    intros F d m slot z ds hnv pv lvl strat oc A2' ds' zr prc pend pbits scr hb h2 lmid d7 st2 m8 c7 FR2 fc2
           o0 o1 o2 z13 h14 h15 h16 h17 o3 o4 o5 o6
           AOK NOK NLE NSK SLT MC9 DI7 NTHN7 PWSN7 SO8 C0'' C8'' C24'' C32' LVR' STR' OCR ED2 EBAD EC1 ESP EPD d8
           NTHN8 MF08 PC8 OB8 L0_8 L3_8 S0_8 SBh_8 HN_8 SH2_8 LM_8 PRA8 Y1 Y2 Y4 Y5 PVL PVH PVI FRM2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (hn' := Z.lor hnv DEF_USED) in *.
    set (gzh := hd_lookup (zt_heads (d_t d7)) (ds_gzhead ds)) in *.
    set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn' |}) in *.
    (* ==== deflateParams(s, level, strategy) at the call site (deflateParams_siteO_r2) ==== *)
    eapply evt_cut.
    { rewrite <- PWSN7.
      eapply (deflateParams_siteO_r2 F d7 st2 m8 c7 slot z ds hn' lvl strat oc (A2' + 16));
        [ exact AOK | exact MC9 | exact DI7 | exact SLT | exact NTHN7 | exact (ZdHdrpApiU.used_set hnv) | exact SO8
        | rewrite PWSN7; unfold zs_curwR; rewrite Z.add_0_r; split; [exact C0''| split; [exact C8''| split; [exact C24''| exact C32']]]
        | clear - Y1 Y4 AH; lia
        | lia | lia | lia | exact ED2 | right; exact EBAD | exact EC1
        | unfold P_DP_RET_PARAMS; cbn; reflexivity | exact FRM2 ]. }
    intros msQ POQ. unfold dpar_postO in POQ. fold gzh in POQ. rewrite ESP in POQ. cbv beta iota in POQ.
    destruct POQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fcQ & mQ & -> & FRMQ & RCR
                     & MCQ & DIQ & CURQ & OLEN & OBY & OBAQ & SOQ & PRPQ).
    fold e2 d8 in MCQ, DIQ. change (def_slot_set d7 slot (zr_strm zr) ds' hn') with d8 in MCQ, DIQ.
    rewrite (ret_pc_even P_DP_RET_PARAMS) by (unfold P_DP_RET_PARAMS; cbn; lia).
    rewrite ?PWSN7. unfold wz.
    (* ==== +0x2624: back from deflateParams: s3 := rc ; the deflatePending call's registers ==== *)
    eapply (dp_s4 _ (ac_sp F) pv (Z_to_bv 64 (zr_rc zr)) mQ FR2 fcQ); [lia| lia|].
    assert (L0Q : rw_cells psegs mQ (ac_sp F + 1168) [C4 (Z_to_bv 64 0)]) by kpV L0_8 PRPQ.
    assert (L3Q : rw_cells psegs mQ (ac_sp F + 1220) [C4 (Z_to_bv 64 0)]) by kpV L3_8 PRPQ.
    (* ==== deflatePending(s, &pend, &bits) at the call site (deflatePending_siteO_r2) ==== *)
    eapply evt_cut.
    { rewrite <- PWSN7.
      eapply (deflatePending_siteO_r2 F d8 st2 mQ c7 slot (zr_strm zr) ds' hn' (Z_to_bv 64 0) (Z_to_bv 64 0));
        [ exact AOK | exact MCQ | exact SLT | exact NTHN8 | exact L0Q | exact L3Q | unfold P_DP_RET_PEND; cbn; reflexivity | exact FRMQ ]. }
    intros msP POP. unfold dpd_postO in POP. rewrite EPD in POP. cbv beta iota in POP.
    destruct POP as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & fcP & mP & -> & FRMP & PRCR & PENDR & PBR
                     & MCP & PC10 & BC10 & PRQP0 & MUP & WMP).
    pose proof (pend_cells4 ds' prc pend pbits EPD) as [PCe BCe]. rewrite PCe in PC10. rewrite BCe in BC10.
    rewrite (ret_pc_even P_DP_RET_PEND) by (unfold P_DP_RET_PEND; cbn; lia).
    rewrite ?PWSN7. unfold wz.
    assert (PRQP : presP F (winArmP F) mQ mP).
    { eapply presP_weakenO; [| exact PRQP0]. intros a [Ha|Ha]; unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF, P_PEND_OFF_r2, P_BITS_OFF_r2 in *; lia. }
    (* ---- the frame pieces, the stream's avail_out, the statics' sc_out and the output bytes ride from m8 to mP ---- *)
    assert (RIDEP : forall Ax csx, rw_cells psegs m8 Ax csx -> ac_sp F <= Ax ->
              (Ax + Z.of_nat (cells_size csx) <= ac_sp F + 520 \/ (ac_sp F + 1172 <= Ax /\ Ax + Z.of_nat (cells_size csx) <= ac_sp F + 1220)) ->
              rw_cells psegs mP Ax csx).
    { intros Ax csx X R1 R2.
      assert (XQ : rw_cells psegs mQ Ax csx).
      { eapply rw_cells_presP_keepO; [exact X| exact PRPQ| exact R1| lia|]. intros a Ha Y. unfold winVP, P_V_OFF in Y. lia. }
      eapply rw_cells_transport; [exact XQ| exact MUP| exact WMP| unfold P_PEND_OFF_r2, P_BITS_OFF_r2; cbn; lia]. }
    assert (S0P : rw_cells psegs mP (ac_sp F) [CB 80 scr]) by (apply (RIDEP _ _ S0_8); [lia| cbn; lia]).
    assert (SBhP : rw_cells psegs mP (ac_sp F + 264) [CB 8 hb]) by (apply (RIDEP _ _ SBh_8); [lia| cbn; lia]).
    assert (HNP : rw_cells psegs mP (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (RIDEP _ _ HN_8); [lia| cbn; lia]).
    assert (SH2P : rw_cells psegs mP (ac_sp F + 288) [CB 232 h2]) by (apply (RIDEP _ _ SH2_8); [lia| cbn; lia]).
    assert (LMP : rw_cells psegs mP (ac_sp F + 1172) [CB 48 lmid]) by (apply (RIDEP _ _ LM_8); [lia| cbn; lia]).
    pose proof CURQ as (_ & _ & _ & C32Q). rewrite PWSN7 in C32Q.
    assert (C32P : rw_cells psegs mP (pv + 32) [C4 (Z_to_bv 64 (oc - zlength (zr_output zr)))])
      by (eapply rw_cells_transport; [exact C32Q| exact MUP| exact WMP| unfold P_PEND_OFF_r2, P_BITS_OFF_r2; cbn; clear - PVH CE ALO; lia]).
    assert (SOP : rw_cells psegs mP (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))])
      by (eapply rw_cells_transport; [exact SOQ| exact MUP| exact WMP| unfold P_PEND_OFF_r2, P_BITS_OFF_r2, PDSL_STATICS; cbn; clear - CE ALO AL; lia]).
    assert (OLN : 0 <= Z.of_nat (length (zr_output zr)) <= oc) by (clear - OLEN; cbv beta delta [ZIface.zlength Prelim.zlength] in OLEN; lia).
    assert (OBAP : bytes_at psegs mP (A2' + 16) (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [exact OBAQ| exact MUP|].
      unfold to_bytes; rewrite length_map; unfold P_PEND_OFF_r2, P_BITS_OFF_r2; cbn.
      clear - Y1 Y4 OLN OCR CE ALO AL AH; lia. }
    assert (PRAP : presP F (winArmP F) m mP).
    { eapply presP_trans; [exact PRA8|]. eapply presP_trans; [eapply presP_weakenO; [exact (winVP_arm F)| exact PRPQ]|]. exact PRQP. }
    (* ==== +0x2638 on: the note, the report, the end (tail_note4) ==== *)
    exact (tail_note4 F d m slot (zr_strm zr) ds' (zr_rc zr) (zr_output zr) hn' pv hnv pend pbits prc lvl strat oc A2' scr hb h2 lmid
             d8 st2 mP c7 FR2 fcP _ _ _ _ _ _ _ _ _ _ _ _ _ _
             AOK NOK NLE NSK RCR SLT MCP DIQ MF08 PC8 OB8 NTHN8 PWSN7 LVR' STR' PENDR PBR PC10 BC10 C32P SOP OBAP OLEN OBY OCR
             Y1 Y2 Y4 Y5 PVL PVH PVI S0P SBhP HNP SH2P LMP PRAP FRMP).
  Qed.

  Theorem dparams_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 4%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hb & SBh) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBh, SB1, SB2.
    (* ---- the model ---- *)
    apply implMD_bind_cps4.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 4%N d) with (zstepD 4%N d).
    rewrite Z4. unfold ZArmsGen.op_def_params_r2.
    unfold arm_regsP. rewrite <- P_DP_ENTRY_arm. unfold wz in *.
    (* ---- the hn word at SPF + 280: the line band as [C8 | CB 232] ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?b :: CB 232 ?cc :: _) => set (h1 := b) in SBs; set (h2 := cc) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w280 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
    clear SBw.
    (* ==== +0x750: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (dp_s0 _ (ac_sp F) (Z_to_bv 64 w280) m FR fc); [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact MEMI| exact HN0|].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1) by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_armA4 F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
      constructor; [cbn; right; right; right; left; lia| constructor]. }
    assert (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 80 scr]) by tr4 SB0 MU1 WM1.
    assert (SBh_1 : rw_cells psegs m1 (ac_sp F + 264) [CB 8 hb]) by tr4 SBh MU1 WM1.
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 288) [CB 232 h2]) by tr4 SH2 MU1 WM1.
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + 1168) [CB 56 loc]) by tr4 SB2 MU1 WM1.
    (* ==== want_def(V, &hn = SPF + 280) ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { eapply (want_def_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_DP_RET_WD) by (unfold P_DP_RET_WD; cbn; lia).
    unfold wz in *.
    assert (PR12 : presP F (winArmP F) m1 m2) by (eapply presP_weakenO; [exact (hn280_arm F)| exact PR2]).
    assert (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 80 scr]) by kpH S0_1 PR2.
    assert (SBh_2 : rw_cells psegs m2 (ac_sp F + 264) [CB 8 hb]) by kpH SBh_1 PR2.
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 288) [CB 232 h2]) by kpH SH2_1 PR2.
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 1168) [CB 56 loc]) by kpH SB2_1 PR2.
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    (* ==== lv <- dsl_choice 11 ;; stc <- dsl_choice 5 : the model ==== *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    destruct PRE2 as (_ & _ & _ & _ & PL2 & PCFE2 & FEPL2 & _ & _).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog d2)) in *.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB4 & REL4 & WF4 & K4). fold P in UB4.
    pose proof (u8D_prstep d2) as PS4.
    unfold choiceD. destruct (u8D d2) as [b1 d4] eqn:EU4. cbn [fst snd N.eqb] in UB4, REL4, WF4, K4, PS4 |- *.
    set (c4 := set_pc c2 (u8_pc c2)) in *.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (UB5 & REL5 & WF5 & K5).
    pose proof K4 as (K4P & _). rewrite K4P in UB5. fold P in UB5.
    pose proof (u8D_prstep d4) as PS5.
    unfold choiceD. destruct (u8D d4) as [b2 d5] eqn:EU5. cbn [fst snd N.eqb] in UB5, REL5, WF5, K5, PS5 |- *.
    set (c5 := set_pc c4 (u8_pc c4)) in *.
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (prstep_mf _ _ PS4 PC2) as MF24.
    assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF24); pose proof (mf_fe _ _ _ MF24); lia).
    pose proof (prstep_mf _ _ PS5 PC4) as MF45.
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45); pose proof (mf_fe _ _ _ MF45); lia).
    assert (MF05 : mf 6 d d5).
    { replace 6 with (6 + 0 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF24| lia| lia]| exact MF45| lia| lia]. }
    pose proof (prstep_dinv _ _ PS4 PC2 DI2) as DI4. pose proof (prstep_dinv _ _ PS5 PC4 DI4) as DI5.
    assert (K25 : dkeep d2 d5) by (eapply dkeep_trans; [exact K4| exact K5]).
    pose proof K25 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
    pose proof (u8_val_range c2 P) as BR1. rewrite <- UB4 in BR1.
    pose proof (u8_val_range c4 P) as BR2. rewrite <- UB5 in BR2.
    assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| exact (conj (Z.le_refl 0) ltac:(lia)) || (rewrite WRES; lia)]. }
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    (* ==== +0x760: the two operand bytes INLINE ==== *)
    apply implM_prefix'.
    eapply (dp_s1 _ (ac_sp F) pv c2 P m2 FR2 fc2);
      [ lia | lia | exact V2 | exact WFC2 | exact MEMI2
      | rewrite F1; unfold u8ro; exact PAY2
      | exact PL2
      | subst P; rewrite to_bytes_length in PL2; zlen4; clear - F1 PL2 PTOP2 CE ALO AL; lia
      | exact PCFE2 | exact FEPL2 | exact PVR | ].
    intros m3 z10 z13 z14 w9 w18.
    rewrite (obyte_u8_4 c2 P). cbv beta iota.
    change (obyte (mv_frame_end c2) P (u8_pc c2)) with (obyte (mv_frame_end c4) P (mv_pc c4)).
    rewrite (obyte_u8_4 c4 P). cbv beta iota.
    intros -> -> V3 MU3 WM3 MI3.
    replace (set_pc c2 (u8_pc c4)) with c5 in V3 by (subst c5 c4; destruct c2; reflexivity).
    rewrite <- UB4, <- UB5.
    assert (BAND3 : PCONSTS_any F m3) by (eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
    assert (EHV5 : mv_h c5 = mv_h c2 /\ mv_arena c5 = mv_arena c2 /\ pws c5 = pws c2) by (subst c5 c4; unfold pws; destruct c2; repeat split; reflexivity).
    destruct EHV5 as (EHV5 & EAR5 & PWS5).
    assert (WB23 : wbelow [(ac_sp F + 536, ac_sp F + 544)] (ac_lo F) (ac_sp F + P_LOCALS_OFF))
      by (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; clear - CE ALO AL; lia).
    assert (MC3 : MINVC F d5 st2 m3 c5).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d2 d5 st2 m2 m3 _ c2 c5);
        first [ exact AOK| exact MC2| exact BAND3| exact MU3| exact WM3| exact WB23| exact MI3| exact ST3| exact REL5| exact WF5| exact V3
              | assumption| reflexivity]. }
    assert (PR23 : presP F (winArmP F) m2 m3).
    { eapply (presP_armA4 F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
      constructor; [cbn; right; right; right; left; lia| constructor]. }
    assert (S0_3 : rw_cells psegs m3 (ac_sp F) [CB 80 scr]) by tr4 S0_2 MU3 WM3.
    assert (SBh_3 : rw_cells psegs m3 (ac_sp F + 264) [CB 8 hb]) by tr4 SBh_2 MU3 WM3.
    assert (SH2_3 : rw_cells psegs m3 (ac_sp F + 288) [CB 232 h2]) by tr4 SH2_2 MU3 WM3.
    assert (SB2_3 : rw_cells psegs m3 (ac_sp F + 1168) [CB 56 loc]) by tr4 SB2_2 MU3 WM3.
    assert (HN3 : rw_cells psegs m3 (ac_sp F + 280) [C8 hw]) by tr4 HN2 MU3 WM3.
    (* the locals band at m3 as [C4 j0 | CB 48 | C4 j3] (deflatePending's outputs at +1168 and +1220) *)
    destruct (locals_split4 m3 (ac_sp F + 1168) loc SB2_3) as (j0 & j3 & lmid & L0 & LM & L3).
    replace (ac_sp F + 1168 + 4) with (ac_sp F + 1172) in LM by lia.
    replace (ac_sp F + 1168 + 52) with (ac_sp F + 1220) in L3 by lia.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3' & REL3' & WF3' & BAND3' & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3' & AUX3).
    assert (PR03 : presP F (winArmP F) m m3) by (eapply presP_trans; [exact PR01| eapply presP_trans; [exact PR12| exact PR23]]).
    (* the statics' sc_out cell at m3 *)
    pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [_ SCC2']. cbn [cells_size csize Nat.add] in SCC2'.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC2') as [SO16 _]. cbn [cells_size csize Nat.add] in SO16.
    change (Z.of_nat 8) with 8 in SO16.
    replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) in SO16 by lia.
    clear SCC2'.
    assert (IN2L : In (p2', A2', 16400) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    assert (HN3' : rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (rewrite MState.Z_to_bv_bv_unsigned; exact HN3).
    pose proof (bv_unsigned_in_range 64 hw) as HWR. unfold bv_modulus in HWR. change (2 ^ Z.of_N 64) with (2^64) in HWR.
    (* ==== +0x1494: pend := 0 ; bits := 0 ; s11 := 2 ; the two NULL tests ==== *)
    eapply (dp_s2 _ (ac_sp F) pv (A2' + 16) (bv_unsigned hw) j0 j3 m3 FR2 fc2);
      [ lia | lia | clear -A16; Z.div_mod_to_equations; lia | exact PVR | clear - Y1 Y4 AH; lia | exact HWR
      | exact MI3 | exact L0 | exact L3 | exact SO16 | exact HN3' | | ].
    - (* ===== s == NULL (sc_out is never NULL): DSL_SKIP ===== *)
      intros m4 z10' [PV0|SO0]; [| exfalso; clear - SO0 Y1; lia].
      intros MU4 WM4 MI4 L0' L3'. apply evt_done.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      cbv beta iota.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (V4 : VAT psegs m4 (ac_sp F + 520) c5).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; try unfold VSIZE; cbn; lia]. }
      assert (MC4 : MINVC F d5 st2 m4 c5).
      { eapply (minvc_step1224 librep hp LR_FRAME LR_VM F d5 d5 st2 m3 m4 _ c5 c5);
          first [ exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact V4| exact REL5| exact WF5| reflexivity
                | (eapply pconsts_transport; [exact BAND3| exact MU4| exact WM4| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia])
                | (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia])
                | (unfold wbelow; repeat constructor; cbn; lia)]. }
      assert (PR34 : presP F (winArmP F) m3 m4).
      { eapply (presP_armA4 F st2 LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | intros iv []].
        constructor; [cbn; right; right; right; left; lia|]. constructor; [cbn; right; right; right; left; lia| constructor]. }
      assert (PRA4 : presP F (winArmP F) m m4) by (eapply presP_trans; [exact PR03| exact PR34]).
      assert (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 80 scr]) by tr4 S0_3 MU4 WM4.
      assert (SBh_4 : rw_cells psegs m4 (ac_sp F + 264) [CB 8 hb]) by tr4 SBh_3 MU4 WM4.
      assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 288) [CB 232 h2]) by tr4 SH2_3 MU4 WM4.
      assert (HN4 : rw_cells psegs m4 (ac_sp F + 280) [C8 hw]) by tr4 HN3 MU4 WM4.
      assert (LM4 : rw_cells psegs m4 (ac_sp F + 1172) [CB 48 lmid]) by tr4 LM MU4 WM4.
      assert (PSCR4 : pscratch F m4).
      { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_4|]. split; [exists hb; exact SBh_4|]. split.
        - eapply rw_band4; [eapply rw_cat4; [exact HN4| exact SH2_4| cbn; lia]| reflexivity].
        - eapply rw_band4; [eapply rw_cat4; [exact L0'| eapply rw_cat4; [exact LM4| exact L3'| cbn; lia]| cbn; lia]| reflexivity]. }
      assert (AF5 : arm_frame d d5) by (eapply mf_arm_frame; [exact MF05| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (ACCT F 4 d d5 m m4 st2 c5 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC4 PSCR4 PRA4 DI5 AF5)
        as (WFC4 & V4' & MEMI4' & SP0 & SPB & PRIME4 & TK).
      eapply (P_tails.tail_generic _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c5 FR2 fc2 WFC4 m4 4 DSL_SKIP);
        [lia| unfold DSL_SKIP; lia| exact V4'| exact PRIME4| exact MEMI4'|].
      eapply TK. exact FRM2.
    - (* ===== both there: the stream at pv, sc_out = A2' + 16 ===== *)
      intros m4 PNZ SNZ MU4 WM4 MI4 L0' L3'.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; clear - WRES PNZ; lia].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      cbv beta iota in HWE. subst hw.
      rewrite (unsigned_lit hnv HNR).
      assert (HN256 : 0 <= Z.lor hnv 256 < 2^64) by (apply lor256_u64_4; exact HNR).
      (* ---- the invariant at m4 (the two locals zeroed) ---- *)
      assert (V4 : VAT psegs m4 (ac_sp F + 520) c5).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; try unfold VSIZE; cbn; lia]. }
      assert (BAND4 : PCONSTS_any F m4) by (eapply pconsts_transport; [exact BAND3| exact MU4| exact WM4| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]).
      assert (MC4 : MINVC F d5 st2 m4 c5).
      { eapply (minvc_step1224 librep hp LR_FRAME LR_VM F d5 d5 st2 m3 m4 _ c5 c5);
          first [ exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact V4| exact REL5| exact WF5| exact BAND4| exact ST4| reflexivity
                | (unfold wbelow; repeat constructor; cbn; lia)]. }
      assert (PR34 : presP F (winArmP F) m3 m4).
      { eapply (presP_armA4 F st2 LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | intros iv []].
        constructor; [cbn; right; right; right; left; lia|]. constructor; [cbn; right; right; right; left; lia| constructor]. }
      pose proof MC4 as (LAq & LBLq & errvq & Vq & RELq & WFq & BANDq & CHq & SCRq & HPq & LRq & AEFq & SOq & PAYq & CFGq & IB1q & IB2q & IB3q & ERRq & UPq & URq & MEMIq & STq & AUXq).
      pose proof (u8_pre_ofA hp F d5 st2 m4 c5 LAq LBLq AOK Vq RELq WFq CHq HPq IB1q IB2q IB3q) as (WFC5 & _ & _ & _).
      assert (NTHN5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite E5H; exact NTH).
      assert (PWSN5 : nthN slot (pws c5) 0 = pv) by (rewrite PWS5; exact PWSL).
      assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
      pose proof (vw_h_len _ WF5) as HL5.
      (* ---- the model: the match, zt_out_ok, the first hstore (n | DEF_USED) ---- *)
      apply evt_done. cbn beta iota zeta.
      first [rewrite T23 | rewrite E5T, T23]. cbn [negb].
      apply implMD_modify_bind.
      set (hn' := Z.lor hnv DEF_USED) in *.
      set (e1 := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn' |}) in *.
      set (d6 := sd_h d5 (set_nthN slot (d_h d5) e1)) in *.
      apply implM_prefix'.
      (* ---- the hset's relation and machine (the copy at +0x14c4) ---- *)
      assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5) h_empty) = h_kind e1 -> nthN j (pws c5) 0 <> pv).
      { intros j Hj Hk. rewrite <- PWSN5.
        apply (LR_WORDS_APART m4 d5 (pws c5) LAq LBLq j slot LRq); [lia| exact SLT| lia| |].
        - assert (INj : In (nthN j (d_h d5) h_empty) (d_h d5)) by (rewrite nthN_nth; apply nth_In; lia).
          pose proof (LR_KINDS m4 d5 (pws c5) LAq LBLq _ LRq INj) as ((KD & _) & _).
          unfold e1 in Hk. cbn [h_kind] in Hk. destruct (KD Hk) as (zj & dsj & Ej). rewrite Ej. discriminate.
        - rewrite NTHN5. discriminate. }
      destruct (hsetP_rel hp (ac_pay F) (ac_cfg F) d5 c5 slot e1 pv (Z.lor hnv 256) RELq WFq WFC5 SLT
                  PWSN5 ltac:(rewrite NTHN5; reflexivity) FIRST
                  ltac:(unfold e1; cbn [h_n]; reflexivity) ltac:(unfold e1; cbn [h_p]; apply LR_HP_SOME; lia) PVR HN256
                  ltac:(unfold e1; cbn [h_kind]; unfold K_DEF; lia)) as (EH & REL6 & WFC6 & PWS6).
      change (h_kind e1) with 3 in EH, REL6, WFC6, PWS6.
      replace (ac_sp F + 728) with (ac_sp F + 520 + 208) by lia.
      eapply (hsetP_14c4 _ (ac_sp F + 520) c5 pv (Z.lor hnv 256) m4 FR2 fc2);
        [ exact V4 | exact WFC5 | exact MI4 | exact PVR | exact HN256 | lia | unfold VSIZE; lia | ].
      intros h14 h15 h16 h17 m5 MU45 WM45 MI5 V5. rewrite EH in V5.
      set (c6 := hset_cP c5 slot 3 pv (Z.lor hnv 256)) in *.
      assert (DI6 : dinv d6) by (unfold d6, e1; apply hstore_dinv4; [exact DI5| reflexivity| unfold K_DEF; lia| exact HN256]).
      assert (NTHN6 : nthN slot (d_h d6) h_empty = e1) by (unfold d6; rewrite d_h_sd_h4; apply nthN_set_nthN_same4; rewrite HL5; lia).
      assert (PWSN6 : nthN slot (pws c6) 0 = pv) by (rewrite PWS6; exact PWSN5).
      assert (LR6 : librep m4 d6 (pws c6) LAq LBLq).
      { rewrite PWS6. exact (LR_DEF_HN_SET m4 d5 (pws c5) LAq LBLq slot z ds hnv st2 (ac_lb F) LRq HPq (proj2 (di_ids _ DI5)) SLT NTHN5). }
      assert (BAND5 : PCONSTS_any F m5) by (eapply pconsts_transport; [exact BAND4| exact MU45| exact WM45| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST4| exact MU45| exact WM45| cbn; lia]).
      assert (MC6 : MINVC F d6 st2 m5 c6).
      { eapply (minvc_reframe_h4 librep hp LR_FRAME F d5 d6 st2 m4 m5 _ c5 c6 LAq LBLq errvq);
          try first [exact Vq| exact RELq| exact WFq| exact CHq| exact SCRq| exact HPq| exact LR6| exact AEFq| exact SOq| exact PAYq| exact CFGq
                    | exact IB1q| exact IB2q| exact IB3q| exact ERRq| exact URq| exact UPq| exact AUXq| exact AOK| exact BAND5| exact MU45| exact WM45| exact MI5
                    | exact ST5| exact V5| exact REL6| reflexivity].
        all: first [apply di_wf; exact DI6| (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia)]. }
      assert (PR45 : presP F (winArmP F) m4 m5).
      { eapply (presP_armA4 F st2 LAq LBLq m4 m5 _ []); [exact HPq| exact AOK| exact MU45| exact WM45| | intros iv []].
        constructor; [cbn; right; right; right; left; lia| constructor]. }
      (* ---- the slot's stream at m5: its cursor cells ---- *)
      assert (HPS6 : h_p (nthN slot (d_h d6) h_empty) = Some (ZO_def z ds)) by (rewrite NTHN6; reflexivity).
      destruct (LibRepCur_def_cells_r2 F d6 st2 m5 c6 slot z ds AOK MC6 SLT HPS6) as (PV0' & PVA & (ni & ai & no & ao & CN & CA & CO & CAO)).
      rewrite PWSN6 in PV0', PVA, CN, CA, CO, CAO. rewrite Z.add_0_r in CN.
      (* the slot's z_stream lies in a non-scratch arena block (LR_ZSTRM), whose range RHEAP bounds (11-15: def_slot_lowO) *)
      pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6' & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6' & _).
      destruct (LR_ZSTRM m5 d6 (pws c6) LA6 LBL6 slot (ZO_def z ds) LR6' SLT HPS6 eq_refl) as (sp6 & SA6 & st6 & INs6 & SL1 & SL2).
      rewrite PWSN6 in SL1, SL2.
      assert (INs6L : In (sp6, SA6, st6) (ac_lb F ++ LA6 ++ LBL6))
        by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INs6).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6 INs6L) as (SR1 & SR2 & SR3 & SR4 & SR5). cbn in SR1, SR2, SR3, SR4, SR5.
      (* ==== +0x2588: next_in := 0 ; avail_in := 0 ; next_out := sc_out ==== *)
      eapply (dp_s3a _ pv (A2' + 16) ni ai no m5 FR2 fc2);
        [ lia | lia | clear - Y1 Y4 AH; lia | exact MI5 | exact CN | exact CA | exact CO | ].
      intros m6 MU56 WM56 MI6 C0' C8' C24'.
      assert (CAO6 : rw_cells psegs m6 (pv + 32) [C4 ao]) by (eapply rw_cells_transport; [exact CAO| exact MU56| exact WM56| cbn; lia]).
      destruct (minvc_cur4 F d6 st2 m5 m6 c6 slot z ds hn' (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (A2' + 16)) ao _
                  AOK MC6 SLT NTHN6 eq_refl
                  ltac:(eapply munch_weaken; [| exact MU56]; unfold sub_fp; rewrite PWSN6; intros a Ha; cbn [outside] in Ha |- *; lia)
                  WM56 MI6
                  ltac:(rewrite PWSN6; unfold zs_curwR; rewrite Z.add_0_r; split; [exact C0'| split; [exact C8'| split; [exact C24'| exact CAO6]]]))
        as (MC7 & PR56).
      (* ==== oc <- dsl_bounded Lz SC_OUT: the model, then the bounded u16 INLINE at +0x2594 ==== *)
      apply evt_done. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_bounded Lz SC_OUT) (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|].
      change SC_OUT with 16384%N.
      pose proof MC7 as (LA7 & LBL7 & errv7 & V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & STF7 & AUX7).
      pose proof (u8_pre_ofA hp F d6 st2 m6 c6 LA7 LBL7 AOK V7 REL7 WF7 CH7 HP7 IB17 IB27 IB37) as (WFC7 & PRE7 & _ & PTOP7).
      assert (EP6 : d_prog d6 = d_prog d2) by (first [exact E5P | (unfold d6; cbn; exact E5P)]).
      rewrite EP6 in PRE7. try rewrite EP6 in PTOP7. fold P in PRE7. try fold P in PTOP7.
      destruct PRE7 as (_ & _ & _ & _ & PL7 & PCFE7 & FEPL7 & _ & _).
      pose proof REL7 as (G1 & G2 & G3 & G4 & G5 & Grest).
      pose proof (bounded_sim4 hp (ac_pay F) (ac_cfg F) d6 c6 REL7 WF7) as (BB & BR & BW & BK). rewrite EP6 in BB, BR. fold P in BB, BR.
      assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (vw_cur _ (di_wf _ DI6)); lia).
      pose proof (boundedD_facts4 16384%N d6 PC6) as (MF67 & DI67).
      pose proof (DI67 DI6) as DI7. clear DI67.
      destruct (boundedD 16384%N d6) as [ocn d7] eqn:EB7. cbn [fst snd] in BB, BR, BW, BK, MF67, DI7 |- *.
      set (c7 := set_pc c6 (u16_pc c6 P)) in *.
      set (oc := Z.of_N ocn) in *.
      assert (U16R : 0 <= u16_val c6 P < 65536) by (unfold u16_val; apply (u16_bounds _ _ _ PCFE7)).
      assert (OCE : oc = u16_val c6 P mod 16385) by exact BB.
      assert (OCR : 0 <= oc <= 16384) by (rewrite OCE; pose proof (Z.mod_pos_bound (u16_val c6 P) 16385 ltac:(lia)); lia).
      pose proof BK as (E7P & E7C & E7F & E7H & E7T & E7A & E7B & E7S & E7N & E7OB & E7OW & E7DG & E7TE).
      assert (EHV7 : mv_h c7 = mv_h c6 /\ mv_arena c7 = mv_arena c6 /\ pws c7 = pws c6) by (unfold c7, pws; repeat split; reflexivity).
      destruct EHV7 as (EHV7 & EAR7 & PWS7).
      apply implM_prefix'.
      assert (EFE6 : mv_frame_end c2 = mv_frame_end c6) by (first [reflexivity | (subst c7 c6 c5 c4; destruct c2; reflexivity)]).
      assert (EPC6 : u8_pc c4 = mv_pc c6) by (first [reflexivity | (subst c7 c6 c5 c4; destruct c2; reflexivity)]).
      rewrite EFE6, EPC6.
      eapply (dp_s3b _ (ac_sp F) c6 P m6 FR2 fc2);
        [ lia | lia | exact V7 | exact WFC7 | exact MI6
        | rewrite G1; unfold u8ro; unfold P; rewrite <- EP6; exact PAY7
        | exact PL7
        | subst P; rewrite to_bytes_length in PL7; zlen4; clear - G1 PL7 PTOP7 CE ALO AL; lia
        | exact PCFE7 | exact FEPL7 | ].
      intros m7 z10' z11' z12' z13' w20.
      assert (EUV : u16_fun (mv_frame_end c6) P (mv_pc c6) = (u16_val c6 P, u16_pc c6 P)) by (unfold u16_val, u16_pc; apply surjective_pairing).
      rewrite EUV. cbv beta iota.
      intros -> V7' MU67 WM67 MI7.
      change (set_pc c6 (u16_pc c6 P)) with c7 in V7'.
      rewrite <- OCE.
      assert (BAND7' : PCONSTS_any F m7) by (eapply pconsts_transport; [exact BAND7| exact MU67| exact WM67| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact STF7| exact MU67| exact WM67| cbn; lia]).
      assert (WB67 : wbelow [(ac_sp F + 536, ac_sp F + 544)] (ac_lo F) (ac_sp F + P_LOCALS_OFF))
        by (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; clear - CE ALO AL; lia).
      assert (MC8 : MINVC F d7 st2 m7 c7).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F d6 d7 st2 m6 m7 _ c6 c7);
          first [ exact AOK| exact MC7| exact BAND7'| exact MU67| exact WM67| exact WB67| exact MI7| exact ST7| exact BR| exact BW| exact V7'
                | assumption| reflexivity]. }
      assert (PR67 : presP F (winArmP F) m6 m7).
      { eapply (presP_armA4 F st2 LA7 LBL7 m6 m7 _ []); [exact HP7| exact AOK| exact MU67| exact WM67| | intros iv []].
        constructor; [cbn; right; right; right; left; lia| constructor]. }
      assert (NTHN7 : nthN slot (d_h d7) h_empty = e1) by (rewrite E7H; exact NTHN6).
      assert (PWSN7 : nthN slot (pws c7) 0 = pv) by (rewrite PWS7; exact PWSN6).
      assert (CAO7 : rw_cells psegs m7 (pv + 32) [C4 ao]) by (eapply rw_cells_transport; [exact CAO6| exact MU67| exact WM67| cbn; lia]).
      (* ==== +0x2610: avail_out := oc ; the deflateParams call's registers ==== *)
      eapply (dp_s3c _ pv oc _ _ ao m7 FR2 fc2);
        [ lia | lia | clear - OCR; lia | exact MI7 | exact CAO7 | ].
      intros m8 MU78 WM78 MI8 C32'.
      assert (C0'' : rw_cells psegs m8 pv [C8 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact C0'| exact MU67| exact WM67| cbn; lia]| exact MU78| exact WM78| cbn; lia]. }
      assert (C8'' : rw_cells psegs m8 (pv + 8) [C4 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact C8'| exact MU67| exact WM67| cbn; lia]| exact MU78| exact WM78| cbn; lia]. }
      assert (C24'' : rw_cells psegs m8 (pv + 24) [C8 (Z_to_bv 64 (A2' + 16))]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact C24'| exact MU67| exact WM67| cbn; lia]| exact MU78| exact WM78| cbn; lia]. }
      destruct (minvc_cur4 F d7 st2 m7 m8 c7 slot z ds hn' (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (A2' + 16)) (Z_to_bv 64 oc) _
                  AOK MC8 SLT NTHN7 eq_refl
                  ltac:(eapply munch_weaken; [| exact MU78]; unfold sub_fp; rewrite PWSN7; intros a Ha; cbn [outside] in Ha |- *; lia)
                  WM78 MI8
                  ltac:(rewrite PWSN7; unfold zs_curwR; rewrite Z.add_0_r; split; [exact C0''| split; [exact C8''| split; [exact C24''| exact C32']]]))
        as (MC9 & PR78).
      (* ---- the model: level / strategy ; the three guards of the patched model are false at a represented stream ---- *)
      apply evt_done. cbv beta.
      assert (ELV : -1 + Z.of_N (Z.to_N b1 mod 11) = b1 mod 11 - 1) by (rewrite N2Z.inj_mod, Z2N.id by lia; change (Z.of_N 11) with 11; lia).
      assert (EST : Z.of_N (Z.to_N b2 mod 5) = b2 mod 5) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
      rewrite ELV, EST.
      pose proof (Z.mod_pos_bound b1 11 ltac:(lia)) as LVR. pose proof (Z.mod_pos_bound b2 5 ltac:(lia)) as STR.
      set (lvl := b1 mod 11 - 1) in *. set (strat := b2 mod 5) in *.
      assert (LVR' : -1 <= lvl <= 9) by (subst lvl; lia).
      assert (STR' : 0 <= strat <= 4) by (subst strat; lia).
      clearbody lvl strat. clear LVR STR ELV EST.
      pose proof MC9 as (LA9 & LBL9 & errv9 & V9 & REL9 & WF9 & BAND9 & CH9 & SCR9 & HP9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29 & IB39 & ERR9 & UP9 & UR9 & MEMI9 & ST9 & AUX9).
      assert (HPS7 : h_p (nthN slot (d_h d7) h_empty) = Some (ZO_def z ds)) by (rewrite NTHN7; reflexivity).
      pose proof (LibRepCur_def_rdi_r2 F d7 st2 m8 c7 slot z ds AOK MC9 SLT HPS7) as RDI9.
      pose proof (LR_DEF_BLK m8 d7 (pws c7) LA9 LBL9 slot z ds LR9 SLT HPS7) as BLK9.
      pose proof (ZdRdiBlkDefU.lf2_d2_false ds lvl strat (proj1 BLK9)) as ED2.
      pose proof (ZdRdiBlkDefU.symlo_c1_false ds lvl strat (proj2 BLK9)) as EC1.
      (* the r2 op (op_def_params_r2,    ) has no refusal branches; the three guard facts are the deflateParams site's premises *)
      apply implMD_hd_get4. cbv beta zeta.
      set (gzh := hd_lookup (zt_heads (d_t d7)) (ds_gzhead ds)) in *.
      pose proof (ZdNoGuardU.rdi_deflate_bad_false gzh ds z 0 oc Z_BLOCK RDI9) as EBAD.
      (* ---- the model: the call's result ; deflatePending ; the second hstore ---- *)
      destruct (DeflateGz.deflateParams_pm gzh ds (mkZCall [] oc z) lvl strat) as [ds' zr] eqn:ESP.
      cbv beta iota zeta.
      destruct (DeflateApi2.deflatePending14_m ds') as [[prc pend] pbits] eqn:EPD.
      cbv beta iota zeta.
      apply implMD_modify_bind.
      set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn' |}) in *.
      set (d8 := sd_h d7 (set_nthN slot (d_h d7) e2)) in *.
      apply implM_prefix'.
      (* the statics' sc_out cell rode from m3 to m8 *)
      assert (SO8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))]).
      { assert (X4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))])
          by (eapply rw_cells_transport; [exact SO16| exact MU4| exact WM4| unfold PDSL_STATICS; cbn; lia]).
        assert (X5 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))])
          by (eapply rw_cells_transport; [exact X4| exact MU45| exact WM45| unfold PDSL_STATICS; cbn; lia]).
        assert (X6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))])
          by (eapply rw_cells_transport; [exact X5| exact MU56| exact WM56| unfold PDSL_STATICS; cbn; clear - SR5 SL1 SL2; lia]).
        assert (X7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2' + 16))])
          by (eapply rw_cells_transport; [exact X6| exact MU67| exact WM67| unfold PDSL_STATICS; cbn; clear - CE ALO AL; lia]).
        (eapply rw_cells_transport; [exact X7| exact MU78| exact WM78| unfold PDSL_STATICS; cbn; clear - SR5 SL1 SL2; lia]). }
      (* ---- the facts at m8 that the call sites' part (params_tail4) takes: the frame pieces, the two locals, the model's
         frame facts at d8, the stream's block bounds ---- *)
      assert (RIDE8 : forall Ax csx, rw_cells psegs m3 Ax csx -> ac_sp F <= Ax ->
                (Ax + Z.of_nat (cells_size csx) <= ac_sp F + 520 \/ (ac_sp F + 1172 <= Ax /\ Ax + Z.of_nat (cells_size csx) <= ac_sp F + 1220)) ->
                rw_cells psegs m8 Ax csx).
      { intros Ax csx X R1 R2.
        assert (X4 : rw_cells psegs m4 Ax csx) by (eapply rw_cells_transport; [exact X| exact MU4| exact WM4| cbn; lia]).
        assert (X5 : rw_cells psegs m5 Ax csx) by (eapply rw_cells_transport; [exact X4| exact MU45| exact WM45| cbn; clear - R1 R2; lia]).
        assert (X6 : rw_cells psegs m6 Ax csx) by (eapply rw_cells_transport; [exact X5| exact MU56| exact WM56| cbn; clear - R1 SL2 SR4 CE ALO; lia]).
        assert (X7 : rw_cells psegs m7 Ax csx) by (eapply rw_cells_transport; [exact X6| exact MU67| exact WM67| cbn; clear - R1 R2; lia]).
        eapply rw_cells_transport; [exact X7| exact MU78| exact WM78| cbn; clear - R1 SL2 SR4 CE ALO; lia]. }
      assert (S0_8 : rw_cells psegs m8 (ac_sp F) [CB 80 scr]) by (apply (RIDE8 _ _ S0_3); [lia| cbn; lia]).
      assert (SBh_8 : rw_cells psegs m8 (ac_sp F + 264) [CB 8 hb]) by (apply (RIDE8 _ _ SBh_3); [lia| cbn; lia]).
      assert (HN_8 : rw_cells psegs m8 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (RIDE8 _ _ HN3); [lia| cbn; lia]).
      assert (SH2_8 : rw_cells psegs m8 (ac_sp F + 288) [CB 232 h2]) by (apply (RIDE8 _ _ SH2_3); [lia| cbn; lia]).
      assert (LM_8 : rw_cells psegs m8 (ac_sp F + 1172) [CB 48 lmid]) by (apply (RIDE8 _ _ LM); [lia| cbn; lia]).
      assert (L0_8 : rw_cells psegs m8 (ac_sp F + 1168) [C4 (Z_to_bv 64 0)]).
      { assert (X5 : rw_cells psegs m5 (ac_sp F + 1168) [C4 (Z_to_bv 64 0)]) by tr4 L0' MU45 WM45.
        assert (X6 : rw_cells psegs m6 (ac_sp F + 1168) [C4 (Z_to_bv 64 0)])
          by (eapply rw_cells_transport; [exact X5| exact MU56| exact WM56| cbn; clear - SL2 SR4 CE ALO; lia]).
        assert (X7 : rw_cells psegs m7 (ac_sp F + 1168) [C4 (Z_to_bv 64 0)]) by tr4 X6 MU67 WM67.
        eapply rw_cells_transport; [exact X7| exact MU78| exact WM78| cbn; clear - SL2 SR4 CE ALO; lia]. }
      assert (L3_8 : rw_cells psegs m8 (ac_sp F + 1220) [C4 (Z_to_bv 64 0)]).
      { assert (X5 : rw_cells psegs m5 (ac_sp F + 1220) [C4 (Z_to_bv 64 0)]) by tr4 L3' MU45 WM45.
        assert (X6 : rw_cells psegs m6 (ac_sp F + 1220) [C4 (Z_to_bv 64 0)])
          by (eapply rw_cells_transport; [exact X5| exact MU56| exact WM56| cbn; clear - SL2 SR4 CE ALO; lia]).
        assert (X7 : rw_cells psegs m7 (ac_sp F + 1220) [C4 (Z_to_bv 64 0)]) by tr4 X6 MU67 WM67.
        eapply rw_cells_transport; [exact X7| exact MU78| exact WM78| cbn; clear - SL2 SR4 CE ALO; lia]. }
      assert (NTHN8 : nthN slot (d_h d8) h_empty = e2) by (unfold d8; rewrite d_h_sd_h4; apply nthN_set_nthN_same4; rewrite (vw_h_len _ BW); lia).
      assert (PC7 : d_pc d7 <= d_fe d7) by (pose proof (mf_pc _ _ _ MF67); pose proof (mf_fe _ _ _ MF67); lia).
      assert (MF07 : mf 6 d d7).
      { replace 6 with (6 + 0 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF05| unfold d6; eapply hstore_mf04; exact MF05| lia| lia]| exact MF67| lia| lia]. }
      assert (MF08 : mf 6 d d8) by (replace 6 with (6 + 0) by reflexivity; eapply mf_trans; [exact MF07| unfold d8; eapply hstore_mf04; exact MF07| lia| lia]).
      assert (PC8 : d_pc d8 <= d_fe d8) by (pose proof (mf_pc _ _ _ MF08); pose proof (mf_fe _ _ _ MF08); lia).
      assert (OB8 : d_out_bytes d8 + 239 * 3 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF08) as OBX; clear - OBX RM3; lia).
      assert (PRA8 : presP F (winArmP F) m m8).
      { eapply presP_trans; [exact PR03|]. eapply presP_trans; [exact PR34|]. eapply presP_trans; [exact PR45|].
        eapply presP_trans; [exact PR56|]. eapply presP_trans; [exact PR67|]. exact PR78. }
      assert (PVL : 16 <= pv) by (clear - SL1 SR1; lia).
      assert (PVH : pv + 112 <= ATOP) by (clear - SL2 SR4; lia).
      assert (PVI : pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) by (clear - SL1 SL2 SR5; lia).
      (* ==== +0x2620 on: deflateParams, deflatePending, then the note's part (params_tail4) ==== *)
      exact (params_tail4 F d m slot z ds hnv pv lvl strat oc A2' ds' zr prc pend pbits scr hb h2 lmid d7 st2 m8 c7 FR2 fc2
               _ _ _ _ _ _ _ _ _ _ _ _
               AOK NOK NLE NSK SLT MC9 DI7 NTHN7 PWSN7 SO8 C0'' C8'' C24'' C32' LVR' STR' OCR ED2 EBAD EC1 ESP EPD
               NTHN8 MF08 PC8 OB8 L0_8 L3_8 S0_8 SBh_8 HN_8 SH2_8 LM_8 PRA8 Y1 Y2 Y4 Y5 PVL PVH PVI FRM2).
  Qed.
End Arm4r2.
