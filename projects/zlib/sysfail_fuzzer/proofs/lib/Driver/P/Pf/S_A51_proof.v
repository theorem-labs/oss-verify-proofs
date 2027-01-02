(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqLeaf SysState ZHooksS LibBlkMap GzReadM GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzSeekRun GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS GzCallP GzCallConcP SchedRepS ZliftSRefileP ZliftSExitP ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzSeekPS GzSeekPSK GzHinvRewindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS HStoreKitS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2 S_A51_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A51.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
 
Definition FMT_gz_rewindS : list Z := str "gz_rewind rc=%d err=%d" ++ [10; 0].
Definition rw_lineS (r e : Z) : list Z := s"gz_rewind rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].
Lemma line_gz_rewindS : forall r e, -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders FMT_gz_rewindS [PA_i r; PA_i e] (rw_lineS r e).
Proof. intros r e R1 R2. unfold FMT_gz_rewindS, rw_lineS. pp_line. Qed.
Lemma rw_lineS_len : forall r e, 1 <= zlength (rw_lineS r e) <= 239.
Proof.
  intros r e. unfold rw_lineS, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length r) as L1. pose proof (PA_model.sdecZ_length e) as L2.
  cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma rw_lineS_bytes : forall r e, Forall (fun ch => 0 <= ch < 256) (rw_lineS r e).
Proof.
  intros. unfold rw_lineS.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Local Lemma stk_store4_51 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
  wmono psegsS m m' -> rw_cells psegsS m' q [C4 w] -> 0 <= q -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi q w (L0 & H0 & HS) MU WM [[_ HB] _] Q0. split; [exact L0|]. split; [exact H0|].
  intros a Ha. destruct (HS a Ha) as [W [b B]]. split; [apply WM; exact W|].
  destruct HB as (B0 & B1 & HB). cbn [cells_bytes cbytes app] in HB, B1.
  destruct (Z_lt_ge_dec a q) as [L|L]; [| destruct (Z_lt_ge_dec a (q + 4)) as [L2|L2]].
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  - assert (I4 : (Z.to_nat (a - q) < length (le4 w ++ []))%nat) by (rewrite app_nil_r, length_le4; lia).
    pose proof (HB _ I4) as HBi.
    destruct (nth_error (le4 w ++ []) (Z.to_nat (a - q))) as [x|] eqn:NE; [| apply nth_error_None in NE; lia].
    exists x. replace (wa a) with (wa (q + Z.of_nat (Z.to_nat (a - q)))) by (f_equal; lia). exact HBi.
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

 
Local Lemma presS_of_munch_out51 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

 
Lemma mf_zexit_h51 : forall (d d' : DS) hs, ZliftSExitP.zexit_shape d d' -> d_alloc_n d' = d_alloc_n d ->
  d_pc d <= d_fe d -> mf 0 d (sd_h d' hs).
Proof.
  intros d d' hs ZX A P. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX. destruct d.
  constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma ztinv_t51 : forall (d : DS) s e, ZtInvU.ztinv d -> - 2 ^ 31 <= e < 2 ^ 31 ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof.
  intros d s e H HE. destruct d as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]; destruct d_t;
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _);
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
          (conj H12 HE)))))))))))).
Qed.

 
Lemma gzrewind_m_res : forall garb g gh a gh',
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g gh = Prog.MRet (a, gh') ->
  a = (-1, g) \/ a = (0, GzStateS.gz_reset_m g).
Proof.
  intros garb g gh a gh' E. unfold GzSeekM.gzrewind_m in E.
  destruct (GzSeekM.gzrewind_ok g).
  - unfold ZIface.sbind in E. cbn [ZHooksS.hooksS ZHooksS.gh_lseek] in E. unfold ZHooksS.sys_step in E.
    destruct (SysState.sys_lseek _ _ _ _ _) as [[r e'] s'] eqn:HL. cbn [Prog.mbind fst snd] in E.
    destruct (r =? -1).
    + cbn in E. injection E as <- _. left. reflexivity.
    + unfold GzErrorS.gz_msg_free_h in E. destruct (GzStateS.gz_msg_freed g) as [b|].
      * cbn in E. injection E as <- _. right. reflexivity.
      * cbn in E. injection E as <- _. right. reflexivity.
  - cbn in E. injection E as <- _. left. reflexivity.
Qed.

 
Lemma gz_runU_reset : forall s g, GzBoundS.gz_runU s g -> GzBoundS.gz_runU s (GzStateS.gz_reset_m g).
Proof.
  intros s g (L & U). unfold GzBoundS.gz_runU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *.
  destruct g. unfold GzStateS.gz_reset_m. cbn in *. try unfold GzBoundS.GZ_STEP in *. lia.
Qed.

Section ArmS51.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
   
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis hget0_siteS : hget0_siteS.hget0_siteS_stmt.
   
  Hypothesis Z51S : zstepS 51%N = ArmsGz4951S.op_gz_rewind raw_malloc raw_free ps_so set_so_ps.
  

  Hypothesis GZRW : @GzSeekPSK.gzrewind_spec_sK_stmt rc psegsS AddrPS.d_fabsent AddrPS.f_gzrewind RHEAP PSpPres.rpres
                      LibBlkMap.lbl_rel LibBlkMap.bmap (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj)
                      SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0 gz_defrep gz_infrep 8208.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
   
  Hypothesis GZRR : GzHinvRewindP.GZ_RHINV_REWIND gz_rhinv.
  Hypothesis GZRM : GzHinvRewindP.GZ_RHINV_MODEL gz_rhinv.
   
  Hypothesis BK51S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 51%N.
  Hypothesis BKK51S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 51%N.

  Theorem rw_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 51%N.
  Proof using GZE GZRM GZRR GZRW LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV TW Z51S hget0_siteS
              note_siteGS.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((51 =? 27)%N) with false. change ((28 <=? 51)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))).
    rewrite Z51S. unfold ArmsGz4951S.op_gz_rewind.
    rewrite <- S51_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implM_prefix'. apply s51_s0. apply evt_done.
    eapply implMD_bind.
    { eapply (hget0_siteS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ
                F d st m c K_GZ);
        first [ exact AOK| exact MC| (cbn; tauto)
              | (match goal with |- ?G => idtac "S51_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S51_RET_HGET) by (unfold S51_RET_HGET; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    unfold wz in *.
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (d2 := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (c2 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| cbn; unfold S_V_OFF; lia]. }
    assert (PRA2 : presS F (winArmS F) m m2) by (eapply presS_monoG; [exact PR2| intros q X; left; exact X]).
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pcG; exact PCB).
    destruct w as [[slot e]|].
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
      destruct (proj1 (MemInvSc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                         & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
      pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 _ _ _ _ _].
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      assert (EIN : In e (d_h d2)).
      { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite WHL2. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      pose proof (KG slot g SL ltac:(rewrite EN; exact HPG)) as (HREP & HHI & HIH).
      change (pws c2) with (pws c) in HREP, HHI, HIH.
      set (pv := nthN slot (pws c) 0) in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
       
      cbv iota. rewrite HPG. cbv iota.
      cbn [fst] in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
      assert (DI2 : dinv d2) by (unfold d2; destruct d; destruct DI; constructor; cbn in *; assumption).
      assert (LOC2X : GzLocaleP.LOCALE_OK psegsS m2 (Z_to_bv 64 RATP)).
      { assert (EXK2 : ExitKitP.exit_kitP m2).
        { eapply ExitKitP.exit_kitP_munch; [exact MU2| exact WM2| | exact EXK].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _).
          cbn [outside]. unfold S_V_OFF, ATOP_MIN in *.
          split; [lia| exact I]. }
        exact (proj2 (proj2 EXK2)). }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (s51_s1 _ pv m2 FR fc); [exact A0R| intros PZ; exfalso; lia|]. intros PNZ.
      apply evt_done.
       
      assert (RMT : d_alloc_n d2 + GzSeekPS.GZSEEK_TICKS < 2^31).
      { unfold GzSeekPS.GZSEEK_TICKS. change (d_alloc_n d2) with (d_alloc_n d). lia. }
      assert (RAE : bv_unsigned (Z_to_bv 64 S51_RET_RW) mod 2 = 0) by (unfold S51_RET_RW; vm_compute; reflexivity).
      pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d2 st m2 c2 LA2 LBL2 (ac_sp F - 336)
                    8208 GzSeekPS.GZSEEK_TICKS (Z_to_bv 64 S51_RET_RW) fc
                    AOK NL2 LR2 LR_BLKS DI2 RMT) as PRE0.
      pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
      assert (ND2 : List.NoDup (map fst (d_blocks d2))) by (pose proof (di_ids _ DI2) as [_ X]; exact X).
      assert (NB2 : List.NoDup (map blk_id LBL2)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDA)). }
      pose proof (GzInHeapS.gz_in_heap_slotS d2 [] LBL2 slot g ltac:(rewrite EN; exact HPG) ND2 PB2 LBR2 NB2) as GIH.
      cbn [app] in GIH.
      pose proof (GzSeekRun.gzrewind_run_nowf ZHooksD.G0 g _ (Permutation_refl _)) as RUN.
      pose proof (vw_alloc_n _ WF2) as WA2.
      destruct (RUN (ZHooksS.gs0 d2)) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & RQ1 & PK1 & REL1).
      pose proof (gzrewind_m_res _ _ _ _ _ RR1) as RES1.
      eapply implMD_bind.
      { eapply (ZliftSRefileP.zliftS_refile_nowf raw_malloc raw_free psegsS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzrewind_m hk g) snd GzSeekRun.gzseek_rel 0 0 d2 slot g st).
        - exact RUN.
        - intros a kept P. exact P.
        - rewrite EN. exact HPG.
        - exact PB2.
        - exact ND2.
        - pose proof (di_ids _ DI2) as [X _]. first [exact X | (unfold ids_ok in X; exact X)].
        - lia.
        - lia.
        - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d2 ga1 gs1 st); [exact RR1|].
          change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g) d2)
            with (GzSeekPS.gzrewind_z g d2).
          unfold S_GQ_RW.
          eapply GZRW.
          refine (conj _ (conj _ (conj HREP (conj GIH (conj _ (conj HIH _)))))).
          + rewrite unsigned_lit; [reflexivity| lia].
          + lia.
          + intros RD. exact (GZRM _ _ _ _ (HHI RD)).
          + apply PRE0; [ lia | lia
                        | (unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia)
                        | lia
                        | (unfold GzSeekPS.GZSEEK_TICKS, ARM_TICKS_MAX; lia)
                        | exact RAE
                        | exact FRM | exact LOC2X ]. }
      cbv beta. intros [r g1] d3 st3 ms3 ((POST & ER1 & ZX & TK & SO & EZ3) & RF).
      unfold GzSeekPSK.gz_seek_postK in POST. cbv beta iota in POST.
      destruct POST as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 & LBL3 & -> &
                        GPOST & GREP3 & GIH3 & RD3 & WR3 & FPK & LK3).
      cbn [fst snd] in ER1, ZX, TK, SO, EZ3, RF. subst ga1.
      assert (GCASE : g1 = g \/ g1 = GzStateS.gz_reset_m g).
      { destruct RES1 as [E1|E1]; injection E1 as _ E2; [left| right]; exact E2. }
      assert (RRANGE : r = -1 \/ r = 0).
      { destruct RES1 as [E1|E1]; injection E1 as E2 _; [left| right]; exact E2. }
      assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g).
      { destruct GCASE as [->| ->]; [reflexivity| destruct g; reflexivity]. }
      assert (TKR : 0 <= d_alloc_n d3 < 2^31).
      { rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (NZ : GzRunS.gz_ntick es1 = 0%nat) by lia.
        rewrite NZ, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 0 (d_alloc_n d2)) by lia. lia. }
      assert (TKE : d_alloc_n d3 = d_alloc_n d2).
      { rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (NZ : GzRunS.gz_ntick es1 = 0%nat) by lia.
        rewrite NZ, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 0 (d_alloc_n d2)) by lia. lia. }
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a -> in_block LBL2 a).
      { intros a [Ha|(b & k & _ & _ & Hk & Hr)].
        - destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
      pose proof (@GzArmCallPf.minv_of_gz_call_post rc hp F d2 d3 st st3 m2 m3 c2 LA2 LBL2 LBL3 _ (ac_sp F - 336) _
                    AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL2 GPOST XIN ZX TKR SO)
        as (NL3 & PRA3 & MAG3 & FC3 & ND3 & IDS3).
       
      unfold ZArmsGen.hstore.
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
      set (d4 := sd_h d3 (set_nthN slot (d_h d3) HE4)).
      pose proof RF as (Fr & nb & INC & DB & DH3 & PERM3 & ND3' & NBF).
      pose proof GPOST as (DP3 & XP3 & NDB3 & IDB3).
      pose proof DP3 as (MI3 & STK3 & RAUX3 & RH3 & LBR3 & RP3 & SYS3 & ERR3 & SCH3 & KL3).
      assert (NB3 : List.NoDup (map blk_id LBL3)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH3) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ NDA). }
      destruct (ZliftSRefileP.refile_lbl d2 d3 Fr nb LBL2 LBL3 DB LBR2 LBR3 ND2 NDB3 NB3 LK3) as (NL & ELBL & LRNL).
      assert (SELF2 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d2) LBL2) (GzStateS.gz_self g) pv 248).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          SB & _). exact SB. }
      destruct (@GzRefileMachS.refile_mach rc hp F d2 d3 st st3 m2 m3 c2 LA2 LBL2 LBL3 (ac_sp F - 336) fc3 slot g g1 0
                  AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL2 GPOST SL ltac:(rewrite EN; exact HPG) SELF2 PB2 ND2
                  LBR2 RF) as (M2 & M3).
      assert (GMODE : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          _ & _ & _ & _ & _ & _ & _ & _ & _ & GM & _). exact GM. }
      assert (GV : GzqS.gz_valid g = true).
      { unfold GzqS.gz_valid. destruct GMODE as [E|E]; rewrite E; reflexivity. }
       
      assert (HINV4 : GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m3
                        (LibBlkMap.bmap (d_blocks d4) LBL3) pv g1).
      { change (d_blocks d4) with (d_blocks d3).
        split; [exact GREP3|]. split.
        - intros RD1. assert (RDg : GzStateS.gz_mode g = GzStateS.GZ_READ) by (rewrite <- GM1; exact RD1).
          exact (GZRR m2 m3 _ _ pv g g1 (HHI RDg) RDg (RD3 RD1) GCASE).
        - intros WR1. exact (WR3 WR1). }
      pose proof (f_equal d_t ZX) as DT3. pose proof (f_equal d_arena ZX) as DA3. pose proof (f_equal d_h ZX) as DHX.
      cbn in DT3, DA3, DHX.
       
      assert (ZT4 : ZtInvU.ztinv d4).
      { pose proof (LR_ZTINV _ _ _ _ _ LR2) as Z2.
         
        assert (ER3 : - 2 ^ 31 <= zt_errno (d_t d3) < 2 ^ 31).
        { rewrite EZ3. refine (GzWrErrno.gzrewind_m_errno ZHooksD.G0 g (ZHooksS.gs0 d2) _ gs1 _ RR1).
          pose proof Z2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER2). exact ER2. }
        pose proof (ztinv_t51 d2 (zt_sys (d_t d3)) (zt_errno (d_t d3)) Z2 ER3) as Z2t.
        apply (HStoreKitS.ztinv_refile37 _ d4 slot HE4 Z2t).
        - unfold d4. cbn [d_t sd_h sd_t]. exact DT3.
        - unfold d4. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
        - intros z ds H. discriminate H.
        - intros z st0 H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
          rewrite GM1.
          pose proof Z2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
       
      assert (LR4 : librep m3 d4 (pws c2) LA2 LBL3).
      { refine (LR_REFILE_GZ m2 m3 d2 d4 (pws c2) LA2 LBL2 LBL3 slot g g1 (zt_sys (d_t d3)) (zt_errno (d_t d3)) Fr nb NL
                  LR2 SL _ _ _ _ INC DB ELBL LRNL ND2 NDB3 _ ZT4 HINV4 M2 M3).
        - rewrite EN. exact HPG.
        - unfold d4. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
        - unfold d4. cbn [d_t sd_h]. exact DT3.
        - unfold d4. cbn [d_arena sd_h]. exact DA3.
        - unfold d4. cbn [d_h d_blocks sd_h]. rewrite DHX.
          unfold ZliftSRefileP.gz_refile_h in PERM3. rewrite EN in PERM3. exact PERM3. }
       
      pose proof NL3 as (V3 & REL3 & WF3 & _).
      pose proof WF3 as WF30. destruct WF30 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL3 WH3 _ _ _ _].
      assert (EIN3 : In e (d_h d3)) by (rewrite DHX; exact EIN).
      assert (HSR3 : hs_rel hp (d_h d3) (mv_h c2)).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & _ & H & _). exact H. }
      set (HS4 := set_nthN slot (d_h d3) HE4).
      assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR3).
        intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE4. cbn in HR |- *.
        destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf (sd_h d3 HS4)).
      { apply HStoreKitS.vm_wf_sd_h37; [exact WF3 | unfold HS4; rewrite length_set_nthN; exact WHL3 |].
        unfold HS4. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH3 |].
        pose proof (proj1 (Forall_forall _ _) WH3 e EIN3) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
       
      pose proof NL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G3 & _).
      assert (GZ4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d3 HS4)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d3 HS4)) g0).
      { intros i g0 Hi Hg. change (d_h (sd_h d3 HS4)) with HS4 in Hg. change (d_steps (sd_h d3 HS4)) with (d_steps d3).
        unfold HS4 in Hg.
        destruct (BudKeepD.nthN_set_nthN_cases (d_h d3) slot i HE4 h_empty) as [E|E]; rewrite E in Hg.
        - unfold HE4 in Hg. cbn [h_p] in Hg. assert (Eg : g0 = g1) by congruence. subst g0.
          pose proof (G3 slot g ltac:(first [exact SL | lia]) ltac:(rewrite DHX, EN; exact HPG)) as R3.
          destruct GCASE as [->| ->]; [exact R3| exact (gz_runU_reset _ _ R3)].
        - exact (G3 i g0 Hi Hg). }
      pose proof (HStoreKitS.minvnl_hstore37 hp F d3 HS4 st3 m3 m3 c2 LA2 LBL3 _ [] AOK NL3 (munch_refl [] m3)
                    (wmono_refl psegsS m3) MI3 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL3 HSR4) WF4 GZ4) as NL4.
      change (sd_h d3 HS4) with d4 in NL4.
      assert (MC4 : MemInvSc librep hp F d4 st3 m3 c2)
        by (apply MemInvSc_NL; exists LA2, LBL3; split; [exact NL4 | exact LR4]).
       
      rewrite (ret_pc_even S51_RET_RW) by (unfold S51_RET_RW; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
      pose proof (GzqRepCellsP.gzrep_bounds psegsS gz_defrep gz_infrep m3 _ pv g1 GREP3) as (_ & _ & GR3).
      destruct (GzqLocalsP.gzrep_gzerror_cells psegsS gz_defrep gz_infrep m3 _ pv g1 GREP3 P0) as (ma & GE).
      assert (LOC3 : rw_cells psegsS m3 (ac_sp F - 336) [CB 232 loc]).
      { apply (GzRepsCFrame.rw_cells_agree_pw m2 m3 _ _ LOC2). intros a Ha. cbn [cells_size csize] in Ha.
        apply MAG3; lia. }
      destruct (GzqLocalsP.locals_split112 psegsS m3 (ac_sp F - 336) loc LOC3) as (l1 & w & l2 & LS3).
      pose proof (GzqLocalsP.locals_e_cell psegsS m3 (ac_sp F - 336) l1 w l2 LS3) as EC3.
      apply PA_fr_lib.implM_prefix'.
      eapply (s51_s2 _ (ac_sp F - 336) w m3 F3 fc3); [exact EC3| exact MI3|].
      intros m4 CQ4 MU4 WM4 MI4.
       
      assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          (k & Hk & HA & Hn) & _).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
        clear - R4 R5 HA Hn. lia. }
       
      assert (QR : 0 < ac_sp F - 336 + 112 /\ ac_sp F - 336 + 112 + 4 <= 2 ^ 64 /\ pv + 248 <= ac_sp F - 336 + 112).
      { clear - PVR A16 ALO ARS ATR AB47 AL. lia. }
      assert (TRH4 : forall A cs, rw_cells psegsS m3 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m4 A cs).
      { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU4| exact WM4|].
        cbn [disjoint_from]. split; [lia| exact I]. }
      assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1; exact GV).
      destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
      unfold S_GQ_ERR.
      eapply (GZE _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma m4 F3 fc3).
      { exact MI4. }
      { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
        split; [apply TRH4; [exact GE6| cbn; lia]|].
        split; [apply TRH4; [exact GE7| cbn; lia]|].
        apply TRH4; [exact GE8| cbn; lia]. }
      { right. destruct QR as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [exact Q2|].
        split; [exists (Z_to_bv 64 0); exact CQ4|]. right. exact Q3. }
      { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
        rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS by lia. discriminate. }
      intros m5 y11'' y12'' y13'' STO CQ5 MU5 WM5 MI5.
      rewrite (ret_pc_even S51_RET_ERR) by (unfold S51_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
       
      assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; lia).
      assert (RR : - 2 ^ 31 <= r < 2 ^ 31) by (destruct RRANGE as [->| ->]; lia).
      eapply (s51_s3 _ _ (ac_sp F - 336) (GzStateS.gz_err g1) m5 F3 fc3); [exact ER1'| exact CQ5|].
      apply evt_done.
      assert (GV1 : GzqS.gz_valid g1 = true) by (unfold GzqS.gz_valid in *; rewrite GM1; exact GV).
      assert (ERRN : GzqS.gz_errnum g1 = GzStateS.gz_err g1) by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
      rewrite ERRN.
      change (s"gz_rewind rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzStateS.gz_err g1) ++ [10])
        with (rw_lineS r (GzStateS.gz_err g1)).
      pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
      cbn in OBX, PCX, FEX.
      assert (OB4 : d_out_bytes d4 = d_out_bytes d).
      { unfold d4; cbn [d_out_bytes sd_h]; rewrite OBX; first [reflexivity | exact OB2 | (unfold d2; destruct d; reflexivity)]. }
      assert (PC4 : d_pc d4 <= d_fe d4).
      { unfold d4; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; first [exact PC2 | (unfold d2 in PC2; exact PC2) | (cbn in *; lia)]. }
       
      pose proof NL3 as (_ & _ & _ & _ & _ & HP3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST3 & _ & _).
      assert (MU35 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m3 m5).
      { intros x Hx. rewrite (MU5 x).
        - apply MU4. exact Hx.
        - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
      assert (WM35 : wmono psegsS m3 m5) by exact (wmono_trans psegsS m3 m4 m5 WM4 WM5).
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { apply (stk_store4_51 m3 m5 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g1)) ST3);
          [| exact WM35| exact CQ5| lia].
        replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU35. }
      assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c2).
      { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V3| exact MU35| exact WM35|].
        cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
      pose proof (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL3 HSR4) as REL4. change (sd_h d3 HS4) with d4 in REL4, WF4.
      assert (MC5 : MemInvSc librep hp F d4 st3 m5 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 st3 m3 m5 _ c2 c2);
          [ exact AOK| exact MC4| exact MU35| exact WM35
          | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
          | exact MI5| exact ST5| exact V5| exact REL4| exact WF4
          | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ..
          | first [ apply Z.le_refl | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ] ]. }
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d4 st3 m5 c2 FMT_gz_rewindS
                  (rw_lineS r (GzStateS.gz_err g1)) [PA_i r; PA_i (GzStateS.gz_err g1)] S_FMT_GZ_REWIND [] []).
          exact AOK. exact MC5. (apply rw_cells_nilG; lia). (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          exact SPD16. (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia). (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          (apply rw_cells_nilG; lia).
          (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end).
          (match goal with |- Pf_iface.args_static _ _ => idtac end;
             cbn [Pf_iface.args_static Pf_iface.arg_static app];
             split; [split; [exact RR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|];
             split; [split; [exact ER1'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]| exact I]).
          (apply line_gz_rewindS; [exact RR| exact ER1']).
          (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end).
          apply rw_lineS_len. apply rw_lineS_bytes.
          (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia).
          (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          exact FC3. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                       & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      apply implMD_ret.
      rewrite (ret_pc_even S51_RET_NOTE) by (unfold S51_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
      apply (s51_s4 _ r m6 FR6 fc6); [exact RR|]. apply evt_done.
      pose proof (rw_lineS_len r (GzStateS.gz_err g1)) as LL.
       
      assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { apply (GzRepsCFrame.rw_cells_agree_pw m2 m3 _ _ SV2). intros a Ha. rewrite cells_size_map_C8G, LSV in Ha.
        apply MAG3; unfold S_DS_SAVES_OFF in *; lia. }
      assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_transport psegsS); [exact SV3| exact MU35| exact WM35|].
        cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
      assert (LOC5 : exists loc', rw_cells psegsS m5 (ac_sp F - 336) [CB 232 loc']).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsS m3 _ _ 0 1 LS3) as P1. cbn in P1. rewrite Z.add_0_r in P1.
        pose proof (GzqRepCellsP.rw_cells_slice psegsS m3 _ _ 2 1 LS3) as P3. cbn in P3.
        assert (P1' : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1]).
        { eapply (rw_cells_transport psegsS); [exact P1| exact MU35| exact WM35|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
        assert (P3' : rw_cells psegsS m5 (ac_sp F - 336 + 116) [CB 116 l2]).
        { eapply (rw_cells_transport psegsS); [exact P3| exact MU35| exact WM35|]. cbn [disjoint_from]. split; [lia| exact I]. }
        assert (J : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]).
        { apply (GzqLocalsP.rw_cells_app2 psegsS m5 _ [CB 112 l1] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 l2]); [exact P1'|].
          replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
          apply (GzqLocalsP.rw_cells_app2 psegsS m5 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 l2]); [exact CQ5|].
          replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g1))])) with (ac_sp F - 336 + 116)
            by (cbn; lia).
          exact P3'. }
        exact (GzqLocalsP.locals_merge112 psegsS m5 _ _ _ _ J). }
      destruct LOC5 as (loc5 & LOC5).
      assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSG F (winVS F)); [exact SV5| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
      assert (LOC6 : rw_cells psegsS m6 (ac_sp F - 336) [CB 232 loc5]).
      { eapply (rw_cells_presSG F (winVS F)); [exact LOC5| exact PR6| unfold S_DS_FRAME; lia|].
        intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. lia. }
       
      assert (PR35 : presS F (winArmS F) m3 m5).
      { apply (presS_of_munch_out51 F _ _ m3 m5 MU35 WM35). intros a Ha HC.
        unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
          cbn [outside]. split; [lia| exact I].
        - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [lia| exact I]. }
      assert (PRA6 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans; [exact PRA3|].
        eapply PA_fr_lib.presS_trans; [exact PR35|]. eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
       
      assert (MF4 : mf 0 d d4).
      { change 0 with (0 + 0). eapply mf_trans; [exact MF2| apply mf_zexit_h51; [exact ZX| exact TKE| exact PC2]| lia| lia]. }
      assert (MF6 : mf (0 + 1) d (PA_model.vnote_d true (rw_lineS r (GzStateS.gz_err g1)) d4)).
      { eapply mf_trans; [exact MF4| apply PA_model.vnote_d_mf; [lia| exact PC4]| lia| lia]. }
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM6|]. split; [unfold DSL_OK, DSL_LIBERR; destruct (r <? 0); lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
      eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      cbv iota.
      apply PA_fr_lib.implM_prefix'.
      eapply (s51_s1 _ 0 m2 FR fc); [lia| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A51_proof : S_A51.S_A51_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK51S BKK51S GZE GZRM GZRR GZRW LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV TW Z51S
              hget0_siteS note_siteGS.
    unfold S_A51.S_A51_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 51%N
             rw_S_core BK51S BKK51S).
  Qed.
End ArmS51.
