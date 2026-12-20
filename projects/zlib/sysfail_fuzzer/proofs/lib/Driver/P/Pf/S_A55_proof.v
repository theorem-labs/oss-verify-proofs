(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqM GzqLeaf SysState ZHooksS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqRun GzRunNoWf GzReadM GzReadRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS GzqStmtPSK GzCallP GzCallConcP SchedRepS ZliftSRefileP ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzRepsC GzRocDS GzReadP GzReadPW2 SysCellsP.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysAbsentOk GzRdWBridge GzArmRdF2 GzDirectRunOI GzEAKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2 S_Agzq_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A55.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A55_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDirectFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
 
Definition FMT_gz_directS : list Z := str "gz_direct rc=%d err=%d" ++ [10; 0].
Definition dir_lineS (r e : Z) : list Z := s"gz_direct rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ nl.
Lemma line_gz_directS : forall r e, -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders FMT_gz_directS [PA_i r; PA_i e] (dir_lineS r e).
Proof. intros r e R1 R2. unfold FMT_gz_directS, dir_lineS, nl. pp_line. Qed.
Lemma dir_lineS_len : forall r e, 1 <= zlength (dir_lineS r e) <= 239.
Proof.
  intros r e. unfold dir_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length r) as L1. pose proof (PA_model.sdecZ_length e) as L2.
  cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dir_lineS_bytes : forall r e, Forall (fun ch => 0 <= ch < 256) (dir_lineS r e).
Proof.
  intros. unfold dir_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Local Lemma stk_store4_55 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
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

 
Local Lemma presS_of_munch_out55 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

 
Lemma mf_zexit55 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k ZX A P K. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX in *. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

 
Lemma ztinv_t55 : forall (d : DS) s e, ZtInvU.ztinv d -> GzRdErrno.erange e ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof.
  intros d s e H HE. destruct d as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]; destruct d_t;
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _);
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 HE)))))))))))).
Qed.

 
Lemma depth_le55 : 0 <= GzqStmtPS.GZDIRECT_STACK_S GzRocDS.GZLOOK_DEPTH_P <= 60000.
Proof. vm_compute. split; discriminate. Qed.

Section Arm55S.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis hget0_siteS : hget0_siteS.hget0_siteS_stmt.
  Hypothesis Z55S : zstepS 55%N = ArmsGzqS.op_gz_direct raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK55S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 55%N.
  Hypothesis BKK55S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 55%N.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
   
  Hypothesis GZD : @GzqStmtPSK.gzdirect_stmtPSK rc RHEAP PSpPres.rpres LibBlkMap.lbl_rel
                     (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
                     LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRocDS.GZLOOK_DEPTH_P.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.

  Theorem dir_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 55%N.
  Proof using GZD GZE LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV TW Z55S hget0_siteS
              note_siteGS.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((55 =? 27)%N) with false. change ((28 <=? 55)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z55S. unfold ArmsGzqS.op_gz_direct, ArmsGzqS.gzq_handle.
    rewrite <- S55_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPA : ATOP <= ac_sp F - 336) by lia.
     
    apply PA_fr_lib.implM_prefix'. apply s55_s0. apply evt_done.
    apply ZcLift.implMD_assoc_l.
    eapply implMD_bind.
    { eapply (hget0_siteS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ);
        first [ exact AOK| exact MC| (cbn; tauto)
              | (match goal with |- ?G => idtac "S55_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S55_RET_HGET) by (unfold S55_RET_HGET; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    unfold wz in *.
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (d2 := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (c2 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
    assert (AN2 : d_alloc_n d2 = d_alloc_n d) by (unfold d2; destruct d; reflexivity).
    assert (DST2 : d_steps d2 = d_steps d) by (unfold d2; destruct d; reflexivity).
    assert (DT2 : d_t d2 = d_t d) by (unfold d2; destruct d; reflexivity).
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
      lazymatch type of GZ2 with _ /\ _ => destruct GZ2 as [GZ2 ASTRm] | _ => idtac end.
      pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 _ _ _ _ _].
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      assert (EIN : In e (d_h d2)).
      { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite WHL2. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
      assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
      pose proof (KG slot g SL HPG2) as (HREP & HHI & HIH).
      change (pws c2) with (pws c) in HREP, HHI, HIH.
      set (pv := nthN slot (pws c) 0) in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
       
      cbv iota. rewrite HPG. rewrite bindD_retD. cbv iota zeta.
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
      eapply (s55_s1 _ pv m2 FR fc); [exact A0R| intros PZ; exfalso; lia|]. intros PNZ.
      apply evt_done.
       
      assert (TKS : 0 <= GzReadP.GZLOOK_TICKS_S <= 64)
        by first [ (vm_compute; split; discriminate) | (unfold GzReadP.GZLOOK_TICKS_S; lia) ].
      assert (RMT : d_alloc_n d2 + GzReadP.GZLOOK_TICKS_S < 2^31) by (rewrite AN2; lia).
      assert (RAE : bv_unsigned (Z_to_bv 64 S55_RET_GZD) mod 2 = 0) by (unfold S55_RET_GZD; vm_compute; reflexivity).
      pose proof depth_le55 as DEP.
      pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d2 st m2 c2 LA2 LBL2 (ac_sp F - 336)
                    (GzqStmtPS.GZDIRECT_STACK_S GzRocDS.GZLOOK_DEPTH_P) GzReadP.GZLOOK_TICKS_S (Z_to_bv 64 S55_RET_GZD) fc
                    AOK NL2 LR2 LR_BLKS DI2 RMT) as PRE0.
      pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
      assert (ND2 : List.NoDup (map fst (d_blocks d2))) by (pose proof (di_ids _ DI2) as [_ X]; exact X).
      assert (LT2 : Forall (fun x => Z.of_N (fst x) < d_alloc_n d2) (d_blocks d2)).
      { pose proof (di_ids _ DI2) as [X _]. first [exact X | (unfold ids_ok in X; exact X)]. }
      assert (NB2 : List.NoDup (map blk_id LBL2)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDA)). }
      pose proof (GzInHeapS.gz_in_heap_slotS d2 [] LBL2 slot g HPG2 ND2 PB2 LBR2 NB2) as GIH.
      cbn [app] in GIH.
       
      assert (GMODE : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          _ & _ & _ & _ & _ & _ & _ & _ & _ & GM & _). exact GM. }
      assert (MO : GzReadRun.gz_msgok g) by exact (GzipDirectFacts.gz_msgok_of_rep55 _ _ _ _ _ _ _ HREP).
      assert (SW2 : SysState.sys_wf (DslZlibS.zt_sys (d_t d2))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS2).
       
      assert (STB : 1 <= d_steps d <= 65536).
      { destruct GR as [G1 _]. pose proof (vw_steps _ WF2) as W1. pose proof (vw_budget _ WF2) as W2.
        pose proof (vw_step_max _ WF2) as W3. rewrite DST2 in W1. first [ (clear - G1 W1 W2 W3; lia) | lia ]. }
      assert (RU0 : GzBoundS.gz_runU (d_steps d - 1) g) by (destruct GR as [_ G2]; exact (G2 slot g SL HPGd)).
      assert (RU2 : GzBoundS.gz_runU (d_steps d2) g) by exact (GZ2 slot g SL HPG2).
      assert (BND : GzBoundS.gz_bndU g) by (eapply GzipDirectFacts.gz_bndU_of_runU55; [| exact RU2]; rewrite DST2; lia).
      assert (RIE : GzqS.gzdirect_looks g = true -> GzReadRun.gz_rinvE g).
      { intros LK. unfold GzqS.gzdirect_looks in LK. apply andb_prop in LK as [LK H0]. apply andb_prop in LK as [HR _].
        apply Z.eqb_eq in HR. apply Z.eqb_eq in H0.
        split; [| exact MO]. split; [exact (proj1 (HHI HR)) | exact H0]. }
      assert (KS : GzqS.gzdirect_looks g = true -> GzipDirectFacts.kp55 g g).
      { intros LK. pose proof (RIE LK) as ((RH & H0) & _).
        unfold GzqS.gzdirect_looks in LK. apply andb_prop in LK as [LK _]. apply andb_prop in LK as [HR _].
        apply Z.eqb_eq in HR. pose proof (HHI HR) as (_ & WQ & _).
        pose proof (GzipDirectFacts.rhinv_have_le55 g RH) as (_ & AV).
        apply GzipDirectFacts.kp55_self; [exact AV | lia | exact WQ]. }
      pose proof (GzipDirectFacts.gzdirect_runB55 g RIE MO) as RUN.
      destruct (RUN (ZHooksS.gs0 d2) SW2) as ([r g'] & gh' & es & E & _ & _ & _ & _ & TK & NT & _ & _ & _ & HR).
      cbv beta in E.
      destruct (GzipDirectFacts.gzdirect_keeps55 (ZHooksS.hooksS ZHooksD.G0) g KS (ZHooksS.gs0 d2) (r, g') gh' I E)
        as ((ER0 & KP) & _). cbn [fst snd] in ER0, KP.
      assert (MOD' : GzStateS.gz_mode g' = GzStateS.gz_mode g).
      { destruct KP as [(_ & ->)|(_ & g0 & (K1 & _) & ->)]; [reflexivity | rewrite GzipDirectFacts.skip_have_mode55; exact K1]. }
      eapply implMD_bind.
      { refine (@ZliftSRefileP.zliftS_refile _ raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd (GzipDirectFacts.rdir55 g) 4 4 d2
                  slot g st _ _ RUN _ SW2 HPG2 PB2 ND2 LT2 _ _ _).
        - intros ax kept (PK0 & _). exact PK0.
        - pose proof (vw_alloc_n _ WF2) as WA. lia.
        - rewrite AN2. lia.
        - refine (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d2 (r, g') gh' st _ _ E _).
          change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g) d2)
            with (GzqLeaf.gzdirect_z g d2).
          unfold S_GQ_GZD.
          refine (GZD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 st d2 (ac_lb F ++ LA2) LBL2 pv g
                    (ac_lo F) (ac_ab F) _ _ _ _ _ _ _).
          + rewrite unsigned_lit; [reflexivity| lia].
          + lia.
          + exact HREP.
          + exact GIH.
          + intros HR'. pose proof (HHI HR') as (RHg & WQg & UIg & WBg & CPg & _).
            pose proof (GzRdWBridge.gz_rdW_of_oi g WQg UIg WBg) as (RWB & RWQ & RUI).
            destruct BND as (BL & BS).
            refine (conj RHg (conj RWQ (conj RUI (conj MO (conj RWB (conj CPg (conj BL _))))))).
            clear - BS. unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP in *. lia.
          + intros _. split;
              [| split; [exact SW2 | (pose proof (LR_ZTINV _ _ _ _ _ LR2)
                                        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERd); exact ERd)]].
            unfold GzReadPW2.rd_f2. intros DO. rewrite DT2 in DO |- *.
            pose proof (FSZ ltac:(lia)) as (FS & AB).
            exact (GzArmRdF2.rd_f2_of_guard _ _ FS AB DO).
          + apply PRE0;
              first [ exact FRM | exact LOC2X | exact SPD16 | exact RAE
                    | (unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) | lia | (unfold ARM_TICKS_MAX; lia)
                    | (match goal with |- ?G => idtac "S55_PRE_LEFT" G end; fail 1) ]. }
       
      cbv beta. intros rg d' s' ms' ((POST & FA & ZX & TKD & SO' & ZE) & RF).
      cbn [fst snd] in FA, ZX, TKD, RF, ZE. subst rg.
      unfold GzqStmtPSK.gzdirect_postK in POST. cbv beta iota in POST |- *.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & -> & GPOST & GR' & GIH' & GRH' & _ & LK & DK & NLK).
      assert (AR22 : d_alloc_n d2 + 64 < 2^31) by (rewrite AN2; exact RM2).
      assert (ALB : d_alloc_n d2 <= d_alloc_n d' <= d_alloc_n d2 + 4).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF2) as WA. clear - WA AR22 NT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ALN : 0 <= d_alloc_n d' < 2^31) by (pose proof (vw_alloc_n _ WF2) as WA; lia).
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a -> in_block LBL2 a).
      { intros a [Ha|(b & k & _ & _ & Hk & Hr)].
        - destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
      pose proof (@GzArmCallPf.minv_of_gz_call_post rc hp F d2 d' st s' m2 m' c2 LA2 LBL2 LBL' _ (ac_sp F - 336) _
                    AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL2 GPOST XIN ZX ALN SO')
        as (NL3 & PRA3 & MAG3 & FC3 & ND3 & IDS3).
       
      unfold ZArmsGen.hstore.
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
      set (d4 := sd_h d' (set_nthN slot (d_h d') HE4)).
      pose proof RF as (Fr & nb & INC & DB & DH3 & PERM3 & ND3' & NBF).
      pose proof GPOST as (DP3 & XP3 & NDB3 & IDB3).
      pose proof DP3 as (MI3 & STK3 & RAUX3 & RH3 & LBR3 & RP3 & SYS3 & ERR3 & SCH3 & KL3).
      assert (NB3 : List.NoDup (map blk_id LBL')).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH3) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ NDA). }
      destruct (ZliftSRefileP.refile_lbl d2 d' Fr nb LBL2 LBL' DB LBR2 LBR3 ND2 NDB3 NB3 LK) as (NL & ELBL & LRNL).
      assert (SELF2 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d2) LBL2) (GzStateS.gz_self g) pv 248).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          SB & _). exact SB. }
      destruct (@GzRefileMachS.refile_mach rc hp F d2 d' st s' m2 m' c2 LA2 LBL2 LBL' (ac_sp F - 336) _ slot g g' 4
                  AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL2 GPOST SL HPG2 SELF2 PB2 ND2 LBR2 RF)
        as (M2 & M3).
      pose proof (f_equal d_t ZX) as DT3. pose proof (f_equal d_arena ZX) as DA3. pose proof (f_equal d_h ZX) as DHX.
      cbn in DT3, DA3, DHX.
       
      assert (ZT4 : ZtInvU.ztinv d4).
      { pose proof (LR_ZTINV _ _ _ _ _ LR2) as Z2.
        assert (ER3 : GzRdErrno.erange (zt_errno (d_t d'))).
        { rewrite ZE. refine (GzWrErrno.gzdirect_hm_errno ZHooksD.G0 g (ZHooksS.gs0 d2) (r, g') gh' _ E).
          pose proof Z2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E2). exact E2. }
        pose proof (ztinv_t55 d2 (zt_sys (d_t d')) (zt_errno (d_t d')) Z2 ER3) as Z2t.
        apply (HStoreKitS.ztinv_refile37 _ d4 slot HE4 Z2t).
        - unfold d4. cbn [d_t sd_h sd_t]. exact DT3.
        - unfold d4. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
        - intros z ds H. discriminate H.
        - intros z st0 H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
          rewrite MOD'.
          pose proof Z2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
       
      assert (HINV4 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                        GzRepsC.gz_whinvC m' (LibBlkMap.bmap (d_blocks d4) LBL') pv g').
      { change (d_blocks d4) with (d_blocks d').
        split; [exact GR'|]. split.
        - intros MR. split; [exact (proj1 (GRH' MR))|].
          assert (MR0 := MR). rewrite MOD' in MR0. pose proof (HHI MR0) as (_ & WQ).
          destruct KP as [(_ & ->)|(LKd & _)]; [exact WQ|].
          destruct WQ as (WQg & UIg & WBg & _ & SZg & EAg).
          destruct (GRH' MR) as (_ & WQ' & UI' & _ & WB' & CP').
          pose proof (GzDirectRunOI.frD_look_run g (RIE LKd) (GzRdWBridge.gz_rdW_of_oi g WQg UIg WBg) SZg LKd) as RL.
          destruct (RL (ZHooksS.gs0 d2) SW2) as (rr2 & gh2 & es2 & E2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & SZ2 & _)).
          cbv beta in E2. pose proof (eq_trans (eq_sym E) E2) as E3. injection E3 as A2 _. subst rr2. cbn [snd] in SZ2.
          pose proof (GzEAKeep.gzdirect_hm_eakeep g (fun _ => EAg) ZHooksD.G0 (ZHooksS.gs0 d2) (r, g') gh' E) as EA2.
          exact (conj WQ' (conj UI' (conj WB' (conj CP' (conj SZ2 (EA2 MR)))))).
        - intros MW. rewrite MOD' in MW.
          assert (NLOOK : GzqS.gzdirect_looks g = false).
          { unfold GzqS.gzdirect_looks. rewrite MW. reflexivity. }
          destruct KP as [(_ & ->)|(LK' & _)]; [| rewrite NLOOK in LK'; discriminate LK'].
          destruct (HIH MW) as [HV WH]. split; [exact HV|].
          destruct (NLK NLOOK) as [NB NO].
          apply (GzRepsCFrame.gz_whinvC_agree m2 m' _ _ pv g WH).
          + intros b Hb. exact (DK b Hb Hb).
          + intros a [Ha|(b & k & Hb & Hns & Hk & Hr)]; [exact (NB a Ha)|].
            apply (NO b k a); [| exact Hb | exact Hk | exact Hr].
            change (GzStateS.gz_blks g) with (GzStateS.gz_self g :: GzStateP.gz_owned g) in Hb.
            destruct Hb as [Hb|Hb]; [exfalso; apply Hns; symmetry; exact Hb | exact Hb]. }
       
      assert (LR4 : librep m' d4 (pws c2) LA2 LBL').
      { refine (LR_REFILE_GZ m2 m' d2 d4 (pws c2) LA2 LBL2 LBL' slot g g' (zt_sys (d_t d')) (zt_errno (d_t d')) Fr nb NL
                  LR2 SL _ _ _ _ INC DB ELBL LRNL ND2 NDB3 _ ZT4 HINV4 M2 M3).
        - exact HPG2.
        - unfold d4. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
        - unfold d4. cbn [d_t sd_h]. exact DT3.
        - unfold d4. cbn [d_arena sd_h]. exact DA3.
        - unfold d4. cbn [d_h d_blocks sd_h]. rewrite DHX.
          unfold ZliftSRefileP.gz_refile_h in PERM3. rewrite EN in PERM3. exact PERM3. }
       
      assert (ES' : d_steps d' = d_steps d2) by exact (f_equal d_steps ZX).
      assert (RU' : GzBoundS.gz_runU (d_steps d') g').
      { rewrite ES', DST2.
        destruct KP as [(_ & ->)|(LK' & g0 & K0 & ->)]; [exact (GzipDirectFacts.gz_runU_same55 (d_steps d) g ltac:(lia) RU0)|].
        unfold GzqS.gzdirect_looks in LK'. apply andb_prop in LK' as [LK' H0]. apply andb_prop in LK' as [HRd _].
        apply Z.eqb_eq in HRd. apply Z.eqb_eq in H0.
        assert (MR' : GzStateS.gz_mode (GzReadM.gz_skip_have_m g0) = GzStateS.GZ_READ)
          by (rewrite GzipDirectFacts.skip_have_mode55; destruct K0 as (K1 & _); rewrite K1; exact HRd).
        pose proof (GzipDirectFacts.rhinv_have_le55 _ (proj1 (GRH' MR'))) as (HB & _).
        exact (GzipDirectFacts.gz_runU_look55 (d_steps d) g g0 STB RU0 H0 K0 (proj2 HB)). }
       
      pose proof NL3 as (V3 & REL3 & WF3 & _).
      pose proof WF3 as WF30. destruct WF30 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL3 WH3 _ _ _ _].
      assert (EIN3 : In e (d_h d')) by (rewrite DHX; exact EIN).
      assert (HSR3 : hs_rel hp (d_h d') (mv_h c2)).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & _ & H & _). exact H. }
      set (HS4 := set_nthN slot (d_h d') HE4).
      assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR3).
        intros [[k p] n] HRl. rewrite <- nthN_nth, DHX, EN in HRl. unfold HE4. cbn in HRl |- *.
        destruct HRl as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf (sd_h d' HS4)).
      { apply HStoreKitS.vm_wf_sd_h37; [exact WF3 | unfold HS4; rewrite length_set_nthN; exact WHL3 |].
        unfold HS4. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH3 |].
        pose proof (proj1 (Forall_forall _ _) WH3 e EIN3) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
      pose proof NL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G3).
      lazymatch type of G3 with _ /\ _ => destruct G3 as [G3 ASTR3] | _ => idtac end.
      assert (GZ4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' HS4)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d' HS4)) g0).
      { intros i g0 Hi Hg. change (d_h (sd_h d' HS4)) with HS4 in Hg. change (d_steps (sd_h d' HS4)) with (d_steps d').
        unfold HS4 in Hg.
        destruct (BudKeepD.nthN_set_nthN_cases (d_h d') slot i HE4 h_empty) as [EC|EC]; rewrite EC in Hg.
        - unfold HE4 in Hg. cbn [h_p] in Hg. assert (Eg : g0 = g') by congruence. subst g0. exact RU'.
        - exact (G3 i g0 Hi Hg). }
      pose proof (HStoreKitS.minvnl_hstore37 hp F d' HS4 s' m' m' c2 LA2 LBL' _ [] AOK NL3 (munch_refl [] m')
                    (wmono_refl psegsS m') MI3 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL3 HSR4) WF4 GZ4) as NL4.
      change (sd_h d' HS4) with d4 in NL4.
      assert (MC4 : MemInvSc librep hp F d4 s' m' c2)
        by (apply MemInvSc_NL; exists LA2, LBL'; split; [exact NL4 | exact LR4]).
       
      rewrite (ret_pc_even S55_RET_GZD) by (unfold S55_RET_GZD; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
      destruct (GzqLocalsP.gzrep_gzerror_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' _ pv g' GR' P0) as (ma & GE).
      assert (LOC3 : rw_cells psegsS m' (ac_sp F - 336) [CB 232 loc]).
      { apply (GzRepsCFrame.rw_cells_agree_pw m2 m' _ _ LOC2). intros a Ha. cbn [cells_size csize] in Ha.
        apply MAG3; lia. }
      destruct (GzqLocalsP.locals_split112 psegsS m' (ac_sp F - 336) loc LOC3) as (l1 & w & l2 & LS3).
      pose proof (GzqLocalsP.locals_e_cell psegsS m' (ac_sp F - 336) l1 w l2 LS3) as EC3.
      apply PA_fr_lib.implM_prefix'.
      eapply (s55_s2 _ (ac_sp F - 336) w m'); [exact EC3| exact MI3|].
      intros m4 CQ4 MU4 WM4 MI4.
       
      assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          (k & Hk & HA & Hn) & _).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
        first [ (clear - HA Hn R4 R5; lia) | lia ]. }
      assert (TRH4 : forall A cs, rw_cells psegsS m' A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m4 A cs).
      { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU4| exact WM4|].
        cbn [disjoint_from]. split; [lia| exact I]. }
      assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { rewrite MOD'. unfold GzqLeaf.gz_mode_ok. destruct GMODE as [-> | ->]; [reflexivity| apply orb_true_r]. }
      destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
      unfold S_GQ_ERR.
      eapply (GZE _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g') (GzStateS.gz_err g') ma m4).
      { exact MI4. }
      { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
        split; [apply TRH4; [exact GE6| cbn; first [ (clear - PVR; lia) | lia ]]|].
        split; [apply TRH4; [exact GE7| cbn; first [ (clear - PVR; lia) | lia ]]|].
        apply TRH4; [exact GE8| cbn; first [ (clear - PVR; lia) | lia ]]. }
      { right. split; [lia|]. split; [lia|]. split; [exists (Z_to_bv 64 0); exact CQ4|]. right.
        first [ (clear - PVR SPA; lia) | lia ]. }
      { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
        rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS by lia. discriminate. }
      intros m5 y11'' y12'' y13'' STO CQ5 MU5 WM5 MI5.
      rewrite (ret_pc_even S55_RET_ERR) by (unfold S55_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
       
      assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g' < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; lia).
      eapply (s55_s3 _ _ (ac_sp F - 336) (GzStateS.gz_err g') m5); [exact ER1'| exact CQ5|].
      apply evt_done.
      assert (GV1 : GzqS.gz_valid g' = true).
      { unfold GzqS.gz_valid. rewrite MOD'. destruct GMODE as [-> | ->]; [reflexivity| apply orb_true_r]. }
      assert (ERRN : GzqS.gz_errnum g' = GzStateS.gz_err g') by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
      rewrite ERRN.
      change (s"gz_direct rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzStateS.gz_err g') ++ nl)
        with (dir_lineS r (GzStateS.gz_err g')).
      assert (RCR : -2^31 <= r < 2^31) by (rewrite ER0; pose proof (GzipDirectFacts.gzdirect_m_range55 g'); lia).
      pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
      cbn in OBX, PCX, FEX.
      assert (OB4 : d_out_bytes d4 = d_out_bytes d).
      { unfold d4; cbn [d_out_bytes sd_h]; rewrite OBX; first [reflexivity | exact OB2 | (unfold d2; destruct d; reflexivity)]. }
      assert (PC4 : d_pc d4 <= d_fe d4).
      { unfold d4; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; first [exact PC2 | (unfold d2 in PC2; exact PC2) | (cbn in *; lia)]. }
       
      pose proof NL3 as (_ & _ & _ & _ & _ & HP3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST3 & _ & _).
      assert (MU35 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m' m5).
      { intros x Hx. rewrite (MU5 x).
        - apply MU4. exact Hx.
        - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
      assert (WM35 : wmono psegsS m' m5) by exact (wmono_trans psegsS m' m4 m5 WM4 WM5).
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { apply (stk_store4_55 m' m5 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g')) ST3);
          [| exact WM35| exact CQ5| lia].
        replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU35. }
      assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c2).
      { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V3| exact MU35| exact WM35|].
        cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
      pose proof (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL3 HSR4) as REL4. change (sd_h d' HS4) with d4 in REL4, WF4.
      assert (MC5 : MemInvSc librep hp F d4 s' m5 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 s' m' m5 _ c2 c2);
          [ exact AOK| exact MC4| exact MU35| exact WM35
          | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
          | exact MI5| exact ST5| exact V5| exact REL4| exact WF4
          | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ..
          | first [ apply Z.le_refl | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ] ]. }
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d4 s' m5 c2 FMT_gz_directS
                  (dir_lineS r (GzStateS.gz_err g')) [PA_i r; PA_i (GzStateS.gz_err g')] S_FMT_GZ_DIRECT [] []).
          exact AOK. exact MC5. (apply rw_cells_nilG; lia). (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          exact SPD16. (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia). (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          (apply rw_cells_nilG; lia).
          (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end).
          (match goal with |- Pf_iface.args_static _ _ => idtac end;
             cbn [Pf_iface.args_static Pf_iface.arg_static app];
             split; [split; [exact RCR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|];
             split; [split; [exact ER1'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]| exact I]).
          (apply line_gz_directS; [exact RCR| exact ER1']).
          (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end).
          apply dir_lineS_len. apply dir_lineS_bytes.
          (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia).
          (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          first [exact FC3 | exact FRM]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                       & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      apply implMD_ret.
      rewrite (ret_pc_even S56_RET_NOTE) by (unfold S56_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
      apply s56_s5. apply evt_done.
      pose proof (dir_lineS_len r (GzStateS.gz_err g')) as LL.
       
      assert (SV3 : rw_cells psegsS m' (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { apply (GzRepsCFrame.rw_cells_agree_pw m2 m' _ _ SV2). intros a Ha. rewrite cells_size_map_C8G, LSV in Ha.
        apply MAG3; unfold S_DS_SAVES_OFF in *; lia. }
      assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_transport psegsS); [exact SV3| exact MU35| exact WM35|].
        cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
      assert (LOC5 : exists loc', rw_cells psegsS m5 (ac_sp F - 336) [CB 232 loc']).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsS m' _ _ 0 1 LS3) as P1. cbn in P1. rewrite Z.add_0_r in P1.
        pose proof (GzqRepCellsP.rw_cells_slice psegsS m' _ _ 2 1 LS3) as P3. cbn in P3.
        assert (P1' : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1]).
        { eapply (rw_cells_transport psegsS); [exact P1| exact MU35| exact WM35|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
        assert (P3' : rw_cells psegsS m5 (ac_sp F - 336 + 116) [CB 116 l2]).
        { eapply (rw_cells_transport psegsS); [exact P3| exact MU35| exact WM35|]. cbn [disjoint_from]. split; [lia| exact I]. }
        assert (J : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 l2]).
        { apply (GzqLocalsP.rw_cells_app2 psegsS m5 _ [CB 112 l1] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 l2]); [exact P1'|].
          replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
          apply (GzqLocalsP.rw_cells_app2 psegsS m5 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 l2]); [exact CQ5|].
          replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g'))])) with (ac_sp F - 336 + 116)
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
       
      assert (PR35 : presS F (winArmS F) m' m5).
      { apply (presS_of_munch_out55 F _ _ m' m5 MU35 WM35). intros a Ha HC.
        unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
          cbn [outside]. split; [lia| exact I].
        - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [lia| exact I]. }
      assert (PRA6 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans; [exact PRA3|].
        eapply PA_fr_lib.presS_trans; [exact PR35|]. eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
       
      assert (MF4 : mf (0 + 4) d d4).
      { eapply mf_trans; [exact MF2| apply mf_zexit55; [exact ZX| exact ALB| exact PC2| lia]| lia| lia]. }
      assert (MF6 : mf (0 + 4 + 1) d (PA_model.vnote_d true (dir_lineS r (GzStateS.gz_err g')) d4)).
      { eapply mf_trans; [exact MF4| apply PA_model.vnote_d_mf; [lia| exact PC4]| lia| lia]. }
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM6|]. split; [unfold DSL_OK; lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
      eapply mf_arm_frame; [exact MF6| first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia)
                                              | (unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia) ]].
    -  
      cbv iota. rewrite bindD_retD. cbv iota.
      apply PA_fr_lib.implM_prefix'.
      eapply (s55_s1 _ 0 m2 FR fc); [lia| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A55_proof : S_A55.S_A55_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK55S BKK55S GZD GZE LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV TW Z55S
              hget0_siteS note_siteGS.
    unfold S_A55.S_A55_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 55%N
             dir_S_core BK55S BKK55S).
  Qed.
End Arm55S.
