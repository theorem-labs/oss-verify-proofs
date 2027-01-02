(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_unlink F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model minvc_sysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A31_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A31.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition FMT_unlinkS : list Z := str "file_unlink rc=%d fds=%d" ++ [10; 0].
Definition unlink_lineS (r n : Z) : list Z := s"file_unlink rc=" ++ sdecZ r ++ s" fds=" ++ sdecZ n ++ [10].
Lemma line_unlinkS : forall r n, -2^31 <= r < 2^31 -> -2^31 <= n < 2^31 ->
  renders FMT_unlinkS [PA_i r; PA_i n] (unlink_lineS r n).
Proof. intros r n R1 R2. unfold FMT_unlinkS, unlink_lineS. pp_lineG. Qed.
Lemma unlink_lineS_len : forall r n, 1 <= zlength (unlink_lineS r n) <= 239.
Proof.
  intros r n. unfold unlink_lineS, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length r) as L1. pose proof (PA_model.sdecZ_length n) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (sdecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma unlink_lineS_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (unlink_lineS r n).
Proof.
  intros. unfold unlink_lineS.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma unlink_r : forall s, fst (SysState.sysm_unlink s) = 0 \/ fst (SysState.sysm_unlink s) = -1.
Proof. intros s. unfold SysState.sysm_unlink. destruct (_ || _); cbn; auto. Qed.
Lemma nfds_range : forall s, 0 <= SysState.sysm_nfds s <= 64.
Proof.
  intros s. unfold SysState.sysm_nfds, SysState.nfds_open, SysState.NFD.
  pose proof (List.filter_length_le (fun d => negb (SysState.d_used d =? 0)) (firstn (Z.to_nat 64) (SysState.s_fds s))) as H.
  rewrite length_firstn in H. lia.
Qed.

 
Lemma vm_rel_t : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_t : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma mf_t : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma zt_errno_same : forall (t : DslZlibS.zt) s',
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t s') (DslZlibS.zt_errno t) = DslZlibS.zt_set_sys t s'.
Proof. intros t s'. destruct t. reflexivity. Qed.

 
Lemma presS_of_munch_out31 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

Section Arm31S.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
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
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis Z31S : zstepS 31%N = SysArmsS.op_file_unlink ps_so set_so_ps.
  Hypothesis BK31S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 31%N.
  Hypothesis BKK31S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 31%N.
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.

  Theorem unlink_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 31%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GROOM _.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((31 =? 27)%N) with false. change ((28 <=? 31)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z31S. unfold SysArmsS.op_file_unlink.
    rewrite <- S_U_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    pose proof (unlink_r (DslZlibS.zt_sys (d_t d))) as RR.
    destruct (SysState.sysm_unlink (DslZlibS.zt_sys (d_t d))) as [r s'] eqn:UNL. cbn [fst] in RR.
    apply PA_fr_lib.implMD_modify_bind.
    set (d1 := sd_t d (DslZlibS.zt_set_sys (d_t d) s')).
     
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    destruct (stk_split psegsS m (ac_lo F) (ac_sp F - 336) (ac_sp F) ST ltac:(lia)) as [STL STH].
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
      reflexivity. }
     
    apply PA_fr_lib.implM_prefix'. apply s31_s0.
    eapply evt_cut.
    { pose proof F_tramp_sysm_unlink.tramp_sysm_unlink_spec as U.
      unfold TrampSysStmt.tramp_sysm_unlink_stmt in U.
      specialize (U (Z_to_bv 64 S_U_RET_UNLINK) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 2) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (DslZlibS.zt_sys (d_t d)) (ac_lo F)).
      rewrite UNL in U. apply U.
      unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
      refine (conj SYS (conj STL (conj _ (conj MEMI (conj _ _))))).
      - lia.
      - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - unfold RATP. lia. }
    cbv beta. intros ms1 (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m1
                          & -> & MU1 & WM1 & MI1 & STK1 & SYS1).
    rewrite (ret_pc_even S_U_RET_UNLINK) by (unfold S_U_RET_UNLINK; cbn; lia).
     
    eapply (s31_s1 _ r m1 FR fc); [exact RR|].
    eapply evt_cut.
    { pose proof F_tramp_sysm_get.tramp_sysm_nfds_spec as G.
      unfold TrampSysStmt.tramp_sysm_nfds_stmt, TrampSysStmt.sysm_getter_stmt in G.
      specialize (G (Z_to_bv 64 S_U_RET_NFDS) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    y5 y6 y7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 r) (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17
                    (Z_to_bv 64 (skip31 r)) s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 FR fc m1 s' (ac_lo F)).
      apply G.
      unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
      refine (conj SYS1 (conj _ (conj _ (conj MI1 (conj _ _))))).
      - rewrite SPDR in STK1. exact STK1.
      - lia.
      - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - unfold RATP. lia. }
    cbv beta. intros ms2 (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m2
                          & -> & MU2 & WM2 & MI2 & STK2 & SYS2).
    rewrite (ret_pc_even S_U_RET_NFDS) by (unfold S_U_RET_NFDS; cbn; lia).
    rewrite SPDR in MU1, MU2, STK2.
    pose proof (wmono_trans psegsS _ _ _ WM1 WM2) as WM12.
     
    assert (OUTH : forall a, a < ATOP -> (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
              outside [(ac_sp F - 336 - 16, ac_sp F - 336);
                       (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent);
                       (RERRNO, RERRNO + 4)] a).
    { intros a H1 H2. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc : munch ([(ac_sp F - 336 - 16, ac_sp F - 336)] ++ minvc_sysS.sys_winS) m m2).
    { unfold minvc_sysS.sys_winS. cbn [app].
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU1) (munch_weaken _ _ _ _ _ MU2)).
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [lia| split; [exact X2| exact I]].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [lia| split; [exact X2| exact I]]. }
    assert (ERR2 : rw_cells psegsS m2 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply (rw_cells_transport psegsS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsS); [exact ERR| exact MU1| exact WM1|].
        cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| exact I]].
      - cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| exact I]]. }
    assert (STH2 : stk psegsS m2 (ac_sp F - 336) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STH| exact MUc| exact WM12|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) STK2 STH2 ltac:(lia)).
    assert (V2 : VAT psegsS m2 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V| exact MUc| exact WM12|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LR2 : librep m2 d1 (pws c) LA LBL).
    { apply (LR_TSYS m m2 d d1 (pws c) LA LBL s' (DslZlibS.zt_errno (d_t d)) LR); try reflexivity;
        try (unfold d1; cbn [d_t sd_t]; symmetry; apply zt_errno_same); try (destruct (LR_ZTINV _ _ _ _ _ LR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EZ); exact EZ).
      intros a Ha. apply MUc.
        assert (AR : 0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
        unfold minvc_sysS.sys_winS. cbn [app].
        destruct AR as [[A1 A2]|A3]; [apply OUTH; lia|].
        cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MC2 : MemInvSc librep hp F d1 st m2 c).
    { eapply (minvc_sysS.minvc_sysS librep hp F d d1 st m m2 [(ac_sp F - 336 - 16, ac_sp F - 336)] c c LA LBL s'
                (DslZlibS.zt_errno (d_t d)) AOK NL); try reflexivity.
      all: first [ exact MUc | exact WM12 | exact MI2 | exact ST2 | exact SYS2 | exact ERR2 | exact V2 | exact LR2
                 | exact (vm_rel_t hp _ _ d c _ REL) | exact (vm_wf_t d _ WF)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
                 | (unfold d1; cbn [d_t sd_t]; symmetry; apply zt_errno_same) ]. }
     
    eapply (s31_s2 _ (SysState.sysm_nfds s') m2 FR fc).
    apply evt_done.
    pose proof (nfds_range s') as NR.
    assert (RRg : -2^31 <= r < 2^31) by (destruct RR as [-> | ->]; lia).
    change (s"file_unlink rc=" ++ sdecZ r ++ s" fds=" ++ sdecZ (SysState.sysm_nfds s') ++ [10])
      with (unlink_lineS r (SysState.sysm_nfds s')).
    assert (OB1 : d_out_bytes d1 = d_out_bytes d) by (unfold d1; destruct d; reflexivity).
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
    assert (PC1 : d_pc d1 <= d_fe d1) by (unfold d1; destruct d; cbn in *; lia).
    assert (ASTAT : Pf_iface.args_static ([Z_to_bv 64 r; Z_to_bv 64 (SysState.sysm_nfds s'); z14; z15; z16; z17] ++ [])
                      [PA_i r; PA_i (SysState.sysm_nfds s')]).
    { cbn [Pf_iface.args_static Pf_iface.arg_static app].
      split; [split; [exact RRg|] |].
      - rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). apply mod64_mod32G.
      - split; [| exact I]. split; [lia|].
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). apply mod64_mod32G. }
    eapply implMD_bind.
    { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d1 st m2 c FMT_unlinkS
                (unlink_lineS r (SysState.sysm_nfds s')) [PA_i r; PA_i (SysState.sysm_nfds s')] S_FMT_UNL [] []);
        first [ exact AOK| exact MC2| exact FRM| exact SPD16| (apply rw_cells_nilG; lia)
              | (apply line_unlinkS; lia)
              | apply unlink_lineS_len | apply unlink_lineS_bytes
              | exact ASTAT
              | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
              | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
              | (change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG; lia)
              | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
              | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia)
              | (rewrite OB1; lia)
              | lia
              | (match goal with |- ?G => idtac "S31_NOTE_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                     & MC6 & FC6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6, MC6. subst d6.
    apply implMD_ret.
    rewrite (ret_pc_even S_U_RET_NOTE) by (unfold S_U_RET_NOTE; cbn; lia).
    eapply (s31_s3 _ (skip31 r) m6 FR6 fc6); [unfold skip31; destruct (r =? 0); auto|].
    apply evt_done.
     
    pose proof (unlink_lineS_len r (SysState.sysm_nfds s')) as LL.
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MUc| exact WM12|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. rewrite cells_size_map_C8G, LSV.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_SAVES_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336) [Cells.CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MUc| exact WM12|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app cells_size csize].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presSG F (winVS F)); [exact SV2| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
      intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
    assert (LOC6 : rw_cells psegsS m6 (ac_sp F - 336) [Cells.CB 232 loc]).
    { eapply (rw_cells_presSG F (winVS F)); [exact LOC2| exact PR6| unfold S_DS_FRAME; lia|].
      intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. lia. }
    assert (PR02 : presS F (winArmS F) m m2).
    { apply (presS_of_munch_out31 F _ _ m m2 MUc WM12). intros a Ha HC.
      unfold minvc_sysS.sys_winS. cbn [app].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_FRAME in *.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; lia.
      - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        split; [unfold S_DS_FRAME; lia|]. split.
        + intros X. apply H2. unfold plib_wS. left.
          unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
        + split; [| exact I]. intros X. apply H2. unfold plib_wS. right; left. unfold ralloc_static. right; left. exact X. }
    assert (PRA6 : presS F (winArmS F) m m6).
    { eapply PA_fr_lib.presS_trans; [exact PR02|]. eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
    assert (MF1 : mf 0 d d1) by (apply mf_t; exact PC0).
    assert (MF6 : mf (0 + 1) d (note_siteGS.vnote_d_S true (unlink_lineS r (SysState.sysm_nfds s')) d1)).
    { eapply mf_trans; [exact MF1| apply PA_model.vnote_d_mf; [lia| exact PC1]| lia| lia]. }
    unfold arm_postS.
    do 31 eexists. split; [destruct RR as [-> | ->]; reflexivity|].
    split; [exact FRM6|]. split; [destruct (r =? 0); unfold DSL_OK, DSL_SKIP; lia|].
    split; [eexists; exact MC6|].
    split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
    eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A31_proof : S_A31.S_A31_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A31.S_A31_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 31%N
             unlink_S_core BK31S BKK31S).
  Qed.
End Arm31S.
