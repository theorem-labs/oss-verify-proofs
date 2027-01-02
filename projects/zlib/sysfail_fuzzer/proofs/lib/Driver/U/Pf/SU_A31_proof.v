(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU LawTsysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model minvc_sysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A31_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A31.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma SU31_ENTRY_arm : SU31_ENTRY = SU_ARM_ENTRY 31.
Proof. vm_compute. reflexivity. Qed.
Lemma SU31_EXIT_depi : SU31_EXIT = SU_DEPI.
Proof. reflexivity. Qed.

 
Definition FMT_unlinkSU : list Z := str "file_unlink rc=%d fds=%d" ++ [10; 0].
Definition unlink_lineSU (r n : Z) : list Z := s"file_unlink rc=" ++ sdecZ r ++ s" fds=" ++ sdecZ n ++ [10].
Lemma line_unlinkSU : forall r n, -2^31 <= r < 2^31 -> -2^31 <= n < 2^31 ->
  renders FMT_unlinkSU [PA_i r; PA_i n] (unlink_lineSU r n).
Proof. intros r n R1 R2. unfold FMT_unlinkSU, unlink_lineSU. pp_line. Qed.
Lemma unlink_lineSU_len : forall r n, 1 <= zlength (unlink_lineSU r n) <= 239.
Proof.
  intros r n. unfold unlink_lineSU, zlength. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length r) as L1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length n) as L2.
  cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (sdecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma unlink_lineSU_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (unlink_lineSU r n).
Proof.
  intros. unfold unlink_lineSU.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma unlink_rU : forall s, fst (SysState.sysm_unlink s) = 0 \/ fst (SysState.sysm_unlink s) = -1.
Proof. intros s. unfold SysState.sysm_unlink. destruct (_ || _); cbn; auto. Qed.
Lemma nfds_rangeU : forall s, 0 <= SysState.sysm_nfds s <= 64.
Proof.
  intros s. unfold SysState.sysm_nfds, SysState.nfds_open, SysState.NFD.
  pose proof (List.filter_length_le (fun d => negb (SysState.d_used d =? 0)) (firstn (Z.to_nat 64) (SysState.s_fds s))) as H.
  rewrite length_firstn in H. lia.
Qed.

 
Lemma vm_rel_tU : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_tU : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma mf_tU : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma zt_errno_sameU : forall (t : DslZlibS.zt) s',
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t s') (DslZlibS.zt_errno t) = DslZlibS.zt_set_sys t s'.
Proof. intros t s'. destruct t. reflexivity. Qed.
Lemma cs_mapC8_31 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

Section Pres31.
  Context {rc : runConstT}.
   
  Lemma presSU_of_munch_out31 : forall F (Wn : Z -> Prop) W (m m' : mem), munch W m m' -> wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientSU F Wn a -> outside W a) -> presSU F Wn m m'.
  Proof using.
    intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
  Qed.
  Lemma presSU_mono31 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|[H|H]]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; left; exact H| right; right; exact H].
  Qed.
End Pres31.

Section Arm31SU.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_TSYS : LawTsysSU.LR_TSYS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis UNLINK : TrampSysStmtSU.tramp_sysm_unlinkSU_stmt.
  Hypothesis NFDS : TrampSysStmtSU.tramp_sysm_nfdsSU_stmt.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis Z31S : zstepS 31%N = SysArmsS.op_file_unlink ps_so set_so_ps.
  Hypothesis BK31S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 31%N.
  Hypothesis BKK31S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 31%N.

   
  Theorem su31_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 31%N.
  Proof using LR_FRAME LR_TSYS LR_ZTINV LR_VM NFDS NOTE UNLINK Z31S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FC FSZ GR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD0 : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
    assert (ESPD : SPD + 352 = ac_sp F) by exact ESPD0.
    assert (ALS' : ac_lo F + 65536 <= SPD) by exact ALS.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((31 =? 27)%N) with false. change ((28 <=? 31)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))    
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z31S. unfold SysArmsS.op_file_unlink.
    rewrite <- SU31_ENTRY_arm. unfold wz in *.
    assert (ND : (SU_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; rewrite Zminus_mod, A16; reflexivity).
    set (frame := CB 248 loc :: map C8 sv).
    assert (FRM : rw_cells psegsUS m SPD frame).
    { subst frame. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LOC|]. exact SV. }
    assert (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_31, LSV. reflexivity. }
     
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    pose proof (unlink_rU (DslZlibS.zt_sys (d_t d))) as RR.
    destruct (SysState.sysm_unlink (DslZlibS.zt_sys (d_t d))) as [r s'] eqn:UNL. cbn [fst] in RR.
    apply PA_fr_lib.implMD_modify_bind.
    set (d1 := sd_t d (DslZlibS.zt_set_sys (d_t d) s')).
     
    destruct (proj1 (MemInvSUc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD) by (apply unsigned_lit; unfold SU_TR_FRAME in AAB; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    destruct (stk_split psegsUS m (ac_lo F) SPD (ac_sp F) ST ltac:(lia)) as [STL STH].
     
    apply PA_fr_lib.implM_prefix'. apply su31_s0.
    eapply evt_cut.
    { pose proof UNLINK as U.
      unfold TrampSysStmtSU.tramp_sysm_unlinkSU_stmt, TrampSysStmt.tramp_sysm_unlink_stmt in U.
      specialize (U (Z_to_bv 64 SU31_RET_UNLINK) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 2) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (DslZlibS.zt_sys (d_t d)) (ac_lo F)).
      rewrite UNL in U. apply U.
      unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
      refine (conj SYS (conj STL (conj _ (conj MEMI (conj _ _))))).
      - lia.
      - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - unfold RATP. lia. }
    cbv beta. intros ms1 (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m1
                          & -> & MU1 & WM1 & MI1 & STK1 & SYS1).
    rewrite (ret_pc_even SU31_RET_UNLINK) by (unfold SU31_RET_UNLINK; cbn; lia).
     
    eapply (su31_s1 _ r m1 FR fc); [exact RR|].
    eapply evt_cut.
    { pose proof NFDS as G.
      unfold TrampSysStmtSU.tramp_sysm_nfdsSU_stmt, TrampSysStmt.tramp_sysm_nfds_stmt, TrampSysStmt.sysm_getter_stmt in G.
      specialize (G (Z_to_bv 64 SU31_RET_NFDS) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 r) (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17
                    (Z_to_bv 64 (skip31U r)) s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 FR fc m1 s' (ac_lo F)).
      apply G.
      unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
      refine (conj SYS1 (conj _ (conj _ (conj MI1 (conj _ _))))).
      - rewrite SPDR in STK1. exact STK1.
      - lia.
      - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - unfold RATP. lia. }
    cbv beta. intros ms2 (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m2
                          & -> & MU2 & WM2 & MI2 & STK2 & SYS2).
    rewrite (ret_pc_even SU31_RET_NFDS) by (unfold SU31_RET_NFDS; cbn; lia).
    rewrite SPDR in MU1, MU2, STK2.
    pose proof (wmono_trans psegsUS _ _ _ WM1 WM2) as WM12.
     
    assert (OUTH : forall a, a < ATOP -> (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
              outside [(SPD - 16, SPD);
                       (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent);
                       (RERRNO, RERRNO + 4)] a).
    { intros a H1 H2. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc : munch ([(SPD - 16, SPD)] ++ minvc_sysSU.sys_winSU) m m2).
    { unfold minvc_sysSU.sys_winSU. cbn [app].
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU1) (munch_weaken _ _ _ _ _ MU2)).
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [lia| split; [exact X2| exact I]].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [lia| split; [exact X2| exact I]]. }
    assert (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsUS); [exact ERR| exact MU1| exact WM1|].
        cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| exact I]].
      - cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| exact I]]. }
    assert (STH2 : stk psegsUS m2 SPD (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact STH| exact MUc| exact WM12|].
      unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsUS m2 (ac_lo F) SPD (ac_sp F) STK2 STH2 ltac:(lia)).
    assert (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MUc| exact WM12|].
      unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_V_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (FRM2 : rw_cells psegsUS m2 SPD frame).
    { eapply (rw_cells_transport psegsUS); [exact FRM| exact MUc| exact WM12|].
      rewrite FRS. unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_DS_FRAME.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LR2 : librep m2 d1 (pws c) LA LBL).
    { assert (ZER : - 2 ^ 31 <= DslZlibS.zt_errno (d_t d) < 2 ^ 31)
        by (destruct (LR_ZTINV _ _ _ _ _ LR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZER); exact ZER).
      apply (LR_TSYS m m2 d d1 (pws c) LA LBL s' (DslZlibS.zt_errno (d_t d)) LR); try reflexivity; try exact ZER;
        try (unfold d1; cbn [d_t sd_t]; symmetry; apply zt_errno_sameU).
      intros a Ha. apply MUc.
        assert (AR : 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
        unfold minvc_sysSU.sys_winSU. cbn [app].
        destruct AR as [[A1 A2]|A3]; [apply OUTH; lia|].
        cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    

    assert (EST1 : d_steps d1 = d_steps d) by reflexivity.
    assert (MC2 : MemInvSUc librep hp F d1 st m2 c).
    { eapply (minvc_sysSU.minvc_sysSU librep hp F d d1 st m m2 [(SPD - 16, SPD)] c c LA LBL s'
                (DslZlibS.zt_errno (d_t d)) AOK NL); try reflexivity.
      all: first [ exact EST1 | exact MUc | exact WM12 | exact MI2 | exact ST2 | exact SYS2 | exact ERR2 | exact V2 | exact LR2
                 | exact (vm_rel_tU hp _ _ d c _ REL) | exact (vm_wf_tU d _ WF)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia)
                 | (unfold d1; cbn [d_t sd_t]; symmetry; apply zt_errno_sameU) ]. }
     
    eapply (su31_s2 _ (SysState.sysm_nfds s') m2 FR fc).
    apply evt_done.
    pose proof (nfds_rangeU s') as NR.
    assert (RRg : -2^31 <= r < 2^31) by (destruct RR as [-> | ->]; lia).
    change (s"file_unlink rc=" ++ sdecZ r ++ s" fds=" ++ sdecZ (SysState.sysm_nfds s') ++ [10])
      with (unlink_lineSU r (SysState.sysm_nfds s')).
    assert (OB1 : d_out_bytes d1 = d_out_bytes d) by (unfold d1; destruct d; reflexivity).
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
    assert (PC1 : d_pc d1 <= d_fe d1) by (unfold d1; destruct d; cbn in *; lia).
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2
                F SPD d1 st m2 c FMT_unlinkSU (unlink_lineSU r (SysState.sysm_nfds s'))
                [PA_i r; PA_i (SysState.sysm_nfds s')] SU31_FMT [] frame);
        [ exact AOK
        | exact MC2
        | exact FRM2
        | rewrite FRS; lia
        | exact SPD16
        | lia
        | lia
        | cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_TR_FRAME in AAB; lia
        | vm_compute; reflexivity
        | cbn [Pf_iface.args_static Pf_iface.arg_static app];
          split; [apply SU_A15_lib.arg_i_ofSU; lia|]; split; [apply SU_A15_lib.arg_i_ofSU; lia| exact I]
        | apply line_unlinkSU; lia
        | vm_compute; reflexivity
        | apply unlink_lineSU_len
        | apply unlink_lineSU_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia
        | rewrite OB1; lia
        | exact FC ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & p0 & p1' & p2' & p3' & p4' & p5' & p6' & p7' & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                     & MC6 & FRM6 & PR26 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
    set (l1 := unlink_lineSU r (SysState.sysm_nfds s')) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply unlink_lineSU_len).
    apply implMD_ret.
    rewrite (ret_pc_even SU31_RET_NOTE) by (unfold SU31_RET_NOTE; cbn; lia).
    eapply (su31_s3 _ (skip31U r) m6 FR6 fc6); [unfold skip31U; destruct (r =? 0); auto|].
    rewrite SU31_EXIT_depi.
    apply evt_done.
     
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM6) as [LO6 SV6]. cbn [cells_size csize Nat.add] in SV6.
    replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV6 by (unfold SU_DS_SAVES_OFF; lia).
    assert (PR02 : presSU F (winArmSU F) m m2).
    { apply (presSU_of_munch_out31 F _ _ m m2 MUc WM12). intros a Ha HC.
      unfold minvc_sysSU.sys_winSU. cbn [app].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. fold SPD in H1. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; lia.
      - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        split; [lia|]. split.
        + intros X. apply H2. unfold plib_wSU. left.
          unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
        + split; [| exact I]. intros X. apply H2. unfold plib_wSU. right; left. unfold ralloc_static. right; left. exact X. }
    assert (PR06 : presSU F (winArmSU F) m m6).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR02|].
      eapply presSU_mono31; [| exact PR26]. intros q X; left; exact X. }
    assert (MF1 : mf 0 d d1) by (apply mf_tU; exact PC0).
    assert (MF6 : mf (0 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d1)).
    { eapply mf_trans; [exact MF1| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC1]| lia| lia]. }
    unfold arm_postSU. cbv beta iota.
    do 31 eexists. split; [destruct RR as [-> | ->]; reflexivity|].
    split; [exact FC6|].
    split; [destruct (r =? 0); unfold DSL_OK, DSL_SKIP; lia|].
    split; [eexists; exact MC6|].
    split; [exact SV6|].
    split; [exact LO6|].
    split; [exact PR06|].
    eapply mf_arm_frame; [exact MF6| first [ (vm_compute; discriminate) | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) ]].
  Qed.

   
  Theorem SU_A31_proof : SU_A31.SU_A31_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK31S BKK31S LR_FRAME LR_TSYS LR_ZTINV LR_VM NFDS NOTE UNLINK Z31S.
    unfold SU_A31.SU_A31_stmt.
    eapply arm_stmtSUxB_of0; [exact su31_core | exact BK31S | exact BKK31S].
  Qed.
End Arm31SU.
