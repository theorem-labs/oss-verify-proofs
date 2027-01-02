(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit A_tr_tailA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_tr_closeA.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A16_walk.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk.

Section SkipSlot.
  Context {rc : runConstT}.
   
  Lemma aframe_skip_slotA : forall F T X hv sn st h2 fsv m, aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 456) [C8 (Z_to_bv 64 SHB)].
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    apply rw_cells_app in H. destruct H as [H _]. unfold aflo_cells in H.
    pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 57 H)) as H1.
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
  Qed.
End SkipSlot.

Section TailSkip.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Definition arm_skipQA (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (A_tr_closeA.arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                                         (Z_to_bv 64 (Z.of_N k)) s5 s8 t3 t4 t5 t6)
                 FR (Z_to_bv 64 A_A16_walk.A16_SKIP) fc None m (seg_rom psegs)
        /\ fst p = 2
        /\ A_tr_closeA.arm_endRA librep hp AI glob_shzA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_skipQ_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    A_tr_closeA.arm_endRA librep hp AI glob_shzA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_skipQA F RNG0 k d0 m0 T sn st fsv gp tp s0 (2, d4) s RNG
      (MS (A_tr_closeA.arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8
                                  t3 t4 t5 t6)
          FR (Z_to_bv 64 A_A16_walk.A16_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros E. unfold arm_skipQA. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, s8, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [reflexivity| exact E].
  Qed.

  

  Lemma arm_skip_evtA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (d d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG d4 s m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    ExecF.evtF psegs RNG
      (fun ms' => fpk (ac_L F) RNG0 RNG
                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0
                       (tt, account_funA (Z.of_N k) 2 d4) s RNG ms')
      (MS (A_tr_closeA.arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8
                                  t3 t4 t5 t6)
          FR (Z_to_bv 64 A_A16_walk.A16_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK BOK BLE BSK FC.
    destruct MI as (c & MC). apply (MemInvAc_iff librep hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RVV & VIM
                       & VAB & _).
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G13 & G14 & G15 & _).
    pose proof (vw_budget _ WF) as WB. pose proof (vw_step_max _ WF) as WSM.
    pose proof (af_n_ok _ _ AFR) as AOKn. pose proof (af_n_liberr _ _ AFR) as ALEn. pose proof (af_n_skip _ _ AFR) as ASKn.
    pose proof (af_budget _ _ AFR) as ABu.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    destruct (A_tr_closeA.aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AF) as (SL384 & SL416 & SL520 & SL528).
    pose proof (aframe_skip_slotA _ _ _ _ _ _ _ _ _ AF) as SL456.
    change (A_tr_closeA.arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8
              t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply (A_A16_walk.sdA_skip FR fc (ac_s1 F) (V_A F) RNG _ (Z.of_N k) (ac_fr F + 160) (Z_to_bv 64 SHB) c m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5
             (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F + 192))
             t3 t4 t5 t6).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A in *. lia.
    - exact V.
    - exact WFC.
    - exact RV6.
    - exact MEMI.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - exact RS1.
    - exact SL416.
    - exact SL456.
    - exact SL520.
    - exact SL528.
    - lia.
    - rewrite G15, ASKn. lia.
    - intros m' y10 y11 y12 V' MU' WM' MI'. apply ExecF.evtF_done.
      assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
      destruct B4 as (B4a & B4b & B4c).
       
      pose proof (A_tr_closeA.acct_closeA librep hp AI glob_shzA) as AC.
      first [specialize (AC LR_FRAME) | idtac]. first [specialize (AC LR_VM) | idtac].
      first [specialize (AC GS_FRAME) | idtac]. first [specialize (AC ACI_FILE) | idtac].
      first [specialize (AC ACI_BUF) | idtac].
      destruct (AC F RNG d4 s m m' c LA LBL errv (Z.of_N k) 2 T X hv sn st h2 fsv AOK ESP MO AF AK ltac:(lia) B4a B4b B4c
                  V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
      split; [exact FPK|].
      unfold arm_postA.
      exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (Z_to_bv 64 (Z.of_N k)), s5, t3, t4, t5, t6, X, hv, h2,
             FR, fc, m'.
      split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
      split; [eapply presFA_trans; [exact PR| exact PR2]|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.fl_relA.
      exists 2, d4. split; [lia|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

   
  Lemma arm_skipQ_closeA : forall (F : actxA) (RNG0 : footprint) (k : N) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (rcv : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      arm_skipQA F RNG0 k d m0 T sn st fsv gp tp s0 (rcv, d4) s RNG ms ->
      ImplA.implMDA RNG (accountD (Z.of_N k) rcv d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 k d m0 T sn st fsv gp tp s0 AOK ESP HK BOK BLE BSK rcv d4 s RNG ms HQ.
    unfold arm_skipQA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5 & s8
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & RC2 & E).
    subst rcv.
    destruct E as (FPK & RV6 & RS1 & MI & AF & AK & PR & DI & AFR & FC). subst ms.
    unfold accountD. apply A_tr_closeA.implMDA_modifyA.
    exact (arm_skip_evtA F RNG0 RNG k d d4 s T X hv sn st h2 fsv m0 m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK BOK BLE BSK FC).
  Qed.
End TailSkip.
