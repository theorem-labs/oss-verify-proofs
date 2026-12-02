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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk.

 
Section MKit.
  Context {rc : runConstT}.

  Lemma implMDA_modify_bindA : forall {B} RNG (f : DS -> DS) (k : unit -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s Q ms,
    ImplA.implMDA RNG (k tt (f d)) s Q ms -> ImplA.implMDA RNG (bindD (DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H. unfold bindD, DslPrimD.modify, modifyD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma implMDA_bindDA : forall {A B} RNG (ma : MD PStateA aptrA DslZlib.zt DslZlib.zobj A)
      (f : A -> MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    ImplA.implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> ImplA.implMDA RNG' (f a d') s' Q ms') ->
    ImplA.implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply ImplAKit.implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.

  Lemma implMDA_modifyA : forall RNG (f : DS -> DS) (d : DS) s Q ms,
    ExecF.evtF psegs RNG (Q (tt, f d) s RNG) ms -> ImplA.implMDA RNG (DslPrimD.modify f d) s Q ms.
  Proof. intros RNG f d s Q ms H. unfold DslPrimD.modify, modifyD. apply ImplAKit.implMDA_ret. exact H. Qed.
End MKit.

 
Lemma acct_digest_foldA : forall d op rc, fnv_fold d [op; rc] = acct_digestA d op rc.
Proof. intros. unfold fnv_fold, acct_digestA. cbn [fold_left]. rewrite !fnv_step_spec. reflexivity. Qed.
Lemma acct_digestA_range : forall d op rc, 0 <= acct_digestA d op rc < 2^64.
Proof. intros. unfold acct_digestA. change (2^64) with 18446744073709551616. apply Z.mod_pos_bound. lia. Qed.



Lemma acct_digest_rc0A : forall d op,
  Z_to_bv 64 (Z.lxor d op * 956575116354345) = Z_to_bv 64 (acct_digestA d op 0).
Proof.
  intros d op. unfold acct_digestA, A_FNV_PRIME. rewrite Z.lxor_0_r.
  rewrite <- (Z_to_bv_mod64 (Z.lxor d op * 956575116354345)).
  change (2^64) with 18446744073709551616.
  f_equal.
  rewrite Z.mul_mod_idemp_l by lia.
  change 956575116354345 with ((1099511628211 * 1099511628211) mod 18446744073709551616).
  rewrite Z.mul_mod_idemp_r by lia.
  f_equal. ring.
Qed.
Lemma acct_digest_rcA : forall d op rc,
  Z_to_bv 64 (Z.lxor ((Z.lxor d op * 1099511628211) mod 18446744073709551616) rc * 1099511628211)
  = Z_to_bv 64 (acct_digestA d op rc).
Proof.
  intros d op rc. unfold acct_digestA, A_FNV_PRIME. change 18446744073709551616 with (2^64).
  rewrite Z_to_bv_mod64. reflexivity.
Qed.
Lemma acct_digest_rc1A : forall d op,
  Z_to_bv 64 (Z.lxor ((Z.lxor d op * 1099511628211) mod 18446744073709551616) 1 * 1099511628211)
  = Z_to_bv 64 (acct_digestA d op 1).
Proof. intros d op. apply acct_digest_rcA. Qed.

 
Lemma account_funA_norm : forall op r (d : DS), 0 <= r -> account_funA op (norm_rcA r) d = account_funA op r d.
Proof.
  intros op r d H. unfold account_funA.
  replace (norm_rc (norm_rcA r)) with (norm_rc r); [reflexivity|].
  unfold norm_rc, norm_rcA, DSL_OK, DSL_LIBERR, DSL_SKIP.
  destruct (Z.ltb_spec r 2) as [L|G]; [reflexivity|].
  destruct (Z.eqb_spec r 0) as [E0|N0]; [lia|]. destruct (Z.eqb_spec r 1) as [E1|N1]; [lia|]. reflexivity.
Qed.

 
Section Slots.
  Context {rc : runConstT}.
  Lemma rw_cells_skipA : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m (A + Z.of_nat (cells_size (firstn k cs))) (skipn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply rw_cells_app in H. exact (proj2 H). Qed.
  Lemma rw_cells_takeA : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m A (firstn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply rw_cells_app in H. exact (proj1 H). Qed.

  

  Lemma aframe_tail_slotsA : forall F T X hv sn st h2 fsv m, aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 384) [C8 (Z_to_bv 64 (V_A F + 88))]
    /\ rw_cells psegs m (ac_s1 F + 416) [C8 (Z_to_bv 64 (V_A F + 104))]
    /\ rw_cells psegs m (ac_s1 F + 520) [C8 (Z_to_bv 64 (ac_fr F + 160))]
    /\ rw_cells psegs m (ac_s1 F + 528) [C8 (Z_to_bv 64 fnv_prime)].
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    apply rw_cells_app in H. destruct H as [H _]. unfold aflo_cells in H.
    split; [| split; [| split]].
    - pose proof (rw_cells_takeA _ _ _ 1 (rw_cells_skipA _ _ _ 48 H)) as H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
      replace (ac_fr F + 568) with (V_A F + 88) in H1 by (unfold V_A, A_V_OFF; lia). exact H1.
    - pose proof (rw_cells_takeA _ _ _ 1 (rw_cells_skipA _ _ _ 52 H)) as H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
      replace (ac_fr F + 584) with (V_A F + 104) in H1 by (unfold V_A, A_V_OFF; lia). exact H1.
    - pose proof (rw_cells_takeA _ _ _ 1 (rw_cells_skipA _ _ _ 65 H)) as H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
    - pose proof (rw_cells_takeA _ _ _ 1 (rw_cells_skipA _ _ _ 66 H)) as H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
  Qed.
End Slots.

Section TailClose.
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

  

  Lemma acct_closeA : forall F RNG (d4 : DS) s m m' (c : vmc) LA LBL errv op rcv T X hv sn st h2 fsv,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo librep hp AI glob_shzA F RNG d4 s m c LA LBL errv ->
    aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    0 <= rcv <= 2 ->
    d_n_ok d4 < d_budget d4 -> d_n_liberr d4 < d_budget d4 -> d_n_skip d4 < d_budget d4 ->
    VAT psegs m' (V_A F) (acct_vmcA c op rcv) ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MemInvA librep hp AI glob_shzA F RNG (account_funA op rcv d4) s m'
    /\ aframeA F T X hv sn st h2 fsv m' /\ afkA F m' /\ presFA AI F (winArmA F) m m'.
  Proof.
    intros F RNG d4 s m m' c LA LBL errv op rcv T X hv sn st h2 fsv AOK ESP MO AF AK RB BOK BLE BSK V' MU WM MI'.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (vw_budget _ WF) as WB.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    assert (ED : rcv = 0 \/ rcv = 1 \/ rcv = 2) by lia.
    set (W := [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)]) in *.
    assert (WA : warmA F W []).
    { unfold W. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_nil. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : win_amem W).
    { unfold W, win_amem. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
        cbn [fst snd]; unfold amem_rng, A_V_SIZE in *; lia. }
     
    assert (DJ : forall A k, (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> disjoint_from W A k).
    { intros A k H. unfold W. cbn [disjoint_from]. unfold A_V_SIZE in H. lia. }
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_munchA; [exact STK| exact MU| exact WM|]. apply DJ. unfold A_V_SIZE. lia. }
    split; [| split; [| split]].
    - exists (acct_vmcA c op rcv).
      eapply (minvc_close_armA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d4 (account_funA op rcv d4) s s m m'
                W [] c (acct_vmcA c op rcv) LA LBL errv MO (actx_okA_site F AOK) MU WM WA SI MI' ST').
      + eapply stdout_file_munchA; [exact SO| exact MU| apply DJ| apply DJ]; left; unfold V_A, A_V_OFF in *; lia.
      + reflexivity.
      + unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia.
      + eapply scratch_okA_munchD; [exact SCR| | exact MU| apply DJ; left; unfold V_A, A_V_OFF in *; lia..|].
        * destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
        * intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          apply DJ. exact (V_apart_blk AI F RNG s LA LBL m HP (actx_okA_site F AOK) b HbL).
      + exact V'.
      + destruct ED as [ -> | [ -> | -> ] ]; unfold account_funA, acct_vmcA, norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP;
          cbn [Z.eqb orb Pos.eqb]; rewrite acct_digest_foldA; vm_rel_fromA REL.
      + destruct ED as [ -> | [ -> | -> ] ]; unfold account_funA, norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP;
          cbn [Z.eqb orb Pos.eqb]; rewrite acct_digest_foldA;
          destruct WF; constructor; dvcbnA; try assumption; try apply acct_digestA_range; lia.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
      + destruct ED as [ -> | [ -> | -> ] ]; reflexivity.
    -  
      unfold aframeA in *. eapply rw_cells_munchD; [exact AF| exact MU|]. apply DJ. right.
      unfold A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    -  
      destruct AK as ((bs & K1) & K2). split.
      + exists bs. eapply rw_cells_munchD; [exact K1| exact MU|].
        change (Z.of_nat (cells_size [CB A_FK_LOCSZ bs])) with 448.
        apply DJ. left. unfold V_A, A_V_OFF, A_FK_LOC. lia.
      + eapply rw_cells_munchD; [exact K2| exact MU|]. rewrite fkloc_shcells_size.
        pose proof (div8_bounds (ac_fr F)).
        apply disjoint_from_band; [exact HA| |]; rewrite shadow_of_div;
          unfold SHB, HIGHMEM_LO, V_A, A_V_OFF, ARM_STACK_A in *; lia.
    - eapply presFA_weaken; [exact (presF_armA AI F RNG s LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI)|].
      intros a Ha. unfold winArmA. unfold winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *. lia.
  Qed.
   
   
   
  

  Definition arm_regs8A (F : actxA) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6 : word)
      : bvmap 5 word :=
    mkR ra (Z_to_bv 64 (ac_s1 F)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
        (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F))
        (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6.

  Lemma arm_regs8A_regsA : forall F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6,
    arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 (ac_fr F + 160)) t3 t4 t5 t6
    = arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6.
  Proof. reflexivity. Qed.

  

  Lemma arm_tail_evtA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (rcv : Z) (d d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG d4 s m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N -> 0 <= rcv <= 2 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    ExecF.evtF psegs RNG
      (fun ms' => fpk (ac_L F) RNG0 RNG
                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0
                       (tt, account_funA (Z.of_N k) rcv d4) s RNG ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 rcv)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC.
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
    destruct (aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AF) as (SL384 & SL416 & SL520 & SL528).
    change (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 rcv)
              t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 rcv) (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply (A_tr_tail RNG _ (ac_s1 F) (V_A F) (Z.of_N k) rcv (ac_fr F + 160) c m FR fc
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5
             (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F + 192))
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
    - exact SL384.
    - exact SL416.
    - exact SL520.
    - exact SL528.
    - lia.
    - exact RB.
    - rewrite G13, AOKn. lia.
    - rewrite G14, ALEn. lia.
    - rewrite G15, ASKn. lia.
    - intros m' y10 y11 y12 V' MU' WM' MI'. apply ExecF.evtF_done.
      assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
      destruct B4 as (B4a & B4b & B4c).
      destruct (acct_closeA F RNG d4 s m m' c LA LBL errv (Z.of_N k) rcv T X hv sn st h2 fsv AOK ESP MO AF AK RB B4a B4b B4c
                  V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
      split; [exact FPK|].
      unfold arm_postA.
      exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (Z_to_bv 64 (Z.of_N k)), s5, t3, t4, t5, t6, X, hv, h2,
             FR, fc, m'.
      split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
      split; [eapply presFA_trans; [exact PR| exact PR2]|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.fl_relA.
      exists rcv, d4. split; [exact RB|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

   
  Lemma arm_tail_closeA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (rcv : Z) (d d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG d4 s m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N -> 0 <= rcv <= 2 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    ImplA.implMDA RNG (accountD (Z.of_N k) rcv d4) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r s' RNG' ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 rcv)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC.
    unfold accountD. apply implMDA_modifyA.
    exact (arm_tail_evtA F RNG0 RNG k rcv d d4 s T X hv sn st h2 fsv m0 m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC).
  Qed.

   
  Lemma arm_clamp_closeA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (r : Z) (d d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG d4 s m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N -> 0 <= r < 2^64 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    ImplA.implMDA RNG (accountD (Z.of_N k) r d4) s
      (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                             /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 r)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_CLAMP) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC.
    unfold accountD. apply implMDA_modifyA. cbv beta.
    change (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 r)
              t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 r) (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply A_tr_clamp; [exact RB|]. intros y10.
    pose proof (norm_rcA_range r ltac:(lia)) as NR.
    pose proof (arm_tail_evtA F RNG0 RNG k (norm_rcA r) d d4 s T X hv sn st h2 fsv m0 m
                  ra gp tp t0 t1 t2 s0 y10 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc
                  AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK NR BOK BLE BSK FC) as E.
    rewrite (account_funA_norm (Z.of_N k) r d4 ltac:(lia)) in E.
    exact E.
  Qed.

   
  

  Definition arm_endRA (F : actxA) (RNG0 : footprint) (d0 : DS) (m0 : mem) (T : atrsA) (X : ascrA) (hv sn st h2 : word)
      (fsv : list cell) (d4 : DS) (s' : PStateA) (RNG' : footprint) (m : mem) (fc : bv 32) : Prop :=
    fpk (ac_L F) RNG0 RNG'
    /\ ExecF.rng RNG' (V_A F) A_V_SIZE /\ ExecF.rng RNG' (ac_s1 F) (A_TRF_SIZE - 32)
    /\ MemInvA librep hp AI glob_shzA F RNG' d4 s' m
    /\ aframeA F T X hv sn st h2 fsv m /\ afkA F m
    /\ presFA AI F (winArmA F) m0 m
    /\ dinv d4 /\ arm_frame d0 d4 /\ frm0 fc.

  Lemma arm_endR_introA : forall F RNG0 d0 m0 T X hv sn st h2 fsv d4 s' RNG' m fc,
    fpk (ac_L F) RNG0 RNG' -> ExecF.rng RNG' (V_A F) A_V_SIZE -> ExecF.rng RNG' (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG' d4 s' m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m -> dinv d4 -> arm_frame d0 d4 -> frm0 fc ->
    arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s' RNG' m fc.
  Proof.
    intros F RNG0 d0 m0 T X hv sn st h2 fsv d4 s' RNG' m fc FPK RV6 RS1 MI AF AK PR DI AFR FC. unfold arm_endRA.
    split; [exact FPK|]. split; [exact RV6|]. split; [exact RS1|]. split; [exact MI|]. split; [exact AF|].
    split; [exact AK|]. split; [exact PR|]. split; [exact DI|]. split; [exact AFR| exact FC].
  Qed.

   
  Definition arm_clampQA (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                             (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 (fst p)) t3 t4 t5 t6)
                 FR (Z_to_bv 64 A_T_CLAMP) fc None m (seg_rom psegs)
        /\ 0 <= fst p < 2^64
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_clampQ_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (r : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    0 <= r < 2^64 -> arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_clampQA F RNG0 k d0 m0 T sn st fsv gp tp s0 (r, d4) s RNG
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 r)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_CLAMP) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros RB E. unfold arm_clampQA. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [exact RB| exact E].
  Qed.

  Lemma arm_clampQ_closeA : forall (F : actxA) (RNG0 : footprint) (k : N) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (r : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      arm_clampQA F RNG0 k d m0 T sn st fsv gp tp s0 (r, d4) s RNG ms ->
      ImplA.implMDA RNG (accountD (Z.of_N k) r d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 k d m0 T sn st fsv gp tp s0 AOK ESP HK BOK BLE BSK r d4 s RNG ms HQ.
    unfold arm_clampQA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & RB & E).
    destruct E as (FPK & RV6 & RS1 & MI & AF & AK & PR & DI & AFR & FC). subst ms.
    exact (arm_clamp_closeA F RNG0 RNG k r d d4 s T X hv sn st h2 fsv m0 m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC).
  Qed.

  

  Definition arm_tailQA (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                             (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 (fst p)) t3 t4 t5 t6)
                 FR (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)
        /\ 0 <= fst p <= 2
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_tailQ_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (rcv : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    0 <= rcv <= 2 -> arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_tailQA F RNG0 k d0 m0 T sn st fsv gp tp s0 (rcv, d4) s RNG
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 (Z_to_bv 64 rcv)
                      t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros RB E. unfold arm_tailQA. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [exact RB| exact E].
  Qed.

  Lemma arm_tailQ_closeA : forall (F : actxA) (RNG0 : footprint) (k : N) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (rcv : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      arm_tailQA F RNG0 k d m0 T sn st fsv gp tp s0 (rcv, d4) s RNG ms ->
      ImplA.implMDA RNG (accountD (Z.of_N k) rcv d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 k d m0 T sn st fsv gp tp s0 AOK ESP HK BOK BLE BSK rcv d4 s RNG ms HQ.
    unfold arm_tailQA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & RB & E).
    destruct E as (FPK & RV6 & RS1 & MI & AF & AK & PR & DI & AFR & FC). subst ms.
    exact (arm_tail_closeA F RNG0 RNG k rcv d d4 s T X hv sn st h2 fsv m0 m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK RB BOK BLE BSK FC).
  Qed.

   
  

   

   
  Lemma cnt_closeA : forall F RNG (d4 : DS) s m1 m m' (c : vmc) LA LBL errv op rcv T X hv sn st h2 fsv,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo librep hp AI glob_shzA F RNG d4 s m1 c LA LBL errv ->
    aframeA F T X hv sn st h2 fsv m1 -> afkA F m1 ->
    0 <= rcv <= 2 ->
    d_n_ok d4 < d_budget d4 -> d_n_liberr d4 < d_budget d4 -> d_n_skip d4 < d_budget d4 ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m1 m -> wmono psegs m1 m ->
    VAT psegs m' (V_A F) (acct_vmcA c op rcv) ->
    munch [(V_A F + 88, V_A F + 120)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MemInvA librep hp AI glob_shzA F RNG (account_funA op rcv d4) s m'
    /\ aframeA F T X hv sn st h2 fsv m' /\ afkA F m' /\ presFA AI F (winArmA F) m1 m'.
  Proof.
    intros F RNG d4 s m1 m m' c LA LBL errv op rcv T X hv sn st h2 fsv AOK ESP MO AF AK RB B1 B2 B3 MU1 WM1 V' MU2 WM2 MI'.
    eapply (acct_closeA F RNG d4 s m1 m' c LA LBL errv op rcv T X hv sn st h2 fsv AOK ESP MO AF AK RB B1 B2 B3 V').
    - eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2].
      unfold sub_fp; cbn [outside]; intros; lia.
    - eapply wmono_trans; [exact WM1| exact WM2].
    - exact MI'.
  Qed.

   
  Lemma aframe_vstoresA : forall F T X hv sn st h2 fsv m1 m,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    aframeA F T X hv sn st h2 fsv m1 ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m1 m ->
    aframeA F T X hv sn st h2 fsv m.
  Proof.
    intros F T X hv sn st h2 fsv m1 m AOK ESP AF MU.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    assert (DJ : forall A0 k0, (A0 + k0 <= V_A F \/ V_A F + A_V_SIZE <= A0) ->
                   disjoint_from [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] A0 k0).
    { intros A0 k0 H. cbn [disjoint_from]. unfold A_V_SIZE in H. lia. }
    unfold aframeA in *. eapply rw_cells_munchD; [exact AF| exact MU|]. apply DJ. right.
    unfold A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
  Qed.

   
  Lemma arm_cnt0_evtA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (d d4 : DS) (s : PStateA) (c : vmc)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m1 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvAc librep hp AI glob_shzA F RNG d4 s m1 c -> aframeA F T X hv sn st h2 fsv m1 -> afkA F m1 ->
    presFA AI F (winArmA F) m0 m1 ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m1 m -> wmono psegs m1 m -> mem_inv psegs m ->
    VAT psegs m (V_A F) (set_drcA c (acct_digestA (mv_digest c) (Z.of_N k) 0) 0) ->
    ExecF.evtF psegs RNG
      (fun ms' => fpk (ac_L F) RNG0 RNG
                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0
                       (tt, account_funA (Z.of_N k) 0 d4) s RNG ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_CNT0) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MC AF AK PR DI AFR HK BOK BLE BSK FC MU1 WM1 MIm Vm.
    apply (MemInvAc_iff librep hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RVV & VIM
                       & VAB & _).
    pose proof MO as (V & REL & WF & _).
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
    pose proof (aframe_vstoresA F T X hv sn st h2 fsv m1 m AOK ESP AF MU1) as AFm.
    destruct (aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AFm) as (SL384 & SL416 & SL520 & SL528).
    pose proof (set_drcA_wf c (acct_digestA (mv_digest c) (Z.of_N k) 0) 0 WFC (acct_digestA_range _ _ _) ltac:(lia)) as WFm.
    change (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply (A_tr_cnt0 RNG _ (ac_s1 F) (V_A F) (ac_fr F + 160) (set_drcA c (acct_digestA (mv_digest c) (Z.of_N k) 0) 0) m FR fc
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F + 192))
             t3 t4 t5 t6).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A in *. lia.
    - exact Vm.
    - exact WFm.
    - exact RV6.
    - exact MIm.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - exact RS1.
    - exact SL384.
    - exact SL520.
    - unfold set_drcA. cbn [mv_n_ok]. rewrite G13, AOKn. lia.
    - intros m' y10 y11 V' MU' WM' MI'. apply ExecF.evtF_done.
      rewrite acct_cnt0 in V'.
      assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
      destruct B4 as (B4a & B4b & B4c).
      destruct (cnt_closeA F RNG d4 s m1 m m' c LA LBL errv (Z.of_N k) 0 T X hv sn st h2 fsv AOK ESP MO AF AK ltac:(lia)
                  B4a B4b B4c MU1 WM1 V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
      split; [exact FPK|].
      unfold arm_postA.
      exists ra, t0, t1, t2, y10, y11, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, t3, t4, t5, t6, X, hv, h2, FR, fc, m'.
      split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
      split; [eapply presFA_trans; [exact PR| exact PR2]|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.fl_relA.
      exists 0, d4. split; [lia|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

   
  Lemma arm_cnt1_evtA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (d d4 : DS) (s : PStateA) (c : vmc)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m1 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvAc librep hp AI glob_shzA F RNG d4 s m1 c -> aframeA F T X hv sn st h2 fsv m1 -> afkA F m1 ->
    presFA AI F (winArmA F) m0 m1 ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    munch [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)] m1 m -> wmono psegs m1 m -> mem_inv psegs m ->
    VAT psegs m (V_A F) (set_drcA c (acct_digestA (mv_digest c) (Z.of_N k) 1) 1) ->
    ExecF.evtF psegs RNG
      (fun ms' => fpk (ac_L F) RNG0 RNG
                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0
                       (tt, account_funA (Z.of_N k) 1 d4) s RNG ms')
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6)
          FR (Z_to_bv 64 A_T_CNT1) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MC AF AK PR DI AFR HK BOK BLE BSK FC MU1 WM1 MIm Vm.
    apply (MemInvAc_iff librep hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RVV & VIM
                       & VAB & _).
    pose proof MO as (V & REL & WF & _).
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
    pose proof (aframe_vstoresA F T X hv sn st h2 fsv m1 m AOK ESP AF MU1) as AFm.
    destruct (aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AFm) as (SL384 & SL416 & SL520 & SL528).
    pose proof (set_drcA_wf c (acct_digestA (mv_digest c) (Z.of_N k) 1) 1 WFC (acct_digestA_range _ _ _) ltac:(lia)) as WFm.
    change (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply (A_tr_cnt1 RNG _ (ac_s1 F) (V_A F) (ac_fr F + 160) (set_drcA c (acct_digestA (mv_digest c) (Z.of_N k) 1) 1) m FR fc
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F + 192))
             t3 t4 t5 t6).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A in *. lia.
    - exact Vm.
    - exact WFm.
    - exact RV6.
    - exact MIm.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - exact RS1.
    - exact SL520.
    - unfold set_drcA. cbn [mv_n_liberr]. rewrite G14, ALEn. lia.
    - intros m' y10 y11 V' MU' WM' MI'. apply ExecF.evtF_done.
      rewrite acct_cnt1 in V'.
      assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
      destruct B4 as (B4a & B4b & B4c).
      destruct (cnt_closeA F RNG d4 s m1 m m' c LA LBL errv (Z.of_N k) 1 T X hv sn st h2 fsv AOK ESP MO AF AK ltac:(lia)
                  B4a B4b B4c MU1 WM1 V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
      split; [exact FPK|].
      unfold arm_postA.
      exists ra, t0, t1, t2, y10, y11, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, t3, t4, t5, t6, X, hv, h2, FR, fc, m'.
      split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
      split; [eapply presFA_trans; [exact PR| exact PR2]|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.fl_relA.
      exists 1, d4. split; [lia|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

  

  Definition arm_selfQA (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) (PC rcv : Z) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 t3 t4 t5 t6)
                 FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)
        /\ fst p = rcv
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_selfQ_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (PC rcv : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_selfQA F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv (rcv, d4) s RNG
      (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 t3 t4 t5 t6)
          FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros E. unfold arm_selfQA. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [reflexivity| exact E].
  Qed.

  

  Definition arm_selfQ8A (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) (PC rcv : Z) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8
                             t3 t4 t5 t6)
                 FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)
        /\ fst p = rcv
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_selfQ8_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (PC rcv : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_selfQ8A F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv (rcv, d4) s RNG
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8 t3 t4 t5 t6)
          FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros E. unfold arm_selfQ8A. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, s8, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [reflexivity| exact E].
  Qed.

   
  Lemma arm_selfQ8_ofA : forall F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv p s' RNG' ms',
    arm_selfQA F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv p s' RNG' ms' ->
    arm_selfQ8A F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv p s' RNG' ms'.
  Proof.
    intros F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv p s' RNG' ms' H. unfold arm_selfQA in H.
    destruct H as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5
                   & t3 & t4 & t5 & t6 & FR & fc & EMS & ER & E).
    unfold arm_selfQ8A.
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, (Z_to_bv 64 (ac_fr F + 160)),
           t3, t4, t5, t6, FR, fc.
    split; [rewrite arm_regs8A_regsA; exact EMS|]. split; [exact ER| exact E].
  Qed.

   
  

   
  Definition arm_selfQ3A (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) (PC rcv : Z) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (Z.of_N k)) s4 s5 s8
                             t3 t4 t5 t6)
                 FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)
        /\ fst p = rcv
        /\ arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_selfQ3_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (PC rcv : Z) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    arm_endRA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_selfQ3A F RNG0 k d0 m0 T sn st fsv gp tp s0 PC rcv (rcv, d4) s RNG
      (MS (arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (Z.of_N k)) s4 s5 s8 t3 t4 t5 t6)
          FR (Z_to_bv 64 PC) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros E. unfold arm_selfQ3A. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s4, s5, s8, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [reflexivity| exact E].
  Qed.
End TailClose.
