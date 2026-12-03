(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitBSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitSA ArmKeepKitSA ASpPresSA RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_zallocA SA_tr_J SA_tr_R ShadowKitA A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a Segs6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ZGrantKitSA SA_fr_R.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation fk_fsizeA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize.
#[local] Abbreviation rpre_wsSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.rpre_wsSA.

Section RpreR.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_HP_NONE : hp None 0.

  Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
  Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
   
  Local Ltac koR KO := apply KO; [lia| cbn [rpre_wsSA outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia].
   
  Local Ltac pdjR := lazymatch goal with
    | |- disjoint_from _ ?B ?n =>
        let a := eval vm_compute in B in let b := eval vm_compute in n in change n with b; change B with a;
        cbn [rpre_wsSA disjoint_from]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia
    | |- _ /\ _ => split; pdjR
    end.

   
  Lemma rpre_presSA : forall F K SPE RNG (d : DS) st m m',
    spctx_okSA F K SPE -> RepHeadSA AI F RNG d st m ->
    munch (rpre_wsSA (V_A F) (ac_sp F)) m m' -> wmono psegsAS m m' ->
    presFA AI F (winFSA F SPE) m m'.
  Proof.
    intros F K SPE RNG d st m m' SP RH MU WM.
    pose proof RH as (_ & _ & _ & HP & _ & _).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (fk_fsizeA SA_TR_FKC) with 2048 in FKF, FK5.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    set (LB := map to_ablock (ac_lb F) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F) 2048) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
     
    assert (BLB : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr b)).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F) 2048) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    IN FK5' NE) as D. cbn in D.
      split; [exact BK0| lia]. }
    assert (SHW : shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4096) ltac:(lia)) as SBW.
    unfold SHB in SBS, SBW, SHB8.
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia. cbn [rpre_wsSA outside].
    unfold aclientA, winFSA, alib_w in HC. unfold V_A, SA_V_OFF in *.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - repeat split; try exact I; lia.
    - destruct (BLB b Hb) as (BKb & DF).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BKb.
      clear FKF TS.
      repeat split; try exact I.
      1: lia. 1: lia. all: lia.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKb.
      change (fk_fsizeA SA_TR_FKC) with 2048 in NW.
      clear FKF TS.
      repeat split; try exact I.
      1: lia. 1: lia. 1: lia. all: lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *.
      repeat split; try exact I; lia.
    - assert (A47 : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 131072 <= ac_sp F)).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK. lia. }
      pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a' \/ shadow_of a' + 1 <= shadow_of (ac_sp F - 4096))
        by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      repeat split; try exact I.
      all: lia.
  Qed.

   
  Lemma rpre_closeSA : forall {St : Type} (tgt : DslRunD.DslTargetD St aptrA DslZlibS.zt DslZlibS.zobj)
      F K SPE RNG (d : DS) st m m' k s sv rep X sh sn st0 pad
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x20 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
    DslRunD.dtD_limits tgt = Lz ->
    spctx_okSA F K SPE -> fpA F RNG -> RepHeadSA AI F RNG d st m -> sprivSA F SPE k s sv m -> slots_invSA F K k ->
    d_prog d = k_prog K -> d_cfg d = k_cfg K ->
    vm_wf (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
             (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
    frm0 fc ->
    VAT psegsAS m' (V_A F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.fresh_vmcSA k (pk_cfg_len k) (d_alloc_n d)) ->
    rw_cells psegsAS m' (ac_sp F)
      (firstn 40 (sa_tr_slot_cells (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn st0 pad)) ->
    rw_cells psegsAS m' (ac_sp F + 320) [C8 (wz rep)] ->
    rw_cells psegsAS m' (ac_sp F + 328)
      (skipn 41 (sa_tr_slot_cells (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn st0 pad)) ->
    rw_cells psegsAS m' AddrAS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    munch (rpre_wsSA (V_A F) (ac_sp F)) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk_shz0 psegsAS m' (ac_sp F) 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (ac_sp F - 4096) 4096 ->
    exists armed, RentSA AI hp F SPE k (set_repSA s rep) sv m RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1
      SA_ZSZ_A 0 [] 0 0 0 0 armed
      (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
         (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) st RNG
      (MS (rmregsSA F SPE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1 SA_ZSZ_A y5 y6 y7 y11 y12 y13 y14 y15 y16
             y17 (wz SA_ZSZ_A) x20 (wz (pk_cfg_len k)) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegsAS)).
  Proof.
    intros St tgt F K SPE RNG d st m m' k s sv rep X sh sn st0 pad y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x20 y28 y29 y30 y31 FR fc
      HL SP FP RH SPR SLI DP DCF VMWF FRM VZ SLP' SLR' SLS' IHC' MU WM MI' SZW MP.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & KSM & SP0 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (fk_fsizeA SA_TR_FKC) with 2048 in FKF, FK5.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                        & SBUF).
    set (LB := map to_ablock (ac_lb F) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F) 2048) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    assert (FR0 : 0 <= ac_fr F) by lia.
    assert (FR8 : ac_fr F mod 8 = 0) by (Z.div_mod_to_equations; lia).
     
    assert (SHW : shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHM : forall a' b', 0 <= a' -> a' + 8 <= b' -> shadow_of a' + 1 <= shadow_of b')
      by (intros a' b' H1 H2; rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4096) ltac:(lia)) as SBW.
    assert (SHW2 : 8 * (shadow_of (ac_sp F - 4096) - SHB) <= ac_sp F - 4096 < 8 * (shadow_of (ac_sp F - 4096) - SHB) + 8)
      by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    unfold SHB in SBS, SBW, SHB8, SHW2.
     
    assert (KO : forall x, 0 <= x < 2^64 -> outside (rpre_wsSA (V_A F) (ac_sp F)) x -> ASpKitSA.eqon m m' x)
      by (intros x Hx O; exact (eqon_munchSA _ m m' x MU WM Hx O)).
    assert (KS2 : forall x, ac_sp F + 328 <= x < 2^47 -> ASpKitSA.eqon m m' x) by (intros x Hx; koR KO).
    assert (KAB : forall x, ac_ab F <= x < 2^47 -> ASpKitSA.eqon m m' x) by (intros x Hx; apply KS2; lia).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAS.d_sc_in <= x < AddrAS.d_sc_win + 8) ->
                   ~ (AddrAS.d_ihdr <= x < AddrAS.d_ihdr + 48) -> ASpKitSA.eqon m m' x).
    { intros iv x IN Hx NS NI. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1. koR KO. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F <= x < V_A F + SA_V_SIZE) -> ASpKitSA.eqon m m' x).
    { intros x Hx NV. unfold SA_V_SIZE in NV. koR KO. }
    assert (BLB : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr b)).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F) 2048) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    IN FK5' NE) as D. cbn in D.
      split; [exact BK0| lia]. }
    assert (KB : forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ASpKitSA.eqon m m' x).
    { intros x Hx. destruct (BLB (ac_buf F) INB) as (BKb & DF).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BKb.
      clear FKF TS. koR KO. }
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> ASpKitSA.eqon m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a') by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      koR KO. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> ASpKitSA.eqon m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      pose proof (SHM a' (ac_sp F - 4096) ltac:(lia) ltac:(lia)) as SM. koR KO. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1.
      pose proof (SHB8 a ltac:(lia)) as SB.
      pose proof (SHM a (ac_sp F - 4096) ltac:(lia) ltac:(lia)) as SM.
      exact (KO (shadow_of a) ltac:(lia) ltac:(cbn [rpre_wsSA outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia)). }
     
    assert (ST' : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport; [exact STK| exact MU| exact WM|]. intros x Hx.
      destruct (Z_lt_le_dec x (ac_sp F - 4096)) as [LX|LX].
      - left. cbn [rpre_wsSA outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia.
      - right. assert (NN : m' (Mem.wa x) <> None) by (apply MP; rewrite Mem.wa_unsigned by lia; lia).
        destruct (m' (Mem.wa x)) as [b|] eqn:E; [exists b; reflexivity| contradiction]. }
    assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx.
      cbn [rpre_wsSA outside]; unfold V_A, SA_V_OFF in *. repeat split; try exact I.
       
      1: lia. 1: lia. 1: lia. 1: lia. all: lia. }
    assert (SZ0' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, ARM_STACK_A in *.
      replace 131072 with ((131072 - 4096) + 4096) by reflexivity.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia
                                                                            | Z.div_mod_to_equations; lia| lia| |].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (ac_sp F - ((131072 - 4096) + 4096))
                      ((131072 - 4096) + 4096) (ac_sp F - ((131072 - 4096) + 4096)) (131072 - 4096) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ0)
          as S1.
        eapply ASpKitSA.shz0_eqon; [exact S1|]. intros a Ha.
        assert (SA0 : shadow_of (ac_sp F - ((131072 - 4096) + 4096)) <= a < shadow_of (ac_sp F - 4096)).
        { unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
        pose proof (SHB8 (ac_sp F - ((131072 - 4096) + 4096)) ltac:(lia)) as SB.
        apply KO; [lia| cbn [rpre_wsSA outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia].
      - replace (ac_sp F - ((131072 - 4096) + 4096) + (131072 - 4096)) with (ac_sp F - 4096) by lia. exact SZW. }
    assert (SW' : stk_shw psegsAS m' (ac_sp F) ARM_STACK_A)
      by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (RR' : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None).
    { intros i Hi. pose proof Hi as Hi0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP i Hi)|].
      rewrite Mem.wa_unsigned by lia. cbn [rpre_wsSA outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia. }
    assert (PEN' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG m').
    { split; [| exact (proj2 PEN)].
      eapply penvA_m_munch6SA; [exact (proj1 PEN)| exact MU| exact WM| | | | | |].
      all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe.
      all: clear TS.
      1: pdjR. 1: pdjR. 1: pdjR. 1: pdjR. 1: pdjR. 1: pdjR. }
     
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m'
                (rpre_wsSA (V_A F) (ac_sp F)) HP MU WM _).
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      cbn [rpre_wsSA].
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [left; right; right; exists SA_TR_FKC, (ac_fr F), 2048; split; [exact FK5'| cbn [fst snd]; unfold V_A, SA_V_OFF; lia]|].
      constructor; [left; right; left; exists iv; split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [| constructor].
      right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
     
    pose proof (base_keepSA AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  F K SPE RNG RNG d st st m m' SP BASE KAB KI KB KHI MI' ST' RT' RR' PEN' SZ0' SW' eq_refl) as BASEm.
    set (dF := DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) in *.
    assert (BASE' : BaseSA F RNG dF st m').
    { assert (EP : d_prog dF = d_prog d) by (subst dF; cbn; symmetry; exact DP).
      assert (EC : d_cfg dF = d_cfg d) by (subst dF; cbn; symmetry; exact DCF).
      assert (ES : d_sched32 dF = d_sched32 d) by (subst dF; reflexivity).
      assert (EA : d_alloc_n dF = d_alloc_n d) by (subst dF; reflexivity).
      assert (ET : d_t dF = d_t d) by (subst dF; reflexivity).
      unfold BaseSA, aef_cells in BASEm |- *. rewrite EP, EC, ES, EA, ET. exact BASEm. }
     
    assert (SPR' : sprivSA F SPE k (set_repSA s rep) sv m').
    { eapply (spriv_keepSA F K SPE k s (set_repSA s rep) sv m m' X sh sn st0 pad SP SPR).
      - exact (slot_cells_joinSA m' (ac_sp F) _ _ _ k (ps_af s) (ps_rep s) rep X sh sn st0 pad SLP' SLR' SLS').
      - intros x Hx. apply KS2. unfold SA_TR_FRAME, SA_TR_SAVES in Hx. lia.
      - exact KF.
      - exact KHS.
      - exact KHF. }
     
    assert (SZV' : shz0 psegsAS m' (V_A F) SA_V_SIZE).
    { eapply ASpKitSA.shz0_eqon; [exact SZV|]. intros a Ha.
      apply (eqon_shadow_spanSA m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 KHF).
      pose proof (shadow_span_inSA (ac_fr F) (ac_fr F + 2048) (V_A F) SA_V_SIZE FR0 FR8 ltac:(Z.div_mod_to_equations; lia)
                    ltac:(unfold V_A, SA_V_OFF; lia) ltac:(unfold SA_V_SIZE; lia) ltac:(unfold V_A, SA_V_OFF, SA_V_SIZE; lia) a Ha) as Xa.
      exact Xa. }
     
    pose proof SLI as (C0 & ECFG & EPAY & EPLEN & ECL & EREP & ETER & ESM & ERNG).
    pose proof (vw_alloc_n _ VMWF) as WAN. pose proof (vw_rng _ VMWF) as WRN.
    subst dF. cbn [DslRunD.fresh_dstate d_alloc_n d_rng] in WAN, WRN.
    assert (CB1 : 0 <= nth 1 (k_cfg K) 0 < 256).
    { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
      exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
    destruct (BLB (ac_buf F) INB) as (BKb & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BKb.
     
    exists armed. unfold RentSA.
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl|].
    split; [exact FP|].
    split; [reflexivity|].
    exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.fresh_vmcSA k (pk_cfg_len k) (d_alloc_n d)),
      y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, x20, y28, y29, y30, y31, FR, fc, m'.
    split; [reflexivity|].
    split; [exact FRM|].
    split.
    { unfold RstabSA.
      split; [cbn; reflexivity|].
      split; [constructor|].
      split; [exact ARB|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact ARMC| intros x Hx; cbn in Hx; koR KO]|].
      split; [eapply ASpKitSA.rw_cells_eqon; [exact FAR| intros x Hx; cbn in Hx; koR KO]|].
      split; [exact IHC'|].
      split; [exact SZV'|].
      split; [exact BASE'|].
      split; [destruct VHU as (VHW & VHR); split; [unfold shw in *; eapply wr_at_transport; [exact VHW| exact WM]| exact VHR]|].
      exact SPR'. }
    split; [intros b []|].
    split; [exact VZ|].
    split.
    { apply fresh_vmcSA_wf.
      all: rewrite ?EPAY, ?EPLEN, ?ECFG, ?ECL, ?EREP, ?ETER, ?ESM, ?ERNG.
      all: try (rewrite (seed_ofSA_eq _ CB1); exact WRN).
      all: try (clear - BUF1 BUF2 BUF3 BSZ BKb WAN KR KSM AL AH; unfold zlength in *; lia).
      all: try (destruct (k_terse K); cbn; lia).
      all: unfold zlength in *; try lia. }
    split; [eapply (vm_rel_freshSA hp LR_HP_NONE); first [exact HL| eassumption| exact CB1| reflexivity]|].
    split; [exact VMWF|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact SCI| intros x Hx; cbn in Hx; koR KO]|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact SCO| intros x Hx; cbn in Hx; koR KO]|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact SCD| intros x Hx; cbn in Hx; koR KO]|].
    split; [eapply ASpKitSA.rw_cells_eqon; [exact SCW| intros x Hx; cbn in Hx; koR KO]|].
    split; [rewrite app_nil_r; exact HP'|].
    split; [exact (rpre_presSA F K SPE RNG d st m m' SP RH MU WM)|].
     
    split.
    { intros x Hx. destruct ACI_DSLC as (iv & IN & I1 & I2).
      apply (KI iv x IN); [unfold A_DSLC_LO, A_DSLC_HI in *; lia| lia| lia]. }
    split; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_fr_R.imgsh_keepSA_of_wmonoSA m m' WM)].
    intros a Ha Hin. destruct ACI_DSLC as (iv & IN & I1 & I2). cbn [In] in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; apply (KI iv _ IN); unfold A_DSLC_LO, A_DSLC_HI in *; lia.
  Qed.

   
  Lemma r_preSA : forall {St : Type} (tgt : DslRunD.DslTargetD St aptrA DslZlibS.zt DslZlibS.zobj)
      F K SPE RNG (d : DS) st m k s sv rep
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop),
    DslRunD.dtD_limits tgt = Lz ->
    spctx_okSA F K SPE -> fpA F RNG -> RepHeadSA AI F RNG d st m -> sprivSA F SPE k s sv m -> slots_invSA F K k ->
    d_prog d = k_prog K -> d_cfg d = k_cfg K ->
    vm_wf (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
             (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
    0 <= rep < k_repeats K -> frm0 fc ->
    (forall armed ms,
       RentSA AI hp F SPE k (set_repSA s rep) sv m RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1 SA_ZSZ_A 0 []
              0 0 0 0 armed
              (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) st RNG ms ->
       Q ms) ->
    ExecF.evtF psegsAS RNG Q
      (MS (hregsSA F SPE k rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31) FR
          (wz SA_REPEAT_HEAD) fc None m (seg_rom psegsAS)).
  Proof.
    intros St tgt F K SPE RNG d st m k s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 FR fc Q
      HL SP FP RH SPR SLI DP DCF VMWF RR FRM KQ.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & KSM & SP0 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SA_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (fk_fsizeA SA_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                        & SBUF).
    pose proof AEF as (AE1 & AE2 & AE3 & _).
    pose proof GLOB as (_ & (_ & _ & SZI0 & _) & SHWD).
    pose proof SPR as ((X0 & sh0 & sn0 & st0 & pad0 & SL0) & _).
    destruct (slot_cells_splitSA _ _ _ _ _ _ _ _ _ _ _ _ _ SL0) as (SLP & SLR & SLS).
    pose proof SLI as (C0 & ECFG & EPAY & EPLEN & ECL & EREP & ETER & ESM & ERNG).
    destruct (v_region_splitSA _ _ _ VJ VJS) as (j0 & j1 & VC).
    pose proof VHU as (VHW & VHR).
    assert (BLBb : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros b Hb. assert (IN : In (to_ablock b) (map to_ablock (ac_lb F) ++ ac_fk F))
        by (apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      exact BK0. }
    pose proof (BLBb _ INB) as BKb.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BKb.
    pose proof (vw_alloc_n _ VMWF) as WAN. pose proof (vw_rng _ VMWF) as WRN.
    cbn [DslRunD.fresh_dstate d_alloc_n d_rng] in WAN, WRN.
    assert (CB1 : 0 <= nth 1 (k_cfg K) 0 < 256).
    { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
      exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
     
    change (hregsSA F SPE k rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31)
      with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) x1 x5 x6 x7
              (wz rep) x11 x12 x13 x14 x15 x16 x17 x19 x20 (wz (pk_cfg_len k)) x28 x29 x30 x31).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_tr_Rpre RNG Q (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
             (ps_af s) (ps_rep s) rep (pk_cfg_len k) (d_alloc_n d) k X0 sh0 sn0 st0 (wz (d_sched32 d)) pad0 j0 j1
             (repeat (Z_to_bv 8 0) 48) m FR fc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31).
    all: try sassum_ce.
     
    all: try (lazymatch goal with
         | |- 0 <= pk_pay _ < _ => rewrite EPAY; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= pk_pay_len _ < _ => rewrite EPLEN; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= pk_cfg_len _ < _ => rewrite ECL; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= pk_cfg _ < _ => rewrite ECFG; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= pk_c0 _ < _ => exact C0
         | |- 0 <= pk_seed _ < _ => rewrite ERNG, (seed_ofSA_eq _ CB1); exact WRN
         | |- 0 <= d_alloc_n _ < _ => exact WAN
         | |- _ mod 8 = 0 => unfold V_A, SA_V_OFF; Z.div_mod_to_equations; lia_nd
         end).
    all: try (lazymatch goal with
         | |- _ = _ + SA_V_OFF => unfold V_A; reflexivity
         | |- HIGHMEM_LO + _ <= _ => unfold HIGHMEM_LO; lia_nd
         | |- V_A _ + _ <= _ => unfold V_A, SA_V_OFF; lia_nd
         | |- amem_rng _ _ => unfold amem_rng, V_A, SA_V_OFF, SHB, HIGHMEM_LO; destruct FKF as [FK|FK]; [left| right]; lia_nd
         | |- _ <= _ < _ => lia_nd
         | |- _ <= _ => lia_nd
         end).
    all: try (lazymatch goal with
         | |- rw_cells _ _ _ _ => first [ exact SLP | exact SLR | exact SLS | exact VC | exact IH | exact AE2 ]
         | |- shz0 _ _ _ _ => first [ exact SZV | exact SZI0 ]
         | |- shw _ _ (ArmStmtSA.vhullA_lo _) _ => exact VHW
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RTC
         | |- mem_inv _ _ => exact MEMI
         end).
    all: try (lazymatch goal with
         | |- rng _ (V_A _) _ => exact FP6
         | |- rng _ AddrAS.img_lo _ => exact FP3
         | |- rng _ _ _ => eapply ExecF.rng_sub'; [exact FP1| lia_nd]
         end).
    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng _ (_ + 16) _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng; eapply ExecF.rng_sub; [exact VHR| |];
             unfold vhullA_lo, vhullA_hi, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, VSIZE, V_A, SA_V_OFF;
             rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia_nd
         end).
    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng _ _ _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng; eapply ExecF.rng_sub; [exact FP4| |];
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
               shadow_of, SHB;
             rewrite !Z.shiftr_div_pow2 by lia_nd; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia_nd
         end).
    all: lazymatch goal with
         | |- forall _, _ => idtac
         | |- shw _ _ _ _ =>
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD];
             unfold A_DSLC_LO, A_DSLC_HI; lia_nd
         | |- stk_shz0 _ _ _ _ =>
             unfold stk_shz0, ARM_STACK_A in *;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia_nd
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ =>
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.stk_mapped; [exact STK| lia_nd| lia_nd| lia_nd]
         | |- _ => idtac
         end.
     
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 VZ SLP' SLR' SLS' IHC' AEF' MU WM MI' SZS' MAP'.
    apply ExecF.evtF_done.
    destruct (rpre_closeSA tgt F K SPE RNG d st m m' k s sv rep X0 sh0 sn0 st0 pad0
                y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x20 y28 y29 y30 y31 FR fc
                HL SP FP RH SPR SLI DP DCF VMWF FRM VZ
                SLP' SLR' SLS' IHC' MU WM MI' SZS' MAP') as (armed' & RT).
    exact (KQ armed' _ RT).
  Qed.

   
  Local Ltac koT KO := apply KO; [lia| cbn [outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia].
  Local Ltac pdjT := lazymatch goal with
    | |- disjoint_from _ ?B ?n =>
        let a := eval vm_compute in B in let b := eval vm_compute in n in change n with b; change B with a;
        cbn [disjoint_from]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia
    | |- _ /\ _ => split; pdjT
    end.

   
  Lemma rreset_presSA : forall F K SPE RNG st m m' LA,
    spctx_okSA F K SPE ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    munch [(ac_sp F - 4112, ac_sp F); (AddrAS.d_fabsent - 1054208, AddrAS.d_fabsent + 1624);
           (shadow_of (ac_sp F - 4112), shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112))] m m' ->
    wmono psegsAS m m' ->
    presFA AI F (winFSA F SPE) m m'.
  Proof.
    intros F K SPE RNG st m m' LA SP HP MU WM.
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (BLB : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros b Hb. assert (IN : In (to_ablock b) LB)
        by (subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      exact BK0. }
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4112) ltac:(lia)) as SBW.
    assert (SHW : shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    unfold SHB in SBS, SBW, SHB8.
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside].
    unfold aclientA, winFSA, alib_w in HC. unfold V_A, SA_V_OFF in *.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - repeat split; try exact I; lia.
    - pose proof (BLB b Hb) as BKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BKb.
      clear TS.
      repeat split; try exact I.
      1: lia. 1: lia. all: lia.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKb.
      clear TS.
      repeat split; try exact I.
      1: lia. 1: lia. all: lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *.
      repeat split; try exact I; lia.
    - assert (A47 : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 131072 <= ac_sp F)).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK. lia. }
      pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a' \/ shadow_of a' + 1 <= shadow_of (ac_sp F - 4112))
        by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      repeat split; try exact I.
      all: lia.
  Qed.

  

  Lemma r_resetSA : forall F K SPE k s sv m0 RNG (d : DS) st (t' : DslZlibS.zt) (c : vmc) (p1 p2 p3 p4 : aptrA)
      (A1 A2 A3 A4 armed : Z) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR : bvmap 5 word)
      (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop),
    spctx_okSA F K SPE -> fpA F RNG ->
    RstabSA F SPE RNG d st m k s sv [(p4, A4, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] A4 armed ->
    d_arena d = [(p4, SA_ZSZ_C); (p3, SA_ZSZ_C); (p2, SA_ZSZ_B); (p1, SA_ZSZ_A)] ->
    (forall b, In b [(p4, A4, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
    VAT psegsAS m (V_A F) c -> mv_arena c = A4 -> vmc_wf c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz (A2 + 16))] ->
    rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz (A4 + 16))] ->
    AHEAPa (ac_L F) RNG (psa_m st)
      (map to_ablock (ac_lb F ++ [(p4, A4, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)]) ++ ac_fk F) m ->
    presFA AI F (winFSA F SPE) m0 m -> astr_keepSA m0 m ->
    shz0 psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent
       - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) ->
    DslZlibS.zt_sys t' = SysState.sysm_reset (DslZlibS.zt_sys (d_t d)) ->
    DslZlibS.zt_errno t' = DslZlibS.zt_errno (d_t d) ->
    (forall (m' : word -> option byte) (z5 z6 z7 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       BegunSA hp AI F RNG (sd_t d t') st m' -> sprivSA F SPE k s sv m' -> presFA AI F (winFSA F SPE) m0 m' ->
       astr_keepSA m0 m' ->
       Q (MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
                (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RTEST) z5 z6 z7 (wz (mv_prog_len c)) (wz (mv_pc c))
                z12 z13 z14 z15 z16 z17 (wz SA_ZSZ_C) (wz (A4 + 16)) (wz (pk_cfg_len k)) z28 z29 z30 z31)
             FR (wz (if mv_pc c <? mv_prog_len c then SA_LOOP_HEAD else SA_TD_HEAD)) fc None m' (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
             (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RTEST) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17
             (wz SA_ZSZ_C) (wz (A4 + 16)) (wz (pk_cfg_len k)) y28 y29 y30 y31)
          FR (wz AddrAS.f_tramp_sysm_reset) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE k s sv m0 RNG d st t' c p1 p2 p3 p4 A1 A2 A3 A4 armed y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      FR fc m Q SP FP RS DA BLA V EAR WFC REL WF SC1 SC2 SC3 SC4 HP PR0 AK SZSYS ESYS EERR KQ.
    set (LA := [(p4, A4, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)]) in *.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN & SYS
                        & SBUF).
    pose proof GLOB as (_ & _ & SHWD).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & SP0 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSA F K SPE SP) as TRS. unfold TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in TRS.
    assert (S512 : 512 <= SPE) by lia.
    pose proof (sa_tr_s1_cases SPE S512 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SA_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKF.
    change (fk_fsizeA SA_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (FR0 : 0 <= ac_fr F) by lia.
    assert (FR8 : ac_fr F mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (EPT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent = AddrAS.d_fabsent - 1054208)
      by (vm_compute; reflexivity).
    assert (ESE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent = AddrAS.d_fabsent + 1624)
      by (vm_compute; reflexivity).
     
    assert (SAS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m RNG).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA.
      split; [exact SZSYS|]. rewrite EPT, ESE in *.
      split.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win.
        split; [unfold amem_rng, SHB; left; lia|]. split; [lia|].
        exists (64 * ((AddrAS.d_fabsent - 1054208) / 64)), (64 * ((AddrAS.d_fabsent + 1624 + 63) / 64)).
        split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
        split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD];
          unfold A_DSLC_LO, A_DSLC_HI; Z.div_mod_to_equations; lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact FP4| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
            shadow_of, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RIS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP) as AC.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells in AC.
      destruct AC as (_ & _ & G3 & G4 & _ & _ & G7 & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots.
      split; [exact G3|]. split; [exact G7| exact G4]. }
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_tr_RT RNG Q (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_lo F)
             c (DslZlibS.zt_sys (d_t d)) m FR fc y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz SA_ZSZ_C) (wz (A4 + 16))
             (wz (pk_cfg_len k)) y28 y29 y30 y31).
    all: try sassum_ce.
    all: try (lazymatch goal with
         | |- amem_rng _ _ => unfold amem_rng, V_A, SA_V_OFF, SHB, HIGHMEM_LO; destruct FKF as [FK|FK]; [left| right]; lia_nd
         | |- HIGHMEM_LO + _ <= _ => unfold HIGHMEM_LO; lia_nd
         | |- V_A _ + _ <= _ => unfold V_A, SA_V_OFF; lia_nd
         | |- _ mod 16 = 0 => Z.div_mod_to_equations; lia_nd
         | |- _ <= _ => lia_nd
         end).
    all: try (lazymatch goal with
         | |- rng _ (V_A _) _ => exact FP6
         | |- rng _ AddrAS.img_lo _ => exact FP3
         | |- rng _ _ _ => eapply ExecF.rng_sub'; [exact FP1| lia_nd]
         | |- stk_shz0 _ _ _ _ =>
             unfold stk_shz0, ARM_STACK_A in *;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia_nd
         end).
     
    intros m' z5 z6 z7 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 V' MU WM MI' ST' SZW SYS'.
    apply ExecF.evtF_done.
     
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> SHB <= shadow_of a' < SHB + 2^44)
      by (intros a' Ha'; rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    assert (SHM : forall a' b', 0 <= a' -> a' + 8 <= b' -> shadow_of a' + 1 <= shadow_of b')
      by (intros a' b' H1 H2; rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
    pose proof (SHB8 (ac_sp F) ltac:(lia)) as SBS. pose proof (SHB8 (ac_sp F - 4112) ltac:(lia)) as SBW.
    assert (SHW : shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112) = shadow_of (ac_sp F)).
    { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHW2 : 8 * (shadow_of (ac_sp F - 4112) - SHB) <= ac_sp F - 4112 < 8 * (shadow_of (ac_sp F - 4112) - SHB) + 8)
      by (rewrite shadow_of_div; Z.div_mod_to_equations; lia).
    unfold SHB in SBS, SBW, SHB8, SHW2.
     
    assert (KO : forall x, 0 <= x < 2^64 ->
                   outside [(ac_sp F - 4112, ac_sp F); (AddrAS.d_fabsent - 1054208, AddrAS.d_fabsent + 1624);
                            (shadow_of (ac_sp F - 4112), shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112))] x ->
                   ASpKitSA.eqon m m' x)
      by (intros x Hx O; exact (eqon_munchSA _ m m' x MU WM Hx O)).
    assert (KS : forall x, ac_sp F <= x < 2^47 -> ASpKitSA.eqon m m' x) by (intros x Hx; koT KO).
    assert (KAB : forall x, ac_ab F <= x < 2^47 -> ASpKitSA.eqon m m' x) by (intros x Hx; apply KS; lia).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                   ~ (AddrAS.d_fabsent - 1054208 <= x < AddrAS.d_fabsent + 1624) -> ASpKitSA.eqon m m' x).
    { intros iv x IN Hx NS. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1. koT KO. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ASpKitSA.eqon m m' x) by (intros x Hx; koT KO).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (BLB : forall b, In b (ac_lb F ++ LA) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [| exact (proj1 (BLA b Hb))].
      assert (IN : In (to_ablock b) LB)
        by (subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      exact BK0. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> ASpKitSA.eqon m m' x).
    { intros b x Hb Hx. pose proof (BLB b Hb) as BKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BKb.
      clear FKF TS. koT KO. }
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> ASpKitSA.eqon m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a') by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      koT KO. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> ASpKitSA.eqon m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      pose proof (SHM a' (ac_sp F - 4112) ltac:(lia) ltac:(lia)) as SM. koT KO. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1.
      pose proof (SHB8 a ltac:(lia)) as SB.
      pose proof (SHM a (ac_sp F - 4112) ltac:(lia) ltac:(lia)) as SM.
      exact (KO (shadow_of a) ltac:(lia) ltac:(cbn [outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia)). }
     
    assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx.
      cbn [outside]; unfold V_A, SA_V_OFF in *. repeat split; try exact I.
      1: lia_nd. 1: lia_nd. all: lia_nd. }
    assert (SZ0' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, ARM_STACK_A in *.
      replace 131072 with ((131072 - 4112) + 4112) by reflexivity.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia
                                                                            | Z.div_mod_to_equations; lia| lia| |].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (ac_sp F - ((131072 - 4112) + 4112))
                      ((131072 - 4112) + 4112) (ac_sp F - ((131072 - 4112) + 4112)) (131072 - 4112) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ0)
          as S1.
        eapply ASpKitSA.shz0_eqon; [exact S1|]. intros a Ha.
        assert (SA0 : shadow_of (ac_sp F - ((131072 - 4112) + 4112)) <= a < shadow_of (ac_sp F - 4112)).
        { unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
        pose proof (SHB8 (ac_sp F - ((131072 - 4112) + 4112)) ltac:(lia)) as SB.
        apply KO; [lia| cbn [outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia].
      - replace (ac_sp F - ((131072 - 4112) + 4112) + (131072 - 4112)) with (ac_sp F - 4112) by lia. exact SZW. }
    assert (SW' : stk_shw psegsAS m' (ac_sp F) ARM_STACK_A)
      by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (RR' : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None).
    { intros i Hi. pose proof Hi as Hi0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP i Hi)|].
      rewrite Mem.wa_unsigned by lia. cbn [outside]; unfold V_A, SA_V_OFF in *; repeat split; try exact I; lia. }
    assert (PEN' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG m').
    { split; [| exact (proj2 PEN)].
      eapply penvA_m_munch6SA; [exact (proj1 PEN)| exact MU| exact WM| | | | | |].
      all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe.
      all: clear TS.
      1: pdjT. 1: pdjT. 1: pdjT. 1: pdjT. 1: pdjT. 1: pdjT. }
     
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m' _ HP MU WM _).
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [left; right; left; exists iv; split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
      constructor; [| constructor].
      right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
     
    assert (SYS'' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (DslZlibS.zt_sys (d_t (sd_t d t')))).
    { change (d_t (sd_t d t')) with t'. rewrite ESYS. exact SYS'. }
    assert (BASE' : BaseSA F RNG (sd_t d t') st m').
    { exact (base_reset_keepSA AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
               F K SPE RNG RNG d (sd_t d t') st st m m' SP BASE eq_refl eq_refl eq_refl eq_refl EERR KAB KI
               (fun x Hx => KB (ac_buf F) x ltac:(apply in_or_app; left; exact INB) Hx) KHI MI' ST' RT' RR' PEN' SZ0' SW'
               SYS'' eq_refl). }
     
    assert (EHF' : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + (ac_fr F + 2048 - ac_fr F) / 8 ->
                     ASpKitSA.eqon m m' x)
      by exact (eqon_shadow_spanSA m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 KHF).
    assert (SZV' : shz0 psegsAS m' (V_A F) SA_V_SIZE).
    { eapply ASpKitSA.shz0_eqon; [exact SZV|]. intros a Ha. apply EHF'.
      exact (shadow_span_inSA (ac_fr F) (ac_fr F + 2048) (V_A F) SA_V_SIZE FR0 FR8 ltac:(Z.div_mod_to_equations; lia)
               ltac:(unfold V_A, SA_V_OFF; lia) ltac:(unfold SA_V_SIZE; lia) ltac:(unfold V_A, SA_V_OFF, SA_V_SIZE; lia) a Ha). }
     
    #[local] Ltac kimg ACI KI := eapply ASpKitSA.rw_cells_eqon; [eassumption|];
      let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
      pose proof ACI as (iv & IN & L & H); let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; cbn in Hx;
      apply (KI iv x IN); clear - L H Hx; unfold A_DSLC_LO, A_DSLC_HI in *; lia.
    apply KQ.
    -  
      exists c, LA, armed, p1, p2, p3, p4, A1, A2, A3, A4.
      assert (PZ' : Forall (fun b : aptrA * Z * Z => rw_cells psegsAS m' (ab3_addr b + 16)
                      [CB (Z.to_nat (ab3_size b - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (ab3_size b - 16)))]) LA).
      { apply Forall_forall. intros b Hb. pose proof (proj1 (Forall_forall _ _) PZ b Hb) as RC. cbv beta in RC.
        eapply ASpKitSA.rw_cells_eqon; [exact RC|]. intros x Hx. pose proof (proj2 (BLA b Hb)) as B6.
        cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
        apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
      pose proof (Forall_inv PZ') as Z4. pose proof (Forall_inv (Forall_inv_tail PZ')) as Z3.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail PZ'))) as Z2.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PZ')))) as Z1.
      cbv beta in Z1, Z2, Z3, Z4. cbn [ab3_addr ab3_size fst snd] in Z1, Z2, Z3, Z4.
      split; [exact V'|]. split; [exact REL|]. split; [destruct WF; constructor; assumption|].
      split.
      { rewrite EAR. eapply ArmKeepKitSA.arena_chain_keepA; [| exact CH]. intros b A cs Hb H1 H2 RC.
        eapply ASpKitSA.rw_cells_eqon; [exact RC|]. intros x Hx. apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
      split; [exact DA|]. split; [reflexivity|]. split; [exact HP'|].
      split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
      split; [exact AR|]. split; [kimg ACI_DSLC KI|]. split; [kimg ACI_DSLC KI|]. split; [kimg ACI_DSLC KI|].
      split; [kimg ACI_DSLC KI|]. split; [kimg ACI_DSLC KI|]. split; [kimg ACI_DSLC KI|]. split; [kimg ACI_DSLC KI|].
      split; [exact SZV'|]. split; [exact BASE'|].
      destruct VHU as (VHW & VHR). split; [unfold shw in *; eapply wr_at_transport; [exact VHW| exact WM]| exact VHR].
    -  
      pose proof SPR as ((X0 & sh0 & sn0 & st0 & pad0 & SL0) & _).
      eapply (spriv_keepSA F K SPE k s s sv m m' X0 sh0 sn0 st0 pad0 SP SPR).
      + eapply ASpKitSA.rw_cells_eqon; [exact SL0|]. intros x Hx.
        pose proof (sa_tr_slot_cells_size (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X0 sh0 sn0 st0 pad0)
          as SLZ.
        unfold SA_TR_SAVES, SA_TR_FRAME in SLZ. apply KS. lia.
      + intros x Hx. apply KS. unfold SA_TR_FRAME, SA_TR_SAVES in Hx. lia.
      + intros x Hx _. exact (KF x Hx).
      + exact KHS.
      + exact KHF.
    -  
      eapply ASpPresSA.presFA_trans; [exact PR0|].
      exact (rreset_presSA F K SPE RNG st m m' LA SP HP MU WM).
    -  
      eapply astr_keep_transSA; [exact AK|]. split.
      + intros x Hx. destruct ACI_DSLC as (iv & IN & I1 & I2).
        apply (KI iv x IN); [unfold A_DSLC_LO, A_DSLC_HI in *; lia| lia].
      + split; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_fr_R.imgsh_keepSA_of_wmonoSA m m' WM)].
        intros a Ha Hin. destruct ACI_DSLC as (iv & IN & I1 & I2). cbn [In] in Hin.
        destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; apply (KI iv _ IN); unfold A_DSLC_LO, A_DSLC_HI in *; lia.
  Qed.
End RpreR.
