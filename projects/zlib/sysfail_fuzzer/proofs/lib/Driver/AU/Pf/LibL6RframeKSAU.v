(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsA RtCellsHeapA CalleeF6a Callee6a Segs6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU TrampSysStmt2SAU F_tramp_sysm_reset PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA RelroLawsAS ASpKitSAU ASpKitFSAU ASpPresSAU ShadowKitA ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SAU_fr_R.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LibL6RpreSAU SAU_tr_regs.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import LibL6RframeSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SAU_fr_RK.         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation ablkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation EQ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.eqon.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation fresh_vmcSAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.fresh_vmcSAU.
#[local] Abbreviation rpre_wsSAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.rpre_wsSAU.

Local Ltac zsz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.
Local Ltac zszin H := repeat match type of H with
  | context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v in H
  end.

Section FrRKL6.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m -> (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) -> glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis LR_HP_NONE : hp None 0.

  Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
  Local Ltac uws := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.rpre_wsSAU.
   
  Local Ltac koR KO := apply KO; [lia| uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia].

   
  Lemma RentK_of_RentSAU : forall F K SPE s sv m0 RNG0 ra n L LA w1 w2 w3 w4 armed (d : DS) st RNG
      (regs : bvmap 5 word) (FR : bvmap 5 word) (pc : word) (fc : bv 32) (m1 : mem),
    RentSAU hp AI F K SPE s sv m0 RNG0 ra n L LA w1 w2 w3 w4 armed d st RNG
      (MState.MS regs FR pc fc None m1 (seg_rom psegsAUS)) ->
    astr_keepSAU m0 m1 ->
    RentKSAU hp AI F K SPE s sv m0 RNG0 ra n L LA w1 w2 w3 w4 armed d st RNG
      (MState.MS regs FR pc fc None m1 (seg_rom psegsAUS)).
  Proof.
    intros F K SPE s sv m0 RNG0 ra n L LA w1 w2 w3 w4 armed d st RNG regs FR pc fc m1 RT AK.
    unfold RentSAU in RT. unfold RentKSAU.
    destruct RT as (E1 & E2 & E3 & c & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & x20 & x22 & x24 & y28 & y29 & y30
                    & y31 & FR' & fc' & mX & EMS & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13).
    assert (EM : m1 = mX) by (injection EMS; intros; assumption).
    subst mX.
    split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
    exists c, y5, y6, y7, y12, y13, y14, y15, y16, y17, x20, x22, x24, y28, y29, y30, y31, FR', fc', m1.
    repeat (split; [assumption|]). exact AK.
  Qed.

  

  Lemma r_preKSAU : forall {St : Type} (tgt : DslRunD.DslTargetD St aptrA zt zobj)
      F K SPE RNG (d : DS) st m s sv rep
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop),
    DslRunD.dtD_limits tgt = DslZlib.Lz ->
    spctx_okSAU F K SPE -> fpA F RNG -> RepHeadSAU AI F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
    d_prog d = k_prog K -> d_cfg d = k_cfg K ->
    vm_wf (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
             (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
    0 <= rep < k_repeats K -> frm0 fc ->
    (forall armed ms,
       RentKSAU hp AI F K SPE (set_repSAU s rep) sv m RNG SAU_TR_RZ1 8192 0 [] 0 0 0 0 armed
         (DslRunD.fresh_dstate tgt (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
            (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) st RNG ms ->
       Q ms) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
      (MState.MS (hregsSAU F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31) FR
          (wz SAU_REPEAT_HEAD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros St tgt F K SPE RNG d st m s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 FR fc Q
      HL SP FP RH SPR SLI DP DCF VMWF RR FRM KQ.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & KSM & _ & SP0).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSAU F K SPE SP) as TRS. unfold TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in TRS.
    assert (S448 : 448 <= SPE) by lia.
    pose proof (sau_tr_s1_cases SPE S448 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SAU_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN
                        & EV & SYS & SBUF).
    pose proof AEF as (AE1 & AE2 & AE3 & _).
    pose proof GLOB as (_ & (_ & _ & SZI0 & _) & SHWD).
    pose proof SPR as (_ & SL0 & _).
    destruct (slots_splitSAU _ _ _ SL0) as (SLP & SLR & SLS).
    unfold SAU_SLOT_OFF in SLP, SLR, SLS.
    replace (ac_sp F + 24 + 240) with (ac_sp F + 264) in SLR by lia.
    replace (ac_sp F + 24 + 248) with (ac_sp F + 272) in SLS by lia.
    pose proof SLI as (SCX & EPLEN & ECL & EREP & ERL & ETER & ESM & ERNG).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & ECFG & EIH & EVPC & EPAY & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EFNVB).
    destruct (v_region_splitL6 _ _ _ VJ VJS) as (j0 & j1 & VC).
    pose proof VHU as (VHW & VHR).
    assert (BLBb : forall b, In b (ac_lb F) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros b Hb. assert (IN : In (to_ablock b) (map to_ablock (ac_lb F) ++ ac_fk F))
        by (apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      exact BK0. }
    pose proof (BLBb _ INB) as BKb.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKb.
    pose proof (vw_alloc_n _ VMWF) as WAN. pose proof (vw_rng _ VMWF) as WRN.
    cbn [DslRunD.fresh_dstate d_alloc_n d_rng] in WAN, WRN.
    assert (CB1 : 0 <= nth 1 (k_cfg K) 0 < 256).
    { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
      exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
     
    change (hregsSAU F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31)
      with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_tr_regs.lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
              x1 x5 x6 x7 (wz rep) x11 x12 x13 x14 x15 x16 x17 x20 (wz (ac_cfg F)) x24 x28 x29 x30 x31).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.tr_RpreSAU RNG Q (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
             rep (d_alloc_n d) (ac_cfg F) s (wz (ta_rep s)) (wz (d_sched32 d)) j0 j1 (repeat (Z_to_bv 8 0) 48) m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31).
     
    all: try (lazymatch goal with
         | |- rw_cells _ _ _ _ => first [ exact SLP | exact SLR | exact SLS | exact VC | exact IH | exact AE2 ]
         | |- ta_vpc _ = _ => rewrite EVPC; reflexivity
         | |- ta_ihdr _ = _ => exact EIH
         | |- shz0 _ _ (V_A _) _ => exact SZV
         | |- shz0 _ _ AddrAUS.d_ihdr _ => exact SZI0
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA _ => exact RTC
         | |- mem_inv _ _ => exact MEMI
         end).
    all: try (lazymatch goal with
         | |- 0 <= ta_pay _ < _ => rewrite EPAY; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= ta_pay_len _ < _ => rewrite EPLEN; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= ta_cfg_len _ < _ => rewrite ECL; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= ta_repeats _ < _ => rewrite EREP; lia_nd
         | |- 0 <= ta_terse _ < _ => rewrite ETER; destruct (k_terse K); cbn; lia
         | |- 0 <= ta_step_max _ < _ => rewrite ESM; lia_nd
         | |- 0 <= ta_rng _ < _ => rewrite ERNG, (seed_ofSAU_eq _ CB1); exact WRN
         | |- 0 <= ta_fnvb _ < _ => rewrite EFNVB; vm_compute; split; congruence
         | |- 0 <= ac_cfg _ < _ => unfold zlength in *; first [ (clear - BUF1 BUF2 BUF3 BSZ BKb AL AH; lia) | lia_nd ]
         | |- 0 <= d_alloc_n _ < _ => lia_nd
         | |- _ mod 8 = 0 => unfold V_A, SAU_V_OFF; clear - FR32; Z.div_mod_to_equations; lia
         end).
    all: try (lazymatch goal with
         | |- HIGHMEM_LO + _ <= _ => unfold HIGHMEM_LO; lia_nd
         | |- V_A _ + _ <= _ => unfold V_A, SAU_V_OFF; lia_nd
         | |- amem_rng _ _ => unfold amem_rng, V_A, SAU_V_OFF, SHB, HIGHMEM_LO; destruct FKF as [FK|FK]; [left| right]; lia_nd
         | |- _ <= _ < _ => lia_nd
         | |- _ <= _ => lia_nd
         end).
    all: try (lazymatch goal with
         | |- rng _ (V_A _) _ => exact FP6
         | |- rng _ AddrAUS.img_lo _ => exact FP3
         | |- rng _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP1| lia_nd]
         end).
    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng _ (_ + 16) _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact VHR| |];
             unfold vhullA_lo, vhullA_hi, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, VSIZE, V_A, SAU_V_OFF;
             rewrite !Z.shiftr_div_pow2 by (clear - FR32 FKF; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8;
             clear - FR32 FKF; Z.div_mod_to_equations; lia
         end).
    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng _ _ _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP4| |];
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
               shadow_of, SHB;
             rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear; Z.div_mod_to_equations; lia
         end).
    

    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win _ (V_A _ + 16) _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win;
             split; [unfold amem_rng, V_A, SAU_V_OFF, SHB, HIGHMEM_LO; clear - FKF AH AL;
                     destruct FKF as [FK|FK]; [left| right]; lia|];
             split; [lia|];
             exists (vhullA_lo (V_A F)), (vhullA_hi (V_A F));
             split; [unfold vhullA_lo; clear; Z.div_mod_to_equations; lia|];
             split; [unfold vhullA_hi; clear; Z.div_mod_to_equations; lia|];
             split; [unfold vhullA_lo; clear; Z.div_mod_to_equations; lia|];
             split; [unfold vhullA_hi, VSIZE; clear; Z.div_mod_to_equations; lia|];
             change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS; exact VHW
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win _ AddrAUS.d_ihdr _ =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win;
             split; [unfold amem_rng, SHB; clear; left; lia|];
             split; [lia|];
             exists (64 * (AddrAUS.d_ihdr / 64)), (64 * ((AddrAUS.d_ihdr + 48 + 63) / 64));
             split; [clear; Z.div_mod_to_equations; lia|]; split; [clear; Z.div_mod_to_equations; lia|];
             split; [clear; Z.div_mod_to_equations; lia|]; split; [clear; Z.div_mod_to_equations; lia|];
             change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD];
             unfold A_DSLC_LO, A_DSLC_HI; clear; Z.div_mod_to_equations; lia
         end).
    all: lazymatch goal with
         | |- forall _, _ => idtac
         | |- stk_shz0 _ _ _ _ =>
             unfold stk_shz0, ARM_STACK_A in *;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia_nd
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ =>
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped; [exact STK| lia_nd| lia_nd| lia_nd]
         | |- _ => idtac
         end.
     
    intros m' y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 VZ SLP' SLR' SLS' IHC' AEF' MU WM MI' SZS' MAP'.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    destruct (rpre_closeSAU hp AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF LR_HP_NONE tgt F K SPE RNG d st m m' s sv rep
                y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x24 y28 y29 y30 y31 FR fc
                HL SP FP RH SPR SLI DP DCF VMWF FRM VZ
                SLP' SLR' SLS' IHC' MU WM MI' SZS' MAP') as (armed' & RT).
    apply (KQ armed' _).
    apply RentK_of_RentSAU; [exact RT|].
     
    assert (AIH : AddrAUS.d_sc_astr + 40001 <= AddrAUS.d_ihdr \/ AddrAUS.d_ihdr + 48 <= AddrAUS.d_sc_astr)
      by (first [ left; apply Z.leb_le; vm_compute; reflexivity | right; apply Z.leb_le; vm_compute; reflexivity ]).
    assert (SHL : SHB <= shadow_of (ac_sp F - 4096))
      by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          assert (0 <= (ac_sp F - 4096) / 8) by (apply Z.div_pos; lia); lia).
    unfold SHB in SHL.
    eapply astr_keep_munchSAU; [exact MU| exact WM|]. intros x Hx.
    uws; cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia.
  Qed.

   
  Local Ltac koT KO := apply KO; [lia| cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia].

   
  Lemma r_resetKSAU : forall F K SPE s sv (m0 : mem) RNG (d : DS) st (t' : zt) (c : vmc) (p1 p2 p3 p4 : aptrA)
      (A1 A2 A3 A4 armed : Z) (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word)
      (fc : bv 32) (m : mem) (Q : machine_state -> Prop),
    spctx_okSAU F K SPE -> fpA F RNG -> frm0 fc ->
    RstabSAU F SPE RNG d st m s sv [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] A4 armed ->
    d_arena d = [(p4, SAU_ZSZ_C); (p3, SAU_ZSZ_C); (p2, SAU_ZSZ_B); (p1, SAU_ZSZ_A)] ->
    (forall b, In b [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] ->
       ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
    VAT psegsAUS m (V_A F) c -> mv_arena c = A4 -> vmc_wf c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz (A2 + 16))] ->
    rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz (A4 + 16))] ->
    AHEAPa (ac_L F) RNG (psa_m st)
      (map to_ablock (ac_lb F ++ [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)]) ++ ac_fk F) m ->
    presFA AI F (winFSAU F SPE) m0 m -> astr_keepSAU m0 m ->
    DslZlibS.zt_sys t' = SysState.sysm_reset (DslZlibS.zt_sys (d_t d)) ->
    DslZlibS.zt_errno t' = DslZlibS.zt_errno (d_t d) ->
    (forall (m' : mem) (z1 z5 z6 z7 z12 z13 z14 z15 z16 z17 z20 z22 z24 z28 z29 z30 z31 : word),
       BegunSAU hp AI F RNG (sd_t d t') st m' -> sprivSAU F SPE s sv m' -> presFA AI F (winFSAU F SPE) m0 m' -> astr_keepSAU m0 m' ->
       Q (MState.MS (lregsSAU F SPE z1 z5 z6 z7 (wz (mv_prog_len c)) (wz (mv_pc c)) z12 z13 z14 z15 z16 z17 z20 z22 z24
                       z28 z29 z30 z31)
             FR (wz (if mv_pc c <? mv_prog_len c then SAU_LOOP_HEAD else SAU_TD_HEAD)) fc None m' (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
      (MState.MS (lregsSAU F SPE (wz SAU_TR_RRESET) y5 y6 y7 (wz (A4 + 16)) (wz SAU_SCW_BASE) y12 y13 y14 y15 y16 y17
                    x20 x22 x24 y28 y29 y30 y31)
          FR (wz SAU_SYSM_RESET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F K SPE s sv m0 RNG d st t' c p1 p2 p3 p4 A1 A2 A3 A4 armed y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31
      FR fc m Q SP FP FRM RS DA BLA V EAR WFC REL WF SC1 SC2 SC3 SC4 HP PR0 AK0 ESYS EERR KQ.
    set (LA := [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)]) in *.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PEN
                        & EV & SYS & SBUF).
    pose proof GLOB as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZSYS & _) & SHWD).
    pose proof SP as (AOK & FK5 & _ & ES1 & SPE16 & SAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SP0).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (spctx_tr_stackSAU F K SPE SP) as TRS. unfold TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in TRS.
    assert (S448 : 448 <= SPE) by lia.
    pose proof (sau_tr_s1_cases SPE S448 SPE16) as (TS & _). rewrite <- ES1 in TS.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      unfold SAU_START_OFF. Z.div_mod_to_equations. lia. }
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    assert (FR0 : 0 <= ac_fr F) by lia.
    assert (FR8 : ac_fr F mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (EPT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent = AddrAUS.d_fabsent - 1054208)
      by (vm_compute; reflexivity).
    assert (ESE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent = AddrAUS.d_fabsent + 1624)
      by (vm_compute; reflexivity).
     
    assert (SAS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA m RNG).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA.
      split; [exact SZSYS|]. rewrite EPT, ESE in *.
      split.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
        split; [unfold amem_rng, SHB; left; lia|]. split; [lia|].
        exists (64 * ((AddrAUS.d_fabsent - 1054208) / 64)), (64 * ((AddrAUS.d_fabsent + 1624 + 63) / 64)).
        split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
        split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD];
          unfold A_DSLC_LO, A_DSLC_HI; Z.div_mod_to_equations; lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP4| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
            shadow_of, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RIS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP) as AC.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells in AC.
      destruct AC as (_ & _ & G3 & G4 & _ & _ & G7 & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots.
      split; [exact G3|]. split; [exact G7| exact G4]. }
    change (lregsSAU F SPE (wz SAU_TR_RRESET) y5 y6 y7 (wz (A4 + 16)) (wz SAU_SCW_BASE) y12 y13 y14 y15 y16 y17
              x20 x22 x24 y28 y29 y30 y31)
      with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_tr_regs.lregs0SAU (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F)
              (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.SAU_TR_RRESET_L6) y5 y6 y7 (wz (A4 + 16)) (wz SAU_SCW_BASE)
              y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.tr_RresetSAU
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_tramp_sysm_reset.tramp_sysm_resetSAU_spec rc)
             RNG Q (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) (ac_lo F)
             c (DslZlibS.zt_sys (d_t d)) m FR fc y5 y6 y7 (wz (A4 + 16)) (wz SAU_SCW_BASE) y12 y13 y14 y15 y16 y17 x20 x22 x24
             y28 y29 y30 y31).
    all: try (lazymatch goal with
         | |- VAT _ _ _ _ => exact V
         | |- vmc_wf _ => exact WFC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells _ _ => exact SYS
         | |- stk _ _ _ _ => exact STK
         | |- mem_inv _ _ => exact MEMI
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA _ => exact RTC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots _ => exact RIS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA _ _ => exact SAS
         end).
    all: try (lazymatch goal with
         | |- amem_rng _ _ => unfold amem_rng, V_A, SAU_V_OFF, SHB, HIGHMEM_LO; destruct FKF as [FK|FK]; [left| right]; lia_nd
         | |- HIGHMEM_LO + _ <= _ => unfold HIGHMEM_LO; lia_nd
         | |- V_A _ + _ <= _ => unfold V_A, SAU_V_OFF; lia_nd
         | |- _ mod 16 = 0 => Z.div_mod_to_equations; lia_nd
         | |- _ <= _ => lia_nd
         end).
    all: try (lazymatch goal with
         | |- rng _ (V_A _) _ => exact FP6
         | |- rng _ AddrAUS.img_lo _ => exact FP3
         | |- rng _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP1| lia_nd]
         | |- stk_shz0 _ _ _ _ =>
             unfold stk_shz0, ARM_STACK_A in *;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia_nd
         end).
     
    intros m' z5 z6 z7 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 V' MU WM MI' ST' SZW SYS'.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
     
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
                   outside [(ac_sp F - 4112, ac_sp F); (AddrAUS.d_fabsent - 1054208, AddrAUS.d_fabsent + 1624);
                            (shadow_of (ac_sp F - 4112), shadow_of (ac_sp F - 4112) + Z.of_nat (nshz (ac_sp F - 4112) 4112))] x ->
                   EQ m m' x)
      by (intros x Hx O; exact (eqon_munchL6 _ m m' x MU WM Hx O)).
    assert (KS : forall x, ac_sp F <= x < 2^47 -> EQ m m' x) by (intros x Hx; koT KO).
    assert (KAB : forall x, ac_ab F <= x < 2^47 -> EQ m m' x) by (intros x Hx; apply KS; lia).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                   ~ (AddrAUS.d_fabsent - 1054208 <= x < AddrAUS.d_fabsent + 1624) -> EQ m m' x).
    { intros iv x IN Hx NS. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. koT KO. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> EQ m m' x) by (intros x Hx; koT KO).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (BLB : forall b, In b (ac_lb F ++ LA) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)).
    { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [| exact (proj1 (BLA b Hb))].
      assert (IN : In (to_ablock b) LB)
        by (subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      exact BK0. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> EQ m m' x).
    { intros b x Hb Hx. pose proof (BLB b Hb) as BKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKb.
      clear FKF TS. koT KO. }
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> EQ m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_sp F) <= shadow_of a') by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      koT KO. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> EQ m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      pose proof (SHM a' (ac_sp F - 4112) ltac:(lia) ltac:(lia)) as SM. koT KO. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      pose proof (SHB8 a ltac:(lia)) as SB.
      pose proof (SHM a (ac_sp F - 4112) ltac:(lia) ltac:(lia)) as SM.
      exact (KO (shadow_of a) ltac:(lia) ltac:(cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia)). }
     
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m' _ HP MU WM _).
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [left; right; left; exists iv; split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
      constructor; [| constructor].
      right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
     
    assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP' RTC).
    assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, ARM_STACK_A in *.
      replace 131072 with ((131072 - 4112) + 4112) by reflexivity.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia
                                                                             | Z.div_mod_to_equations; lia| lia| |].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F - ((131072 - 4112) + 4112))
                      ((131072 - 4112) + 4112) (ac_sp F - ((131072 - 4112) + 4112)) (131072 - 4112) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ0)
          as S1.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact S1|]. intros a Ha.
        assert (SA0 : shadow_of (ac_sp F - ((131072 - 4112) + 4112)) <= a < shadow_of (ac_sp F - 4112)).
        { unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
        pose proof (SHB8 (ac_sp F - ((131072 - 4112) + 4112)) ltac:(lia)) as SB.
        apply KO; [lia| cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia].
      - replace (ac_sp F - ((131072 - 4112) + 4112) + (131072 - 4112)) with (ac_sp F - 4112) by lia. exact SZW. }
    assert (SW' : stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A)
      by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (RR' : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None).
    { intros i Hi. pose proof Hi as Hi0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP i Hi)|].
      rewrite Mem.wa_unsigned by lia. cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia. }
    assert (PEN' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG m').
    { split; [| exact (proj2 PEN)].
      eapply penvA_m_munch_sysL6; [| | exact MU| exact WM| exact (proj1 PEN)].
      - intros A n L1 L2 L3 L4. cbn [disjoint_from]. unfold V_A, SAU_V_OFF in *. clear TS.
        repeat split; try exact I; lia.
      - intros A n L1 L2 L3. cbn [disjoint_from]. unfold V_A, SAU_V_OFF, SHB in *. clear TS.
        pose proof (div8_bounds AddrAUS.img_hi).
        repeat split; try exact I; lia. }
     
    assert (SYS'' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (DslZlibS.zt_sys (d_t (sd_t d t')))).
    { change (d_t (sd_t d t')) with t'. rewrite ESYS. exact SYS'. }
    assert (BASE' : BaseSAU F RNG (sd_t d t') st m').
    { exact (base_reset_keepSAU AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF F K SPE RNG RNG d (sd_t d t') st st m m' SP BASE eq_refl eq_refl eq_refl eq_refl EERR KAB KI
               (fun x Hx => KB (ac_buf F) x ltac:(apply in_or_app; left; exact INB) Hx) KHI MI' ST' RT' RR' PEN' SZ0' SW'
               SYS'' eq_refl). }
     
    assert (EHF' : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + (ac_fr F + 2048 - ac_fr F) / 8 -> EQ m m' x)
      by exact (eqon_shadow_spanL6 m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 KHF).
    assert (SZV' : shz0 psegsAUS m' (V_A F) SAU_V_SIZE).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZV|]. intros a Ha. apply EHF'.
      exact (shadow_span_inL6 (ac_fr F) (ac_fr F + 2048) (V_A F) SAU_V_SIZE FR0 FR8 ltac:(Z.div_mod_to_equations; lia)
               ltac:(unfold V_A, SAU_V_OFF; lia) ltac:(unfold SAU_V_SIZE; lia) ltac:(unfold V_A, SAU_V_OFF, SAU_V_SIZE; lia) a Ha). }
     
    #[local] Ltac kimgR6 ACI KI := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [eassumption|];
      let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
      pose proof ACI as (iv & IN & L & H); let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; cbn in Hx;
      apply (KI iv x IN); clear - L H Hx; unfold A_DSLC_LO, A_DSLC_HI in *; lia.
    apply (KQ m' (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LibL6RpreSAU.SAU_TR_RRESET_L6) z5 z6 z7 z12 z13 z14 z15 z16 z17
             x20 x22 x24 z28 z29 z30 z31).
    -  
      exists c, LA, armed, p1, p2, p3, p4, A1, A2, A3, A4.
      assert (PZ' : Forall (fun b : aptrA * Z * Z => rw_cells psegsAUS m' (ab3_addr b + 16)
                      [CB (Z.to_nat (ab3_size b - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (ab3_size b - 16)))]) LA).
      { apply Forall_forall. intros b Hb. pose proof (proj1 (Forall_forall _ _) PZ b Hb) as RC. cbv beta in RC.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact RC|]. intros x Hx.
        pose proof (proj2 (BLA b Hb)) as B6.
        cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
        apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
      pose proof (Forall_inv PZ') as Z4. pose proof (Forall_inv (Forall_inv_tail PZ')) as Z3.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail PZ'))) as Z2.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PZ')))) as Z1.
      cbv beta in Z1, Z2, Z3, Z4. cbn [ab3_addr ab3_size fst snd] in Z1, Z2, Z3, Z4.
      split; [exact V'|]. split; [exact REL|]. split; [destruct WF; constructor; assumption|].
      split.
      { rewrite EAR. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.arena_chain_keepA; [| exact CH].
        intros b A cs Hb H1 H2 RC.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact RC|].
        intros x Hx. apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
      split; [exact DA|]. split; [reflexivity|]. split; [exact HP'|].
      split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
      split; [exact AR|]. split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|].
      split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|]. split; [kimgR6 ACI_DSLC KI|].
      split; [exact SZV'|]. split; [exact BASE'|].
      destruct VHU as (VHW & VHR). split; [unfold shw in *; eapply wr_at_transport; [exact VHW| exact WM]| exact VHR].
    -  
      destruct SPR as ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & STF & SWF).
      pose proof (sv_cellsSAU_size sv) as E6.
      assert (SP0' : 0 <= ac_sp F) by lia.
      assert (EHF2 : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + 256 -> EQ m m' x).
      { intros x Hx. apply EHF'. replace (ac_fr F + 2048 - ac_fr F) with 2048 by lia. exact Hx. }
      assert (T : forall A cs, rw_cells psegsAUS m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^47 ->
                    rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply KS. lia. }
      assert (TF : forall A cs, rw_cells psegsAUS m A cs -> ac_fr F <= A -> A + Z.of_nat (cells_size cs) <= ac_fr F + 2048 ->
                     rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply KF; lia. }
      assert (TH : forall A cs, rw_cells psegsAUS m A cs -> shadow_of (ac_fr F) <= A ->
                     A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 256 -> rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply EHF2. lia. }
      unfold sprivSAU, fkprivSAU.
      unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_SLOT_FR2, SAU_S_OFF, SAU_TR_SAVES, SAU_V_OFF, SAU_V_SIZE, SAU_TR_MID, SAU_TR_LINE,
        SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *.
      split; [exists j1; eapply T; [exact S1| lia| zsz; lia]|].
      split; [eapply T; [exact S2| lia| zsz; lia]|].
      split; [exists j3; eapply T; [exact S3| lia| zsz; lia]|].
      split; [eapply T; [exact S4| lia| zsz; lia]|].
      split; [exists j5; eapply T; [exact S5| lia| zsz; lia]|].
      split; [eapply T; [exact S6| lia| lia]|].
      split.
      { destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
        split; [eapply TF; [exact K1| lia| zsz; lia]|].
        split; [exists j2; eapply TF; [exact K2| lia| zsz; lia]|].
        split; [exists ln; eapply TF; [exact K3| lia| zsz; lia]|].
        split; [exists j4; eapply TF; [exact K4| lia| zsz; lia]|].
        split; [eapply TF; [exact K5| lia| zsz; lia]|].
        split; [eapply TH; [exact K6| lia| zsz; lia]|].
        eapply TH; [exact K7| lia| zsz; lia]. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZ|]. intros a Ha.
        apply (eqon_shadow_spanL6 m m' (ac_sp F) (2^47) SP0' ltac:(Z.div_mod_to_equations; lia) KHS).
        eapply shadow_span_inL6; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.stk_eqon; [exact STF|]. intros a Ha. apply KS. lia. }
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shw_eqon; [exact SWF|]. intros a Ha.
        apply (eqon_shadow_spanL6 m m' (ac_sp F) (2^47) SP0' ltac:(Z.div_mod_to_equations; lia) KHS).
        eapply shadow_span_inL6; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
    -  
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR0|].
      exact (rreset_presSAU AI F K SPE RNG st m m' LA SP HP MU WM).
    -  
      eapply astr_keep_transSAU; [exact AK0|].
      assert (ASY : AddrAUS.d_sc_astr + 40001 <= AddrAUS.d_fabsent - 1054208 \/ AddrAUS.d_fabsent + 1624 <= AddrAUS.d_sc_astr)
        by (first [ left; apply Z.leb_le; vm_compute; reflexivity | right; apply Z.leb_le; vm_compute; reflexivity ]).
      eapply astr_keep_munchSAU; [exact MU| exact WM|]. intros x Hx.
      cbn [outside]; unfold V_A, SAU_V_OFF in *; repeat split; try exact I; lia.
  Qed.
End FrRKL6.
