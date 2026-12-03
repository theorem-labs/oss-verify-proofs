(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzDpostSeqAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Lemma gecdo_fold_amalloc_pos : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

Section GzErrorCaseDFoldSA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis APRES_STK : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis APRES_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis APRES_SHIFT : @GzCallAU.GZA_APRES_SHIFT rc apresS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.

  #[local] Abbreviation cpreF :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation cpostF :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  

  Lemma gecdo_fold_mallocA : forall (D TICKS TICKS2 TICKS3 TICKS4 : Z) (L : alayout) (RNG RNG1 : footprint)
      (m m2 m3 m4 m5 m6 : mem) (st st1 : PStateA) (d d1 : DSA) (LB LBL LBL5 : list ablk3) (FK : list ablock)
      (ra ra2 ra3 ra4 sp tp : word) (fc fc5 : bv 32) (lo B p : Z) (X : Z -> Prop) (kS : ablk3),
    cpreF D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK <= D ->
    munch [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)] m m2 -> wmono psegsAUS m m2 ->
    GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp - 80) (bv_unsigned sp) X
      [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)] ->
    cpreF (D - 80) TICKS2 L RNG m2 st d LB LBL FK ra2 (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B ->
    GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp - 80) m2 m3 -> mem_inv psegsAUS m3 ->
    stk psegsAUS m3 lo (bv_unsigned sp - 80) ->
    cpreF (D - 80) TICKS3 L RNG m3 st d LB LBL FK ra3 (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B ->
    GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp - 80) m3 m4 -> mem_inv psegsAUS m4 ->
    stk psegsAUS m4 lo (bv_unsigned sp - 80) ->
    cpreF (D - 80) TICKS4 L RNG m4 st d LB LBL FK ra4 (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B ->
    cpostF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK (Z_to_bv 64 (bv_unsigned sp - 80)) tp
      L RNG LB LBL FK (fun _ => False) lo m4 st1 d1 m5 LBL5 fc5 B RNG1 ->
    munch [(p + 128, p + 136); (p + 120, p + 124)] m5 m6 -> wmono psegsAUS m5 m6 ->
    In kS LBL5 -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS ->
    (forall a, p + 120 <= a < p + 124 \/ p + 128 <= a < p + 136 -> X a) ->
    mem_inv psegsAUS m6 -> stk psegsAUS m6 lo (bv_unsigned sp) ->
    cpostF D sp tp L RNG LB LBL FK X lo m st1 d1 m6 LBL5 fc5 B RNG1.
  Proof.
    intros D TICKS TICKS2 TICKS3 TICKS4 L RNG RNG1 m m2 m3 m4 m5 m6 st st1 d d1 LB LBL LBL5 FK ra ra2 ra3 ra4 sp tp
      fc fc5 lo B p X kS Hpre HMD MU12 WM12 WFX PRE2 CHG3 MI3 ST3 PRE3 CHG4 MI4 ST4 PRE4 CP5 MU6 WM6 IkS AkS SkS XC
      MI6 ST6.
    pose proof gecdo_fold_amalloc_pos as AMP.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof Hpre as Hpre'.
    destruct Hpre' as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & STK0 & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    pose proof (proj1 STK0) as LO0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    assert (AM8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK mod 8 = 0).
    { (vm_compute; reflexivity). }
     
    assert (CPa : cpostF (D - 80) (Z_to_bv 64 (bv_unsigned sp - 80)) tp L RNG LB LBL FK (fun _ => False) lo m2 st d m3
                    LBL fc B RNG).
    { (pose proof GzDpostSeqAU.gz_call_post_frameA as FRA; unfold GzDpostSeqAU.gz_call_post_frameA_stmt in FRA;
         eapply FRA;
         first [ exact HPF | exact L1 | exact L2 | exact L3 | exact APRES_STK | exact PRE2
               | (rewrite USP; exact CHG3) | exact MI3 | (rewrite USP; exact ST3) ]). }
    assert (CPb : cpostF (D - 80) (Z_to_bv 64 (bv_unsigned sp - 80)) tp L RNG LB LBL FK (fun _ => False) lo m3 st d m4
                    LBL fc B RNG).
    { (pose proof GzDpostSeqAU.gz_call_post_frameA as FRA; unfold GzDpostSeqAU.gz_call_post_frameA_stmt in FRA;
         eapply FRA;
         first [ exact HPF | exact L1 | exact L2 | exact L3 | exact APRES_STK | exact PRE3
               | (rewrite USP; exact CHG4) | exact MI4 | (rewrite USP; exact ST4) ]). }
    

    assert (CPc : cpostF (D - 80) (Z_to_bv 64 (bv_unsigned sp - 80)) tp L RNG LB LBL FK (fun _ => False) lo m4 st1 d1
                    m5 LBL5 fc5 B RNG1).
    { (pose proof GzDpostSeqAU.gz_call_post_depthA as DPA; unfold GzDpostSeqAU.gz_call_post_depthA_stmt in DPA;
         eapply DPA with (Dk' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK);
         first [ exact C_APRES | exact C_STKSH | exact X_STKSH | exact CP5 | exact X1 | exact AMP
               | (intros a _ HF; exact HF)
               | (intros HLT; rewrite USP;
                  destruct PRE4 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q13 & Q14 & _ & _) _];
                  rewrite USP in Q13, Q14;
                  apply (GzDpostSeqAU.shok_sub psegsAUS m4 (bv_unsigned sp - 80 - (D - 80)) (D - 80));
                  [ split; [exact Q13 | exact Q14] | lia | lia | lia | lia ])
               | lia
               | (rewrite USP; lia)
               | (rewrite USP; Z.div_mod_to_equations; lia) ]). }
     
    assert (CPab : cpostF (D - 80) (Z_to_bv 64 (bv_unsigned sp - 80)) tp L RNG LB LBL FK (fun a => False \/ False) lo
                     m2 st d m4 LBL fc B RNG).
    { (pose proof GzDpostSeqAU.gz_call_post_transA as TRA; unfold GzDpostSeqAU.gz_call_post_transA_stmt in TRA;
         eapply TRA; first [ exact A_TRANS | exact A_MONO | exact APRES_LIST | exact CPa | exact CPb ]). }
    assert (CPin : cpostF (D - 80) (Z_to_bv 64 (bv_unsigned sp - 80)) tp L RNG LB LBL FK
                     (fun a => (False \/ False) \/ False) lo m2 st1 d1 m5 LBL5 fc5 B RNG1).
    { (pose proof GzDpostSeqAU.gz_call_post_transA as TRA; unfold GzDpostSeqAU.gz_call_post_transA_stmt in TRA;
         eapply TRA; first [ exact A_TRANS | exact A_MONO | exact APRES_LIST | exact CPab | exact CPc ]). }
     
    assert (INB5 : In (GzCallAU.to_ablockS kS) (GzCallAU.gz_blocksA LB LBL5 FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
    (pose proof GzDpostSeqAU.gz_call_post_seq_wfA as SQA; unfold GzDpostSeqAU.gz_call_post_seq_wfA_stmt in SQA;
       eapply SQA with (Dk := D - 80) (sp_k := Z_to_bv 64 (bv_unsigned sp - 80)) (m1 := m2) (m2 := m5)
         (Xk := fun a => (False \/ False) \/ False)
         (W1 := [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)])
         (W2 := [(p + 128, p + 136); (p + 120, p + 124)]);
       first [ exact W_AHEAP | exact L3 | exact W_APRES | exact W_RAUXV | exact W_SCHED | exact W_RT | exact W_GLOB
             | exact W_STKSH | exact L1 | exact W_SYS | exact W_ERRNO | exact A_TRANS | exact APRES_SHIFT
             | exact C_APRES | exact C_STKSH | exact X_STKSH | exact Hpre | exact MU12 | exact WM12
             | exact CPin | exact MU6 | exact WM6 | exact MI6
             | (rewrite USP; exact WFX)
             | lia
             | (rewrite USP; lia)
             | (rewrite USP; Z.div_mod_to_equations; lia)
             | (intros a _ HX; cbv beta in HX; tauto)
             | (intros a HX; cbv beta in HX; tauto)
             | (rewrite USP; destruct ST6 as (S0 & S1 & S2); split; [lia|]; split; [lia|];
                intros a Ha; apply S2; lia)
             | (rewrite USP; unfold GzDpostSeqAU.gz_wfx_okA;
                apply Forall_cons;
                [ cbn [fst snd]; right; split; [exists kS; split; [exact INB5 | lia] | intros a Ha; apply XC; lia] |];
                apply Forall_cons;
                [ cbn [fst snd]; right; split; [exists kS; split; [exact INB5 | lia] | intros a Ha; apply XC; lia] |];
                apply Forall_nil) ]).
  Qed.
End GzErrorCaseDFoldSA.
