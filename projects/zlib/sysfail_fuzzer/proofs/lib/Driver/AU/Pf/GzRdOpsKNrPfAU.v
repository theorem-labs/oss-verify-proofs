(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzReadSAU GzReadSAUW2 GzRdOpsSAU ZliftSKitA GzRdOpsKSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadNrKSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FwPf1U GzRdOpsNrLeafPfAU GzRdOpsNrPfAU GzRdOpsKNrLeafPfAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).

Section KNrSA.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFREAD_DEPTH_SA GZUNGETC_DEPTH_SA GZREADX_DEPTH_SA : Z.

   
  Hypothesis HDF : 64 <= GZFREAD_DEPTH_SA.
  Hypothesis HDU : 64 <= GZUNGETC_DEPTH_SA.
  Hypothesis HDR : 80 <= GZREADX_DEPTH_SA.
   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.

  #[local] Abbreviation nr_entry :=
    (GzRdOpsNrPfAU.nr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS
       glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6).
  #[local] Abbreviation nr_callpost :=
    (GzRdOpsNrPfAU.nr_callpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
       sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 L2 L3 L5).
  Lemma nr_reppost : forall (m m' : mem) (Lm : N -> option ablk3) p g LBs lo sp,
    (GzReadSAU.repA gz_defrep gz_infrep) m Lm p g -> GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs -> 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> chg lo sp m m' ->
    (GzReadSAU.repA gz_defrep gz_infrep) m' Lm p g /\ ((GzCallAU.gz_whinvA psegsAUS) m Lm p g -> (GzCallAU.gz_whinvA psegsAUS) m' Lm p g).
  Proof.
    intros m m' Lm p g LBs lo sp represented owned heap positive upper floor changed.
    split.
    - exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' Lm p g LBs lo sp FDH FIH
               represented owned heap floor (proj1 changed) (proj2 changed)).
    - exact (FwPf1U.gzf_whinv_chgA m m' Lm p g lo sp positive upper floor changed).
  Qed.

   
  Theorem gzfread_nr_specSAK :
    @GzRdOpsKSAU.gzfread_nr_stmtK_SA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFREAD_DEPTH_SA.
  Proof.
    intros p g b size nitems. unfold GzRdOpsKSAU.rdo_contractXA.
    intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    destruct Hargs as (_ & _ & _ & Ha3).
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, [], g) d st).
    { unfold GzRdOpsM.gzfread_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    destruct (nr_entry GZFREAD_DEPTH_SA 0 64 L RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) Hpre Hrep HIH)
      as (MI & ST & GEO & FP & APART & PRE & (HP0 & HPB) & HA & LD & HB).
    eapply ExecF.evtF_mono.
    all: try exact (GzRdOpsNrLeafPfAU.gzfread_nr_walkAU gz_defrep gz_infrep ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
                      a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m _ p g RNG lo Ha3 Hm Hrep MI ST GEO FP APART PRE).
    intros ms' (a4' & a5' & a6' & a7' & m' & -> & EQ & MI' & ST' & WM).
    assert (CHG : chg lo (bv_unsigned sp) m m') by (split; [exact WM | intros x Hx; apply EQ; lia]).
    exists t0, t1, t2, a1, a2, a3, a4', a5', a6', a7', t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (nr_callpost GZFREAD_DEPTH_SA 0 L RNG m m' st d LB LBL FK ra sp tp fc lo B _ Hpre CHG MI' ST')|].
    split; [reflexivity|].
    unfold GzRdOpsSAU.rdo_nrpostA. split; [reflexivity|]. split; [reflexivity|].
    exact (nr_reppost m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) Hrep HIH HB HP0 HPB HA CHG).
  Qed.

   
  Theorem gzungetc_nr_specSAK :
    @GzRdOpsKSAU.gzungetc_nr_stmtK_SA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZUNGETC_DEPTH_SA.
  Proof.
    intros p g c Hc32. unfold GzRdOpsKSAU.rdo_contractXA.
    intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    destruct Hargs as (_ & Ha1).
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (-1, g) d st).
    { unfold GzRdOpsM.gzungetc_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    destruct (nr_entry GZUNGETC_DEPTH_SA 0 64 L RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) Hpre Hrep HIH)
      as (MI & ST & GEO & FP & APART & PRE & (HP0 & HPB) & HA & LD & HB).
    eapply ExecF.evtF_mono.
    all: try exact (GzRdOpsNrLeafPfAU.gzungetc_nr_walkAU gz_defrep gz_infrep ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
                      a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m _ p g RNG lo Ha1 Hm Hrep MI ST GEO FP APART PRE).
    intros ms' (a1' & a2' & m' & -> & EQ & MI' & ST' & WM).
    assert (CHG : chg lo (bv_unsigned sp) m m') by (split; [exact WM | intros x Hx; apply EQ; lia]).
    exists t0, t1, t2, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (nr_callpost GZUNGETC_DEPTH_SA 0 L RNG m m' st d LB LBL FK ra sp tp fc lo B _ Hpre CHG MI' ST')|].
    split; [reflexivity|].
    unfold GzRdOpsSAU.rdo_nrpostA. split; [reflexivity|]. split; [reflexivity|].
    exact (nr_reppost m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) Hrep HIH HB HP0 HPB HA CHG).
  Qed.

   
  Theorem gzread_nr_specSAK :
    @GzReadNrKSAU.gzread_nr_siteSA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV gz_defrep gz_infrep
      GZREADX_DEPTH_SA.
  Proof.
    intros p g b len. unfold GzReadSAUW2.rdo_contractBKA.
    intros L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep HIH Hm _ _ _.
    destruct Hargs as (Ha0 & _ & _).
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (-1, [], g) d st).
    { unfold GzReadM.gzread_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    destruct (nr_entry GZREADX_DEPTH_SA 0 80 L RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) Hpre Hrep HIH)
      as (MI & ST & GEO & FP & APART & PRE & (HP0 & HPB) & HA & LD & HB).
    eapply ExecF.evtF_mono.
    all: try exact (GzRdOpsKNrLeafPfAU.gzread_nr_walkA gz_defrep gz_infrep ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5
                      a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m _ p g RNG lo Ha0 Hm Hrep MI ST GEO FP APART
                      PRE).
    intros ms' (a3' & a4' & a5' & m' & -> & EQ & MI' & ST' & WM).
    assert (CHG : chg lo (bv_unsigned sp) m m') by (split; [exact WM | intros x Hx; apply EQ; lia]).
    exists t0, t1, t2, a1, a2, a3', a4', a5', a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (nr_callpost GZREADX_DEPTH_SA 0 L RNG m m' st d LB LBL FK ra sp tp fc lo B _ Hpre CHG MI' ST')|].
    split; [intros x e k _ _ HK; exact (LibBlkMapA.bmapA_In _ _ _ _ HK)|].
    unfold GzRdOpsSAU.rdo_nrpostA. split; [reflexivity|]. split; [reflexivity|].
    exact (nr_reppost m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) Hrep HIH HB HP0 HPB HA CHG).
  Qed.
End KNrSA.
