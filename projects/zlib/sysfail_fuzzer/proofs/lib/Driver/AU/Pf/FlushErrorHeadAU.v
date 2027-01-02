(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzErrorCaseStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU PinnedSequenceAU.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzWriteRun GzFlushM GzErrorS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzFlushPS GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzSeekSAU GzFlushSpecAU ZliftSKitA GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzLeafKeepAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzFlushWalkSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).

Lemma gzf2_cellsA : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
  /\ rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 (gz_again g))]
  /\ rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))]
  /\ rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 4 1 Hc) as K4.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 14 1 Hc) as K14.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 22 1 Hc) as K22.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 23 1 Hc) as K23.
  split; [exact K4|]. split; [exact K14|]. split; [exact K22 | exact K23].
Qed.

Module FwMono.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.
  Import ExecF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.Exc.
  Lemma implF_monoF : forall {node A : Type} segs at_node fstep RNG (t : itree node (exc A))
      (Q Q' : exc A -> footprint -> machine_state -> Prop) ms,
    implF segs at_node fstep RNG t Q ms -> (forall r RNG' ms', Q r RNG' ms' -> Q' r RNG' ms') ->
    implF segs at_node fstep RNG t Q' ms.
  Proof.
    intros node A segs at_node fstep RNG t. revert RNG. induction t as [r|n k IH]; intros RNG Q Q' ms H K.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms' H'. exact (K _ _ _ H').
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. exact (IH rsp RNG' Q Q' _ (Hk rsp RNG' HF) K).
  Qed.
End FwMono.

Lemma implMDA_monoF : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
    (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms -> (forall a s' RNG' ms', Q a s' RNG' ms' -> Q' a s' RNG' ms') ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q' ms.
Proof.
  intros A RNG c s Q Q' ms H K. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF in *. unfold ZliftSKitF.implMF in *.
  eapply FwMono.implF_monoF; [exact H|]. intros r RNG' ms'.
  destruct r as [|p]; cbn; intros HQ; [exact HQ | exact (K _ _ _ _ HQ)].
Qed.

Lemma implMDA_prefixF : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
    (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  ExecF.evtF psegsAUS RNG (fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms') ms -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms H. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF.
  eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF. exact H'.
Qed.

Section FwPf2.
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
  Variable LOCPS : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZFLUSH_STACK_SA : Z.
  
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_DEPTH_SA : Z.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation whinvA := (GzCallAU.gz_whinvA psegsAUS).
  #[local] Abbreviation errpostA :=
    (@GzOpenSAU.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_SA).

  Hypothesis DFIT0 : 48 <= GZFLUSH_STACK_SA.
  Hypothesis EDPOS : 0 < GZERROR_DEPTH_SA.
  Hypothesis EDFIT : GZERROR_DEPTH_SA + 48 <= GZFLUSH_STACK_SA.
  Hypothesis ETFIT : GzOpenS.GZERROR_TICKS <= GzFlushPS.GZFLUSH_TICKS.
  
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis LPF : GzipRuntimePinAU.stack_law psegsAUS RATPA LOCPS.
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  
  Hypothesis HERR : @GzErrorCaseStmtSAU.gzerr_case_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out gz_defrep
                      gz_infrep GZERROR_DEPTH_SA LOCPS (fun _ _ msg _ => msg=None).

  Lemma gzf2_entryA : forall L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 48 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - GZFLUSH_STACK_SA
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
    /\ (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    eapply GzEntryKitAU.gz_entryA with (D := GZFLUSH_STACK_SA) (K := 48); try eassumption; lia.
  Qed.

  Lemma gzflush_go_headA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    gz_mode g = GZ_WRITE -> whinvA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    (gz_err g = 0 \/ gz_again g <> 0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g Z_OK None d) st
      (fun r st' RNG' ms' => exists m2 : mem,
         munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 /\ wmono psegsAUS m m2
         /\ rw_cells psegsAUS m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
         /\ errpostA (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp
              (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) a1
              s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g (bmapA (DState.d_blocks d) LBL) m2 d r st' RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzflush) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH MW HWI LP Hpre OK.
    destruct (gzf2_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (ES32 : - 2 ^ 31 <= gz_err g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (AS32 : - 2 ^ 31 <= gz_again g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    destruct (gzf2_cellsA m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CM & CA & _ & CE).
    rewrite MW in CM.
    pose proof (proj1 (proj2 Hpre)) as Etp.
    assert (PO : GzPathS.gz_path_ok g).
    { destruct HWI as ((_ & WX) & _). unfold GzWriteRun.gz_wokx in WX. tauto. }
    apply implMDA_prefixF.
    eapply (GzFlushWalkSAU.gzf_to_errorA RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p (gz_err g) (gz_again g)
              Ea0 Hp ltac:(lia) ES32 AS32 OK CM CA CE MI ST LO48 LOA FSTK FIMG SB BLK FPA SEP).
    intros a3' a4' m2 MU WM MI2 ST2 FR.
    apply ExecF.evtF_done. cbv beta.
    assert (CHG : chg lo (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    assert (CHGq : chg (bv_unsigned sp + -48) (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 (bv_unsigned sp + -48) (bv_unsigned sp) 48);
          [lia | lia | exact MU | exact WM]).
    assert (Hpre2 : call_preA GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m2 st d LB LBL FK
                      (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo B).
    { eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
                GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m m2 st d LB LBL FK
                ra _ sp tp fc (bv_unsigned sp + -48) lo B Hpre).
      - exact EDPOS.
      - lia.
      - lia.
      - lia.
      - replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by lia. reflexivity.
      - exact ETFIT.
      - vm_compute. reflexivity.
      - exact CHGq.
      - exact MI2.
      - replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) by lia. exact ST2. }
    assert (Hrep2 : repA m2 (bmapA (DState.d_blocks d) LBL) p g).
    { destruct CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m2 _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    assert (LP2 : GzipRuntimePinAU.pin psegsAUS LOCPS m2 tp).
    { rewrite Etp in LP |- *. exact (LPF m m2 lo (bv_unsigned sp) LP LOA CHG). }
    eapply implMDA_monoF.
    - eapply (HERR (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7
                (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) a1 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc L RNG m2 st d LB LBL FK p g Z_OK None lo B).
      + reflexivity.
      + apply unsigned_lit; lia.
      + exact Hp.
      + vm_compute. reflexivity.
      + unfold gz_s32, Z_OK. lia.
      + vm_compute. reflexivity.
      + exact PO.
      + exact Hrep2.
      + exact HIH.
      + exact (proj1 LP2).
      + exact Hpre2.
    - intros r st' RNG' ms' HQ. exists m2.
      split; [exact MU|]. split; [exact WM|]. split; [exact FR | exact HQ].
  Qed.
End FwPf2.
