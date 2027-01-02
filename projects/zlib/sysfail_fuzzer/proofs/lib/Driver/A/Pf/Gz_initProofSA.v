(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseStmtSA.


From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzWrite_m GzErrorRun GzWriteRunPf GzPathS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzWriteDSA GzWriteSA GzDpostSeqA GzEntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzMallocCalleeSA ZliftSKitA ZliftSKitF GzOpenSA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeStepSA GzStateRebuildA GzLiftSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzInitPfA Gz_initKitSA Gz_initWalkSA GzErrLitPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzMemsetLawA GzDeflInitCallSA GzCloseCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Gz_initDir0SA.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTier0U.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma gziA_implMDA_prefix : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
  ExecF.evtF psegsAS RNG (fun ms' => ImplA.implMDA RNG c s Q ms') ms -> ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms H. rewrite ZliftSKitA.implMDA_is_implMF.
  eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- ZliftSKitA.implMDA_is_implMF. exact H'.
Qed.

 
Lemma gziA_evtF_sp : forall RNG (Q : machine_state -> Prop)
    (x1 sp x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word) F pc fc o m r,
  ExecF.evtF psegsAS RNG Q (MS (mkR x1 (wz (bv_unsigned sp)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                                    x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc fc o m r) ->
  ExecF.evtF psegsAS RNG Q (MS (mkR x1 sp x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                                    x24 x25 x26 x27 x28 x29 x30 x31) F pc fc o m r).
Proof. intros. rewrite Z_to_bv_bv_unsigned in H. exact H. Qed.

 
Lemma gziA_ra108 : 4096 <= GzInitPfA.GZI_108 < 2 ^ 47 /\ GzInitPfA.GZI_108 mod 2 = 0
                   /\ GzInitPfA.GZI_108 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
Proof. unfold GzInitPfA.GZI_108. vm_compute. repeat split; congruence. Qed.

Section Gz_initProofSA.
  Context {rc : runConstT}.
   
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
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
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A : Z).

  #[local] Abbreviation DEPTH :=
    (GzWriteSA.GZINIT_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A).
  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzStateA.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
  Hypothesis P_SYS : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis P_ERRNO : GzCallA.GZA_ERRNO_PUSH errno_preA.
  Hypothesis TPOS : 0 < TMALLOC_DEPTH_A.
   
  Hypothesis HMALLOC : @GzMallocCalleeSA.malloc_spec_sA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                         errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                         RESV TMALLOC_DEPTH_A.
   
  Hypothesis H_ROW108 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; GzInitPfA.GZI_108] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).

   
  Definition gziA_Q1 (L : alayout) (RNG : footprint) (m : mem) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (lo B p W : Z)
      : (option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z)) * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun r st1 RNG1 ms1 =>
      exists (m1 : mem) (j : list byte),
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m1
        /\ mem_inv psegsAS m1 /\ stk psegsAS m1 lo (bv_unsigned sp - 112)
        /\ rw_cells psegsAS m1 (bv_unsigned sp - 112) (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        /\ exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem) (LBL1 : list ablk3) (aa : Z),
             ms1 = MS (mkR (wz GzInitPfA.GZI_108) (wz (bv_unsigned sp - 112)) gp tp t0' t1' t2' (wz p) (wz (p + 44))
                           (wz aa) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 (wz SHB) (wz (shadow_of p + 5)) s9 s10
                           s11 t3' t4' t5' t6')
                      F (ret_pc (wz GzInitPfA.GZI_108)) fc None m2 (seg_rom psegsAS)
             /\ call_postA TMALLOC_DEPTH_A (wz (bv_unsigned sp - 112)) tp L RNG LB LBL FK (fun _ => False) lo m1 st1
                  (snd r) m2 LBL1 fc B RNG1
             /\ GzCallA.gz_bkeepA d (snd r) LBL (fun _ => False)
             /\ GzCallA.gz_lkeepA d (snd r) LBL LBL1
             /\ GzMallocCalleeSA.malloc_resA (2 * W) d LBL (fst r) aa (snd r) LBL1 m2.

   
  Lemma gziA_to_malloc1 : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    call_preA DEPTH GzWriteSA.GZINIT_TICKS_A L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    1 <= gz_want g -> 2 * gz_want g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => ZHooksS.gh_malloc hk (2 * gz_want g)) d)
      st (gziA_Q1 L RNG m d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B p (gz_want g))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_init) fc None m (seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hpre Hrep HIH W1 W2.
    destruct (Gz_initKitSA.gziA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                GZERROR_DEPTH_A MEMSET_DEPTH_A L1 L3 L4 L6 TPOS GzWriteSA.GZINIT_TICKS_A L RNG m st d LB LBL FK ra sp
                tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO112 & LOA & LD & SP16 & S47 & HML & FIMG & FSTK & SB & FPA & BLK & SEP & PB & HB).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & _).
    assert (CW : rw_cells psegsAS m (p + 44) [C4 (wz (gz_want g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 8 1 Hc).
    assert (WR : 0 <= gz_want g < 2 ^ 31).
    { assert (AQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX < 2 ^ 32) by (vm_compute; reflexivity).
      assert (E31 : 2 ^ 31 = 2147483648) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
      lia. }
    assert (Ea0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    apply gziA_implMDA_prefix. apply gziA_evtF_sp.
    apply (GzInitPfA.gzi_headA RNG _ p (gz_want g) (bv_unsigned sp) lo m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 MI ST LO112 SP16 S47 HML FIMG FSTK Hp CW WR SB BLK FPA SEP).
    intros m1 j y11 MU1 WM1 MI1 ST1 FR1. apply ExecF.evtF_done.
    pose proof gziA_ra108 as (RA0 & RA2 & RA3).
    pose proof (Gz_initKitSA.gziA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A)
      as (DT & _).
    assert (CHG1 : chg (bv_unsigned sp - 112) (bv_unsigned sp) m m1)
      by exact (Gz_initKitSA.gziA_chg_frame m m1 (bv_unsigned sp - 112) (bv_unsigned sp) ltac:(lia) MU1 WM1).
    assert (Hpre1 : call_preA TMALLOC_DEPTH_A 1 L RNG m1 st d LB LBL FK (wz GzInitPfA.GZI_108)
                      (wz (bv_unsigned sp - 112)) tp fc lo B).
    { apply (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS
               glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH GzWriteSA.GZINIT_TICKS_A TMALLOC_DEPTH_A 1 L RNG
               m m1 st d LB LBL FK ra (wz GzInitPfA.GZI_108) sp tp fc lo B Hpre TPOS ltac:(lia) LO112).
      - unfold GzWriteSA.GZINIT_TICKS_A. lia.
      - rewrite unsigned_lit by lia. exact RA2.
      - exact CHG1.
      - exact MI1.
      - exact ST1. }
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    unfold GzCallA.gz_fp0A in P15. destruct P15 as (F1 & _).
    assert (USP : bv_unsigned (wz (bv_unsigned sp - 112)) = bv_unsigned sp - 112) by (apply unsigned_lit; lia).
    assert (UP : bv_unsigned (wz p) = p) by (apply unsigned_lit; lia).
    assert (URA : bv_unsigned (wz GzInitPfA.GZI_108) = GzInitPfA.GZI_108) by (apply unsigned_lit; lia).
     
    assert (UNW : exists tr : list Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw m1 L RNG lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC (wz (bv_unsigned sp - 112)) (wz p)
                                        (wz GzInitPfA.GZI_108) tr).
    { exists []. left. rewrite USP, UP, URA.
      split; [lia|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_stop; intros (H1 & _); lia|].
      split; [cbn; lia|]. split; [exact (H_ROW108 L X13) | exact F1]. }
    unfold GzInitPfA.gzi_ms.
    pose proof (HMALLOC (wz GzInitPfA.GZI_108) (wz (bv_unsigned sp - 112)) gp tp t0 t1 t2 (wz p) (wz (p + 44))
                  (wz (2 * gz_want g)) y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) (wz (shadow_of p + 5)) s9 s10 s11
                  t3 t4 t5 t6 F fc L RNG m1 st d LB LBL FK (2 * gz_want g) lo B
                  ltac:(apply unsigned_lit; lia) ltac:(lia) UNW
                  ltac:(rewrite USP, UP; lia) ltac:(rewrite URA; lia) ltac:(rewrite URA; exact RA3) Hpre1) as K.
    unfold ImplA.implMDA in *.
    eapply ITreeAU2.implF_epost_mono; [exact K|]. clear K.
    intros [[r d'] st'] RNG' ms' Q0. cbn [fst snd] in *.
    destruct Q0 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & LBL1 & aa
                    & EMS & CP & BK & LK & MR).
    unfold gziA_Q1. cbn [fst snd].
    exists m1, j. split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FR1|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m2, LBL1, aa.
    split; [exact EMS|]. split; [exact CP|]. split; [exact BK|]. split; [exact LK | exact MR].
  Qed.



   
  Hypothesis L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis L5 : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
  Hypothesis C_APRES : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis C_ABOVE : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis C_HEAP : GzCallA.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_STKSH : @GzCallA.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : forall x, GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA (Z_to_bv 64 RATPA) x -> x < ATOP.
  Hypothesis X_OFFH : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_OFFL : GzCallA.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis ID_EQ : GzCallA.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis F_AHEAP : @GzCallA.GZA_AHEAP_FRAME rc psegsAS AHEAPS.
  Hypothesis F_RAUXV : @GzCallA.GZA_RAUXV_FRAME rc psegsAS rauxv_okA.
  Hypothesis F_SCHED : @GzCallA.GZA_SCHED_FRAME rc psegsAS sched_rep.
  Hypothesis F_RT : @GzCallA.GZA_RT_FRAME rc psegsAS rt_cellsS.
  Hypothesis F_GLOB : @GzCallA.GZA_GLOB_FRAME rc psegsAS glob_shzS.
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallA.GZA_APRES_LIST apresS.
  Hypothesis N_SYS : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis LP_APRES : GzCallA.GZA_LOCPIN_APRES psegsAS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallA.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : @GzCallA.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis FDK : GzStateKeepA.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzStateKeepA.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis W_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
   
  Hypothesis T8 : TMALLOC_DEPTH_A mod 8 = 0.
  Hypothesis E8 : GZERROR_DEPTH_A mod 8 = 0.
  Hypothesis EPOS : 0 < GZERROR_DEPTH_A.
   
  Hypothesis K_SOR : GzErrLitPfA.GZ_STR_OUT_RO_A str_out.
  Hypothesis K_LITSH : forall (m : mem) (a : Z) (s : list Z),
      glob_shzS m -> In (a, s) RoLitSA.gz_ro_lits -> shz psegsAS m a (Z.of_nat (length s) + 1).
   
  Hypothesis K_LITWIN : forall (m : mem) (a : Z) (s : list Z),
      glob_shzS m -> In (a, s) RoLitSA.gz_ro_lits ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m a (Z.of_nat (length s) + 1).
   
  Hypothesis HGZE : @GzErrorCaseStmtSA.gzerr_case_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                      sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out
                      gz_defrep gz_infrep GZERROR_DEPTH_A LOCPS (fun _ err _ _ => err = ZIface.Z_MEM_ERROR).
  

  Hypothesis H_ROW332 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC; GzInitPfA.GZI_332] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).
  Hypothesis HFREE : @GzCloseCalleeSA.free_spec_zSA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                       errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
                       FREE_DEPTH_A.
  Hypothesis H_ROW520 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; GzInitPfA.GZI_520] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).
  Hypothesis F8 : FREE_DEPTH_A mod 8 = 0.
  Hypothesis FPOS : 0 < FREE_DEPTH_A.
  Hypothesis H_ROW476 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; GzInitPfA.GZI_476] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).
  Hypothesis H_ROW492 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; GzInitPfA.GZI_492] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).
  

  Hypothesis A_NONCL : forall (LBs : list ablock) (sp : Z) (X X' : Z -> Prop) (m m' : mem),
    apresS LBs sp X m m' -> (forall a, X a -> X' a \/ ~ aclientS LBs sp a) -> apresS LBs sp X' m m'.
  Hypothesis A_FRESH : forall (L0 L : alayout) (RNG0 RNG : footprint) (s0 s : astateA) (LBs LBs' : list ablock)
      (m0 m : mem) (k : ablk3) (sp a : Z),
    AHEAPS L0 RNG0 s0 LBs m0 -> AHEAPS L RNG s LBs' m -> In (GzCallA.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_block LBs a -> a < sp -> ~ aclientS LBs sp a.
  

  Hypothesis HRTMS : GzMemsetLawA.GZA_RT_MEMSET rt_cellsS.
  Hypothesis M2224 : 2224 <= MEMSET_DEPTH_A.
  Hypothesis HDINITc : @GzDeflInitCallSA.gz_deflateInit2_stmtSA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                         errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
                         gz_defrep DEFL_DEPTH_A.
  Hypothesis D8 : DEFL_DEPTH_A mod 8 = 0.
  Hypothesis DPOS : 0 < DEFL_DEPTH_A.
  Hypothesis GZA_DCFG : forall L RNG s LBs m,
    AHEAPS L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.DeflPremA.dcfg_okA m.
  Hypothesis K_VERSH : forall (m : mem), glob_shzS m -> shz psegsAS m AddrAS.d_gzwrite____str__5 1.

  #[local] Abbreviation whA := (GzWriteSA.gz_whandleA gz_defrep gz_infrep).
  #[local] Abbreviation wpostA :=
    (@GzWriteSA.gz_w_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS DEPTH whA).
  #[local] Abbreviation lpinA := (GzCallA.gz_locale_pinA psegsAS LOCPS).

   
  Lemma gziA_route_null : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state),
    whA m d LBL p g -> gz_size g = 0 -> lpinA m tp ->
    call_preA DEPTH GzWriteSA.GZINIT_TICKS_A L RNG m st d LB LBL FK ra sp tp fc lo B ->
    gziA_Q1 L RNG m d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B p (gz_want g)
      (None, d1) st1 RNG1 ms1 ->
    ImplA.implMDA RNG1
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                      (fun g1 => ZIface.sret (-1, g1))) d1)
      st1 (wpostA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1 st1 RNG1 ms1
      HWH HSZ HLP Hpre HQ1.
    pose proof HWH as (HMD & Hrep & HHV & (WW & HNX) & HHEAP).
    pose proof WW as (WK & WX). pose proof WX as (XA & XB & XC).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
    assert (HB0 : GzStateP.gz_bufs g = false) by (unfold GzStateP.gz_bufs; rewrite HSZ; reflexivity).
    destruct HQ1 as (m1 & j & MU1 & WM1 & MI1 & ST1 & FR1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                     & t3' & t4' & t5' & t6' & m2 & LBL1 & aa & EMS & CP & BK & LK & MR).
    cbn [fst snd] in CP, BK, LK, MR.
    destruct MR as (EA & ELB & ED1). subst aa LBL1.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    unfold GzWriteSA.GZINIT_TICKS_A in X9. unfold GzCallA.GZA_PAGE in P9.
    pose proof (Gz_initKitSA.gziA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A)
      as (DT & DF & DE & DD & DM).
    destruct (Gz_initKitSA.gziA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                GZERROR_DEPTH_A MEMSET_DEPTH_A L1 L3 L4 L6 TPOS GzWriteSA.GZINIT_TICKS_A L RNG m st d LB LBL FK ra sp
                tp fc lo B p g Hpre Hrep HHEAP)
      as (MI & ST & LO112 & LOA & LD & SP16 & S47 & HML & FIMG & FSTK & SB & FPA & BLK & SEP & PB & HB).
    pose proof (@GzDpostSeqA.atop_hmA rc) as HM.
    pose proof gziA_ra108 as (RA0 & RA2 & RA3).
     
    assert (EB1 : DState.d_blocks d1 = DState.d_blocks d) by (rewrite ED1; reflexivity).
    assert (ES32 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite ED1; reflexivity).
    assert (ECF : DState.d_cfg d1 = DState.d_cfg d) by (rewrite ED1; reflexivity).
    assert (ESY : DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d)) by (rewrite ED1; reflexivity).
    assert (EA1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
    { rewrite ED1. cbn [DState.d_alloc_n DState.sd_alloc_n]. rewrite DslBytes.m32_mod.
      apply Z.mod_small. unfold DslBytes.two32. lia. }
    assert (SWd1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))).
    { rewrite ESY. destruct (L1 _ _ _ _ _ _ P6) as (SC & _). exact (W_SYSWF m _ SC). }
    assert (ETK : GzOpenS.GZERROR_TICKS <= 7) by (unfold GzOpenS.GZERROR_TICKS; lia).
     
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK0).
    pose proof Hs as (ks & Hks & Aks & Sks).
    pose proof HHEAP as (HND & HIN & HID).
    assert (INs : In ks LBL).
    { assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
      destruct (HIN _ Hself) as (ks' & Hks' & INs). rewrite Hks in Hks'. injection Hks' as <-. exact INs. }
    destruct (Gz_initKitSA.gziA_lblk AI L RNG (ModelA.psa_m st) LB LBL FK m ks P1 INs) as (INBs & KS1 & KS2 & KS3).
    rewrite Aks in KS1, KS2, KS3.
    assert (Hp0 : 0 < p) by lia.
     
    assert (CHG1 : chg (bv_unsigned sp - 112) (bv_unsigned sp) m m1)
      by exact (Gz_initKitSA.gziA_chg_frame m m1 (bv_unsigned sp - 112) (bv_unsigned sp) ltac:(lia) MU1 WM1).
    assert (CHGL : chg lo (bv_unsigned sp) m m1)
      by exact (Gz_initKitSA.gziA_chg_frame m m1 lo (bv_unsigned sp) ltac:(lia) MU1 WM1).
    assert (FR2 : rw_cells psegsAS m2 (bv_unsigned sp - 112)
                    (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { exact (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
               RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW TMALLOC_DEPTH_A sp tp L RNG RNG1 LB LBL LBL FK
               (fun _ => False) lo B m1 m2 st1 d1 fc (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CP X1
               ltac:(lia) ltac:(lia) ltac:(unfold GzInitPfA.gzi_frame; cbn; lia) (fun a _ HF => HF) FR1). }
    pose proof (stk_of_rw_cells psegsAS m2 (bv_unsigned sp - 112) _ FR2) as S2.
    replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11))) with (bv_unsigned sp) in S2 by (unfold GzInitPfA.gzi_frame; cbn; lia).
    assert (CP1 : call_postA DEPTH sp tp L RNG LB LBL FK (fun _ => False) lo m st1 d1 m2 LBL fc B RNG1).
    { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
               X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
               DEPTH GzWriteSA.GZINIT_TICKS_A TMALLOC_DEPTH_A L RNG m m1 m2 st d LB LBL FK ra sp tp fc fc lo B
               (fun _ => False) (fun _ => False) st1 d1 LBL RNG1 Hpre TPOS ltac:(lia) T8 LO112 CHG1 CP S2
               (fun a H => H) (fun a _ H => H)). }
    pose proof CP1 as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & _).
     
    destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH GzWriteSA.GZINIT_TICKS_A DEPTH GzOpenS.GZERROR_TICKS L RNG RNG1 m st d LB LBL FK
                ra ra sp tp fc lo B (fun _ => False) st1 d1 m2 LBL fc Hpre HLP CP1 (fun a _ H => H)
                ltac:(lia) X3 ES32 ECF ltac:(lia) ltac:(lia))
      as (PRE2 & PIN2).
     
    pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m _ p g Hrep IN0 OUT0 STR0) as POS.
    pose proof (F_AHEAP L RNG (ModelA.psa_m st) _ m m1 lo (bv_unsigned sp) P1 P9 S47 CHGL) as PA1.
    assert (Hrep1 : repA m1 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (GzStateA.gzrepA_stk_chg gz_defrep gz_infrep m m1 _ p g LBL lo (bv_unsigned sp)
                  (GzStateKeepA.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzStateKeepA.gz_infrep_frame_of_keepA gz_infrep FIK)
                  Hrep HHEAP (fun k Hk => HB k (in_or_app _ _ _ (or_intror Hk))) ltac:(lia) (proj1 CHGL) (proj2 CHGL)).
    destruct (Gz_initKitSA.gziA_rep_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA RATPA
                rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP X_OFFH ID_EQ FDK FIK
                TMALLOC_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG RNG1 (ModelA.psa_m st) LB LBL LBL FK
                (fun _ => False) lo m1 m2 st1 d d1 fc B p g PA1 CP X1 BK LK P2 Hrep1 HHEAP POS
                (fun _ _ _ _ _ _ H => H))
      as (Hrep2 & HHEAP2).
    rewrite EB1 in Hrep2, HHEAP2.
    pose proof Hrep2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3
                         & q4 & Hs2 & Hc2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK2).
    destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG RNG1 LB LBL LBL FK (fun _ => False) lo m m2 st1 d1 fc B p
                (gz_self g) CP1 P15 ltac:(lia) ltac:(rewrite EB1; exact Hs2))
      as (FPA2 & FP02).
    pose proof FP02 as (FS1 & FSS1 & RIMG1 & RSH1).
    assert (CIN2 : rw_cells psegsAS m2 (p + 48) [C8 (Z_to_bv 64 ia2)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 9 1 Hc2).
     
    assert (HAM : forall b k, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
                    amem_rng (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k)).
    { intros b k Hb Hk. destruct (HIN b Hb) as (k' & Hk' & INk). rewrite Hk in Hk'. injection Hk' as <-.
      exact (proj2 (proj2 (proj2 (Gz_initKitSA.gziA_lblk AI L RNG (ModelA.psa_m st) LB LBL FK m k P1 INk)))). }
     
    assert (RP108 : ret_pc (Z_to_bv 64 GzInitPfA.GZI_108) = Z_to_bv 64 GzInitPfA.GZI_108)
      by (apply ret_pc_even; [lia | exact RA2]).
    rewrite RP108 in EMS. subst ms1.
    apply gziA_implMDA_prefix.
    apply (Gz_initWalkSA.gziA_p108n RNG1 _ p 0 (bv_unsigned sp) m2 F fc (Z_to_bv 64 ia2) (Z_to_bv 64 GzInitPfA.GZI_108)
             gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s9 s10 s11 t3' t4' t5' t6' RIMG1 Q2 Hp0 BLK2
             FPA2 CIN2 ltac:(lia)).
    intros m3 MU3 WM3 MI3 BLK3 C3. split; [intros _ | intros NE; exfalso; lia].
    apply (GzInitPfA.gzi_p232A RNG1 _ p (bv_unsigned sp) m3); [exact RIMG1|].
    apply ExecF.evtF_done. cbv beta. unfold GzInitPfA.gzi_ms.
     
    assert (Hrep3 : repA m3 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (Gz_initKitSA.gziA_rep_in0 gz_defrep gz_infrep FDK FIK m2 m3 _ p g Hrep2 IN0 OUT0 STR0 HB0 AV0 HAM MU3 WM3
                  C3).
    pose proof CP as ((_ & _ & ST2c & _) & _). rewrite unsigned_lit in ST2c by lia.
    assert (DJ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from [(p + 48, p + 56)] lo (bv_unsigned sp - lo)).
    { cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (ST3s : stk psegsAS m3 lo (bv_unsigned sp)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 48, p + 56)] m2 m3 lo (bv_unsigned sp) Q3 MU3 WM3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (ST3c : stk psegsAS m3 lo (bv_unsigned sp - 112)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 48, p + 56)] m2 m3 lo (bv_unsigned sp - 112) ST2c MU3 WM3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (CP2 : call_postA DEPTH sp tp L RNG1 LB LBL FK (fun a => p + 48 <= a < p + 56) lo m2 st1 d1 m3 LBL fc B RNG1).
    { apply (GzDpostSeqA.gz_call_post_wrA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
               sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
               W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
               DEPTH GzOpenS.GZERROR_TICKS L RNG1 m2 m3 st1 d1 LB LBL FK ra sp tp fc lo B (bv_unsigned sp)
               (fun a => p + 48 <= a < p + 56) [(p + 48, p + 56)] PRE2 ltac:(lia) MU3 WM3); [| exact MI3 | exact ST3s].
      constructor; [| constructor]. cbn [fst snd]. right. split; [| intros a Ha; exact Ha].
      exists ks. split; [exact INBs|]. lia. }
     
    assert (HXL : forall a, GzCallA.gz_locale_fpA LOCPS tp a -> ~ (p + 48 <= a < p + 56)).
    { intros a Hl Ha. apply (X_OFFL L RNG1 _ _ m2 (GzCallA.to_ablockS ks) a Q5 INBs); [| rewrite <- X1; exact Hl].
      destruct ks as [[pk Ak] nk].
      cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *. lia. }
    destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH GzOpenS.GZERROR_TICKS DEPTH GzOpenS.GZERROR_TICKS L RNG1 RNG1 m2 st1 d1 LB LBL FK
                ra ra sp tp fc lo B (fun a => p + 48 <= a < p + 56) st1 d1 m3 LBL fc PRE2 PIN2 CP2 HXL
                ltac:(lia) X3 eq_refl eq_refl ltac:(lia) ltac:(lia))
      as (PRE3 & PIN3).
    pose proof PRE3 as [(R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & GL3 & R13 & R14 & R15 & R16) _].
    assert (RA252 : Z.of_nat 0 <= 0 /\ bv_unsigned (Z_to_bv 64 GzInitPfA.GZI_252) mod 2 = 0).
    { split; [lia|]. rewrite unsigned_lit by (unfold GzInitPfA.GZI_252; lia). unfold GzInitPfA.GZI_252.
      vm_compute. reflexivity. }
    assert (PREe : call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG1 m3 st1 d1 LB LBL FK
                     (Z_to_bv 64 GzInitPfA.GZI_252) (Z_to_bv 64 (bv_unsigned sp - 112)) tp fc lo B)
      by exact (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                  rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH GzOpenS.GZERROR_TICKS
                  GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG1 m3 m3 st1 d1 LB LBL FK ra (Z_to_bv 64 GzInitPfA.GZI_252)
                  sp tp fc lo B PRE3 EPOS ltac:(lia) LO112 ltac:(lia) (proj2 RA252)
                  (Gz_initKitSA.gziA_chg_refl m3 _ _) MI3 ST3c).
     
    assert (HLIT : In (AddrAS.d_gzwrite____str__4, GzWrite_m.MSG_OOM) RoLitSA.gz_ro_lits)
      by (unfold RoLitSA.gz_ro_lits; repeat (first [left; reflexivity | right])).
    assert (HXE : forall x, GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g x -> AddrAS.img_hi <= x).
    { intros x Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL p g x HHEAP2 Hs2 Hx) as (k & INk & Hr & _).
      destruct (Gz_initKitSA.gziA_lblk AI L RNG1 _ LB LBL FK m2 k Q5 INk) as (_ & K1 & _). lia. }
    destruct (GzErrLitPfA.gz_err_lit_branchA sched_fp errno_addrA sys_fpA glob_shzS str_out K_SOR K_LITSH RNG1 m3 aclientS
                (GzCallA.gz_blocksA LB LBL FK) (Z_to_bv 64 (bv_unsigned sp - 112)) tp AddrAS.d_gzwrite____str__4
                GzWrite_m.MSG_OOM (bmapA (DState.d_blocks d) LBL) p g HLIT MI3 GL3 RIMG1 RSH1 HXE)
      as (MC1 & MC2 & MC3 & (slack & MS1 & MS2 & MS3 & MS4 & MS5)).
    assert (UM : bv_unsigned (Z_to_bv 64 AddrAS.d_gzwrite____str__4) = AddrAS.d_gzwrite____str__4)
      by (apply unsigned_lit; lia).
    assert (MATOP : AddrAS.d_gzwrite____str__4 <= ATOP)
      by (unfold HIGHMEM_LO in *; lia).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
     
    pose proof (HGZE (Z_to_bv 64 GzInitPfA.GZI_252) (Z_to_bv 64 (bv_unsigned sp - 112)) gp tp t0' t1' t2'
                  (Z_to_bv 64 p) (Z_to_bv 64 (p + 44)) (Z_to_bv 64 p) (Z_to_bv 64 (-4))
                  (Z_to_bv 64 AddrAS.d_gzwrite____str__4) a3' a4' a5' a6' a7' s2 (Z_to_bv 64 (p + 48)) s4 s5 s6
                  (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of p + 5)) s9 (Z_to_bv 64 (shadow_of p + 6)) s11 t3' t4' t5' t6'
                  F fc L RNG1 m3 st1 d1 LB LBL FK p g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) lo B eq_refl UP Hp0
                  ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_MEM_ERROR; lia)) as KE.
    rewrite EB1 in KE.
    specialize (KE ltac:(cbn [GzErrorCaseStmtSA.gzerr_msg_okA]; rewrite EB1, UM; split; [exact MC1|]; split; [exact MC2|]; split; [exact MATOP|];
                         split; [exact MC3|]; exists slack; split; [exact MS1|]; split; [exact MS2|];
                         split; [exact MS3|];
                         split; [unfold GzOpenSA.gz_msg_roA; split; apply Z.leb_le; vm_compute; reflexivity|];
                         split; [exact (K_LITWIN m3 _ _ GL3 HLIT)|]; split; [exact MS4 | exact MS5])
                   XC Hrep3 HHEAP2 PIN3 PREe).
     
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) (gz_blks g) XA
                  (Permutation_refl _)) as RL3.
    specialize (RL3 ltac:(intros s Es b; injection Es as <-; apply GzWriteRunPf.req_okT_of_bool;
                          unfold gz_msg_size; unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in XC;
                          assert (MLEN : Z.of_nat (length GzWrite_m.MSG_OOM) <= 40)
                            by (vm_compute; intros HC; discriminate HC);
                          apply andb_true_intro; split; apply Z.leb_le; lia)).
    destruct (RL3 (ZHooksS.gs0 d1) SWd1) as (a3g & gh3 & es3 & E3 & LG3 & SC3x & CF3x & EV3 & TK3 & NT3 & _ & _ & SW3
                                             & HR3).
    destruct gh3 as [t3g sc3 cf3 sy3 er3 lg3]. cbn in SC3x, CF3x. subst sc3 cf3.
    refine (ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG1 gzst (Z * gzst) ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
              (fun a _ => ZIface.sret (-1, a)) d1 a3g t3g sy3 er3 lg3 (-1, a3g) t3g sy3 er3 [] st1 _ _ _ E3
              (fun l => eq_refl) KE _).
     
    intros d3 st3 RNG3 ms3 (F' & fc' & FREG & (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e
                                                & t3e & t4e & t5e & t6e & m4 & LBL3 & EMS4 & CPe & BKe & LKe & REP4
                                                & HEAP4 & LKP4)).
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG3 _ ZHooksD.G0 _ (-1, a3g) d3 st3);
      [reflexivity|].
    assert (RP252 : ret_pc (Z_to_bv 64 GzInitPfA.GZI_252) = Z_to_bv 64 GzInitPfA.GZI_252)
      by (apply ret_pc_even; unfold GzInitPfA.GZI_252; [split|]; vm_compute; first [discriminate | reflexivity]).
    rewrite RP252 in EMS4. subst ms3.
     
    pose proof CPe as ((_ & MI4 & ST4c & _) & _). rewrite unsigned_lit in ST4c by lia.
    assert (FR3 : rw_cells psegsAS m3 (bv_unsigned sp - 112)
                    (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ FR2 MU3 WM3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (XFR : forall a, bv_unsigned sp - 112 <= a < bv_unsigned sp ->
                    ~ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a Ha Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL p g a HHEAP2 Hs2 Hx) as (k & INk & Hr & _).
      destruct (Gz_initKitSA.gziA_lblk AI L RNG1 _ LB LBL FK m2 k Q5 INk) as (_ & _ & K2 & _). lia. }
    assert (FR4 : rw_cells psegsAS m4 (bv_unsigned sp - 112)
                    (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { exact (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
               RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW GZERROR_DEPTH_A sp tp L RNG1 RNG3 LB LBL LBL3
               FK (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g) lo B m3 m4 st3 d3 fc'
               (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPe X1 ltac:(lia) ltac:(lia)
               ltac:(unfold GzInitPfA.gzi_frame; cbn; lia) XFR FR3). }
    pose proof (stk_of_rw_cells psegsAS m4 (bv_unsigned sp - 112) _ FR4) as S4.
    replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11))) with (bv_unsigned sp) in S4 by (unfold GzInitPfA.gzi_frame; cbn; lia).
    assert (STKA : amem_rng (bv_unsigned sp - DEPTH) DEPTH) by (unfold amem_rng; right; lia).
    assert (XSH : forall a, bv_unsigned sp - DEPTH <= a < bv_unsigned sp ->
                    ~ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g (shadow_of a)).
    { intros a Ha Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL p g _ HHEAP2 Hs2 Hx) as (k & INk & Hr & _).
      destruct (Gz_initKitSA.gziA_lblk AI L RNG1 _ LB LBL FK m2 k Q5 INk) as (_ & _ & _ & K3).
      exact (shadow_apart _ _ _ _ a STKA K3 ltac:(lia) Hr). }
    assert (CP4 : call_postA DEPTH sp tp L RNG1 LB LBL FK (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g)
                    lo m3 st3 d3 m4 LBL3 fc' B RNG3).
    { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
               X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
               DEPTH GzOpenS.GZERROR_TICKS GZERROR_DEPTH_A L RNG1 m3 m3 m4 st1 d1 LB LBL FK ra sp tp fc fc' lo B
               _ _ st3 d3 LBL3 RNG3 PRE3 EPOS ltac:(lia) E8 LO112 (Gz_initKitSA.gziA_chg_refl m3 _ _) CPe S4
               (fun a H => H) XSH). }
    destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG1 RNG3 LB LBL LBL3 FK _ lo m3 m4 st3 d3 fc' B p (gz_self a3g)
                CP4 FP02 ltac:(lia) ltac:(destruct REP4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                            & _ & _ & HsE & _); exact HsE))
      as (FPA4 & FP04).
    pose proof FP04 as (FS4 & _ & RIMG4 & _).
    apply (GzInitPfA.gzi_p252A RNG3 _ p (bv_unsigned sp) m4 F' fc'); [exact RIMG4|].
    apply (GzInitPfA.gzi_epiA RNG3 _ p (bv_unsigned sp) lo m4 F' fc' j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [exact RIMG4 | exact (ExecF.rng_sub RNG3 lo _ (bv_unsigned sp - 112) 112 FS4 ltac:(lia) ltac:(lia))
      | exact MI4 | exact ST4c | lia | lia | exact FR4 |].
    intros ST4. apply ExecF.evtF_done. cbv beta.
     
    unfold GzWriteSA.gz_w_postA.
    exists t0e, t1e, t2e, a1e, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, F', fc', m4, LBL3.
    split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
    split.
    { pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG1 LB LBL LBL
                    LBL FK _ _ lo B m m2 m3 st1 st1 d1 d1 fc fc CP1 CP2) as CP12.
      pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG3 LB LBL LBL
                    LBL3 FK _ _ lo B m m3 m4 st1 st3 d1 d3 fc fc' CP12 CP4) as CP124.
      eapply (Gz_initKitSA.gziA_post_weaken AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS A_MONO); [exact CP124 |].
      intros a [[[] | Ha] | Hx]; [left; lia|].
      destruct (Gz_initKitSA.gziA_errx_blk _ LBL p g a HHEAP2 Hs2 Hx) as (k & INk & Hr & [HcE | (b & Ho & Hb)]); [left; lia|].
      right. exists b, k. split; [change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho|].
      split; [| split; [exact Hb | exact Hr]].
      intros E. subst b. rewrite Hks in Hb. injection Hb as <-.
      pose proof (Hap (gz_self g) ks Ho Hks) as AP. clear - AP Aks Sks; lia. }
    split.
    { intros x e Hx. rewrite <- EB1 in Hx. destruct (BKe x e Hx) as [H | H]; [left; exact H | right].
      intros k Hk Hid a Ha. specialize (H k Hk Hid a Ha). try rewrite EB1 in H.
      destruct (Gz_initKitSA.gziA_errx_blk _ LBL p g a HHEAP2 Hs2 H) as (k' & INk & Hr & [HcE | (b & Ho & Hb)]); [left; lia|].
      right. exists b, k'. split; [change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho|].
      split; [| split; [exact Hb | exact Hr]].
      intros E. subst b. rewrite Hks in Hb. injection Hb as <-.
      pose proof (Hap (gz_self g) ks Ho Hks) as AP. clear - AP Aks Sks; lia. }
    split.
    { intros x e k H1 H2 H3. rewrite <- EB1 in H1, H3. exact (LKe x e k H1 H2 H3). }
    destruct HR3 as (_ & alloc & EA3).
    pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc WW) as W3.
    rewrite <- EA3 in W3. pose proof W3 as ((MD3 & _) & _).
    split; [exact MD3|]. split; [exact REP4|]. split; [rewrite EA3; exact HHV|].
    split; [| exact HEAP4]. split; [exact W3|].
    intros HS3. exfalso. apply HS3. rewrite EA3. exact HSZ.
  Qed.


  

  Lemma gziA_route_dir : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state) (bi : N) (fi : Z -> Z),
    whA m d LBL p g -> gz_size g = 0 -> gz_direct g <> 0 -> lpinA m tp ->
    call_preA DEPTH GzWriteSA.GZINIT_TICKS_A L RNG m st d LB LBL FK ra sp tp fc lo B ->
    gziA_Q1 L RNG m d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B p (gz_want g)
      (Some (bi, fi), d1) st1 RNG1 ms1 ->
    ImplA.implMDA RNG1
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun _ => ZIface.sret (0, gz_set_size (gz_want g)
                                     (gz_set_next_in (GpAt 0)
                                        (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * gz_want g))) g)))) d1)
      st1 (wpostA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1 st1 RNG1 ms1 bi fi
      HWH HSZ HD0 HLP Hpre HQ1.
    pose proof HWH as (HMD & Hrep & HHV & (WW & HNX) & HHEAP).
    pose proof WW as (WK & WX).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
    assert (DIR1 : gz_direct g = 1) by (destruct WDR as [E | E]; [contradiction | exact E]).
    destruct HQ1 as (m1 & j & MU1 & WM1 & MI1 & ST1 & FR1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                     & t3' & t4' & t5' & t6' & m2 & LBL1 & aa & EMS & CP & BK & LK & MR).
    cbn [fst snd] in CP, BK, LK, MR.
    destruct MR as (Ebi & Efi & AA0 & AA8 & k & junk & ELB & EKA & EKS & ED1 & CBK2 & SHK2). subst LBL1.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    unfold GzWriteSA.GZINIT_TICKS_A in X9. unfold GzCallA.GZA_PAGE in P9.
    pose proof (Gz_initKitSA.gziA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A)
      as (DT & DF & DE & DD & DM).
    destruct (Gz_initKitSA.gziA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                GZERROR_DEPTH_A MEMSET_DEPTH_A L1 L3 L4 L6 TPOS GzWriteSA.GZINIT_TICKS_A L RNG m st d LB LBL FK ra sp
                tp fc lo B p g Hpre Hrep HHEAP)
      as (MI & ST & LO112 & LOA & LD & SP16 & S47 & HML & FIMG & FSTK & SB & FPA & BLK & SEP & PB & HB).
    pose proof (@ATOP_hi rc) as AHI.
    assert (E47 : 2 ^ 47 = 140737488355328) by reflexivity.
    assert (E64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
    pose proof gziA_ra108 as (RA0 & RA2 & RA3).
     
    assert (EB1 : DState.d_blocks d1 = (bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d)
      by (rewrite ED1; reflexivity).
    assert (ES32 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite ED1; reflexivity).
    assert (ECF : DState.d_cfg d1 = DState.d_cfg d) by (rewrite ED1; reflexivity).
    assert (EA1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
    { rewrite ED1. cbn [DState.d_alloc_n DState.sd_alloc_n]. rewrite DslBytes.m32_mod.
      apply Z.mod_small. unfold DslBytes.two32. lia. }
    assert (FRB : ~ In bi (map fst (DState.d_blocks d))).
    { intros Hin. apply in_map_iff in Hin as (x & Ex & Hx). pose proof X11 as (FA & _).
      rewrite Forall_forall in FA. specialize (FA x Hx). rewrite Ex, Ebi in FA. rewrite Z2N.id in FA by lia. lia. }
     
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK0).
    pose proof Hs as (ks & Hks & Aks & Sks).
    pose proof HHEAP as (HND & HIN & HID).
    assert (INs : In ks LBL).
    { assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
      destruct (HIN _ Hself) as (ks' & Hks' & INs). rewrite Hks in Hks'. injection Hks' as <-. exact INs. }
    destruct (Gz_initKitSA.gziA_lblk AI L RNG (ModelA.psa_m st) LB LBL FK m ks P1 INs) as (INBs & KS1 & KS2 & KS3).
    rewrite Aks in KS1, KS2, KS3.
    assert (Hp0 : 0 < p) by lia.
     
    assert (CHG1 : chg (bv_unsigned sp - 112) (bv_unsigned sp) m m1)
      by exact (Gz_initKitSA.gziA_chg_frame m m1 (bv_unsigned sp - 112) (bv_unsigned sp) ltac:(lia) MU1 WM1).
    assert (CHGL : chg lo (bv_unsigned sp) m m1)
      by exact (Gz_initKitSA.gziA_chg_frame m m1 lo (bv_unsigned sp) ltac:(lia) MU1 WM1).
    assert (FR2 : rw_cells psegsAS m2 (bv_unsigned sp - 112)
                    (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { exact (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
               RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW TMALLOC_DEPTH_A sp tp L RNG RNG1 LB LBL
               (k :: LBL) FK (fun _ => False) lo B m1 m2 st1 d1 fc
               (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CP X1
               ltac:(lia) ltac:(lia) ltac:(unfold GzInitPfA.gzi_frame; cbn; lia) (fun a _ HF => HF) FR1). }
    pose proof (stk_of_rw_cells psegsAS m2 (bv_unsigned sp - 112) _ FR2) as S2.
    replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11))) with (bv_unsigned sp) in S2 by (unfold GzInitPfA.gzi_frame; cbn; lia).
    assert (CP1 : call_postA DEPTH sp tp L RNG LB LBL FK (fun _ => False) lo m st1 d1 m2 (k :: LBL) fc B RNG1).
    { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
               X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
               DEPTH GzWriteSA.GZINIT_TICKS_A TMALLOC_DEPTH_A L RNG m m1 m2 st d LB LBL FK ra sp tp fc fc lo B
               (fun _ => False) (fun _ => False) st1 d1 (k :: LBL) RNG1 Hpre TPOS ltac:(lia) T8 LO112 CHG1 CP S2
               (fun a H => H) (fun a _ H => H)). }
    pose proof CP1 as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & _).
     
    destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH GzWriteSA.GZINIT_TICKS_A DEPTH 0 L RNG RNG1 m st d LB LBL FK
                ra ra sp tp fc lo B (fun _ => False) st1 d1 m2 (k :: LBL) fc Hpre HLP CP1 (fun a _ H => H)
                ltac:(lia) X3 ES32 ECF ltac:(lia) ltac:(lia))
      as (PRE2 & PIN2).
     
    destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k ks Q5 INs) as (IDK & KAP0 & KB0 & KB1).
    rewrite EKA, EKS, Aks in KAP0. rewrite EKA in KB0. rewrite EKA, EKS in KB1.
    assert (KAP : aa + 2 * gz_want g <= p \/ p + 248 <= aa) by (clear - KAP0 Sks; lia).
     
    pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m _ p g Hrep IN0 OUT0 STR0) as POS.
    pose proof (F_AHEAP L RNG (ModelA.psa_m st) _ m m1 lo (bv_unsigned sp) P1 P9 S47 CHGL) as PA1.
    assert (Hrep1 : repA m1 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (GzStateA.gzrepA_stk_chg gz_defrep gz_infrep m m1 _ p g LBL lo (bv_unsigned sp)
                  (GzStateKeepA.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzStateKeepA.gz_infrep_frame_of_keepA gz_infrep FIK)
                  Hrep HHEAP (fun k0 Hk => HB k0 (in_or_app _ _ _ (or_intror Hk))) ltac:(lia) (proj1 CHGL) (proj2 CHGL)).
    destruct (Gz_initKitSA.gziA_rep_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA RATPA
                rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP X_OFFH ID_EQ FDK FIK
                TMALLOC_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG RNG1 (ModelA.psa_m st) LB LBL (k :: LBL) FK
                (fun _ => False) lo m1 m2 st1 d d1 fc B p g PA1 CP X1 BK LK P2 Hrep1 HHEAP POS
                (fun _ _ _ _ _ _ H => H))
      as (Hrep2 & HHEAP2).
    rewrite EB1 in Hrep2, HHEAP2.
    pose proof Hrep2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3
                         & q4 & Hs2 & Hc2 & HQ1 & HQ2 & HQ3 & HQ4 & Hrg2 & Hrest2 & Hbf2 & Hmd2 & Hap2 & BLK2).
    destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG RNG1 LB LBL (k :: LBL) FK (fun _ => False) lo m m2 st1 d1 fc B
                p (gz_self g) CP1 P15 ltac:(lia) ltac:(rewrite EB1; exact Hs2))
      as (FPA2 & FP02).
    pose proof FP02 as (FS1 & FSS1 & RIMG1 & RSH1).
     
    assert (HAM : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k0 ->
                    amem_rng (LibBlkMapA.ab3_addr k0) (LibBlkMapA.ab3_size k0)).
    { intros b k0 Hb Hk. destruct (HIN b Hb) as (k' & Hk' & INk). rewrite Hk in Hk'. injection Hk' as <-.
      exact (proj2 (proj2 (proj2 (Gz_initKitSA.gziA_lblk AI L RNG (ModelA.psa_m st) LB LBL FK m k0 P1 INk)))). }
    assert (NBI : forall b, In b (gz_blks g) -> b <> bi).
    { intros b Hb ->. destruct (HIN bi Hb) as (k0 & Hk0 & _). exact (FRB (Gz_initKitSA.gziA_bmap_in _ _ _ _ Hk0)). }
    assert (AMB2 : forall b k0, In b (gz_blks g) ->
                     bmapA ((bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL) b = Some k0 ->
                     amem_rng (LibBlkMapA.ab3_addr k0) (LibBlkMapA.ab3_size k0)).
    { intros b k0 Hb Hk0. rewrite Gz_initKitSA.gziA_bmap_old in Hk0 by exact (NBI b Hb). exact (HAM b k0 Hb Hk0). }
    pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m2 _ p g Hrep2 IN0 OUT0 STR0) as POS2.
     
    assert (CIN2 : rw_cells psegsAS m2 (p + 48) [C8 (Z_to_bv 64 ia2)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 9 1 Hc2).
    assert (CDI2 : rw_cells psegsAS m2 (p + 64) [C4 (Z_to_bv 64 (gz_direct g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 11 1 Hc2).
    assert (CWT2 : rw_cells psegsAS m2 (p + 44) [C4 (Z_to_bv 64 (gz_want g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 8 1 Hc2).
    assert (CSZ2 : exists sz0, rw_cells psegsAS m2 (p + 40) [C4 sz0])
      by (eexists; exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 7 1 Hc2)).
    destruct CSZ2 as (sz0 & CSZ2).
    assert (CNI2 : exists ni0, rw_cells psegsAS m2 (p + 136) [C8 ni0])
      by (eexists; exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 26 1 Hc2)).
    destruct CNI2 as (ni0 & CNI2).
     
    assert (RP108 : ret_pc (Z_to_bv 64 GzInitPfA.GZI_108) = Z_to_bv 64 GzInitPfA.GZI_108)
      by (apply ret_pc_even; [lia | exact RA2]).
    rewrite RP108 in EMS. subst ms1.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _
             (0, gz_set_size (gz_want g) (gz_set_next_in (GpAt 0)
                   (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * gz_want g))) g))) d1 st1);
      [reflexivity|].
     
    apply (Gz_initWalkSA.gziA_p108n RNG1 _ p aa (bv_unsigned sp) m2 F fc (Z_to_bv 64 ia2) (Z_to_bv 64 GzInitPfA.GZI_108)
             gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s9 s10 s11 t3' t4' t5' t6' RIMG1 Q2 Hp0 BLK2
             FPA2 CIN2 ltac:(lia)).
    intros m3 MU3 WM3 MI3 BLK3 C3. split; [intros E; exfalso; lia | intros _].
    assert (CDI3 : rw_cells psegsAS m3 (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ CDI2 MU3 WM3). cbn. repeat split; lia. }
    assert (CWT3 : rw_cells psegsAS m3 (p + 44) [C4 (Z_to_bv 64 (gz_want g))]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ CWT2 MU3 WM3). cbn. repeat split; lia. }
    assert (CSZ3 : rw_cells psegsAS m3 (p + 40) [C4 sz0]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ CSZ2 MU3 WM3). cbn. repeat split; lia. }
    assert (CNI3 : rw_cells psegsAS m3 (p + 136) [C8 ni0]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ CNI2 MU3 WM3). cbn. repeat split; lia. }
    apply (GzInitPfA.gzi_p136A RNG1 _ p (gz_direct g) (bv_unsigned sp) m3);
      [exact RIMG1 | exact Hp0 | exact BLK3 | exact FPA2 | exact CDI3 | lia | intros E; exfalso; lia |].
    intros _ y10.
    apply (Gz_initWalkSA.gziA_p168n RNG1 _ p (gz_want g) (bv_unsigned sp) m3 F fc ni0 sz0);
      [exact RIMG1 | exact MI3 | exact Hp0 | exact BLK3 | exact FPA2 | exact CNI3 | exact CWT3 | lia | exact CSZ3 |].
    intros m4 MU4 WM4 MI4 BLK4 C136 CWT4 C40.
     
    assert (MU24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 48, p + 56); (p + 136, p + 144); (p + 40, p + 44)] m2 m4).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_trans [(p + 48, p + 56); (p + 136, p + 144); (p + 40, p + 44)] m2 m3 m4).
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken [(p + 48, p + 56)] _ m2 m3); [| exact MU3].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.sub_fp. intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx |- *. clear - Hx. tauto.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken [(p + 136, p + 144); (p + 40, p + 44)] _ m3 m4); [| exact MU4].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.sub_fp. intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx |- *. clear - Hx. tauto. }
    assert (WM24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m2 m4) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_trans psegsAS m2 m3 m4 WM3 WM4).
    assert (C48 : rw_cells psegsAS m4 (p + 48) [C8 (Z_to_bv 64 aa)]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 136, p + 144); (p + 40, p + 44)] m3 m4 _ _ C3 MU4 WM4).
      cbn. repeat split; lia. }
    assert (CS : Z.of_nat (cells_size [CB (Z.to_nat (2 * gz_want g)) junk]) = 2 * gz_want g)
      by (first [cbn [cells_size csize]; lia | cbn; lia | simpl; lia]).
    assert (CBK4 : rw_cells psegsAS m4 aa [CB (Z.to_nat (2 * gz_want g)) junk]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS _ m2 m4 _ _ CBK2 MU24 WM24). rewrite CS.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; lia. }
    assert (SHE : forall x, aa <= x < aa + 2 * gz_want g -> m4 (wa (shadow_of x)) = m2 (wa (shadow_of x))).
    { intros x Hx. pose proof SHK2 as (_ & AMN). pose proof BLK2 as (_ & _ & RVp). apply MU24.
      assert (BX : 0 <= shadow_of x < 2 ^ 64).
      { clear - AMN Hx. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. assert (E47' : 2 ^ 47 = 140737488355328) by reflexivity.
        assert (E64' : 2 ^ 64 = 18446744073709551616) by reflexivity. Z.div_mod_to_equations. lia. }
      rewrite wa_unsigned by lia.
      apply (Gz_initKitSA.gziA_outside_of (fun y => p <= y < p + 248) _ _).
      - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros y Hy; lia.
      - intros HH. apply (shadow_apart aa (2 * gz_want g) p 248 x AMN RVp Hx). lia. }
    assert (SHK4 : GzStateA.blk_shA m4 aa (2 * gz_want g))
      by exact (GzStateA.blk_shA_agree m2 m4 aa (2 * gz_want g) ltac:(lia) SHK2 (SHE aa ltac:(lia)) SHE).
    assert (AG : forall a, p <= a < p + 248 -> ~ (p + 40 <= a < p + 44) -> ~ (p + 48 <= a < p + 56) ->
                   ~ (p + 136 <= a < p + 144) -> m4 (wa a) = m2 (wa a)).
    { intros a Ha N1 N2 N3. apply MU24. rewrite wa_unsigned by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside].
      clear - N1 N2 N3. tauto. }
    assert (WIN : Forall (fun iv => forall x, fst iv <= x < snd iv -> GzStateP.gz_state_w p x)
                    [(p + 48, p + 56); (p + 136, p + 144); (p + 40, p + 44)]).
    { repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros x Hx; unfold GzStateP.gz_state_w; lia. }
    assert (STW : GzStateRebuildA.gz_stw_keepA (bmapA ((bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL))
                    p g m2 m4)
      by exact (Gz_initKitSA.gziA_stw_keep_store gz_defrep gz_infrep m2 m4 _ p g _ Hrep2 AMB2 POS2 MU24 WIN).
    assert (REST4 : GzStateA.gzrestA gz_defrep gz_infrep m4
                      (bmapA ((bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL)) p g pa2 ma2 ia2 oa2)
      by exact (GzStateRebuildA.gzrestA_munch_fp_L gz_defrep gz_infrep m2 m4 _ _ p g pa2 ma2 ia2 oa2
                  (GzStateKeepA.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzStateKeepA.gz_infrep_frame_of_keepA gz_infrep FIK)
                  Hrest2 Hap2 WM24 (fun _ _ => eq_refl) STW).
     
    pose proof CP as ((_ & _ & ST2c & _) & _). rewrite unsigned_lit in ST2c by lia.
    assert (ST4c : stk psegsAS m4 lo (bv_unsigned sp - 112)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS _ m2 m4 lo (bv_unsigned sp - 112) ST2c MU24 WM24).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat (split; [right; lia |]). exact I. }
    assert (ST4s : stk psegsAS m4 lo (bv_unsigned sp)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS _ m2 m4 lo (bv_unsigned sp) Q3 MU24 WM24).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat (split; [right; lia |]). exact I. }
    assert (FR4 : rw_cells psegsAS m4 (bv_unsigned sp - 112)
                    (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS _ m2 m4 _ _ FR2 MU24 WM24).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat (split; [right; lia |]). exact I. }
     
    assert (INB2 : In (GzCallA.to_ablockS ks) (GzCallA.gz_blocksA LB (k :: LBL) FK)).
    { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. right. exact INs. }
    assert (CP2 : call_postA DEPTH sp tp L RNG1 LB (k :: LBL) FK
                    (fun a => (p + 48 <= a < p + 56) \/ (p + 136 <= a < p + 144) \/ (p + 40 <= a < p + 44))
                    lo m2 st1 d1 m4 (k :: LBL) fc B RNG1).
    { apply (GzDpostSeqA.gz_call_post_wrA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
               sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
               W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
               DEPTH 0 L RNG1 m2 m4 st1 d1 LB (k :: LBL) FK ra sp tp fc lo B (bv_unsigned sp)
               _ [(p + 48, p + 56); (p + 136, p + 144); (p + 40, p + 44)] PRE2 ltac:(lia) MU24 WM24);
        [| exact MI4 | exact ST4s].
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right;
        (split; [exists ks; split; [exact INB2 | lia] | intros a Ha; lia]). }
     
    apply (GzInitPfA.gzi_epiA RNG1 _ p (bv_unsigned sp) lo m4 F fc j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [exact RIMG1 | exact (ExecF.rng_sub RNG1 lo _ (bv_unsigned sp - 112) 112 FS1 ltac:(lia) ltac:(lia))
      | exact MI4 | exact ST4c | lia | lia | exact FR4 |].
    intros ST4. apply ExecF.evtF_done. cbv beta.
     
    unfold GzWriteSA.gz_w_postA.
    do 18 eexists.
    split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
    split.
    { pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG1 LB LBL
                    (k :: LBL) (k :: LBL) FK _ _ lo B m m2 m4 st1 st1 d1 d1 fc fc CP1 CP2) as CP12.
      eapply (Gz_initKitSA.gziA_post_weaken AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS A_MONO); [exact CP12 |].
      intros a [[] | Ha]. left. lia. }
    split.
    { intros x e Hx. destruct (BK x e Hx) as [H | H]; [left; exact H | right].
      intros k0 Hk0 Hid a Ha. exfalso. exact (H k0 Hk0 Hid a Ha). }
    split; [exact LK|].
    exact (Gz_initKitSA.gziA_whandle_dir gz_defrep gz_infrep m2 m4 d d1 LBL k p aa (gz_want g) g bi fi junk
             pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4
             eq_refl HMD HHV WW HSZ HD0 HHEAP Hs HQ1 HQ2 HQ3 HQ4 Hrg REST4 Hap Hc2 WM24 AG C40 C48 C136 CBK4 SHK4 BLK4
             EB1 FRB IDK EKA EKS KAP).
  Qed.

  

  Lemma H_DIR0 : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state) (bi : N) (fi : Z -> Z),
    whA m d LBL p g -> gz_size g = 0 -> gz_direct g = 0 -> lpinA m tp ->
    call_preA DEPTH GzWriteSA.GZINIT_TICKS_A L RNG m st d LB LBL FK ra sp tp fc lo B ->
    gziA_Q1 L RNG m d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B p (gz_want g)
      (Some (bi, fi), d1) st1 RNG1 ms1 ->
    ImplA.implMDA RNG1
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk : ZHooksS.gzhooks ZHooksS.zgS =>
            ZIface.sbind (ZHooksS.gh_malloc hk (gz_want g))
              (fun ro : option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z)) =>
                 match ro with
                 | Some (bo, fo) =>
                     ZIface.sbind
                       (Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                          {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                          (gz_level g) 8 31 8 (gz_strategy g))
                       (fun rd : option DeflateState.deflate_state * ZIface.ZRet =>
                          match rd with
                          | (Some ds, zr) =>
                              if ZIface.zr_rc zr =? ZIface.Z_OK
                              then
                                ZIface.sret
                                  (0, gz_set_next 0
                                        (gz_set_next_out (GpBuf 0)
                                           (gz_set_avail_out (gz_want g)
                                              (gz_set_size (gz_want g)
                                                 (gz_set_next_in (GpAt 0)
                                                    (gz_set_strm (GzDef (ZIface.zr_strm zr) ds)
                                                       (gz_set_out (Some (bo, GzWrite_m.fresh_bytes fo (gz_want g)))
                                                          (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * gz_want g)))
                                                             g))))))))
                              else
                                ZIface.sbind (ZHooksS.gh_free hk bo)
                                  (fun _ : unit =>
                                     ZIface.sbind (ZHooksS.gh_free hk bi)
                                       (fun _ : unit =>
                                          ZIface.sbind
                                            (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                                            (fun g1 : gzst => ZIface.sret (-1, g1))))
                          | (None, _) =>
                              ZIface.sbind (ZHooksS.gh_free hk bo)
                                (fun _ : unit =>
                                   ZIface.sbind (ZHooksS.gh_free hk bi)
                                     (fun _ : unit =>
                                        ZIface.sbind
                                          (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                                          (fun g1 : gzst => ZIface.sret (-1, g1))))
                          end)
                 | None =>
                     ZIface.sbind (ZHooksS.gh_free hk bi)
                       (fun _ : unit =>
                          ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                            (fun g1 : gzst => ZIface.sret (-1, g1)))
                 end)) d1)
      st1 (wpostA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1 st1 RNG1 ms1 bi fi
      HWH HSZ HD0 HLP Hpre HQ1.
    unfold gziA_Q1 in HQ1. cbn [fst snd] in HQ1.
    destruct HQ1 as (m1 & j & MU1 & WM1 & MI1 & ST1 & FR1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                     & t3' & t4' & t5' & t6' & m2 & LBL1 & aa & -> & CP & BK & LK & MR).
    eapply Gz_initDir0SA.gziA_dir0; eassumption.
  Qed.

  

  Theorem gziA_top :
    @GzWriteSA.gz_init_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep DEFL_DEPTH_A
      TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A.
  Proof.
    unfold GzWriteSA.gz_init_stmtA.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L RNG st d
      LB LBL FK p g lo B Ha0 HWH HSZ HAREQ HLP Hpre.
    pose proof HWH as HWH0.
    destruct HWH as (HMD & Hrep & HHV & (WW & HNX) & HHEAP).
    pose proof WW as (WK & WX).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    assert (SWd : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct (L1 _ _ _ _ _ _ P6) as (SC & _). exact (W_SYSWF m _ SC). }
     
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK0).
    pose proof Hs as (ks & Hks & Aks & Sks).
    pose proof HHEAP as (HND & HIN & HID).
    assert (INs : In ks LBL).
    { assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
      destruct (HIN _ Hself) as (ks' & Hks' & INs). rewrite Hks in Hks'. injection Hks' as <-. exact INs. }
    destruct (Gz_initKitSA.gziA_lblk AI L RNG (ModelA.psa_m st) LB LBL FK m ks P1 INs) as (_ & KS1 & _ & _).
    rewrite Aks in KS1.
    assert (Hp0 : 0 < p) by lia.
    unfold GzWriteSA.gz_init_zA, GzWrite_m.gz_init_m. cbv zeta.
    rewrite (GzWriteRunPf.land_2want (gz_want g)), (GzWriteRunPf.land_want (gz_want g)) by lia.
    refine (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG (option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z))) (Z * gzst)
              ZHooksD.G0 (fun hk => ZHooksS.gh_malloc hk (2 * gz_want g)) _ d 1 1 6 6 (gz_blks g)
              (fun ri kept => match ri with None => kept = gz_blks g | Some (bi, _) => kept = gz_blks g ++ [bi] end)
              (fun ri => match ri with None => gz_blks g | Some (bi, _) => gz_blks g ++ [bi] end)
              (fun _ => GzWriteRun.wrel g) st
              (gziA_Q1 L RNG m d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B p (gz_want g))
              _ _ SWd _ _ _ _ _).
    -  
      apply GzRunFacts.gz_runL_malloc; [intros b; apply GzWriteRunPf.req_okT_of_bool; apply andb_true_intro;
        split; apply Z.leb_le; lia | reflexivity | intros t; reflexivity].
    -  
      destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0). pose proof WX as (XA & XB & XC).
      intros [[bi fi]|] kept HK; cbv beta iota.
      2: { apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_refl]. }
      destruct (gz_direct g =? 0) eqn:D0; cbn [negb].
      2: {
        apply Z.eqb_neq in D0. apply GzRunFacts.gz_runL_ret; [lia | lia |].
        unfold GzWriteRun.wrel. cbn [snd].
        split; [|split; [| split; [reflexivity | intros ES; change (gz_s32 (gz_err g)); exact ES]]].
        - split; [|split].
          + unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
            split; [exact WMD|]. split; [lia|]. split; [lia|]. split; [exact WDR|]. split; [exact WSK|].
            split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
            split; [intros H; lia|]. intros _. split; [reflexivity|].
            split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                    split; [apply GzWriteRunPf.zlen_fresh; lia | apply GzWriteRunPf.byte_list_fresh]|].
            split; [left; split; [exact AV0 | left; reflexivity]|].
            split; [intros _; split; [exact OUT0 | exact STR0]|]. intros H; lia.
          + exact XA.
          + split; [cbn; rewrite STR0; intros z ds H; discriminate H | exact XC].
        - eapply Permutation_trans; [| apply Permutation_refl].
          exact (GzWriteRunPf.blks_set_in g bi _ IN0). }
      apply Z.eqb_eq in D0.
      eapply (GzWriteRunPf.gz_runL_bindN 1 1 5 5)
        with (R1 := fun ro kept => match ro with None => kept = gz_blks g ++ [bi]
                                    | Some (bo, _) => kept = (gz_blks g ++ [bi]) ++ [bo] end); [lia | lia | lia | |].
      { apply GzRunFacts.gz_runL_malloc; [intros b; apply GzWriteRunPf.req_okT_of_bool; apply andb_true_intro;
          split; apply Z.leb_le; lia | reflexivity | intros t; reflexivity]. }
      intros [[bo fo]|] kept2 HK2; subst kept2.
      2: {
        eapply (GzWriteRunPf.gz_runL_bindN 0 0 5 5) with (R1 := fun _ kept => Permutation kept (gz_blks g));
          [lia | lia | lia | |].
        - eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k Pk; exact Pk].
        - intros [] kept3 Pk. apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact Pk]. }
      eapply (GzWriteRunPf.gz_runL_bindN 5 5 0 0);
        [lia | lia | lia | apply GzWriteRunPf.gz_runL_wit_t, GzWriteRunPf.dinit14_runL |].
      intros [od zr] kept4 (DRL & gh0 & gh1 & EQI). unfold GzWriteRunPf.dinit_rel in DRL. cbn [fst snd] in DRL.
      cbv beta in EQI.
      destruct od as [ds|].
      + destruct DRL as (-> & RC & CK & GH & HD & DV).
        apply GzSizeInv.deflateInit2_14_wcfg in EQI. unfold GzSizeInv.gz_wcfg in EQI. injection EQI as EWi ELi.
        rewrite RC, Z.eqb_refl.
        apply GzRunFacts.gz_runL_ret; [lia | lia |].
        unfold GzWriteRun.wrel. cbn [snd].
        split; [|split; [| split; [reflexivity | intros ES; change (gz_s32 (gz_err g)); exact ES]]].
        * split; [|split].
          -- unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
             split; [exact WMD|]. split; [lia|]. split; [lia|]. split; [exact WDR|]. split; [exact WSK|].
             split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
             split; [intros H; lia|]. intros _. split; [reflexivity|].
             split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                     split; [apply GzWriteRunPf.zlen_fresh; lia | apply GzWriteRunPf.byte_list_fresh]|].
             split; [left; split; [exact AV0 | left; reflexivity]|].
             split; [intros H; lia|]. intros _.
             exists bo, (GzWrite_m.fresh_bytes fo (gz_want g)), (ZIface.zr_strm zr), ds, 0.
             split; [reflexivity|]. split; [apply GzWriteRunPf.zlen_fresh; lia|].
             split; [apply GzWriteRunPf.byte_list_fresh|].
             split; [reflexivity|]. split; [exact GH|]. split; [exact EWi|]. split; [exact ELi|]. split; [exact HD|].
             split; [reflexivity|].
             split; [lia|]. split; [lia|]. split; [lia | lia].
          -- exact XA.
          -- split; [cbn; intros z' ds' H; injection H as <- <-; split; [exact CK | exact DV] | exact XC].
        * cbn [gz_blks gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in].
          eapply Permutation_trans; [apply GzWriteRunPf.blks_set_strm; exact STR0|]. apply Permutation_app_tail.
          eapply Permutation_trans; [apply GzWriteRunPf.blks_set_out; exact OUT0|]. apply Permutation_app_tail.
          apply GzWriteRunPf.blks_set_in. exact IN0.
      + eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g ++ [bi]));
          [lia | lia | lia | |].
        * eapply GzWriteRunPf.free_perm_runL; [| intros k Pk; exact Pk].
          eapply Permutation_trans; [exact DRL | apply Permutation_sym, Permutation_cons_append].
        * intros [] kept1 P1'.
          eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
            [lia | lia | lia | |].
          -- eapply GzWriteRunPf.free_perm_runL; [| intros k Pk; exact Pk].
             eapply Permutation_trans; [exact P1' | apply Permutation_sym, Permutation_cons_append].
          -- intros [] kept2 P2'.
             apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact P2'].
    -  
      intros ri.
      repeat (cbv beta iota zeta;
              first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                    | intros ?]
                    | GzWriteRunPf.lfr1 ]).
    -  
      exact (gziA_to_malloc1 L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B Ha0 Hp0 Hpre Hrep HHEAP ltac:(lia) HAREQ).
    -  
      intros ri d1 st1 RNG1 ms1 HQ1. destruct ri as [[bi fi]|]; cbv beta iota.
      + destruct (gz_direct g =? 0) eqn:D0; cbn [negb].
        * exact (H_DIR0 L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1 st1 RNG1
                   ms1 bi fi HWH0 HSZ (proj1 (Z.eqb_eq _ _) D0) HLP Hpre HQ1).
        * exact (gziA_route_dir L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1
                   st1 RNG1 ms1 bi fi HWH0 HSZ (proj1 (Z.eqb_neq _ _) D0) HLP Hpre HQ1).
      + exact (gziA_route_null L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1
                 st1 RNG1 ms1 HWH0 HSZ HLP Hpre HQ1).
  Qed.
End Gz_initProofSA.
