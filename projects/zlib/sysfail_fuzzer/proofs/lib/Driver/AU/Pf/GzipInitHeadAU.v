(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteDSAU GzWriteSAU GzDpostSeqAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU ZliftSKitA GzOpenSAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzInitPfAU Gz_initKitSAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTier0U.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma gziA_implMDA_prefix : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
  ExecF.evtF psegsAUS RNG (fun ms' => ImplA.implMDA RNG c s Q ms') ms -> ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms H. rewrite ZliftSKitA.implMDA_is_implMF.
  eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- ZliftSKitA.implMDA_is_implMF. exact H'.
Qed.

 
Lemma gziA_evtF_sp : forall RNG (Q : machine_state -> Prop)
    (x1 sp x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word) F pc fc o m r,
  ExecF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (bv_unsigned sp)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                                    x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc fc o m r) ->
  ExecF.evtF psegsAUS RNG Q (MS (mkR x1 sp x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                                    x24 x25 x26 x27 x28 x29 x30 x31) F pc fc o m r).
Proof. intros. rewrite Z_to_bv_bv_unsigned in H. exact H. Qed.

 
Lemma gziA_ra108 : 4096 <= GzInitPfAU.GZI_112 < 2 ^ 47 /\ GzInitPfAU.GZI_112 mod 2 = 0
                   /\ GzInitPfAU.GZI_112 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
Proof. unfold GzInitPfAU.GZI_112. vm_compute. repeat split; congruence. Qed.

Section GzipInitHeadAU.
  Context {rc : runConstT}.
   
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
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
    (GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A).
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis TPOS : 0 < TMALLOC_DEPTH_A.
   
  Hypothesis HMALLOC : @GzMallocCalleeSAU.malloc_spec_sAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                         errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                         RESV TMALLOC_DEPTH_A.
   
  Hypothesis H_ROW108 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; GzInitPfAU.GZI_112] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).

   
  Definition gziA_Q1 (L : alayout) (RNG : footprint) (m : mem) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (lo B p W : Z)
      : (option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z)) * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun r st1 RNG1 ms1 =>
      exists (m1 : mem),
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m1
        /\ mem_inv psegsAUS m1 /\ stk psegsAUS m1 lo (bv_unsigned sp - 96)
        /\ rw_cells psegsAUS m1 (bv_unsigned sp - 96) (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10)
        /\ exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem) (LBL1 : list ablk3) (aa : Z),
             ms1 = MS (mkR (wz GzInitPfAU.GZI_112) (wz (bv_unsigned sp - 96)) gp tp t0' t1' t2' (wz p) (wz (p + 44))
                           (wz aa) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 (wz SHB) (wz (shadow_of p + 5)) s8 s9 s10
                           s11 t3' t4' t5' t6')
                      F (ret_pc (wz GzInitPfAU.GZI_112)) fc None m2 (seg_rom psegsAUS)
             /\ call_postA TMALLOC_DEPTH_A (wz (bv_unsigned sp - 96)) tp L RNG LB LBL FK (fun _ => False) lo m1 st1
                  (snd r) m2 LBL1 fc B RNG1
             /\ GzCallAU.gz_bkeepA d (snd r) LBL (fun _ => False)
             /\ GzCallAU.gz_lkeepA d (snd r) LBL LBL1
             /\ GzMallocCalleeSAU.malloc_resA (2 * W) d LBL (fst r) aa (snd r) LBL1 m2.

   
  Lemma gziA_to_malloc1 : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    call_preA DEPTH GzWriteSAU.GZINIT_TICKS_AU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    1 <= gz_want g -> 2 * gz_want g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => ZHooksS.gh_malloc hk (2 * gz_want g)) d)
      st (gziA_Q1 L RNG m d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B p (gz_want g))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_init) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hpre Hrep HIH W1 W2.
    destruct (Gz_initKitSAU.gziA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                GZERROR_DEPTH_A MEMSET_DEPTH_A L1 L3 L4 L6 TPOS GzWriteSAU.GZINIT_TICKS_AU L RNG m st d LB LBL FK ra sp
                tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO112 & LOA & LD & SP16 & S47 & HML & FIMG & FSTK & SB & FPA & BLK & SEP & PB & HB).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & _).
    assert (CW : rw_cells psegsAUS m (p + 44) [C4 (wz (gz_want g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 8 1 Hc).
    assert (WR : 0 <= gz_want g < 2 ^ 31).
    { assert (AQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX < 2 ^ 32) by (vm_compute; reflexivity).
      assert (E31 : 2 ^ 31 = 2147483648) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
      lia. }
    assert (Ea0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    apply gziA_implMDA_prefix. apply gziA_evtF_sp.
    apply (GzInitPfAU.gzi_headAU RNG _ p (gz_want g) (bv_unsigned sp) lo m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 MI ST LO112 SP16 S47 HML FIMG FSTK Hp CW WR SB BLK FPA SEP).
    intros m1 MU1 WM1 MI1 ST1 FR1. apply ExecF.evtF_done.
    pose proof gziA_ra108 as (RA0 & RA2 & RA3).
    pose proof (Gz_initKitSAU.gziA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A)
      as (DT & _).
    assert (CHG1 : chg (bv_unsigned sp - 96) (bv_unsigned sp) m m1)
      by exact (Gz_initKitSAU.gziA_chg_frame m m1 (bv_unsigned sp - 96) (bv_unsigned sp) ltac:(lia) MU1 WM1).
    assert (Hpre1 : call_preA TMALLOC_DEPTH_A 1 L RNG m1 st d LB LBL FK (wz GzInitPfAU.GZI_112)
                      (wz (bv_unsigned sp - 96)) tp fc lo B).
    { apply (Gz_initKitSAU.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS
               glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH GzWriteSAU.GZINIT_TICKS_AU TMALLOC_DEPTH_A 1 L RNG
               m m1 st d LB LBL FK ra (wz GzInitPfAU.GZI_112) sp tp fc lo B Hpre TPOS ltac:(lia) LO112).
      - unfold GzWriteSAU.GZINIT_TICKS_AU. lia.
      - rewrite unsigned_lit by lia. exact RA2.
      - exact CHG1.
      - exact MI1.
      - exact ST1. }
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    unfold GzCallAU.gz_fp0A in P15. destruct P15 as (F1 & _).
    assert (USP : bv_unsigned (wz (bv_unsigned sp - 96)) = bv_unsigned sp - 96) by (apply unsigned_lit; lia).
    assert (UP : bv_unsigned (wz p) = p) by (apply unsigned_lit; lia).
    assert (URA : bv_unsigned (wz GzInitPfAU.GZI_112) = GzInitPfAU.GZI_112) by (apply unsigned_lit; lia).
     
    assert (UNW : exists tr : list Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw m1 L RNG lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC (wz (bv_unsigned sp - 96)) (wz p)
                                        (wz GzInitPfAU.GZI_112) tr).
    { exists []. left. rewrite USP, UP, URA.
      split; [lia|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_stop; intros (H1 & _); lia|].
      split; [cbn; lia|]. split; [exact (H_ROW108 L X13) | exact F1]. }
    unfold GzInitPfAU.gzi_ms.
    pose proof (HMALLOC (wz GzInitPfAU.GZI_112) (wz (bv_unsigned sp - 96)) gp tp t0 t1 t2 (wz p) (wz (p + 44))
                  (wz (2 * gz_want g)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB) (wz (shadow_of p + 5)) s8 s9 s10 s11
                  t3 t4 t5 t6 F fc L RNG m1 st d LB LBL FK (2 * gz_want g) lo B
                  ltac:(apply unsigned_lit; lia) ltac:(lia) UNW
                  ltac:(rewrite USP, UP; lia) ltac:(rewrite URA; lia) ltac:(rewrite URA; exact RA3) Hpre1) as K.
    unfold ImplA.implMDA in *.
    eapply ITreeAU2.implF_epost_mono; [exact K|]. clear K.
    intros [[r d'] st'] RNG' ms' Q0. cbn [fst snd] in *.
    destruct Q0 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & LBL1 & aa
                    & EMS & CP & BK & LK & MR).
    unfold gziA_Q1. cbn [fst snd].
    exists m1. split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FR1|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m2, LBL1, aa.
    split; [exact EMS|]. split; [exact CP|]. split; [exact BK|]. split; [exact LK | exact MR].
  Qed.



End GzipInitHeadAU.
