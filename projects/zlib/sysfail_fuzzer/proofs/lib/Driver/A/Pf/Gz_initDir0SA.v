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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzWrite_m GzErrorRun GzWriteRunPf GzPathS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA DeflPremA AMemsetW AsanMemset6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzMemsetLawA GzDeflInitCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzWriteDSA GzWriteSA GzDpostSeqA GzEntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzMallocCalleeSA ZliftSKitA ZliftSKitF GzOpenSA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeStepSA GzStateRebuildA GzLiftSeqA GzCloseCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzInitPfA GzInitPf2A Gz_initKitSA Gz_initWalkSA GzErrLitPfA.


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

 
Lemma gziD_prefix : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
  ExecF.evtF psegsAS RNG (fun ms' => ImplA.implMDA RNG c s Q ms') ms -> ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms H. rewrite ZliftSKitA.implMDA_is_implMF.
  eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- ZliftSKitA.implMDA_is_implMF. exact H'.
Qed.



Lemma gziD_implMDA_leaves : forall {A} (P : A -> DSA -> Prop) RNG
    (m : DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj A) (d : DSA) (s : PStateA)
    (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
  ImplA.implMDA RNG (m d) s Q ms -> ZcLift.mleaves P m d ->
  ImplA.implMDA RNG (m d) s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ P (fst r) (snd r)) ms.
Proof.
  intros A P RNG m d s Q ms H LV. rewrite ZliftSKitA.implMDA_is_implMF in H |- *.
  unfold ZliftSKitF.implMF in H |- *. specialize (LV s). revert RNG ms H LV. generalize (m d s). intros t.
  induction t as [r|n k IH]; intros RNG ms H LV.
  - destruct r as [|[[a d'] s']]; cbn in H, LV |- *; [exact H|].
    eapply ExecF.evtF_mono; [exact H|]. intros ms' HQ. split; [exact HQ | exact LV].
  - cbn in H, LV |- *. eapply ExecF.evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' HF. exact (IH rsp RNG' _ (Hk rsp RNG' HF) (LV rsp)).
Qed.

 
Lemma gziD_ra332 : 4096 <= GzInitPfA.GZI_332 < 2 ^ 47 /\ GzInitPfA.GZI_332 mod 2 = 0
                   /\ GzInitPfA.GZI_332 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
Proof. unfold GzInitPfA.GZI_332. vm_compute. repeat split; congruence. Qed.

Lemma gziD_ra108 : 4096 <= GzInitPfA.GZI_108 < 2 ^ 47 /\ GzInitPfA.GZI_108 mod 2 = 0.
Proof. unfold GzInitPfA.GZI_108. vm_compute. repeat split; congruence. Qed.

 
Lemma gziD_ra520 : 4096 <= GzInitPfA.GZI_520 < 2 ^ 47 /\ GzInitPfA.GZI_520 mod 2 = 0
                   /\ GzInitPfA.GZI_520 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC.
Proof. unfold GzInitPfA.GZI_520. vm_compute. repeat split; congruence. Qed.

Lemma gziD_ra252 : 4096 <= GzInitPfA.GZI_252 < 2 ^ 47 /\ GzInitPfA.GZI_252 mod 2 = 0.
Proof. unfold GzInitPfA.GZI_252. vm_compute. repeat split; congruence. Qed.

 
Lemma gziD_ra380 : 4096 <= GzInitPfA.GZI_380 < 2 ^ 47 /\ GzInitPfA.GZI_380 mod 2 = 0.
Proof. unfold GzInitPfA.GZI_380. vm_compute. repeat split; congruence. Qed.

Lemma gziD_ra456 : 4096 <= GzInitPfA.GZI_456 < 2 ^ 47 /\ GzInitPfA.GZI_456 mod 2 = 0.
Proof. unfold GzInitPfA.GZI_456. vm_compute. repeat split; congruence. Qed.



Lemma gziD_ra476 : 4096 <= GzInitPfA.GZI_476 < 2 ^ 47 /\ GzInitPfA.GZI_476 mod 2 = 0
                   /\ GzInitPfA.GZI_476 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC.
Proof. unfold GzInitPfA.GZI_476. vm_compute. repeat split; congruence. Qed.

Lemma gziD_ra492 : 4096 <= GzInitPfA.GZI_492 < 2 ^ 47 /\ GzInitPfA.GZI_492 mod 2 = 0
                   /\ GzInitPfA.GZI_492 <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC.
Proof. unfold GzInitPfA.GZI_492. vm_compute. repeat split; congruence. Qed.

Section Gz_initDir0SA.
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
  

  Definition gz_dinit_stmtD : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (pv level strategy ver lo B : Z) (junk0 junk1 : list byte),
      rw_cells psegsAS m pv [CB 64 junk0; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 junk1] ->
      pv mod 8 = 0 -> 0 < pv ->
      (exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= pv
                 /\ pv + 112 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
      -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
      AddrAS.img_lo <= ver -> ver < AddrAS.img_hi ->
      bytes_at psegsAS m ver (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes [49]) -> shz psegsAS m ver 1 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.DeflPremA.dcfg_okA m ->
      call_preA DEFL_DEPTH_A GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
           (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) (ZIface.mkZCall [] 0 ZIface.zstrm0) level 8 31 8 strategy)
           d) st
        (fun res st' RNG' ms' => let '(r, d') := res in let '(os, zr) := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem)
                  (LBL' : list ablk3),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (ZIface.zr_rc zr)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6
                           s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsAS)
             /\ -2^31 <= ZIface.zr_rc zr < 2^31
             /\ @GzDeflInitCallSA.cpostA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  rt_cellsS glob_shzS DEFL_DEPTH_A sp tp L RNG LB LBL FK (GzDeflInitCallSA.gzdi_winA pv) lo m st' d' m'
                  LBL' fc' B RNG'
             /\ GzCallA.gz_bkeepA d d' LBL (fun _ => False)
             /\ GzCallA.gz_lkeepA d d' LBL LBL'
             /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A
             /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d
             /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                   ZHooksD.blk_lookup x (DState.d_blocks d') = Some e)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.DeflPremA.dcfg_okA m'
             /\ @GzDeflInitCallSA.gzdi_resA gz_defrep pv d d' LBL LBL' m' os zr)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz level) (wz 8) (wz 31) (wz 8) (wz strategy) (wz ver) (wz 112)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrAS.f_deflateInit2_) fc None m (seg_rom psegsAS)).
  

  Hypothesis HDINITc : @GzDeflInitCallSA.gz_deflateInit2_stmtSA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                         errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
                         gz_defrep DEFL_DEPTH_A.
  Let HDINIT : gz_dinit_stmtD := HDINITc.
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

  

  Definition gziD_QM (L : alayout) (RNG1 : footprint) (m2 : mem) (st1 : PStateA) (d1 : DSA) (LB LBL : list ablk3)
      (k : ablk3) (FK : list ablock) (ra sp gp tp s2 s6 s9 : word) (F : bvmap 5 word) (fc : bv 32) (lo B p aa W : Z)
      : (option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z)) * DSA) -> PStateA -> footprint
        -> machine_state -> Prop :=
    fun res st' RNG' ms' =>
      exists m3 : mem,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 48, p + 56)] m2 m3
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m2 m3 /\ mem_inv psegsAS m3 /\ gz_blkA m3 p
        /\ rw_cells psegsAS m3 (p + 48) [C8 (wz aa)]
        /\ call_postA DEPTH sp tp L RNG1 LB (k :: LBL) FK (fun a => p + 48 <= a < p + 56) lo m2 st1 d1 m3 (k :: LBL)
             fc B RNG1
        /\ call_preA DEPTH 1 L RNG1 m3 st1 d1 LB (k :: LBL) FK ra sp tp fc lo B
        /\ lpinA m3 tp
        /\ exists (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m4 : mem) (LBL2 : list ablk3) (a2 : Z),
             ms' = MS (mkR (wz GzInitPfA.GZI_332) (wz (bv_unsigned sp - 112)) gp tp u0 u1 u2 (wz p) (wz (p + 44))
                           (wz a2) b1 b2 b3 b4 b5 b6 b7 s2 (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) s6 (wz SHB)
                           (wz (shadow_of p + 5)) s9 (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) u3 u4 u5 u6)
                      F (ret_pc (wz GzInitPfA.GZI_332)) fc None m4 (seg_rom psegsAS)
             /\ call_postA TMALLOC_DEPTH_A (wz (bv_unsigned sp - 112)) tp L RNG1 LB (k :: LBL) FK (fun _ => False) lo
                  m3 st' (snd res) m4 LBL2 fc B RNG'
             /\ GzCallA.gz_bkeepA d1 (snd res) (k :: LBL) (fun _ => False)
             /\ GzCallA.gz_lkeepA d1 (snd res) (k :: LBL) LBL2
             /\ GzMallocCalleeSA.malloc_resA W d1 (k :: LBL) (fst res) a2 (snd res) LBL2 m4.

  

  Definition gziD_QF (L : alayout) (RNG2 : footprint) (m4 : mem) (st2 : PStateA) (d2 : DSA) (LB LBL : list ablk3)
      (k : ablk3) (FK : list ablock) (ra sp gp tp s6 : word) (F : bvmap 5 word) (fc : bv 32) (lo B p : Z) (bi : N)
      : (unit * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' =>
      exists m5 : mem,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 56, p + 64)] m4 m5
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m4 m5 /\ mem_inv psegsAS m5 /\ gz_blkA m5 p
        /\ rw_cells psegsAS m5 (p + 56) [C8 (wz 0)]
        /\ call_postA DEPTH sp tp L RNG2 LB (k :: LBL) FK (fun a => p + 56 <= a < p + 64) lo m4 st2 d2 m5 (k :: LBL)
             fc B RNG2
        /\ call_preA DEPTH 0 L RNG2 m5 st2 d2 LB (k :: LBL) FK ra sp tp fc lo B
        /\ lpinA m5 tp
        /\ @GzCloseCalleeSA.callee_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
             rt_cellsS glob_shzS FREE_DEPTH_A (wz GzInitPfA.GZI_520) (wz (bv_unsigned sp - 112)) gp tp (wz p)
             (wz (p + 44)) (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) s6 (wz SHB) (wz (shadow_of p + 5))
             (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) L RNG2 LB (k :: LBL) FK lo B m5 d2
             (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d2) (k :: LBL)) [bi]) [bi] (fun _ => True) unit
             res st' RNG' ms'.

  

  Definition gziD_QFo (L : alayout) (RNG3 : footprint) (m7 : mem) (d3 : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (sp gp tp : word) (lo B p : Z) (bo : N) : (unit * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' =>
      @GzCloseCalleeSA.callee_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
        rt_cellsS glob_shzS FREE_DEPTH_A (wz GzInitPfA.GZI_476) (wz (bv_unsigned sp - 112)) gp tp (wz p)
        (wz (p + 44)) (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) (wz (p + 96)) (wz SHB)
        (wz (shadow_of p + 5)) (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) L RNG3 LB LBL FK lo B
        m7 d3 (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) LBL) [bo]) [bo] (fun _ => True) unit res st' RNG' ms'.

  Definition gziD_QFi (L : alayout) (RNG4 : footprint) (m8 : mem) (d4 : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (sp gp tp : word) (lo B p : Z) (bi : N) : (unit * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' =>
      @GzCloseCalleeSA.callee_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
        rt_cellsS glob_shzS FREE_DEPTH_A (wz GzInitPfA.GZI_492) (wz (bv_unsigned sp - 112)) gp tp (wz p)
        (wz (p + 44)) (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) (wz (p + 96)) (wz SHB)
        (wz (shadow_of p + 5)) (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) L RNG4 LB LBL FK lo B
        m8 d4 (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d4) LBL) [bi]) [bi] (fun _ => True) unit res st' RNG' ms'.

  

  Definition gziD_QD (L : alayout) (RNG2 : footprint) (m4 : mem) (st2 : PStateA) (d2 : DSA) (LB LBL2 : list ablk3)
      (FK : list ablock) (ra sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (lo B p a2 : Z) (g : gzst)
      (a1d : option DeflateState.deflate_state * ZIface.ZRet)
      : ((option DeflateState.deflate_state * ZIface.ZRet) * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' =>
      exists m5 m6 : mem,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 56, p + 64)] m4 m5
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m4 m5
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch
             [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m5 m6 /\ mem_inv psegsAS m6 /\ gz_blkA m6 p
        /\ repA m6 (bmapA (DState.d_blocks d2) LBL2) p g
        /\ rw_cells psegsAS m6 (p + 56) [C8 (wz a2)]
        /\ rw_cells psegsAS m6 (p + 200) [C8 (wz 0); C8 (wz 0); C8 (wz 0)]
        /\ call_postA DEPTH sp tp L RNG2 LB LBL2 FK (fun a => p + 56 <= a < p + 64 \/ p + 200 <= a < p + 224) lo m4
             st2 d2 m6 LBL2 fc B RNG2
        /\ call_preA DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG2 m6 st2 d2 LB LBL2 FK ra sp tp fc lo B
        /\ lpinA m6 tp
        /\ (let '(r, d') := res in let '(os, zr) := r in
            exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem)
                   (LBL' : list ablk3),
              ms' = MS (mkR (wz GzInitPfA.GZI_456) (wz (bv_unsigned sp - 112)) gp tp t0' t1' t2' (wz p) (wz (p + 44))
                            (wz (ZIface.zr_rc zr)) a1' a2' a3' a4' a5' a6' a7' (wz (p + 56)) (wz (p + 48)) (wz (p + 64))
                            (wz (p + 136)) (wz (p + 96)) (wz SHB) (wz (shadow_of p + 5)) (wz (shadow_of p + 7))
                            (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) t3' t4' t5' t6')
                       F (ret_pc (wz GzInitPfA.GZI_456)) fc' None m' (seg_rom psegsAS)
              /\ -2^31 <= ZIface.zr_rc zr < 2^31
              /\ @GzDeflInitCallSA.cpostA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                   rt_cellsS glob_shzS DEFL_DEPTH_A (wz (bv_unsigned sp - 112)) tp L RNG2 LB LBL2 FK
                   (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 st' d' m' LBL' fc' B RNG'
              /\ GzCallA.gz_bkeepA d2 d' LBL2 (fun _ => False)
              /\ GzCallA.gz_lkeepA d2 d' LBL2 LBL'
              /\ DState.d_alloc_n d2 <= DState.d_alloc_n d'
                   <= DState.d_alloc_n d2 + GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A
              /\ DState.d_sched32 d' = DState.d_sched32 d2 /\ DState.d_cfg d' = DState.d_cfg d2
              /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
                    ZHooksD.blk_lookup x (DState.d_blocks d') = Some e)
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.DeflPremA.dcfg_okA m'
              /\ @GzDeflInitCallSA.gzdi_resA gz_defrep (p + 136) d2 d' LBL2 LBL' m' os zr)
         
        /\ fst res = a1d.

  

  Lemma gziA_dir0 : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (bi : N) (fi : Z -> Z)
      (m1 : mem) (j : list byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem)
      (LBL1 : list ablk3) (aa : Z),
    whA m d LBL p g -> gz_size g = 0 -> gz_direct g = 0 -> lpinA m tp ->
    call_preA DEPTH GzWriteSA.GZINIT_TICKS_A L RNG m st d LB LBL FK ra sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m1 ->
    mem_inv psegsAS m1 -> stk psegsAS m1 lo (bv_unsigned sp - 112) ->
    rw_cells psegsAS m1 (bv_unsigned sp - 112) (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    call_postA TMALLOC_DEPTH_A (wz (bv_unsigned sp - 112)) tp L RNG LB LBL FK (fun _ => False) lo m1 st1 d1 m2 LBL1
      fc B RNG1 ->
    GzCallA.gz_bkeepA d d1 LBL (fun _ => False) ->
    GzCallA.gz_lkeepA d d1 LBL LBL1 ->
    GzMallocCalleeSA.malloc_resA (2 * gz_want g) d LBL (Some (bi, fi)) aa d1 LBL1 m2 ->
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
      st1 (wpostA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d)
      (MS (mkR (wz GzInitPfA.GZI_108) (wz (bv_unsigned sp - 112)) gp tp t0' t1' t2' (wz p) (wz (p + 44))
               (wz aa) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 (wz SHB) (wz (shadow_of p + 5)) s9 s10
               s11 t3' t4' t5' t6')
          F (ret_pc (wz GzInitPfA.GZI_108)) fc None m2 (seg_rom psegsAS)).
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1 st1 RNG1 bi fi
      m1 j t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 LBL1 aa
      HWH HSZ HD0 HLP Hpre MU1 WM1 MI1 ST1 FR1 CP BK LK MR.
    pose proof HWH as (HMD & Hrep & HHV & (WW & HNX) & HHEAP).
    pose proof WW as (WK & WX). pose proof WX as (XA & XB & XC).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
    assert (HB0 : GzStateP.gz_bufs g = false) by (unfold GzStateP.gz_bufs; rewrite HSZ; reflexivity).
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
     
    pose proof (@GzDpostSeqA.atop_hmA rc) as HMa.
    assert (STKA : amem_rng (bv_unsigned sp - DEPTH) DEPTH) by (unfold amem_rng; right; lia).
    pose proof gziD_ra108 as (RA0 & RA2).
    pose proof gziD_ra332 as (RB0 & RB2 & RB3).
    assert (WR : 0 <= gz_want g < 2 ^ 31).
    { assert (AQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX < 2 ^ 32) by (vm_compute; reflexivity).
      assert (E31 : 2 ^ 31 = 2147483648) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
      lia. }
    assert (SWd : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct (L1 _ _ _ _ _ _ P6) as (SC & _). exact (W_SYSWF m _ SC). }
    assert (SWd1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite ED1; exact SWd).
     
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
    assert (AN0 : 0 <= DState.d_alloc_n d) by lia.
     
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
                LP_XSYS E_ZAPART DEPTH GzWriteSA.GZINIT_TICKS_A DEPTH 1 L RNG RNG1 m st d LB LBL FK
                ra ra sp tp fc lo B (fun _ => False) st1 d1 m2 (k :: LBL) fc Hpre HLP CP1 (fun a _ H => H)
                ltac:(lia) X3 ES32 ECF ltac:(lia) ltac:(lia))
      as (PRE2 & PIN2).
     
    destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k ks Q5 INs)
      as (IDK & KAP0 & KB0 & KB1).
    rewrite EKA, EKS, Aks in KAP0. rewrite EKA in KB0. rewrite EKA, EKS in KB1.
     
    pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m _ p g Hrep IN0 OUT0 STR0) as POS.
    pose proof (F_AHEAP L RNG (ModelA.psa_m st) _ m m1 lo (bv_unsigned sp) P1 P9 S47 CHGL) as PA1.
    assert (Hrep1 : repA m1 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (GzStateA.gzrepA_stk_chg gz_defrep gz_infrep m m1 _ p g LBL lo (bv_unsigned sp)
                  (GzStateKeepA.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzStateKeepA.gz_infrep_frame_of_keepA gz_infrep FIK)
                  Hrep HHEAP (fun k0 Hk => HB k0 (in_or_app _ _ _ (or_intror Hk))) ltac:(lia) (proj1 CHGL) (proj2 CHGL)).
    destruct (Gz_initKitSA.gziA_rep_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA RATPA
                rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP X_OFFH
                ID_EQ FDK FIK TMALLOC_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG RNG1 (ModelA.psa_m st) LB LBL
                (k :: LBL) FK (fun _ => False) lo m1 m2 st1 d d1 fc B p g PA1 CP X1 BK LK P2 Hrep1 HHEAP POS
                (fun _ _ _ _ _ _ H => H))
      as (Hrep2 & HHEAP2).
    rewrite EB1 in Hrep2, HHEAP2.
    pose proof Hrep2 as (pa2 & ma2 & ia2 & oa2 & nx2 & sr2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3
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
     
    assert (CIN2 : rw_cells psegsAS m2 (p + 48) [C8 (Z_to_bv 64 ia2)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 9 1 Hc2).
    assert (CDI2 : rw_cells psegsAS m2 (p + 64) [C4 (Z_to_bv 64 (gz_direct g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 11 1 Hc2).
    assert (CWT2 : rw_cells psegsAS m2 (p + 44) [C4 (Z_to_bv 64 (gz_want g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 8 1 Hc2).
    assert (RP108 : ret_pc (Z_to_bv 64 GzInitPfA.GZI_108) = Z_to_bv 64 GzInitPfA.GZI_108)
      by (apply ret_pc_even; [lia | exact RA2]).
    rewrite RP108.
    assert (INB2 : In (GzCallA.to_ablockS ks) (GzCallA.gz_blocksA LB (k :: LBL) FK)).
    { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. right. exact INs. }
    

    eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG1
              (option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z -> Z))) (Z * gzst) ZHooksD.G0
              (fun hk => ZHooksS.gh_malloc hk (gz_want g)) _ d1 1 1 5 5 (gz_blks g ++ [bi])
              (fun ro kept => match ro with None => kept = gz_blks g ++ [bi]
                                         | Some (bo, _) => kept = (gz_blks g ++ [bi]) ++ [bo] end)
              (fun ro => match ro with None => gz_blks g ++ [bi] | Some (bo, _) => (gz_blks g ++ [bi]) ++ [bo] end)
              (fun _ => GzWriteRun.wrel g) st1
              (gziD_QM L RNG1 m2 st1 d1 LB LBL k FK ra sp gp tp s2 s6 s9 F fc lo B p aa (gz_want g)));
      [exact SWd1 | | | | |].
    -  
      clear - W2 W8.
      apply GzRunFacts.gz_runL_malloc; [intros b; apply GzWriteRunPf.req_okT_of_bool; apply andb_true_intro;
        split; apply Z.leb_le; lia | reflexivity | intros t; reflexivity].
    -  
      clear - WW WMD W2 W8 WDR WSK WAG WRS WFN AV0 OUT0 STR0 IN0 XA XC HD0 HSZ.
      intros [[bo fo]|] kept2 HK2; cbv beta iota in HK2 |- *; subst kept2.
      2: {
        eapply (GzWriteRunPf.gz_runL_bindN 0 0 5 5) with (R1 := fun _ kept => Permutation kept (gz_blks g));
          [lia | lia | lia | |].
        - eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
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
        * eapply GzWriteRunPf.free_perm_runL; [| intros k0 Pk; exact Pk].
          eapply Permutation_trans; [exact DRL | apply Permutation_sym, Permutation_cons_append].
        * intros [] kept1 P1'.
          eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
            [lia | lia | lia | |].
          -- eapply GzWriteRunPf.free_perm_runL; [| intros k0 Pk; exact Pk].
             eapply Permutation_trans; [exact P1' | apply Permutation_sym, Permutation_cons_append].
          -- intros [] kept2 P2'.
             apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact P2'].
    -  
      clear - WW.
      intros ri.
      repeat (cbv beta iota zeta;
              first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                    | intros ?]
                    | GzWriteRunPf.lfr1 ]).
    - 

      apply gziD_prefix.
      apply (Gz_initWalkSA.gziA_p108n RNG1 _ p aa (bv_unsigned sp) m2 F fc (Z_to_bv 64 ia2)
               (Z_to_bv 64 GzInitPfA.GZI_108) gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s9 s10 s11
               t3' t4' t5' t6' RIMG1 Q2 Hp0 BLK2 FPA2 CIN2 ltac:(lia)).
      intros m3 MU3 WM3 MI3 BLK3 C3. split; [intros E; exfalso; lia | intros _].
      assert (CDI3 : rw_cells psegsAS m3 (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ CDI2 MU3 WM3).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
      assert (CWT3 : rw_cells psegsAS m3 (p + 44) [C4 (Z_to_bv 64 (gz_want g))]).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ CWT2 MU3 WM3).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
       
      pose proof CP as ((_ & _ & ST2c & _) & _). rewrite unsigned_lit in ST2c by lia.
      assert (ST3s : stk psegsAS m3 lo (bv_unsigned sp)).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 48, p + 56)] m2 m3 lo (bv_unsigned sp) Q3 MU3 WM3).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
      assert (ST3c : stk psegsAS m3 lo (bv_unsigned sp - 112)).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 48, p + 56)] m2 m3 lo (bv_unsigned sp - 112) ST2c MU3 WM3).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
      assert (CP2 : call_postA DEPTH sp tp L RNG1 LB (k :: LBL) FK (fun a => p + 48 <= a < p + 56) lo m2 st1 d1 m3
                      (k :: LBL) fc B RNG1).
      { apply (GzDpostSeqA.gz_call_post_wrA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
                 sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                 W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
                 DEPTH 1 L RNG1 m2 m3 st1 d1 LB (k :: LBL) FK ra sp tp fc lo B (bv_unsigned sp)
                 (fun a => p + 48 <= a < p + 56) [(p + 48, p + 56)] PRE2 ltac:(lia) MU3 WM3); [| exact MI3 | exact ST3s].
        constructor; [| constructor]. cbn [fst snd]. right. split; [| intros a Ha; exact Ha].
        exists ks. split; [exact INB2|]. lia. }
      assert (HXL : forall a, GzCallA.gz_locale_fpA LOCPS tp a -> ~ (p + 48 <= a < p + 56)).
      { intros a Hl Ha. apply (X_OFFL L RNG1 _ _ m2 (GzCallA.to_ablockS ks) a Q5 INB2); [| rewrite <- X1; exact Hl].
        destruct ks as [[pk Ak] nk].
        cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Aks, Sks |- *. lia. }
      destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                  errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                  LP_XSYS E_ZAPART DEPTH 1 DEPTH 1 L RNG1 RNG1 m2 st1 d1 LB (k :: LBL) FK
                  ra ra sp tp fc lo B (fun a => p + 48 <= a < p + 56) st1 d1 m3 (k :: LBL) fc PRE2 PIN2 CP2 HXL
                  ltac:(lia) X3 eq_refl eq_refl ltac:(lia) ltac:(lia))
        as (PRE3 & PIN3).
      pose proof PRE3 as [(R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16) _].
      unfold GzCallA.gz_fp0A in R15. destruct R15 as (F1' & _).
       
      apply (GzInitPfA.gzi_p136A RNG1 _ p (gz_direct g) (bv_unsigned sp) m3).
      1: exact RIMG1.
      1: exact Hp0.
      1: exact BLK3.
      1: exact FPA2.
      1: exact CDI3.
      1: lia.
      2: intros E; exfalso; first [ exact (E HD0) | (clear - E HD0; lia) ].
      intros _ y10.
      apply (GzInitPf2A.gzi_p316A RNG1 _ p (gz_want g) (bv_unsigned sp) m3);
        [exact RIMG1 | exact Hp0 | exact BLK3 | exact FPA2 | exact CWT3 | lia |].
      apply ExecF.evtF_done. cbv beta. unfold GzInitPfA.gzi_ms.
      assert (USP : bv_unsigned (wz (bv_unsigned sp - 112)) = bv_unsigned sp - 112) by (apply unsigned_lit; lia).
      assert (UP : bv_unsigned (wz p) = p) by (apply unsigned_lit; lia).
      assert (URB : bv_unsigned (wz GzInitPfA.GZI_332) = GzInitPfA.GZI_332) by (apply unsigned_lit; lia).
      assert (PREm : call_preA TMALLOC_DEPTH_A 1 L RNG1 m3 st1 d1 LB (k :: LBL) FK (wz GzInitPfA.GZI_332)
                       (wz (bv_unsigned sp - 112)) tp fc lo B).
      { apply (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                 rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH 1 TMALLOC_DEPTH_A 1 L RNG1
                 m3 m3 st1 d1 LB (k :: LBL) FK ra (wz GzInitPfA.GZI_332) sp tp fc lo B PRE3 TPOS ltac:(lia) LO112).
        - lia.
        - rewrite URB. exact RB2.
        - exact (Gz_initKitSA.gziA_chg_refl m3 _ _).
        - exact MI3.
        - exact ST3c. }
       
      assert (UNW : exists tr : list Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw m3 L RNG1 lo
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC (wz (bv_unsigned sp - 112)) (wz p)
                      (wz GzInitPfA.GZI_332) tr).
      { exists []. left. rewrite USP, UP, URB.
        split; [lia|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_stop; intros (H1 & _); lia|].
        split; [cbn; lia|]. split; [exact (H_ROW332 L X13) | exact F1']. }
       
      assert (WQ : 1 <= gz_want g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX).
      { assert (AQ2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX = 536805376) by reflexivity.
        lia. }
      pose proof (HMALLOC (wz GzInitPfA.GZI_332) (wz (bv_unsigned sp - 112)) gp tp t0' t1' t2' (wz p) (wz (p + 44))
                    (wz (gz_want g)) (wz 0) a2' a3' a4' a5' a6' a7' s2 (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) s6
                    (wz SHB) (wz (shadow_of p + 5)) s9 (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) t3' t4' t5' t6'
                    F fc L RNG1 m3 st1 d1 LB (k :: LBL) FK (gz_want g) lo B
                    ltac:(apply unsigned_lit; lia) WQ UNW
                    ltac:(rewrite USP, UP; lia) ltac:(rewrite URB; lia) ltac:(rewrite URB; exact RB3) PREm) as K.
      unfold ImplA.implMDA in K |- *.
      eapply ITreeAU2.implF_epost_mono; [exact K|]. clear K.
      intros [[r d'] st'] RNG' ms' Q0. cbn [fst snd] in Q0 |- *.
      destruct Q0 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m4 & LBL2 & a2
                      & EMS & CPm & BKm & LKm & MRm).
      unfold gziD_QM. cbn [fst snd].
      exists m3. split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact BLK3|].
      split; [exact C3|]. split; [exact CP2|]. split; [exact PRE3|]. split; [exact PIN3|].
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m4, LBL2, a2.
      split; [exact EMS|]. split; [exact CPm|]. split; [exact BKm|]. split; [exact LKm | exact MRm].
    -  
      intros ro d2 st2 RNG2 ms2 HQM. unfold gziD_QM in HQM. cbn [fst snd] in HQM.
      destruct HQM as (m3 & MU3 & WM3 & MI3 & BLK3 & C3 & CP2 & PRE3 & PIN3 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5
                       & b6 & b7 & u3 & u4 & u5 & u6 & m4 & LBL2 & a2 & EMS2 & CPm & BKm & LKm & MRm).
      destruct ro as [[bo fo]|]; cbv beta iota in MRm |- *.
       
      1: shelve.
       
      destruct MRm as (EA2 & ELB2 & ED2). subst a2 LBL2.
      assert (EB2 : DState.d_blocks d2 = DState.d_blocks d1) by (rewrite ED2; reflexivity).
      assert (ES2 : DState.d_sched32 d2 = DState.d_sched32 d1) by (rewrite ED2; reflexivity).
      assert (EC2 : DState.d_cfg d2 = DState.d_cfg d1) by (rewrite ED2; reflexivity).
      assert (EA2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + 1).
      { rewrite ED2. cbn [DState.d_alloc_n DState.sd_alloc_n]. rewrite DslBytes.m32_mod.
        apply Z.mod_small. unfold DslBytes.two32. lia. }
      assert (SWd2 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d2))) by (rewrite ED2; exact SWd1).
       
      pose proof CP as ((_ & _ & ST2c & _) & _). rewrite unsigned_lit in ST2c by lia.
      assert (ST3c : stk psegsAS m3 lo (bv_unsigned sp - 112)).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 48, p + 56)] m2 m3 lo (bv_unsigned sp - 112) ST2c MU3 WM3).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
      assert (FR3 : rw_cells psegsAS m3 (bv_unsigned sp - 112)
                      (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ FR2 MU3 WM3).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
      assert (FR4 : rw_cells psegsAS m4 (bv_unsigned sp - 112)
                      (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
      { exact (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                 RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW TMALLOC_DEPTH_A sp tp L RNG1 RNG2 LB (k :: LBL)
                 (k :: LBL) FK (fun _ => False) lo B m3 m4 st2 d2 fc
                 (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPm X1
                 ltac:(lia) ltac:(lia) ltac:(unfold GzInitPfA.gzi_frame; cbn; lia) (fun a _ HF => HF) FR3). }
      pose proof (stk_of_rw_cells psegsAS m4 (bv_unsigned sp - 112) _ FR4) as S4.
      replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11))) with (bv_unsigned sp) in S4 by (unfold GzInitPfA.gzi_frame; cbn; lia).
       
      assert (CP3 : call_postA DEPTH sp tp L RNG1 LB (k :: LBL) FK (fun _ => False) lo m3 st2 d2 m4 (k :: LBL) fc B RNG2).
      { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                 errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
                 X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
                 DEPTH 1 TMALLOC_DEPTH_A L RNG1 m3 m3 m4 st1 d1 LB (k :: LBL) FK ra sp tp fc fc lo B
                 (fun _ => False) (fun _ => False) st2 d2 (k :: LBL) RNG2 PRE3 TPOS ltac:(lia) T8 LO112
                 (Gz_initKitSA.gziA_chg_refl m3 _ _) CPm S4 (fun a H => H) (fun a _ H => H)). }
      pose proof CP3 as ((V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & V10 & V11 & V12 & V13 & V14 & V15) & _).
       
      pose proof PRE3 as [(R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16) _].
      assert (Hrep3 : repA m3 (bmapA (DState.d_blocks d1) (k :: LBL)) p g).
      { rewrite EB1. exact (Gz_initKitSA.gziA_rep_inv gz_defrep gz_infrep FDK FIK m2 m3 _ p g aa Hrep2 IN0 OUT0 STR0 HB0
                              AV0 AMB2 MU3 WM3 C3). }
      assert (HHEAP3 : GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d1) (k :: LBL)) g (k :: LBL))
        by (rewrite EB1; exact HHEAP2).
      pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m3 _ p g Hrep3 IN0 OUT0 STR0) as POS3.
      destruct (Gz_initKitSA.gziA_rep_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA RATPA
                  rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP X_OFFH
                  ID_EQ FDK FIK TMALLOC_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG1 RNG2 (ModelA.psa_m st1) LB
                  (k :: LBL) (k :: LBL) FK (fun _ => False) lo m3 m4 st2 d1 d2 fc B p g R1 CPm X1 BKm LKm R2 Hrep3 HHEAP3
                  POS3 (fun _ _ _ _ _ _ H => H))
        as (Hrep4 & HHEAP4).
      rewrite EB2 in Hrep4, HHEAP4.
      pose proof Hrep4 as (pa4 & ma4 & ia4 & oa4 & nx4 & sr4 & jk4 & hw4 & ef4 & rs4 & fn4 & ni4 & no4 & ao4 & r1 & r2 & r3
                           & r4 & Hs4 & Hc4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK4).
      destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG1 RNG2 LB (k :: LBL) (k :: LBL) FK (fun _ => False) lo m3 m4
                  st2 d2 fc B p (gz_self g) CP3 R15 ltac:(lia) ltac:(rewrite EB2; exact Hs4))
        as (FPA4 & FP04).
      pose proof FP04 as (FS4 & FSS4 & RIMG4 & RSH4).
      assert (COUT4 : rw_cells psegsAS m4 (p + 56) [C8 (Z_to_bv 64 oa4)])
        by exact (GzqRepCellsP.rw_cells_slice psegsAS m4 p _ 10 1 Hc4).
      assert (CIN4 : rw_cells psegsAS m4 (p + 48) [C8 (wz aa)]).
      { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                 RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH TMALLOC_DEPTH_A
                 (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG1 RNG2 (ModelA.psa_m st1) LB (k :: LBL) (k :: LBL) FK
                 (fun _ => False) lo m3 m4 st2 d2 fc B ks (p + 48) _ R1 CPm X1 (or_intror INs));
          [rewrite Aks; lia | change (Z.of_nat (cells_size [C8 (wz aa)])) with 8; rewrite Aks; lia | intros a _ [] | exact C3]. }
       
      destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                  errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                  LP_XSYS E_ZAPART DEPTH 1 DEPTH 0 L RNG1 RNG2 m3 st1 d1 LB (k :: LBL) FK
                  ra ra sp tp fc lo B (fun _ => False) st2 d2 m4 (k :: LBL) fc PRE3 PIN3 CP3 (fun a _ H => H)
                  ltac:(lia) X3 ltac:(rewrite ES2; reflexivity) ltac:(rewrite EC2; reflexivity) ltac:(lia) ltac:(lia))
        as (PRE4 & PIN4).
      assert (RP332 : ret_pc (Z_to_bv 64 GzInitPfA.GZI_332) = Z_to_bv 64 GzInitPfA.GZI_332)
        by (apply ret_pc_even; [lia | exact RB2]).
      rewrite RP332 in EMS2. subst ms2.
      pose proof gziD_ra520 as (RC0 & RC2 & RC3).
      assert (USP : bv_unsigned (wz (bv_unsigned sp - 112)) = bv_unsigned sp - 112) by (apply unsigned_lit; lia).
      assert (UP : bv_unsigned (wz p) = p) by (apply unsigned_lit; lia).
      assert (URC : bv_unsigned (wz GzInitPfA.GZI_520) = GzInitPfA.GZI_520) by (apply unsigned_lit; lia).
      pose proof CPm as ((_ & _ & ST4c & _) & _). rewrite unsigned_lit in ST4c by lia.
       
      eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG2 unit (Z * gzst) ZHooksD.G0
                (fun hk => ZHooksS.gh_free hk bi) _ d2 0 0 5 5 (gz_blks g ++ [bi])
                (fun _ kept => Permutation kept (gz_blks g)) (fun _ => gz_blks g) (fun _ => GzWriteRun.wrel g) st2
                (gziD_QF L RNG2 m4 st2 d2 LB LBL k FK ra sp gp tp s6 F fc lo B p bi));
        [exact SWd2 | | | | |].
      +  
        clear - WW.
        eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
      +  
        clear - WW W2 W8.
        intros [] kept3 Pk. apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_refl].
      +  
        clear - WW.
        intros [].
        repeat (cbv beta iota zeta;
                first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                      | intros ?]
                      | GzWriteRunPf.lfr1 ]).
      +  
        apply gziD_prefix.
        apply (Gz_initWalkSA.gziA_p332n RNG2 _ p 0 (bv_unsigned sp) m4 F fc (Z_to_bv 64 oa4) (wz GzInitPfA.GZI_332)
                 gp tp u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s2 (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) s6 s9
                 (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) u3 u4 u5 u6 RIMG4 V2 Hp0 BLK4 FPA4 COUT4 ltac:(lia)).
        intros m5 MU5 WM5 MI5 BLK5 C5. split; [intros _ | intros NE; exfalso; clear - NE; lia].
        assert (CIN5 : rw_cells psegsAS m5 (p + 48) [C8 (wz aa)]).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CIN4 MU5 WM5).
          cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
        assert (ST5s : stk psegsAS m5 lo (bv_unsigned sp)).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 56, p + 64)] m4 m5 lo (bv_unsigned sp) V3 MU5 WM5).
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
        assert (ST5c : stk psegsAS m5 lo (bv_unsigned sp - 112)).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 56, p + 64)] m4 m5 lo (bv_unsigned sp - 112) ST4c MU5 WM5).
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
        assert (CPo : call_postA DEPTH sp tp L RNG2 LB (k :: LBL) FK (fun a => p + 56 <= a < p + 64) lo m4 st2 d2 m5
                        (k :: LBL) fc B RNG2).
        { apply (GzDpostSeqA.gz_call_post_wrA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
                   sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                   W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
                   DEPTH 0 L RNG2 m4 m5 st2 d2 LB (k :: LBL) FK ra sp tp fc lo B (bv_unsigned sp)
                   (fun a => p + 56 <= a < p + 64) [(p + 56, p + 64)] PRE4 ltac:(lia) MU5 WM5); [| exact MI5 | exact ST5s].
          constructor; [| constructor]. cbn [fst snd]. right. split; [| intros a Ha; exact Ha].
          exists ks. split; [exact INB2|]. lia. }
        assert (HXL2 : forall a, GzCallA.gz_locale_fpA LOCPS tp a -> ~ (p + 56 <= a < p + 64)).
        { intros a Hl Ha. apply (X_OFFL L RNG2 _ _ m4 (GzCallA.to_ablockS ks) a V5 INB2); [| rewrite <- X1; exact Hl].
          destruct ks as [[pk Ak] nk].
          cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Aks, Sks |- *. lia. }
        destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                    errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                    LP_XSYS E_ZAPART DEPTH 0 DEPTH 0 L RNG2 RNG2 m4 st2 d2 LB (k :: LBL) FK
                    ra ra sp tp fc lo B (fun a => p + 56 <= a < p + 64) st2 d2 m5 (k :: LBL) fc PRE4 PIN4 CPo HXL2
                    ltac:(lia) X3 eq_refl eq_refl ltac:(lia) ltac:(lia))
          as (PRE5 & PIN5).
        apply (GzInitPf2A.gzi_p504A RNG2 _ p aa (bv_unsigned sp) m5);
          [exact RIMG4 | exact Hp0 | exact BLK5 | exact FPA4 | exact CIN5 |].
        apply ExecF.evtF_done. cbv beta. unfold GzInitPfA.gzi_ms.
         
        assert (PREf : call_preA FREE_DEPTH_A 0 L RNG2 m5 st2 d2 LB (k :: LBL) FK (wz GzInitPfA.GZI_520)
                         (wz (bv_unsigned sp - 112)) tp fc lo B).
        { apply (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                   rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH 0 FREE_DEPTH_A 0 L RNG2
                   m5 m5 st2 d2 LB (k :: LBL) FK ra (wz GzInitPfA.GZI_520) sp tp fc lo B PRE5 FPOS ltac:(lia) LO112).
          - lia.
          - rewrite URC. exact RC2.
          - exact (Gz_initKitSA.gziA_chg_refl m5 _ _).
          - exact MI5.
          - exact ST5c. }
        assert (LKB : ZHooksD.blk_lookup bi (DState.d_blocks d2) <> None).
        { rewrite EB2, EB1. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. discriminate. }
        assert (BMK : bmapA (DState.d_blocks d2) (k :: LBL) bi = Some k)
          by (rewrite EB2, EB1; apply Gz_initKitSA.gziA_bmap_new).
        assert (IDL : GzCloseCalleeSA.ids_listedA d2 (k :: LBL) [bi]).
        {  
          split; [constructor; [intros Hn; inversion Hn | constructor] |].
          intros b [<- | []]. split; [exact LKB | exists k; split; [exact BMK | left; reflexivity]]. }
        assert (A0K : bv_unsigned (wz aa) = LibBlkMapA.ab3_addr k) by (rewrite unsigned_lit by lia; exact (eq_sym EKA)).
        pose proof (HFREE (wz GzInitPfA.GZI_520) (wz (bv_unsigned sp - 112)) gp tp u0 u1 u2 (wz p) (wz (p + 44)) (wz aa)
                      (wz 0) b2 b3 b4 b5 b6 b7 (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) s6 (wz SHB)
                      (wz (shadow_of p + 5)) (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8))
                      u3 u4 u5 u6 F fc L RNG2 m5 st2 d2 LB (k :: LBL) FK bi k lo B IDL BMK A0K
                      ltac:(rewrite UP, USP; lia) ltac:(rewrite URC; exact (H_ROW520 L X13))
                      ltac:(rewrite URC; lia) ltac:(rewrite URC; exact RC3) PREf) as KF.
        unfold ImplA.implMDA in KF |- *.
        eapply ITreeAU2.implF_epost_mono; [exact KF|]. clear KF.
        intros [[r d'] st'] RNG' ms' H0.
        unfold gziD_QF. exists m5. split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact BLK5|].
        split; [exact C5|]. split; [exact CPo|]. split; [exact PRE5|]. split; [exact PIN5 | exact H0].
      +  
        intros [] d3 st3 RNG3 ms3 HQF. unfold gziD_QF in HQF.
        destruct HQF as (m5 & MU5 & WM5 & MI5 & BLK5 & C5 & CPo & PRE5 & PIN5 & HFP).
        cbv beta iota in HFP.
        destruct HFP as (w0 & w1 & w2 & wa0 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & F3 & fc3
                         & m6 & LBL3 & EM3 & CPf & FPf & _).
        subst ms3.
        destruct FPf as (ED3 & LKD3 & LST3 & BM3).
        assert (ES3 : DState.d_sched32 d3 = DState.d_sched32 d2) by (rewrite ED3; reflexivity).
        assert (EC3 : DState.d_cfg d3 = DState.d_cfg d2) by (rewrite ED3; reflexivity).
        assert (EA3 : DState.d_alloc_n d3 = DState.d_alloc_n d2) by (rewrite ED3; reflexivity).
        assert (ET3 : DState.d_t d3 = DState.d_t d2) by (rewrite ED3; reflexivity).
        assert (SWd3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3))) by (rewrite ET3; exact SWd2).
        assert (ETK : GzOpenS.GZERROR_TICKS <= 7) by (unfold GzOpenS.GZERROR_TICKS; lia).
        pose proof (@GzDpostSeqA.atop_hmA rc) as HM.
        assert (RP520 : ret_pc (wz GzInitPfA.GZI_520) = wz GzInitPfA.GZI_520) by (apply ret_pc_even; [lia | exact RC2]).
        rewrite RP520.
         
        assert (BMK : bmapA (DState.d_blocks d2) (k :: LBL) bi = Some k)
          by (rewrite EB2, EB1; apply Gz_initKitSA.gziA_bmap_new).
         
        assert (XKB : forall a, GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d2) (k :: LBL)) [bi] a ->
                        LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
        { intros a (b & k0 & Hb & Hk0 & Ha). destruct Hb as [<- | []].
          rewrite EB2, EB1, Gz_initKitSA.gziA_bmap_new in Hk0. injection Hk0 as <-. exact Ha. }
         
        assert (ST5c : stk psegsAS m5 lo (bv_unsigned sp - 112)).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 56, p + 64)] m4 m5 lo (bv_unsigned sp - 112) ST4c MU5 WM5).
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
        assert (FR5 : rw_cells psegsAS m5 (bv_unsigned sp - 112)
                        (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ FR4 MU5 WM5).
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
        assert (FR6 : rw_cells psegsAS m6 (bv_unsigned sp - 112)
                        (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
        { apply (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                   RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW FREE_DEPTH_A sp tp L RNG2 RNG3 LB (k :: LBL)
                   LBL3 FK (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d2) (k :: LBL)) [bi]) lo B m5 m6 st3 d3 fc3
                   (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPf X1);
            [lia | lia | unfold GzInitPfA.gzi_frame; cbn; lia | | exact FR5].
          intros a Ha Hx. pose proof (XKB a Hx) as Hka. lia. }
        pose proof (stk_of_rw_cells psegsAS m6 (bv_unsigned sp - 112) _ FR6) as S6.
        replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
          s11))) with (bv_unsigned sp) in S6 by (unfold GzInitPfA.gzi_frame; cbn; lia).
        pose proof CPf as ((_ & MI6 & ST6c & _) & _). rewrite unsigned_lit in ST6c by lia.
        destruct (Gz_initKitSA.gziA_lblk AI L RNG1 (ModelA.psa_m st1) LB (k :: LBL) FK m2 k Q5 (or_introl eq_refl))
          as (_ & _ & _ & KAM).
        assert (XSH5 : forall a, bv_unsigned sp - DEPTH <= a < bv_unsigned sp ->
                         ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d2) (k :: LBL)) [bi] (shadow_of a)).
        { intros a Ha Hx. pose proof (XKB _ Hx) as Hr. exact (shadow_apart _ _ _ _ a STKA KAM ltac:(lia) Hr). }
        assert (CP5 : call_postA DEPTH sp tp L RNG2 LB (k :: LBL) FK
                        (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d2) (k :: LBL)) [bi]) lo m5 st3 d3 m6 LBL3 fc3 B RNG3).
        { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                   errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
                   X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
                   DEPTH 0 FREE_DEPTH_A L RNG2 m5 m5 m6 st2 d2 LB (k :: LBL) FK ra sp tp fc fc3 lo B
                   _ _ st3 d3 LBL3 RNG3 PRE5 FPOS ltac:(lia) F8 LO112 (Gz_initKitSA.gziA_chg_refl m5 _ _) CPf S6
                   (fun a H => H) XSH5). }
         
        assert (RD : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; rewrite WMD; reflexivity).
        assert (AMB4 : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d1) (k :: LBL) b = Some k0 ->
                         amem_rng (LibBlkMapA.ab3_addr k0) (LibBlkMapA.ab3_size k0)) by (rewrite EB1; exact AMB2).
        assert (Hrep5 : repA m5 (bmapA (DState.d_blocks d2) (k :: LBL)) p g).
        { rewrite EB2. exact (Gz_initKitSA.gziA_rep_outv gz_defrep gz_infrep FDK FIK m4 m5 _ p g 0 Hrep4 IN0 OUT0 STR0 HB0 RD
                                AMB4 MU5 WM5 C5). }
        assert (HHEAP5 : GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d2) (k :: LBL)) g (k :: LBL))
          by (rewrite EB2; exact HHEAP4).
        pose proof PRE5 as [(T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8b & T9 & T10 & T11 & T12 & T13 & T14 & T15 & T16) _].
        pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m5 _ p g Hrep5 IN0 OUT0 STR0) as POS5.
        assert (BE5 : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d2) (k :: LBL) b = Some k0 ->
                        bmapA (DState.d_blocks d3) LBL3 b = Some k0 /\ In k0 (k :: LBL) /\ In k0 LBL3).
        { intros b k0 Hb Hk0.
          assert (Hb3 : bmapA (DState.d_blocks d3) LBL3 b = Some k0).
          { apply BM3; [intros [E | []]; exact (NBI b Hb (eq_sym E)) | exact Hk0]. }
          split; [exact Hb3|]. split; [exact (LibBlkMapA.bmapA_In _ _ _ _ Hk0) | exact (LibBlkMapA.bmapA_In _ _ _ _ Hb3)]. }
        assert (HXB5 : forall b k0 a, In b (gz_blks g) -> bmapA (DState.d_blocks d2) (k :: LBL) b = Some k0 ->
                         LibBlkMapA.ab3_addr k0 <= a < LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0 ->
                         ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d2) (k :: LBL)) [bi] a).
        { intros b k0 a Hb Hk0 Ha Hx. pose proof (XKB a Hx) as Hka.
          rewrite EB2, EB1, Gz_initKitSA.gziA_bmap_old in Hk0 by exact (NBI b Hb).
          destruct (HIN b Hb) as (k1 & Hk1 & INk1). rewrite Hk0 in Hk1. injection Hk1 as <-.
          destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k k0 Q5 INk1)
            as (_ & KAP & _ & _).
          clear - Hka Ha KAP. lia. }
        destruct (Gz_initKitSA.gziA_rep_keep_be AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                    RATPA rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP
                    X_OFFH FDK FIK FREE_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG2 RNG3 (ModelA.psa_m st2) LB
                    (k :: LBL) LBL3 FK (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d2) (k :: LBL)) [bi]) lo m5 m6 st3
                    _ _ d3 fc3 B p g T1 CPf X1 BE5 Hrep5 HHEAP5 POS5 HXB5)
          as (Hrep6 & HHEAP6).
        pose proof Hrep6 as (pa6 & ma6 & ia6 & oa6 & nx6 & sr6 & jk6 & hw6 & ef6 & rs6 & fn6 & ni6 & no6 & ao6 & e1 & e2
                             & e3 & e4 & Hs6 & Hc6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK6).
        pose proof CP5 as ((Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15) & _).
        destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                    rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG2 RNG3 LB (k :: LBL) LBL3 FK _ lo m5 m6 st3 d3 fc3 B p
                    (gz_self g) CP5 T15 ltac:(lia) Hs6)
          as (FPA6 & FP06).
        pose proof FP06 as (FS6 & FSS6 & RIMG6 & RSH6).
         
        assert (INBk : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB (k :: LBL) FK)).
        { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
        assert (HXL3 : forall a, GzCallA.gz_locale_fpA LOCPS tp a ->
                         ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d2) (k :: LBL)) [bi] a).
        { intros a Hl Hx. pose proof (XKB a Hx) as Hka.
          apply (X_OFFL L RNG2 _ _ m5 (GzCallA.to_ablockS k) a T1 INBk); [| rewrite <- X1; exact Hl].
          destruct k as [[pk Ak] nk].
          cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Hka |- *. lia. }
        destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                    errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                    LP_XSYS E_ZAPART DEPTH 0 DEPTH GzOpenS.GZERROR_TICKS L RNG2 RNG3 m5 st2 d2 LB (k :: LBL) FK
                    ra ra sp tp fc lo B _ st3 d3 m6 LBL3 fc3 PRE5 PIN5 CP5 HXL3
                    ltac:(lia) X3 ES3 EC3 ltac:(lia) ltac:(unfold GzOpenS.GZERROR_TICKS; lia))
          as (PRE6 & PIN6).
        pose proof PRE6 as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & GL6 & Z13 & Z14 & Z15 & Z16) _].
        pose proof gziD_ra252 as (RD0 & RD2).
        assert (URD : bv_unsigned (wz GzInitPfA.GZI_252) = GzInitPfA.GZI_252) by (apply unsigned_lit; lia).
        assert (PREe : call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG3 m6 st3 d3 LB LBL3 FK
                         (wz GzInitPfA.GZI_252) (wz (bv_unsigned sp - 112)) tp fc3 lo B).
        { apply (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                   rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH GzOpenS.GZERROR_TICKS
                   GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG3 m6 m6 st3 d3 LB LBL3 FK ra (wz GzInitPfA.GZI_252) sp tp fc3
                   lo B PRE6 EPOS ltac:(lia) LO112).
          - lia.
          - rewrite URD. exact RD2.
          - exact (Gz_initKitSA.gziA_chg_refl m6 _ _).
          - exact MI6.
          - exact ST6c. }
         
        assert (HLIT : In (AddrAS.d_gzwrite____str__4, GzWrite_m.MSG_OOM) RoLitSA.gz_ro_lits)
          by (unfold RoLitSA.gz_ro_lits; repeat (first [left; reflexivity | right])).
        assert (HXE : forall x, GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d3) LBL3) p g x -> AddrAS.img_hi <= x).
        { intros x Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL3 p g x HHEAP6 Hs6 Hx) as (k0 & INk0 & Hr & _).
          destruct (Gz_initKitSA.gziA_lblk AI L RNG3 _ LB LBL3 FK m6 k0 Y5 INk0) as (_ & K1 & _). lia. }
        destruct (GzErrLitPfA.gz_err_lit_branchA sched_fp errno_addrA sys_fpA glob_shzS str_out K_SOR K_LITSH RNG3 m6 aclientS
                    (GzCallA.gz_blocksA LB LBL3 FK) (Z_to_bv 64 (bv_unsigned sp - 112)) tp AddrAS.d_gzwrite____str__4
                    GzWrite_m.MSG_OOM (bmapA (DState.d_blocks d3) LBL3) p g HLIT MI6 GL6 RIMG6 RSH6 HXE)
          as (MC1 & MC2 & MC3 & (slack & MS1 & MS2 & MS3 & MS4 & MS5)).
        assert (UM : bv_unsigned (Z_to_bv 64 AddrAS.d_gzwrite____str__4) = AddrAS.d_gzwrite____str__4)
          by (apply unsigned_lit; lia).
        assert (MATOP : AddrAS.d_gzwrite____str__4 <= ATOP) by (unfold HIGHMEM_LO in *; lia).
         
        apply gziD_prefix.
        apply (GzInitPf2A.gzi_p520A RNG3 _ p (bv_unsigned sp) m6 F3 fc3 (wz GzInitPfA.GZI_520) gp tp w0 w1 w2 wa0 wa1 wa2
                 wa3 wa4 wa5 wa6 wa7 (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) s6 (wz (shadow_of p + 7))
                 (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) w3 w4 w5 w6 RIMG6).
        apply ExecF.evtF_done. cbv beta. unfold GzInitPfA.gzi_ms.
         
        pose proof (HGZE (Z_to_bv 64 GzInitPfA.GZI_252) (Z_to_bv 64 (bv_unsigned sp - 112)) gp tp w0 w1 w2
                      (Z_to_bv 64 p) (Z_to_bv 64 (p + 44)) (Z_to_bv 64 p) (Z_to_bv 64 (-4))
                      (Z_to_bv 64 AddrAS.d_gzwrite____str__4) wa3 wa4 wa5 wa6 wa7 (wz (p + 56)) (wz (p + 48)) (wz (p + 64))
                      (wz (p + 136)) s6 (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of p + 5)) (wz (shadow_of p + 7))
                      (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) w3 w4 w5 w6
                      F3 fc3 L RNG3 m6 st3 d3 LB LBL3 FK p g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) lo B eq_refl UP Hp0
                      ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_MEM_ERROR; lia)) as KE.
        specialize (KE ltac:(cbn [GzErrorCaseStmtSA.gzerr_msg_okA]; rewrite UM; split; [exact MC1|]; split; [exact MC2|]; split; [exact MATOP|];
                             split; [exact MC3|]; exists slack; split; [exact MS1|]; split; [exact MS2|];
                             split; [exact MS3|];
                             split; [unfold GzOpenSA.gz_msg_roA; split; apply Z.leb_le; vm_compute; reflexivity|];
                             split; [exact (K_LITWIN m6 _ _ GL6 HLIT)|]; split; [exact MS4 | exact MS5])
                       XC Hrep6 HHEAP6 PIN6 PREe).
         
        pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) (gz_blks g) XA
                      (Permutation_refl _)) as RL3.
        specialize (RL3 ltac:(intros s Es b; injection Es as <-; apply GzWriteRunPf.req_okT_of_bool;
                              unfold gz_msg_size; unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in XC;
                              assert (MLEN : Z.of_nat (length GzWrite_m.MSG_OOM) <= 40)
                                by (vm_compute; intros HC; discriminate HC);
                              apply andb_true_intro; split; apply Z.leb_le; lia)).
        destruct (RL3 (ZHooksS.gs0 d3) SWd3) as (a3g & gh3 & es3 & E3 & LG3 & SC3x & CF3x & EV3 & TK3 & NT3 & _ & _ & SW3
                                                 & HR3).
        destruct gh3 as [t3g sc3 cf3 sy3 er3 lg3]. cbn in SC3x, CF3x. subst sc3 cf3.
        refine (ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG3 gzst (Z * gzst) ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                  (fun a _ => ZIface.sret (-1, a)) d3 a3g t3g sy3 er3 lg3 (-1, a3g) t3g sy3 er3 [] st3 _ _ _ E3
                  (fun l => eq_refl) KE _).
         
        intros d4 st4 RNG4 ms4 (F' & fc' & FREG & (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e
                                                    & t3e & t4e & t5e & t6e & m7 & LBL4 & EMS7 & CPe & BKe & LKe & REP7
                                                    & HEAP7 & LKP7)).
        apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG4 _ ZHooksD.G0 _ (-1, a3g) d4 st4);
          [reflexivity|].
        assert (RP252 : ret_pc (Z_to_bv 64 GzInitPfA.GZI_252) = Z_to_bv 64 GzInitPfA.GZI_252)
          by (apply ret_pc_even; [lia | exact RD2]).
        rewrite RP252 in EMS7. subst ms4.
         
        pose proof CPe as ((_ & MI7 & ST7c & _) & _). rewrite unsigned_lit in ST7c by lia.
        assert (XFR : forall a, bv_unsigned sp - 112 <= a < bv_unsigned sp ->
                        ~ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d3) LBL3) p g a).
        { intros a Ha Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL3 p g a HHEAP6 Hs6 Hx) as (k0 & INk0 & Hr & _).
          destruct (Gz_initKitSA.gziA_lblk AI L RNG3 _ LB LBL3 FK m6 k0 Y5 INk0) as (_ & _ & K2 & _). lia. }
        assert (FR7 : rw_cells psegsAS m7 (bv_unsigned sp - 112)
                        (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
        { exact (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                   RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW GZERROR_DEPTH_A sp tp L RNG3 RNG4 LB LBL3 LBL4
                   FK (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d3) LBL3) p g) lo B m6 m7 st4 d4 fc'
                   (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPe X1 ltac:(lia) ltac:(lia)
                   ltac:(unfold GzInitPfA.gzi_frame; cbn; lia) XFR FR6). }
        pose proof (stk_of_rw_cells psegsAS m7 (bv_unsigned sp - 112) _ FR7) as S7.
        replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
          s11))) with (bv_unsigned sp) in S7 by (unfold GzInitPfA.gzi_frame; cbn; lia).
        assert (XSH7 : forall a, bv_unsigned sp - DEPTH <= a < bv_unsigned sp ->
                         ~ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d3) LBL3) p g (shadow_of a)).
        { intros a Ha Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL3 p g _ HHEAP6 Hs6 Hx) as (k0 & INk0 & Hr & _).
          destruct (Gz_initKitSA.gziA_lblk AI L RNG3 _ LB LBL3 FK m6 k0 Y5 INk0) as (_ & _ & _ & K3).
          exact (shadow_apart _ _ _ _ a STKA K3 ltac:(lia) Hr). }
        assert (CP7 : call_postA DEPTH sp tp L RNG3 LB LBL3 FK (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d3) LBL3) p g)
                        lo m6 st4 d4 m7 LBL4 fc' B RNG4).
        { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                   errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
                   X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
                   DEPTH GzOpenS.GZERROR_TICKS GZERROR_DEPTH_A L RNG3 m6 m6 m7 st3 d3 LB LBL3 FK ra sp tp fc3 fc' lo B
                   _ _ st4 d4 LBL4 RNG4 PRE6 EPOS ltac:(lia) E8 LO112 (Gz_initKitSA.gziA_chg_refl m6 _ _) CPe S7
                   (fun a H => H) XSH7). }
        destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                    rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG3 RNG4 LB LBL3 LBL4 FK _ lo m6 m7 st4 d4 fc' B p (gz_self a3g)
                    CP7 Z15 ltac:(lia) ltac:(destruct REP7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                                & _ & _ & HsE & _); exact HsE))
          as (FPA7 & FP07).
        pose proof FP07 as (FS7 & _ & RIMG7 & _).
        apply (GzInitPfA.gzi_p252A RNG4 _ p (bv_unsigned sp) m7 F' fc'); [exact RIMG7|].
        apply (GzInitPfA.gzi_epiA RNG4 _ p (bv_unsigned sp) lo m7 F' fc' j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact RIMG7 | exact (ExecF.rng_sub RNG4 lo _ (bv_unsigned sp - 112) 112 FS7 ltac:(lia) ltac:(lia))
          | exact MI7 | exact ST7c | lia | lia | exact FR7 |].
        intros ST7. apply ExecF.evtF_done. cbv beta.
         
        assert (HB3 : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k0 ->
                        bmapA (DState.d_blocks d3) LBL3 b = Some k0).
        { intros b k0 Hb Hk0. apply (proj1 (BE5 b k0 Hb ltac:(rewrite EB2, EB1, Gz_initKitSA.gziA_bmap_old by exact (NBI b Hb);
                                                             exact Hk0))). }
        assert (HB3' : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d3) LBL3 b = Some k0 ->
                         bmapA (DState.d_blocks d) LBL b = Some k0).
        { intros b k0 Hb Hk0. destruct (HIN b Hb) as (k1 & Hk1 & _). rewrite (HB3 b k1 Hb Hk1) in Hk0.
          injection Hk0 as <-. exact Hk1. }
         
        unfold GzWriteSA.gz_w_postA.
        exists t0e, t1e, t2e, a1e, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, F', fc', m7, LBL4.
        split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
        split.
        { pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                        errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG1 LB LBL
                        (k :: LBL) (k :: LBL) FK _ _ lo B m m2 m3 st1 st1 d1 d1 fc fc CP1 CP2) as CQ2.
          pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                        errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG2 LB LBL
                        (k :: LBL) (k :: LBL) FK _ _ lo B m m3 m4 st1 st2 d1 d2 fc fc CQ2 CP3) as CQ3.
          pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                        errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG2 RNG2 LB LBL
                        (k :: LBL) (k :: LBL) FK _ _ lo B m m4 m5 st2 st2 d2 d2 fc fc CQ3 CPo) as CQ4.
          pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                        errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG2 RNG3 LB LBL
                        (k :: LBL) LBL3 FK _ _ lo B m m5 m6 st2 st3 d2 d3 fc fc3 CQ4 CP5) as CQ5.
          pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                        errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG3 RNG4 LB LBL
                        LBL3 LBL4 FK _ _ lo B m m6 m7 st3 st4 d3 d4 fc3 fc' CQ5 CP7) as CQ7.
           
          pose proof (Gz_initKitSA.gziA_post_clip AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                        rt_cellsS glob_shzS aclientS A_NONCL DEPTH sp tp L RNG LB LBL FK _
                        (fun a => (p + 48 <= a < p + 64) \/ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d3) LBL3) p g a)
                        lo m st4 d4 m7 LBL4 fc' B RNG4 CQ7) as CQc.
          assert (CQ8 : call_postA DEPTH sp tp L RNG LB LBL FK
                          (fun a => (p + 48 <= a < p + 64) \/ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d3) LBL3) p g a)
                          lo m st4 d4 m7 LBL4 fc' B RNG4).
          { apply CQc.
            - intros a Ha. destruct Ha as [[[[[[] | H48] | []] | H56] | HK] | HE].
              + left. left. lia.
              + left. left. lia.
              + right. pose proof (XKB a HK) as Hka.
                apply (A_FRESH L L RNG RNG1 (ModelA.psa_m st) (ModelA.psa_m st1) (GzCallA.gz_blocksA LB LBL FK)
                         (GzCallA.gz_blocksA LB (k :: LBL) FK) m m2 k (bv_unsigned sp) a P1 Q5 INBk Hka).
                * intros (b & Hb & Hab).
                  destruct (Gz_initKitSA.gziA_new_apart_all AI L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k b Q5 Hb) as [H | H];
                    lia.
                * lia.
              + left. right. exact HE.
            - intros k0 a Hk0 Ha HX. destruct HX as [[[[[[] | H48] | []] | H56] | HK] | HE].
              + left. lia.
              + left. lia.
              + exfalso. pose proof (XKB a HK) as Hka.
                destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k k0 Q5 Hk0)
                  as (_ & KAP & _ & _).
                clear - Hka Ha KAP. lia.
              + right. exact HE. }
          eapply (Gz_initKitSA.gziA_post_weaken AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                    rt_cellsS glob_shzS A_MONO); [exact CQ8 |].
          intros a [Ha | Hx]; [left; lia|].
          destruct (Gz_initKitSA.gziA_errx_blk _ LBL3 p g a HHEAP6 Hs6 Hx) as (k0 & INk0 & Hr & [HcE | (b & Ho & Hb)]);
            [left; lia|].
          assert (Hbg : In b (gz_blks g))
            by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho).
          pose proof (HB3' b k0 Hbg Hb) as Hb0.
          right. exists b, k0. split; [exact Hbg|].
          split; [| split; [exact Hb0 | exact Hr]].
          intros E. subst b. rewrite Hks in Hb0. injection Hb0 as <-.
          pose proof (Hap (gz_self g) ks Ho Hks) as AP. clear - AP Aks Sks. lia. }
         
        assert (LKIN : forall (x : N) (bl : list (N * (aptrA * Z))) e,
                         ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl)).
        { intros x bl e. induction bl as [|[b' pq] bl IH]; cbn [ZHooksD.blk_lookup map fst]; [discriminate|].
          destruct (N.eqb_spec b' x) as [<- | _]; [intros _; left; reflexivity | intros H; right; exact (IH H)]. }
        assert (KNE : forall k0, In k0 LBL -> k0 <> k).
        { intros k0 Hk0 ->. apply IDK. exact (in_map (fun k3 : ablk3 => fst (fst k3)) LBL k Hk0). }
        split.
        {  
          intros x e Hx.
          assert (NXB : x <> bi) by (intros ->; exact (FRB (LKIN bi _ e Hx))).
          destruct (BK x e Hx) as [Hx1 | H]; [| right; intros k0 Hk0 Hid a Ha; exfalso; exact (H k0 Hk0 Hid a Ha)].
          destruct (BKm x e Hx1) as [Hx2 | H];
            [| right; intros k0 Hk0 Hid a Ha; exfalso; exact (H k0 (or_intror Hk0) Hid a Ha)].
          assert (Hx3 : ZHooksD.blk_lookup x (DState.d_blocks d3) = Some e).
          { rewrite LKD3. cbn [existsb]. replace (N.eqb x bi) with false by (symmetry; apply N.eqb_neq; exact NXB).
            cbn [orb]. exact Hx2. }
          destruct (BKe x e Hx3) as [Hx4 | H]; [left; exact Hx4 | right].
          intros k0 Hk0 Hid a Ha.
          assert (Hk03 : In k0 LBL3).
          { apply LST3; [right; exact Hk0|]. intros b [<- | []] E. rewrite BMK in E. injection E as E.
            exact (KNE k0 Hk0 (eq_sym E)). }
          pose proof (H k0 Hk03 Hid a Ha) as HxE.
          destruct (Gz_initKitSA.gziA_errx_blk _ LBL3 p g a HHEAP6 Hs6 HxE) as (k1 & INk1 & Hr & [HcE | (b & Ho & Hb)]);
            [left; lia|].
          assert (Hbg : In b (gz_blks g))
            by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho).
          pose proof (HB3' b k1 Hbg Hb) as Hb0.
          right. exists b, k1. split; [exact Hbg|].
          split; [| split; [exact Hb0 | exact Hr]].
          intros E. subst b. rewrite Hks in Hb0. injection Hb0 as <-.
          pose proof (Hap (gz_self g) ks Ho Hks) as AP. clear - AP Aks Sks. lia. }
        split.
        {  
          intros x e k0 H1 H2 H3.
          assert (NXB : x <> bi) by (intros ->; exact (FRB (LKIN bi _ e H1))).
          assert (H1' : ZHooksD.blk_lookup x (DState.d_blocks d3) = Some e).
          { rewrite LKD3. cbn [existsb]. replace (N.eqb x bi) with false by (symmetry; apply N.eqb_neq; exact NXB).
            cbn [orb]. rewrite EB2, EB1. cbn [ZHooksD.blk_lookup].
            replace (N.eqb bi x) with false by (symmetry; apply N.eqb_neq; intros E; exact (NXB (eq_sym E))).
            exact H1. }
          assert (H3' : bmapA (DState.d_blocks d3) LBL3 x = Some k0).
          { apply BM3; [intros [E | []]; exact (NXB (eq_sym E)) |].
            rewrite EB2, EB1, Gz_initKitSA.gziA_bmap_old by exact NXB. exact H3. }
          exact (LKe x e k0 H1' H2 H3'). }
         
        destruct HR3 as (_ & alloc & EA3g).
        pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc WW) as W3.
        rewrite <- EA3g in W3. pose proof W3 as ((MD3 & _) & _).
        split; [exact MD3|]. split; [exact REP7|]. split; [rewrite EA3g; exact HHV|].
        split; [| exact HEAP7]. split; [exact W3|].
        intros HS3. exfalso. apply HS3. rewrite EA3g. exact HSZ.
  Unshelve.
   
  destruct MRm as (Ebo & Efo & AB0 & AB8 & kb & junkb & ELB2 & EKAb & EKSb & ED2 & CBKb & SHKb). subst LBL2.
  assert (SWd2 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d2))) by (rewrite ED2; exact SWd1).
  assert (EB2 : DState.d_blocks d2 = (bo, (fst (fst kb), gz_want g)) :: DState.d_blocks d1) by (rewrite ED2; reflexivity).
  assert (ES2 : DState.d_sched32 d2 = DState.d_sched32 d1) by (rewrite ED2; reflexivity).
  assert (EC2 : DState.d_cfg d2 = DState.d_cfg d1) by (rewrite ED2; reflexivity).
  assert (EA2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + 1).
  { rewrite ED2. cbn [DState.d_alloc_n DState.sd_alloc_n]. rewrite DslBytes.m32_mod.
    apply Z.mod_small. unfold DslBytes.two32. lia. }
  assert (RP332 : ret_pc (Z_to_bv 64 GzInitPfA.GZI_332) = Z_to_bv 64 GzInitPfA.GZI_332)
    by (apply ret_pc_even; [lia | exact RB2]).
  rewrite RP332 in EMS2. subst ms2.
     
    pose proof CP as ((_ & _ & ST2c & _) & _). rewrite unsigned_lit in ST2c by lia.
    assert (ST3c : stk psegsAS m3 lo (bv_unsigned sp - 112)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 48, p + 56)] m2 m3 lo (bv_unsigned sp - 112) ST2c MU3 WM3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (FR3 : rw_cells psegsAS m3 (bv_unsigned sp - 112)
                    (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ FR2 MU3 WM3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (FR4 : rw_cells psegsAS m4 (bv_unsigned sp - 112)
                    (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { exact (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
               RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW TMALLOC_DEPTH_A sp tp L RNG1 RNG2 LB (k :: LBL)
               (kb :: k :: LBL) FK (fun _ => False) lo B m3 m4 st2 d2 fc
               (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPm X1
               ltac:(lia) ltac:(lia) ltac:(unfold GzInitPfA.gzi_frame; cbn; lia) (fun a _ HF => HF) FR3). }
    pose proof (stk_of_rw_cells psegsAS m4 (bv_unsigned sp - 112) _ FR4) as S4.
    replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11))) with (bv_unsigned sp) in S4 by (unfold GzInitPfA.gzi_frame; cbn; lia).
    assert (CP3 : call_postA DEPTH sp tp L RNG1 LB (k :: LBL) FK (fun _ => False) lo m3 st2 d2 m4 (kb :: k :: LBL) fc B
                    RNG2).
    { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
               X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
               DEPTH 1 TMALLOC_DEPTH_A L RNG1 m3 m3 m4 st1 d1 LB (k :: LBL) FK ra sp tp fc fc lo B
               (fun _ => False) (fun _ => False) st2 d2 (kb :: k :: LBL) RNG2 PRE3 TPOS ltac:(lia) T8 LO112
               (Gz_initKitSA.gziA_chg_refl m3 _ _) CPm S4 (fun a H => H) (fun a _ H => H)). }
    pose proof CP3 as ((V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & V10 & V11 & V12 & V13 & V14 & V15) & _).
    pose proof PRE3 as [(R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16) _].
     
    assert (Hrep3 : repA m3 (bmapA (DState.d_blocks d1) (k :: LBL)) p g).
    { rewrite EB1. exact (Gz_initKitSA.gziA_rep_inv gz_defrep gz_infrep FDK FIK m2 m3 _ p g aa Hrep2 IN0 OUT0 STR0 HB0
                            AV0 AMB2 MU3 WM3 C3). }
    assert (HHEAP3 : GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d1) (k :: LBL)) g (k :: LBL))
      by (rewrite EB1; exact HHEAP2).
    pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m3 _ p g Hrep3 IN0 OUT0 STR0) as POS3.
    destruct (Gz_initKitSA.gziA_rep_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA RATPA
                rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP X_OFFH
                ID_EQ FDK FIK TMALLOC_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG1 RNG2 (ModelA.psa_m st1) LB
                (k :: LBL) (kb :: k :: LBL) FK (fun _ => False) lo m3 m4 st2 d1 d2 fc B p g R1 CPm X1 BKm LKm R2 Hrep3
                HHEAP3 POS3 (fun _ _ _ _ _ _ H => H))
      as (Hrep4 & HHEAP4).
    rewrite EB2 in Hrep4, HHEAP4.
    pose proof Hrep4 as (pa4 & ma4 & ia4 & oa4 & nx4 & sr4 & jk4 & hw4 & ef4 & rs4 & fn4 & ni4 & no4 & ao4 & r1 & r2 & r3
                         & r4 & Hs4 & Hc4 & HL14 & HL24 & HL34 & HL44 & _ & _ & _ & _ & _ & BLK4).
    destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG1 RNG2 LB (k :: LBL) (kb :: k :: LBL) FK (fun _ => False) lo
                m3 m4 st2 d2 fc B p (gz_self g) CP3 R15 ltac:(lia) ltac:(rewrite EB2; exact Hs4))
      as (FPA4 & FP04).
    pose proof FP04 as (FS4 & FSS4 & RIMG4 & RSH4).
    assert (COUT4 : rw_cells psegsAS m4 (p + 56) [C8 (Z_to_bv 64 oa4)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m4 p _ 10 1 Hc4).
     
    destruct (Gz_initKitSA.gziA_lblk AI L RNG2 (ModelA.psa_m st2) LB (kb :: k :: LBL) FK m4 kb V5 (or_introl eq_refl))
      as (INBb & KBb1 & KBb2 & KBb3).
     
    destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH 1 DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG1 RNG2 m3 st1 d1 LB
                (k :: LBL) FK ra ra sp tp fc lo B (fun _ => False) st2 d2 m4 (kb :: k :: LBL) fc PRE3 PIN3 CP3
                (fun a _ H => H) ltac:(lia) X3 ltac:(rewrite ES2; reflexivity) ltac:(rewrite EC2; reflexivity)
                ltac:(lia) ltac:(unfold GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A; lia))
      as (PRE4 & PIN4).
  

  assert (RLD : GzRunFacts.gz_runL 5 5 ZHooksD.G0
                  (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                               {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                               (gz_level g) 8 31 8 (gz_strategy g))
                  ((gz_blks g ++ [bi]) ++ [bo])
                  (fun rd kept => GzWriteRunPf.dinit_rel ((gz_blks g ++ [bi]) ++ [bo]) rd kept
                                  /\ exists gh gh', Api14.deflateInit2_14_m (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0))
                                       {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                       (gz_level g) 8 31 8 (gz_strategy g) gh
                                       = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (rd, gh'))).
  { clear - WW. apply GzWriteRunPf.gz_runL_wit_t, GzWriteRunPf.dinit14_runL. }
  destruct (RLD (ZHooksS.gs0 d2) SWd2) as (a1d & gh1d & es1d & E1d & _ & _ & _ & _ & _ & _ & _ & _ & _ & HR1d).
   
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG2
            (option DeflateState.deflate_state * ZIface.ZRet) (Z * gzst) ZHooksD.G0
            (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                         {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                         (gz_level g) 8 31 8 (gz_strategy g))
            _ d2 5 5 0 0 ((gz_blks g ++ [bi]) ++ [bo])
            (fun rd kept => GzWriteRunPf.dinit_rel ((gz_blks g ++ [bi]) ++ [bo]) rd kept
                            /\ exists gh gh', Api14.deflateInit2_14_m (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0))
                                 {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                 (gz_level g) 8 31 8 (gz_strategy g) gh
                                 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (rd, gh'))
            (fun rd => match fst rd with
                       | Some ds => ((gz_blks g ++ [bi]) ++ [bo]) ++ gz_def_blks ds
                       | None => (gz_blks g ++ [bi]) ++ [bo] end)
            (fun _ => GzWriteRun.wrel g) st2
            (gziD_QD L RNG2 m4 st2 d2 LB (kb :: k :: LBL) FK ra sp gp tp F fc lo B p a2 g a1d));
    [exact SWd2 | | | | |].
  *  
    exact RLD.
  *  
    clear - WW WMD W2 W8 WDR WSK WAG WRS WFN AV0 OUT0 STR0 IN0 XA XC HD0 HSZ.
    intros [od zr] kept4 (DRL & gh0 & gh1 & EQI). unfold GzWriteRunPf.dinit_rel in DRL. cbn [fst snd] in DRL.
    cbv beta in EQI.
    destruct od as [ds|].
    ** destruct DRL as (-> & RC & CK & GH & HD & DV).
      apply GzSizeInv.deflateInit2_14_wcfg in EQI. unfold GzSizeInv.gz_wcfg in EQI. injection EQI as EWi ELi.
      cbv beta iota. rewrite RC, Z.eqb_refl.
      apply GzRunFacts.gz_runL_ret; [lia | lia |].
      unfold GzWriteRun.wrel. cbn [snd].
      split; [|split; [| split; [reflexivity | intros ES; change (gz_s32 (gz_err g)); exact ES]]].
      -- split; [|split].
         ++ unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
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
         ++ exact XA.
         ++ split; [cbn; intros z' ds' H; injection H as <- <-; split; [exact CK | exact DV] | exact XC].
      -- cbn [gz_blks gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in].
         eapply Permutation_trans; [apply GzWriteRunPf.blks_set_strm; exact STR0|]. apply Permutation_app_tail.
         eapply Permutation_trans; [apply GzWriteRunPf.blks_set_out; exact OUT0|]. apply Permutation_app_tail.
         apply GzWriteRunPf.blks_set_in. exact IN0.
    ** cbv beta iota.
      eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g ++ [bi]));
        [lia | lia | lia | |].
      -- cbn [fst].
         eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
      -- intros [] kept1 P1'.
         eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
           [lia | lia | lia | |].
         ++ eapply GzWriteRunPf.free_perm_runL; [| intros k0 Pk; exact Pk].
            eapply Permutation_trans; [exact P1' | apply Permutation_sym, Permutation_cons_append].
         ++ intros [] kept2 P2'.
            apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact P2'].
  *  
    clear - WW.
    intros [[ds|] zr]; cbv beta iota zeta; [destruct (ZIface.zr_rc zr =? ZIface.Z_OK)|];
      repeat (cbv beta iota zeta;
              first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                    | intros ?]
                    | GzWriteRunPf.lfr1 ]).
  *  
    apply gziD_prefix.
     
     
    apply (Gz_initWalkSA.gziA_p332n RNG2 _ p a2 (bv_unsigned sp) m4 F fc (Z_to_bv 64 oa4) (wz GzInitPfA.GZI_332)
             gp tp u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s2 (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) s6 s9
             (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) u3 u4 u5 u6 RIMG4 V2 Hp0 BLK4 FPA4 COUT4 ltac:(lia)).
    intros m5 MU5 WM5 MI5 BLK5 C5. split; [intros E; exfalso; lia | intros _].
     
    pose proof CPm as ((_ & _ & ST4c & _) & _). rewrite unsigned_lit in ST4c by lia.
    assert (USP : bv_unsigned (wz (bv_unsigned sp - 112)) = bv_unsigned sp - 112) by (apply unsigned_lit; lia).
    assert (UA0 : bv_unsigned (wz (p + 200)) = p + 200) by (apply unsigned_lit; lia).
    assert (UA1 : bv_unsigned (wz 0) = 0) by (apply unsigned_lit; lia).
    assert (UA2 : bv_unsigned (wz 24) = 24) by (apply unsigned_lit; lia).
    assert (ST5s : stk psegsAS m5 lo (bv_unsigned sp)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 56, p + 64)] m4 m5 lo
               (bv_unsigned sp) V3 MU5 WM5).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (ST5c : stk psegsAS m5 lo (bv_unsigned sp - 112)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 56, p + 64)] m4 m5 lo
               (bv_unsigned sp - 112) ST4c MU5 WM5).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (INBs4 : In (GzCallA.to_ablockS ks) (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK)).
    { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. right. right. exact INs. }
    assert (CPo : call_postA DEPTH sp tp L RNG2 LB (kb :: k :: LBL) FK (fun a => p + 56 <= a < p + 64) lo m4 st2 d2 m5
                    (kb :: k :: LBL) fc B RNG2).
    { apply (GzDpostSeqA.gz_call_post_wrA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
               sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
               W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
               DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG2 m4 m5 st2 d2 LB (kb :: k :: LBL) FK ra sp tp fc lo B
               (bv_unsigned sp) (fun a => p + 56 <= a < p + 64) [(p + 56, p + 64)] PRE4 ltac:(lia) MU5 WM5);
        [| exact MI5 | exact ST5s].
      constructor; [| constructor]. cbn [fst snd]. right. split; [| intros a Ha; exact Ha].
      exists ks. split; [exact INBs4|]. lia. }
    assert (HXL2 : forall a, GzCallA.gz_locale_fpA LOCPS tp a -> ~ (p + 56 <= a < p + 64)).
    { intros a Hl Ha. apply (X_OFFL L RNG2 _ _ m4 (GzCallA.to_ablockS ks) a V5 INBs4); [| rewrite <- X1; exact Hl].
      destruct ks as [[pk Ak] nk].
      cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd]
        in Aks, Sks |- *. lia. }
    destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A DEPTH
                GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG2 RNG2 m4 st2 d2 LB (kb :: k :: LBL) FK
                ra ra sp tp fc lo B (fun a => p + 56 <= a < p + 64) st2 d2 m5 (kb :: k :: LBL) fc PRE4 PIN4 CPo HXL2
                ltac:(lia) X3 eq_refl eq_refl ltac:(lia) ltac:(unfold GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A; lia))
      as (PRE5 & PIN5).
     
    pose proof CPo as ((_ & _ & _ & _ & AH5 & _ & _ & _ & _ & _ & _ & RT5 & _ & _ & _) & _).
    destruct (Gz_initKitSA.gziA_win_blk AI L RNG2 (ModelA.psa_m st2) (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK) m5 ks
                (p + 200) 24 AH5 INBs4 ltac:(lia) ltac:(lia) ltac:(lia))
      as (SZD & (AMD & NSZ & WIND) & WSR).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanMemset6a.am_win m5 (p + 200) 24 ltac:(lia) ltac:(lia)
                ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia) WIND)
      as (R2W & WR2W).
    destruct (Gz_initKitSA.gziA_strm_bytes m4 p g pa4 ma4 ia4 oa4 nx4 sr4 jk4 hw4 ef4 rs4 fn4 ni4 no4 ao4 r1 r2 r3 r4 Hc4
                HL34 HL44)
      as (j0 & jh & j1 & LJ0 & LJH & LJ1 & CJ04 & CJH4 & CJ14).
    assert (CJH5 : rw_cells psegsAS m5 (p + 200) [CB 24 jh]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CJH4 MU5 WM5).
      cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    destruct (HRTMS m5 RT5) as (RG1 & RG2 & RG3 & RG4 & RG5 & RG6).
    pose proof FPA4 as (FPB4 & _).
    assert (KH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo).
    { pose proof (@ATOP_range rc) as ARG. unfold ATOP_MIN, ATOP_MAX in ARG.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH. clear - ARG P9. lia. }
    unfold GzInitPfA.gzi_ms.
    eapply ExecF.evtF_cut.
    { change psegsAS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AMemsetW.amemset_spec RNG2 (wz GzInitPfA.GZI_380)
               (wz (bv_unsigned sp - 112)) gp tp u0 u1 u2 (wz p) (wz (p + 44)) (wz (p + 200)) (wz 0) (wz 24) b3 b4 b5 b6 b7
               (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) (wz (p + 96)) (wz SHB) (wz (shadow_of p + 5))
               (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) u3 u4 u5 u6 F fc m5 lo jh
               (64 * ((p + 200) / 64)) (64 * ((p + 200 + 24 + 63) / 64))).
      ** exact MI5.
      ** rewrite USP. exact ST5c.
      ** rewrite USP. lia.
      ** exact KH.
      ** exact RG1.
      ** exact RG2.
      ** exact RG3.
      ** exact RG4.
      ** exact RG5.
      ** exact RG6.
      ** rewrite UA0, UA2. exact CJH5.
      ** rewrite UA0, UA2, USP. left. lia.
      ** rewrite UA0, UA2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanMemset6a.am_app_blk; [lia | exact AMD].
      ** rewrite UA0, UA2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanMemset6a.am_unpoisoned_of_shz;
           [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SZD].
      ** rewrite UA2. lia.
      ** rewrite UA0, UA2. exact R2W.
      ** exact WR2W.
      ** exact RIMG4.
      ** rewrite USP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FS4 | lia | lia].
      ** rewrite UA0, UA2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FPB4 | lia | lia].
      ** exact WSR. }
    intros ms6 Hm6. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AMemsetW.amemset_post in Hm6.
    destruct Hm6 as (t0m & t1m & t2m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m6 & -> & MU6 & WM6
                     & MI6 & ST6c & Z6).
    rewrite USP, UA0, UA2 in MU6. rewrite USP in ST6c. rewrite UA0, UA1, UA2 in Z6.
    replace (p + 200 + 24) with (p + 224) in MU6 by lia.
    pose proof (Gz_initKitSA.gziA_zero3 m6 (p + 200) Z6) as Z3.
     
    assert (S5 : stk psegsAS m5 (bv_unsigned sp - 112) (bv_unsigned sp)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS [(p + 56, p + 64)] m4 m5
               (bv_unsigned sp - 112) (bv_unsigned sp) S4 MU5 WM5).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [lia | exact I]. }
    assert (S6 : stk psegsAS m6 (bv_unsigned sp - 112) (bv_unsigned sp)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6
               (bv_unsigned sp - 112) (bv_unsigned sp) S5 MU6 WM6).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [lia | split; [lia | exact I]]. }
    assert (ST6s : stk psegsAS m6 lo (bv_unsigned sp)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_merge psegsAS m6 lo (bv_unsigned sp - 112) (bv_unsigned sp));
        [exact ST6c | exact S6 | lia]. }
     
    assert (CPz : call_postA DEPTH sp tp L RNG2 LB (kb :: k :: LBL) FK (fun a => p + 200 <= a < p + 224) lo m5 st2 d2 m6
                    (kb :: k :: LBL) fc B RNG2).
    { apply (GzDpostSeqA.gz_call_post_wrA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
               sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
               W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
               DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG2 m5 m6 st2 d2 LB (kb :: k :: LBL) FK ra sp tp fc lo B
               (bv_unsigned sp - 112 - 2224) (fun a => p + 200 <= a < p + 224)
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] PRE5 ltac:(lia) MU6 WM6);
        [| exact MI6 | exact ST6s].
      constructor; [cbn [fst snd]; left; lia | constructor; [| constructor]].
      cbn [fst snd]. right. split; [| intros a Ha; exact Ha].
      exists ks. split; [exact INBs4|]. lia. }
    pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG2 RNG2 RNG2 LB
                  (kb :: k :: LBL) (kb :: k :: LBL) (kb :: k :: LBL) FK _ _ lo B m4 m5 m6 st2 st2 d2 d2 fc fc CPo CPz)
      as CPoz.
    assert (HXLz : forall a, GzCallA.gz_locale_fpA LOCPS tp a -> ~ (p + 200 <= a < p + 224)).
    { intros a Hl Ha. apply (X_OFFL L RNG2 _ _ m4 (GzCallA.to_ablockS ks) a V5 INBs4); [| rewrite <- X1; exact Hl].
      destruct ks as [[pk Ak] nk].
      cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd]
        in Aks, Sks |- *. lia. }
    destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A DEPTH
                GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG2 RNG2 m5 st2 d2 LB (kb :: k :: LBL) FK
                ra ra sp tp fc lo B (fun a => p + 200 <= a < p + 224) st2 d2 m6 (kb :: k :: LBL) fc PRE5 PIN5 CPz HXLz
                ltac:(lia) X3 eq_refl eq_refl ltac:(lia) ltac:(unfold GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A; lia))
      as (PRE6 & PIN6).
     
    pose proof gziD_ra380 as (RZ0 & RZ2).
    pose proof gziD_ra456 as (RD0 & RD2).
    assert (RP380 : ret_pc (wz GzInitPfA.GZI_380) = wz GzInitPfA.GZI_380) by (apply ret_pc_even; [lia | exact RZ2]).
    assert (URD : bv_unsigned (wz GzInitPfA.GZI_456) = GzInitPfA.GZI_456) by (apply unsigned_lit; lia).
    rewrite RP380.
    pose proof Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GLV & GST & _).
    unfold gz_s32 in GLV, GST.
    assert (BLK6 : gz_blkA m6 p).
    { pose proof BLK5 as (_ & _ & RV5).
      apply (gz_blkA_munch [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 p
               ltac:(lia)); [| exact BLK5 | exact MU6].
      intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside].
      pose proof (@ATOP_range rc) as ARG.
      clear - Hx RV5 ARG P9 LD DM M2224.
      unfold amem_rng, SHB, HIGHMEM_LO, ATOP_MIN, ATOP_MAX in *.
      repeat split; lia. }
    assert (CLV4 : rw_cells psegsAS m4 (p + 96) [C4 (wz (gz_level g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m4 p _ 18 1 Hc4).
    assert (CST4 : rw_cells psegsAS m4 (p + 100) [C4 (wz (gz_strategy g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m4 p _ 19 1 Hc4).
    assert (CLV6 : rw_cells psegsAS m6 (p + 96) [C4 (wz (gz_level g))]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _); [| exact MU6 | exact WM6 |].
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CLV4 MU5 WM5).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia.
      - cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    assert (CST6 : rw_cells psegsAS m6 (p + 100) [C4 (wz (gz_strategy g))]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _); [| exact MU6 | exact WM6 |].
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CST4 MU5 WM5).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia.
      - cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    apply (GzInitPf2A.gzi_p380A RNG2 _ p (bv_unsigned sp) m6 F fc (wz (gz_level g)) (wz (gz_strategy g))
             (wz GzInitPfA.GZI_380) gp tp t0m t1m t2m (wz (p + 200)) a1m a2m a3m a4m a5m a6m a7m
             (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8))
             t3m t4m t5m t6m RIMG4 Hp0 BLK6 FPA4 CLV6 CST6).
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.sx32_small (gz_level g)) by lia.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.sx32_small (gz_strategy g)) by lia.
    apply ExecF.evtF_done. cbv beta. unfold GzInitPfA.gzi_ms.
     
    pose proof CPz as ((_ & _ & _ & _ & AH6 & _ & _ & _ & _ & _ & _ & RT6 & GS6 & _ & _) & _).
    assert (CJ06 : rw_cells psegsAS m6 (p + 136) [CB 64 j0]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _); [| exact MU6 | exact WM6 |].
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CJ04 MU5 WM5).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia.
      - cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    assert (CJ16 : rw_cells psegsAS m6 (p + 224) [CB 24 j1]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _); [| exact MU6 | exact WM6 |].
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CJ14 MU5 WM5).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia.
      - cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    assert (C6 : rw_cells psegsAS m6 (p + 56) [C8 (wz a2)]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _ C5 MU6 WM6).
      cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    assert (PREd : call_preA DEFL_DEPTH_A GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG2 m6 st2 d2 LB (kb :: k :: LBL) FK
                     (wz GzInitPfA.GZI_456) (wz (bv_unsigned sp - 112)) tp fc lo B).
    { apply (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
               rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A
               DEFL_DEPTH_A GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A L RNG2 m6 m6 st2 d2 LB (kb :: k :: LBL) FK ra
               (wz GzInitPfA.GZI_456) sp tp fc lo B PRE6 DPOS ltac:(lia) LO112).
      - lia.
      - rewrite URD. exact RD2.
      - exact (Gz_initKitSA.gziA_chg_refl m6 _ _).
      - exact MI6.
      - exact ST6c. }
     
    assert (RD : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; rewrite WMD; reflexivity).
    assert (AMB6 : forall b k0, In b (gz_blks g) ->
                     bmapA ((bo, (fst (fst kb), gz_want g)) :: DState.d_blocks d1) (kb :: k :: LBL) b = Some k0 ->
                     amem_rng (LibBlkMapA.ab3_addr k0) (LibBlkMapA.ab3_size k0)).
    { intros b k0 Hb Hk0. pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hk0) as INk0.
      destruct (Gz_initKitSA.gziA_lblk AI L RNG2 _ LB (kb :: k :: LBL) FK m4 k0 V5 INk0) as (_ & _ & _ & K3).
      exact K3. }
    assert (Hrep5 : repA m5 (bmapA ((bo, (fst (fst kb), gz_want g)) :: DState.d_blocks d1) (kb :: k :: LBL)) p g)
      by exact (Gz_initKitSA.gziA_rep_outv gz_defrep gz_infrep FDK FIK m4 m5 _ p g a2 Hrep4 IN0 OUT0 STR0 HB0 RD AMB6
                  MU5 WM5 C5).
    pose proof Hrep4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & _ & _ & _ & _ & Hap4 & _).
    assert (CZ14 : rw_cells psegsAS m4 (p + 148) [CB 12 r3])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m4 p _ 28 1 Hc4).
    assert (CZ24 : rw_cells psegsAS m4 (p + 172) [CB 76 r4])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m4 p _ 31 1 Hc4).
    destruct (Gz_initKitSA.gziA_cb3_split m4 (p + 172) r4 HL44 CZ24) as (CZa4 & _ & CZc4).
    replace (p + 172 + 52) with (p + 224) in CZc4 by lia.
    assert (CZ16 : rw_cells psegsAS m6 (p + 148) [CB 12 r3]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _); [| exact MU6 | exact WM6 |].
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CZ14 MU5 WM5).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia.
      - cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    assert (CZa6 : rw_cells psegsAS m6 (p + 172) [CB 28 (firstn 28 r4)]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _); [| exact MU6 | exact WM6 |].
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CZa4 MU5 WM5).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia.
      - cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    assert (CZc6 : rw_cells psegsAS m6 (p + 224) [CB 24 (skipn 52 r4)]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
               [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _); [| exact MU6 | exact WM6 |].
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CZc4 MU5 WM5).
        cbn. repeat split; clear - PB P9 LD DM M2224; lia.
      - cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
    assert (LZa : length (firstn 28 r4) = 28%nat) by (rewrite firstn_length_le; [reflexivity | lia]).
    assert (LZb : length (repeat (Z_to_bv 8 0) 24) = 24%nat) by (rewrite repeat_length; reflexivity).
    assert (LZc : length (skipn 52 r4) = 24%nat) by (rewrite length_skipn, HL44; reflexivity).
    assert (CZ26 : rw_cells psegsAS m6 (p + 172) [CB 76 (firstn 28 r4 ++ repeat (Z_to_bv 8 0) 24 ++ skipn 52 r4)]).
    { apply (Gz_initKitSA.gziA_cb3_join m6 (p + 172) _ _ _ LZa LZb LZc CZa6).
      - replace (p + 172 + 28) with (p + 200) by lia. exact Z6.
      - replace (p + 172 + 52) with (p + 224) by lia. exact CZc6. }
    assert (LZ2 : length (firstn 28 r4 ++ repeat (Z_to_bv 8 0) 24 ++ skipn 52 r4) = 76%nat)
      by (rewrite !length_app, LZa, LZb, LZc; reflexivity).
    assert (STKW : amem_rng (bv_unsigned sp - 112 - 2224) 2224) by (clear - STKA DM M2224; unfold amem_rng in *; lia).
    assert (RW2 : amem_rng (p + 200) 24)
      by (pose proof (proj2 (proj2 BLK4)) as RVb; clear - RVb; unfold amem_rng in *; lia).
     
    assert (HBY : forall a, p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA
                    (bmapA ((bo, (fst (fst kb), gz_want g)) :: DState.d_blocks d1) (kb :: k :: LBL))
                    (GzStateBlkA.gz_ownedA g) a ->
                    exists lo0 n0, amem_rng lo0 n0 /\ lo0 <= a < lo0 + n0 /\ lo0 + n0 <= ATOP
                      /\ (p <= a < p + 248 \/ lo0 + n0 <= p \/ p + 248 <= lo0)).
    { intros a [Ha | (b & k0 & Hb & Hk0 & Ha)].
      - exists p, 248. split; [exact (proj2 (proj2 BLK4))|]. split; [exact Ha|]. destruct PB as (_ & PB1).
        split; [exact PB1 | left; exact Ha].
      - pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hk0) as INk0.
        destruct (Gz_initKitSA.gziA_lblk AI L RNG2 _ LB (kb :: k :: LBL) FK m4 k0 V5 INk0) as (_ & _ & K2 & K3).
        exists (LibBlkMapA.ab3_addr k0), (LibBlkMapA.ab3_size k0).
        split; [exact K3|]. split; [exact Ha|]. split; [exact K2|]. right. exact (Hap4 b k0 Hb Hk0). }
    assert (Hrep6 : repA m6 (bmapA ((bo, (fst (fst kb), gz_want g)) :: DState.d_blocks d1) (kb :: k :: LBL)) p g).
    { apply (Gz_initKitSA.gziA_rep_pads gz_defrep gz_infrep m5 m6 _ _ p g r3
               (firstn 28 r4 ++ repeat (Z_to_bv 8 0) 24 ++ skipn 52 r4) Hrep5 STR0 HB0 (fun _ _ => eq_refl)
               (GzStateKeepA.gz_wkeepA_of_wmono _ m5 m6 WM6)); [| | exact HL34 | exact LZ2 | exact CZ16 | exact CZ26].
      -  
        intros a Ha N1 N2. destruct (HBY a Ha) as (lo0 & n0 & AM0 & AM1 & AM2 & AM3).
        assert (A0 : 0 <= a) by (clear - AM0 AM1; unfold amem_rng, HIGHMEM_LO in AM0; lia).
        pose proof (@ATOP_hi rc) as AHI'.
        apply MU6. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside].
        rewrite wa_unsigned by (clear - A0 AM1 AM2 AHI'; lia).
        split; [clear - AM1 AM2 P9 LD DM M2224; lia | split; [clear - AM1 AM3 N1 N2; lia | exact I]].
      -  
        intros a Ha. destruct (HBY a Ha) as (lo0 & n0 & AM0 & AM1 & _ & _).
        assert (SB64 : 0 <= shadow_of a < 2 ^ 64).
        { clear - AM0 AM1. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia.
          change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        apply MU6. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside].
        rewrite wa_unsigned by exact SB64.
        split.
        + intros HH. apply (shadow_apart lo0 n0 (bv_unsigned sp - 112 - 2224) 2224 a AM0 STKW AM1). clear - HH. lia.
        + split; [intros HH; apply (shadow_apart lo0 n0 (p + 200) 24 a AM0 RW2 AM1); clear - HH; lia | exact I]. }
    rewrite <- EB2 in Hrep6.
    pose proof Gz_initKitSA.gziA_ver_rng as (VR0 & VR1).
    assert (PBK : exists k0, In k0 (LB ++ kb :: k :: LBL) /\ LibBlkMapA.ab3_addr k0 <= p + 136
                             /\ p + 136 + 112 <= LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0).
    { exists ks. split; [apply in_or_app; right; right; right; exact INs|]. clear - Aks Sks. lia. }
    pose proof (HDINIT (wz GzInitPfA.GZI_456) (wz (bv_unsigned sp - 112)) gp tp t0m t1m t2m (wz p) (wz (p + 44))
                  (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) (wz (p + 96)) (wz SHB) (wz (shadow_of p + 5))
                  (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) t3m t4m t5m t6m F fc L RNG2 m6 st2 d2
                  LB (kb :: k :: LBL) FK (p + 136) (gz_level g) (gz_strategy g) AddrAS.d_gzwrite____str__5 lo B j0 j1
                  (Gz_initKitSA.gziA_strm_join m6 p j0 j1 CJ06 Z3 CJ16)
                  ltac:(pose proof BLK6 as (P8m & _ & _); clear - P8m; lia) ltac:(lia) PBK
                  ltac:(lia) ltac:(lia) VR0 VR1 (Gz_initKitSA.gziA_ver_byte m6 MI6) (K_VERSH m6 GS6)
                  (GZA_DCFG L RNG2 _ _ m6 AH6) PREd) as KD0.
     
    pose proof (gziD_implMDA_leaves _ RNG2
                  (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                     (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                                  {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                  (gz_level g) 8 31 8 (gz_strategy g)))
                  d2 st2 _ _ KD0
                  (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD RESV) ModelA.afreeD _ ZHooksD.G0
                     (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
                                  {| ZIface.zc_input := []; ZIface.zc_avail_out := 0; ZIface.zc_strm := ZIface.zstrm0 |}
                                  (gz_level g) 8 31 8 (gz_strategy g))
                     d2 a1d gh1d E1d)) as KD.
    clear KD0.
    unfold ImplA.implMDA in KD |- *.
    eapply ITreeAU2.implF_epost_mono; [exact KD|]. clear KD.
    intros [[[os zr] d'] st'] RNG' ms' [H0 HLV].
    unfold gziD_QD. exists m5, m6.
    split; [exact MU5|]. split; [exact WM5|]. split; [exact MU6|]. split; [exact WM6|]. split; [exact MI6|].
    split; [exact BLK6|]. split; [exact Hrep6|]. split; [exact C6|]. split; [exact Z3|]. split; [exact CPoz|].
    split; [exact PRE6|].
    split; [exact PIN6|]. split; [exact H0 | exact (proj1 HLV)].
  * 

    intros [os zr] d3 st3 RNG3 ms3 HQD.
    unfold gziD_QD in HQD. cbv beta iota in HQD.
    destruct HQD as (m5 & m6 & MU5 & WM5 & MU6 & WM6 & MI6 & BLK6 & Hrep6 & C6 & Z3 & CPoz & PRE6 & PIN6
                     & (t0d & t1d & t2d & ra1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & fcd & m7 & LBL7
                        & EM7 & RCR & CPd & BKd & LKd & TKd & ESd & ECd & KPd & DC7 & RES) & FAd).
    cbn [fst] in FAd.
    subst ms3.
    pose proof gziD_ra456 as (RD0 & RD2).
    assert (RP456 : ret_pc (wz GzInitPfA.GZI_456) = wz GzInitPfA.GZI_456) by (apply ret_pc_even; [lia | exact RD2]).
    rewrite RP456.
     
    assert (WIN : exists j1 j2 : list byte, rw_cells psegsAS m7 (p + 136 + 16) [CB 8 j1]
                                            /\ rw_cells psegsAS m7 (p + 136 + 40) [CB 72 j2]).
    { destruct os as [ds|].
      - destruct RES as (_ & _ & _ & _ & _ & jx1 & jx2 & Cx1 & Cx2). exists jx1, jx2. split; [exact Cx1 | exact Cx2].
      - destruct RES as (_ & _ & jx1 & jx2 & Cx1 & Cx2). exists jx1, jx2. split; [exact Cx1 | exact Cx2]. }
    destruct WIN as (j1f & j2f & CJ1f & CJ2f).
       pose proof CPd as ((_ & MI7 & ST7c & _ & AH7 & REL7 & _ & SC7 & _ & _ & _ & RT7 & GS7 & _ & _) & _).
       rewrite unsigned_lit in ST7c by lia.
       assert (SWd3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3))) by exact (W_SYSWF _ _ SC7).
        
       assert (FR5 : rw_cells psegsAS m5 (bv_unsigned sp - 112)
                       (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ FR4 MU5 WM5).
         cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
       assert (FR6 : rw_cells psegsAS m6 (bv_unsigned sp - 112)
                       (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                  [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _ FR5 MU6 WM6).
         cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | split; [right; lia | exact I]]. }
       assert (FR7 : rw_cells psegsAS m7 (bv_unsigned sp - 112)
                       (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
       { apply (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW DEFL_DEPTH_A sp tp L RNG2 RNG3 LB (kb :: k :: LBL)
                  LBL7 FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo B m6 m7 st3 d3 fcd
                  (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPd X1);
           [lia | lia | unfold GzInitPfA.gzi_frame; cbn; lia | | exact FR6].
         intros a Ha Hx. unfold GzDeflInitCallSA.gzdi_winA in Hx. clear - Ha Hx PB P9 LO112. lia. }
       pose proof (stk_of_rw_cells psegsAS m7 (bv_unsigned sp - 112) _ FR7) as S7.
       replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11))) with (bv_unsigned sp) in S7 by (unfold GzInitPfA.gzi_frame; cbn; lia).
        
       assert (XSH7 : forall a, bv_unsigned sp - DEPTH <= a < bv_unsigned sp ->
                        ~ GzDeflInitCallSA.gzdi_winA (p + 136) (shadow_of a)).
       { intros a Ha Hx. unfold GzDeflInitCallSA.gzdi_winA in Hx.
         assert (Hr : p <= shadow_of a < p + 248) by (clear - Hx; lia).
         exact (shadow_apart _ _ _ _ a STKA (proj2 (proj2 BLK4)) ltac:(clear - Ha; lia) Hr). }
       assert (CP7 : call_postA DEPTH sp tp L RNG2 LB (kb :: k :: LBL) FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 st3
                       d3 m7 LBL7 fcd B RNG3).
       { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                  errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
                  X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
                  DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A DEFL_DEPTH_A L RNG2 m6 m6 m7 st2 d2 LB (kb :: k :: LBL) FK
                  ra sp tp fc fcd lo B _ _ st3 d3 LBL7 RNG3 PRE6 DPOS ltac:(lia) D8 LO112
                  (Gz_initKitSA.gziA_chg_refl m6 _ _) CPd S7 (fun a H => H) XSH7). }
        
       pose proof CPoz as ((_ & _ & _ & _ & AH6 & REL6 & _) & _).
       assert (HHEAP6 : GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d2) (kb :: k :: LBL)) g (kb :: k :: LBL))
         by (rewrite EB2; exact HHEAP4).
       pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m6 _ p g Hrep6 IN0 OUT0 STR0) as POS6.
       pose proof Hrep6 as (pa6 & ma6 & ia6 & oa6 & nx6 & sr6 & jk6 & hw6 & ef6 & rs6 & fn6 & ni6 & no6 & ao6 & e1 & e2 & e3
                            & e4 & Hs6 & Hc6 & _ & _ & HL36 & HL46 & _).
       assert (CZ16 : rw_cells psegsAS m6 (p + 148) [CB 12 e3])
         by exact (GzqRepCellsP.rw_cells_slice psegsAS m6 p _ 28 1 Hc6).
       assert (CZ26 : rw_cells psegsAS m6 (p + 172) [CB 76 e4])
         by exact (GzqRepCellsP.rw_cells_slice psegsAS m6 p _ 31 1 Hc6).
       destruct (Gz_initKitSA.gziA_cb2_split m6 (p + 148) 4 8 e3 HL36 CZ16) as (CZ1a & _).
       destruct (Gz_initKitSA.gziA_cb2_split m6 (p + 172) 4 72 e4 HL46 CZ26) as (CZ2a & _).
       assert (CZ1b : rw_cells psegsAS m7 (p + 148) [CB 4 (firstn 4 e3)]).
       { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH DEFL_DEPTH_A
                  (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG2 RNG3 (ModelA.psa_m st2) LB (kb :: k :: LBL) LBL7
                  FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 m7 st3 d3 fcd B ks (p + 148) _ AH6 CPd X1
                  (or_intror (or_intror INs)));
           [rewrite Aks; lia | change (Z.of_nat (cells_size [CB 4 (firstn 4 e3)])) with 4; rewrite Aks; lia
           | | exact CZ1a].
         intros a Ha Hx. unfold GzDeflInitCallSA.gzdi_winA in Hx. cbv beta in Ha.
         change (Z.of_nat (cells_size [CB 4 (firstn 4 e3)])) with 4 in Ha. clear - Ha Hx. lia. }
       assert (CZ2b : rw_cells psegsAS m7 (p + 172) [CB 4 (firstn 4 e4)]).
       { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH DEFL_DEPTH_A
                  (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG2 RNG3 (ModelA.psa_m st2) LB (kb :: k :: LBL) LBL7
                  FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 m7 st3 d3 fcd B ks (p + 172) _ AH6 CPd X1
                  (or_intror (or_intror INs)));
           [rewrite Aks; lia | change (Z.of_nat (cells_size [CB 4 (firstn 4 e4)])) with 4; rewrite Aks; lia
           | | exact CZ2a].
         intros a Ha Hx. unfold GzDeflInitCallSA.gzdi_winA in Hx. cbv beta in Ha.
         change (Z.of_nat (cells_size [CB 4 (firstn 4 e4)])) with 4 in Ha. clear - Ha Hx. lia. }
       assert (LJ1f : length j1f = 8%nat) by (destruct CJ1f as ((WF & _) & _); exact (proj1 WF)).
       assert (LJ2f : length j2f = 72%nat) by (destruct CJ2f as ((WF & _) & _); exact (proj1 WF)).
       assert (LE3 : length (firstn 4 e3) = 4%nat) by (rewrite firstn_length_le; [reflexivity | lia]).
       assert (LE4 : length (firstn 4 e4) = 4%nat) by (rewrite firstn_length_le; [reflexivity | lia]).
       assert (CZ17 : rw_cells psegsAS m7 (p + 148) [CB 12 (firstn 4 e3 ++ j1f)]).
       { apply (Gz_initKitSA.gziA_cb2_join m7 (p + 148) 4 8 _ _ LE3 LJ1f CZ1b).
         replace (p + 148 + Z.of_nat 4) with (p + 136 + 16) by lia. exact CJ1f. }
       assert (CZ27 : rw_cells psegsAS m7 (p + 172) [CB 76 (firstn 4 e4 ++ j2f)]).
       { apply (Gz_initKitSA.gziA_cb2_join m7 (p + 172) 4 72 _ _ LE4 LJ2f CZ2b).
         replace (p + 172 + Z.of_nat 4) with (p + 136 + 40) by lia. exact CJ2f. }
       assert (LZ17 : length (firstn 4 e3 ++ j1f) = 12%nat) by (rewrite length_app, LE3, LJ1f; reflexivity).
       assert (LZ27 : length (firstn 4 e4 ++ j2f) = 76%nat) by (rewrite length_app, LE4, LJ2f; reflexivity).
       assert (BKdw : GzCallA.gz_bkeepA d2 d3 (kb :: k :: LBL) (GzDeflInitCallSA.gzdi_winA (p + 136))).
       { intros x e Hx. destruct (BKd x e Hx) as [H | H]; [left; exact H | right].
         intros k0 Hk0 Hid a Ha. exfalso. exact (H k0 Hk0 Hid a Ha). }
       destruct (Gz_initKitSA.gziA_rep_keep_pads AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                   RATPA rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP
                   X_OFFH ID_EQ DEFL_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG2 RNG3 (ModelA.psa_m st2) LB
                   (kb :: k :: LBL) LBL7 FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 m7 st3 d2 d3 fcd B p g
                   (firstn 4 e3 ++ j1f) (firstn 4 e4 ++ j2f) AH6 CPd X1 BKdw LKd REL6 Hrep6 HHEAP6 POS6 STR0 HB0
                   ltac:(intros a Ha; unfold GzDeflInitCallSA.gzdi_winA in Ha; lia) LZ17 LZ27 CZ17 CZ27)
         as (Hrep7 & HHEAP7 & BMK7).
       pose proof Hrep7 as (pa7 & ma7 & ia7 & oa7 & nx7 & sr7 & jk7 & hw7 & ef7 & rs7 & fn7 & ni7 & no7 & ao7 & q7a & q7b
                            & q7c & q7d & Hs7 & Hc7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK7).
        
       pose proof PRE6 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FP06 & _) _].
       destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                   rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG2 RNG3 LB (kb :: k :: LBL) LBL7 FK _ lo m6 m7 st3 d3
                   fcd B p (gz_self g) CP7 FP06 ltac:(clear - LOA; lia) Hs7)
         as (FPA7 & FP07).
       pose proof FP07 as (FS7 & FSS7 & RIMG7 & RSH7).
       assert (C7 : rw_cells psegsAS m7 (p + 56) [C8 (wz a2)]).
       { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH DEFL_DEPTH_A
                  (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG2 RNG3 (ModelA.psa_m st2) LB (kb :: k :: LBL) LBL7
                  FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 m7 st3 d3 fcd B ks (p + 56) _ AH6 CPd X1
                  (or_intror (or_intror INs)));
           [rewrite Aks; lia | change (Z.of_nat (cells_size [C8 (wz a2)])) with 8; rewrite Aks; lia | | exact C6].
         intros a Ha Hx. unfold GzDeflInitCallSA.gzdi_winA in Hx. cbv beta in Ha.
         change (Z.of_nat (cells_size [C8 (wz a2)])) with 8 in Ha. clear - Ha Hx. lia. }
        
       assert (CIN4 : rw_cells psegsAS m4 (p + 48) [C8 (wz aa)]).
       { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH TMALLOC_DEPTH_A
                  (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG1 RNG2 (ModelA.psa_m st1) LB (k :: LBL) (kb :: k :: LBL) FK
                  (fun _ => False) lo m3 m4 st2 d2 fc B ks (p + 48) _ R1 CPm X1 (or_intror INs));
           [rewrite Aks; lia | change (Z.of_nat (cells_size [C8 (wz aa)])) with 8; rewrite Aks; lia | intros a _ [] | exact C3]. }
       assert (CIN6 : rw_cells psegsAS m6 (p + 48) [C8 (wz aa)]).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                  [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _); [| exact MU6 | exact WM6 |].
         - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CIN4 MU5 WM5).
           cbn. repeat split; clear - PB P9 LD DM M2224; lia.
         - cbn. repeat split; clear - PB P9 LD DM M2224; lia. }
       assert (CIN7 : rw_cells psegsAS m7 (p + 48) [C8 (wz aa)]).
       { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH DEFL_DEPTH_A
                  (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG2 RNG3 (ModelA.psa_m st2) LB (kb :: k :: LBL) LBL7
                  FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 m7 st3 d3 fcd B ks (p + 48) _ AH6 CPd X1
                  (or_intror (or_intror INs)));
           [rewrite Aks; lia | change (Z.of_nat (cells_size [C8 (wz aa)])) with 8; rewrite Aks; lia | | exact CIN6].
         intros a Ha Hx. unfold GzDeflInitCallSA.gzdi_winA in Hx. cbv beta in Ha.
         change (Z.of_nat (cells_size [C8 (wz aa)])) with 8 in Ha. clear - Ha Hx. lia. }
        
       assert (INBs6 : In (GzCallA.to_ablockS ks) (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK)).
       { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. right. right. exact INs. }
       assert (HXL7 : forall a, GzCallA.gz_locale_fpA LOCPS tp a -> ~ GzDeflInitCallSA.gzdi_winA (p + 136) a).
       { intros a Hl Ha. apply (X_OFFL L RNG2 _ _ m6 (GzCallA.to_ablockS ks) a AH6 INBs6); [| rewrite <- X1; exact Hl].
         unfold GzDeflInitCallSA.gzdi_winA in Ha. clear - Aks Sks Ha. destruct ks as [[pk Ak] nk].
         cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd]
           in Aks, Sks |- *. lia. }
       destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                   errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                   LP_XSYS E_ZAPART DEPTH GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A DEPTH 0 L RNG2 RNG3 m6 st2 d2 LB
                   (kb :: k :: LBL) FK ra ra sp tp fc lo B (GzDeflInitCallSA.gzdi_winA (p + 136)) st3 d3 m7 LBL7
                   fcd PRE6 PIN6 CP7 HXL7 ltac:(lia) X3 ESd ECd ltac:(lia)
                   ltac:(unfold GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A in TKd; lia))
         as (PRE7 & PIN7).
    destruct os as [ds|].
    --  
       destruct RES as (RCOK & DREP & DGZ & DBLKS & DEXL & _ & _ & _ & _).
        
       rewrite <- FAd in HR1d.
       destruct HR1d as (DRL & gh0 & gh1 & EQI). unfold GzWriteRunPf.dinit_rel in DRL. cbn [fst snd] in DRL.
       destruct DRL as (KEPTd & RC & CK & GH & HD & DV).
       pose proof EQI as EQI'. apply GzSizeInv.deflateInit2_14_wcfg in EQI'. unfold GzSizeInv.gz_wcfg in EQI'.
       injection EQI' as EWi ELi.
        
       eapply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG3 _ ZHooksD.G0 _ _ d3 st3);
         [cbv beta; rewrite RCOK; reflexivity|].
        
       apply (GzInitPf2A.gzi_p456A RNG3 _ p (ZIface.zr_rc zr) a2 (bv_unsigned sp) m7 F fcd (wz GzInitPfA.GZI_456) gp tp
                t0d t1d t2d ra1d a2d a3d a4d a5d a6d a7d (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) (wz (p + 96))
                (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) t3d t4d t5d t6d RIMG7 Hp0 BLK7 FPA7 C7 RCR).
       2: { intros RNZ. exfalso. apply RNZ. rewrite RCOK. reflexivity. }
       intros RZ0. rewrite RZ0.
       assert (CDI7 : rw_cells psegsAS m7 (p + 64) [C4 (Z_to_bv 64 (gz_direct g))])
         by exact (GzqRepCellsP.rw_cells_slice psegsAS m7 p _ 11 1 Hc7).
       rewrite HD0 in CDI7.
       eapply (Gz_initWalkSA.gziA_p532n RNG3 _ p (gz_want g) a2 (bv_unsigned sp) m7 F fcd);
         [exact RIMG7 | exact MI7 | exact Hp0 | exact BLK7 | exact FPA7 | exact CDI7
         | exact (GzqRepCellsP.rw_cells_slice psegsAS m7 p _ 26 1 Hc7)
         | exact (GzqRepCellsP.rw_cells_slice psegsAS m7 p _ 8 1 Hc7)
         | exact WR
         | exact (GzqRepCellsP.rw_cells_slice psegsAS m7 p _ 7 1 Hc7)
         | exact (GzqRepCellsP.rw_cells_slice psegsAS m7 p _ 30 1 Hc7)
         | exact C7
         | exact (GzqRepCellsP.rw_cells_slice psegsAS m7 p _ 29 1 Hc7)
         | exact (GzqRepCellsP.rw_cells_slice psegsAS m7 p _ 2 1 Hc7) |].
       intros m8 y11 y13 MU8 WM8 MI8 BLK8 CDI8 CNI8 CWT8 CSZ8 CAO8 COUT8 CNO8 CNX8.
        
       assert (ST8c : stk psegsAS m8 lo (bv_unsigned sp - 112)).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS
                  [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]
                  m7 m8 lo (bv_unsigned sp - 112) ST7c MU8 WM8).
         cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from].
         repeat split; clear - PB P9 LD LOA LO112; lia. }
       assert (FR8 : rw_cells psegsAS m8 (bv_unsigned sp - 112)
                       (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                  [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]
                  m7 m8 _ _ FR7 MU8 WM8).
         cbn. repeat split; clear - PB P9 LD LOA LO112; lia. }
       apply (GzInitPfA.gzi_epiA RNG3 _ p (bv_unsigned sp) lo m8 F fcd j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
         [exact RIMG7 | exact (ExecF.rng_sub RNG3 lo _ (bv_unsigned sp - 112) 112 FS7 ltac:(lia) ltac:(lia))
         | exact MI8 | exact ST8c | lia | lia | exact FR8 |].
       intros ST8. apply ExecF.evtF_done. cbv beta.
        
       pose proof CP7 as ((_ & _ & ST7s & _) & _).
       assert (ST8s : stk psegsAS m8 lo (bv_unsigned sp)).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAS
                  [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]
                  m7 m8 lo (bv_unsigned sp) ST7s MU8 WM8).
         cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from].
         repeat split; clear - PB P9 LD LOA LO112; lia. }
       pose proof Hs7 as (ks7 & Hks7 & Aks7 & Sks7).
       assert (INBs7 : In (GzCallA.to_ablockS ks7) (GzCallA.gz_blocksA LB LBL7 FK)).
       { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
         exact (LibBlkMapA.bmapA_In _ _ _ _ Hks7). }
       assert (CPset : call_postA DEPTH sp tp L RNG3 LB LBL7 FK (fun a => p <= a < p + 248) lo m7 st3 d3 m8 LBL7 fcd B
                         RNG3).
       { apply (GzDpostSeqA.gz_call_post_wrA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
                  rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                  aresv_okS W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
                  DEPTH 0 L RNG3 m7 m8 st3 d3 LB LBL7 FK ra sp tp fcd lo B (bv_unsigned sp)
                  (fun a => p <= a < p + 248)
                  [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]
                  PRE7 ltac:(lia) MU8 WM8); [| exact MI8 | exact ST8s].
         repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right;
           (split; [exists ks7; split; [exact INBs7 | clear - Aks7 Sks7; lia] | intros a Ha; clear - Ha; lia]). }
        
       unfold GzWriteSA.gz_w_postA.
       do 18 eexists.
       split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
       split.
       { pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                       errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG1 LB LBL
                       (k :: LBL) (k :: LBL) FK _ _ lo B m m2 m3 st1 st1 d1 d1 fc fc CP1 CP2) as CQ2.
         pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                       errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG2 LB LBL
                       (k :: LBL) (kb :: k :: LBL) FK _ _ lo B m m3 m4 st1 st2 d1 d2 fc fc CQ2 CP3) as CQ3.
         pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                       errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG2 RNG2 LB LBL
                       (kb :: k :: LBL) (kb :: k :: LBL) FK _ _ lo B m m4 m6 st2 st2 d2 d2 fc fc CQ3 CPoz) as CQ4.
         pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                       errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG2 RNG3 LB LBL
                       (kb :: k :: LBL) LBL7 FK _ _ lo B m m6 m7 st2 st3 d2 d3 fc fcd CQ4 CP7) as CQ5.
         pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                       errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG3 RNG3 LB LBL
                       LBL7 LBL7 FK _ _ lo B m m7 m8 st3 st3 d3 d3 fcd fcd CQ5 CPset) as CQ6.
         eapply (Gz_initKitSA.gziA_post_weaken AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                   rt_cellsS glob_shzS A_MONO); [exact CQ6 |].
         intros a Ha. left.
         destruct Ha as [[[[[[] | H48] | []] | [H56 | H200]] | HDw] | HS];
           [clear - H48 | clear - H56 | clear - H200 | unfold GzDeflInitCallSA.gzdi_winA in HDw; clear - HDw
           | clear - HS]; lia. }
        
       assert (LIN : forall (x : N) (bl : list (N * (aptrA * Z))) e,
                       ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl)).
       { intros x bl e. induction bl as [|[b' pq] bl IH]; cbn [ZHooksD.blk_lookup map fst]; [discriminate|].
         destruct (N.eqb_spec b' x) as [<- | _]; [intros _; left; reflexivity | intros H; right; exact (IH H)]. }
       assert (FRBo : ~ In bo (map fst (DState.d_blocks d))).
       { intros Hin. apply in_map_iff in Hin as (x & Ex & Hx). pose proof X11 as (FAx & _).
         rewrite Forall_forall in FAx. specialize (FAx x Hx). rewrite Ex, Ebo, EA1 in FAx.
         rewrite Z2N.id in FAx by (clear - AN0; lia). clear - FAx; lia. }
       assert (LK2 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                       x <> bi /\ x <> bo /\ ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e).
       { intros x e Hx.
         assert (NXB : x <> bi) by (intros ->; exact (FRB (LIN bi _ e Hx))).
         assert (NXO : x <> bo) by (intros ->; exact (FRBo (LIN bo _ e Hx))).
         split; [exact NXB|]. split; [exact NXO|].
         rewrite EB2, EB1. cbn [ZHooksD.blk_lookup].
         replace (N.eqb bo x) with false by (symmetry; apply N.eqb_neq; intros E; exact (NXO (eq_sym E))).
         replace (N.eqb bi x) with false by (symmetry; apply N.eqb_neq; intros E; exact (NXB (eq_sym E))).
         exact Hx. }
       split.
       {  
         intros x e Hx. left. destruct (LK2 x e Hx) as (_ & _ & Hx2). exact (KPd x e Hx2). }
       split.
       {  
         intros x e k0 H1 H2 H3. destruct (LK2 x e H1) as (NXB & NXO & Hx2).
         apply (LKd x e k0 Hx2 H2).
         rewrite EB2, Gz_initKitSA.gziA_bmap_old by exact NXO.
         rewrite EB1, Gz_initKitSA.gziA_bmap_old by exact NXB. exact H3. }
        
       assert (LKI2s : ZHooksD.blk_lookup bi (DState.d_blocks d2) = Some (fst (fst k), 2 * gz_want g)).
       { assert (BNOs : bo <> bi).
         { intros E. rewrite Ebo, Ebi, EA1 in E. apply (f_equal Z.of_N) in E.
           rewrite !Z2N.id in E by (clear - AN0; lia). clear - E; lia. }
         rewrite EB2, EB1. cbn [ZHooksD.blk_lookup].
         replace (N.eqb bo bi) with false by (symmetry; apply N.eqb_neq; exact BNOs).
         rewrite N.eqb_refl. reflexivity. }
       pose proof (KPd bi _ LKI2s) as LKI3s.
       destruct (LibBlkMapKeepA.lookup_bmapA _ _ bi _ REL7 LKI3s) as (ki' & Hki' & EKi1 & EKi2).
       cbn [fst snd] in EKi1, EKi2.
       pose proof CPd as ((_ & _ & _ & _ & AH7s & _) & _).
       assert (EKis : ki' = k).
       { apply (ID_EQ L RNG3 (ModelA.psa_m st3) (GzCallA.gz_blocksA LB LBL7 FK) m7 ki' k AH7s);
           [| | exact EKi1].
         - unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
           exact (LibBlkMapA.bmapA_In _ _ _ _ Hki').
         - unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
           apply (LKd bi _ k LKI2s LKI3s).
           rewrite EB2, Gz_initKitSA.gziA_bmap_old by (intros E; rewrite Ebo, Ebi, EA1 in E;
             apply (f_equal Z.of_N) in E; rewrite !Z2N.id in E by (clear - AN0; lia); clear - E; lia).
           rewrite EB1. apply Gz_initKitSA.gziA_bmap_new. }
       subst ki'.
        
       assert (LKB2s : ZHooksD.blk_lookup bo (DState.d_blocks d2) = Some (fst (fst kb), gz_want g)).
       { rewrite EB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. reflexivity. }
       pose proof (KPd bo _ LKB2s) as LKB3s.
       destruct (LibBlkMapKeepA.lookup_bmapA _ _ bo _ REL7 LKB3s) as (kb' & Hkb' & EKb1 & EKb2).
       cbn [fst snd] in EKb1, EKb2.
       assert (EKbs : kb' = kb).
       { apply (ID_EQ L RNG3 (ModelA.psa_m st3) (GzCallA.gz_blocksA LB LBL7 FK) m7 kb' kb AH7s);
           [| | exact EKb1].
         - unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
           exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb').
         - unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
           apply (LKd bo _ kb LKB2s LKB3s). rewrite EB2. apply Gz_initKitSA.gziA_bmap_new. }
       subst kb'.
        
       assert (KAPi : aa + 2 * gz_want g <= p \/ p + 248 <= aa)
         by (clear - KAP0 EKA EKS Aks Sks; lia).
       destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG2 (ModelA.psa_m st2) LB (k :: LBL) FK m4 kb ks V5 (or_intror INs))
         as (_ & KAPb0 & _ & KBb1s).
       assert (KAPo : a2 + gz_want g <= p \/ p + 248 <= a2)
         by (clear - KAPb0 EKAb EKSb Aks Sks; lia).
        
       assert (CSi : Z.of_nat (cells_size [CB (Z.to_nat (2 * gz_want g)) junk]) = 2 * gz_want g)
         by (first [cbn [cells_size csize]; lia | cbn; lia | simpl; lia]).
       assert (CBI3 : rw_cells psegsAS m3 aa [CB (Z.to_nat (2 * gz_want g)) junk]).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 48, p + 56)] m2 m3 _ _ CBK2
                  MU3 WM3).
         rewrite CSi. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; clear - KAPi; lia. }
       assert (CBI4 : rw_cells psegsAS m4 aa [CB (Z.to_nat (2 * gz_want g)) junk]).
       { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH TMALLOC_DEPTH_A
                  (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG1 RNG2 (ModelA.psa_m st1) LB (k :: LBL) (kb :: k :: LBL) FK
                  (fun _ => False) lo m3 m4 st2 d2 fc B k aa _ R1 CPm X1 (or_introl eq_refl));
           [rewrite EKA; lia | rewrite CSi, EKA, EKS; lia | intros a _ [] | exact CBI3]. }
       assert (CBI5 : rw_cells psegsAS m5 aa [CB (Z.to_nat (2 * gz_want g)) junk]).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CBI4
                  MU5 WM5).
         rewrite CSi. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; clear - KAPi; lia. }
       assert (CBI6 : rw_cells psegsAS m6 aa [CB (Z.to_nat (2 * gz_want g)) junk]).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                  [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _ CBI5 MU6 WM6).
         rewrite CSi. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from].
         repeat split; clear - KAPi KB1 EKA EKS LOA LD DM M2224; lia. }
       assert (CBI7 : rw_cells psegsAS m7 aa [CB (Z.to_nat (2 * gz_want g)) junk]).
       { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH DEFL_DEPTH_A
                  (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG2 RNG3 (ModelA.psa_m st2) LB (kb :: k :: LBL) LBL7
                  FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 m7 st3 d3 fcd B k aa _ AH6 CPd X1
                  (or_intror (or_introl eq_refl)));
           [rewrite EKA; lia | rewrite CSi, EKA, EKS; lia | | exact CBI6].
         intros a Ha Hx. unfold GzDeflInitCallSA.gzdi_winA in Hx. cbv beta in Ha. rewrite CSi in Ha.
         clear - Ha Hx KAPi. lia. }
       assert (CBI8 : rw_cells psegsAS m8 aa [CB (Z.to_nat (2 * gz_want g)) junk]).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                  [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]
                  m7 m8 _ _ CBI7 MU8 WM8).
         rewrite CSi. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; clear - KAPi; lia. }
        
       assert (CSo : Z.of_nat (cells_size [CB (Z.to_nat (gz_want g)) junkb]) = gz_want g)
         by (first [cbn [cells_size csize]; lia | cbn; lia | simpl; lia]).
       assert (CBO5 : rw_cells psegsAS m5 a2 [CB (Z.to_nat (gz_want g)) junkb]).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS [(p + 56, p + 64)] m4 m5 _ _ CBKb
                  MU5 WM5).
         rewrite CSo. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; clear - KAPo; lia. }
       assert (CBO6 : rw_cells psegsAS m6 a2 [CB (Z.to_nat (gz_want g)) junkb]).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                  [(bv_unsigned sp - 112 - 2224, bv_unsigned sp - 112); (p + 200, p + 224)] m5 m6 _ _ CBO5 MU6 WM6).
         rewrite CSo. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from].
         repeat split; clear - KAPo KBb1s EKAb EKSb LOA LD DM M2224; lia. }
       assert (CBO7 : rw_cells psegsAS m7 a2 [CB (Z.to_nat (gz_want g)) junkb]).
       { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                  RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH DEFL_DEPTH_A
                  (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG2 RNG3 (ModelA.psa_m st2) LB (kb :: k :: LBL) LBL7
                  FK (GzDeflInitCallSA.gzdi_winA (p + 136)) lo m6 m7 st3 d3 fcd B kb a2 _ AH6 CPd X1
                  (or_introl eq_refl));
           [rewrite EKAb; lia | rewrite CSo, EKAb, EKSb; lia | | exact CBO6].
         intros a Ha Hx. unfold GzDeflInitCallSA.gzdi_winA in Hx. cbv beta in Ha. rewrite CSo in Ha.
         clear - Ha Hx KAPo. lia. }
       assert (CBO8 : rw_cells psegsAS m8 a2 [CB (Z.to_nat (gz_want g)) junkb]).
       { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                  [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]
                  m7 m8 _ _ CBO7 MU8 WM8).
         rewrite CSo. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; clear - KAPo; lia. }
        
       pose proof CPset as ((_ & _ & _ & _ & AH8 & _) & _).
       assert (INk8 : In k LBL7) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hki').
       assert (INkb8 : In kb LBL7) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb').
       destruct (Gz_initKitSA.gziA_lblk AI L RNG3 (ModelA.psa_m st3) LB LBL7 FK m8 k AH8 INk8) as (INBk8 & _ & _ & AMk8).
       destruct (Gz_initKitSA.gziA_lblk AI L RNG3 (ModelA.psa_m st3) LB LBL7 FK m8 kb AH8 INkb8)
         as (INBkb8 & _ & _ & AMkb8).
       assert (SHI8 : GzStateA.blk_shA m8 aa (2 * gz_want g)).
       { split; [| rewrite <- EKA, <- EKS; exact AMk8].
         exact (proj1 (Gz_initKitSA.gziA_win_blk AI L RNG3 (ModelA.psa_m st3) _ m8 k aa (2 * gz_want g) AH8 INBk8
                         ltac:(rewrite EKA; lia) ltac:(rewrite EKA, EKS; lia) ltac:(lia))). }
       assert (SHO8 : GzStateA.blk_shA m8 a2 (gz_want g)).
       { split; [| rewrite <- EKAb, <- EKSb; exact AMkb8].
         exact (proj1 (Gz_initKitSA.gziA_win_blk AI L RNG3 (ModelA.psa_m st3) _ m8 kb a2 (gz_want g) AH8 INBkb8
                         ltac:(rewrite EKAb; lia) ltac:(rewrite EKAb, EKSb; lia) ltac:(lia))). }
        
       assert (AMB7 : forall b k0, bmapA (DState.d_blocks d3) LBL7 b = Some k0 ->
                        amem_rng (LibBlkMapA.ab3_addr k0) (LibBlkMapA.ab3_size k0)).
       { intros b k0 Hk0. exact (proj2 (proj2 (proj2 (Gz_initKitSA.gziA_lblk AI L RNG3 (ModelA.psa_m st3) LB LBL7 FK m7 k0
                                    AH7 (LibBlkMapA.bmapA_In _ _ _ _ Hk0))))). }
       assert (POS7 : forall b k0, bmapA (DState.d_blocks d3) LBL7 b = Some k0 -> 0 < LibBlkMapA.ab3_size k0).
       { intros b k0 Hk0. exact (Gz_initKitSA.gziA_lblk_pos AI L RNG3 (ModelA.psa_m st3) LB LBL7 FK m7 k0 AH7
                                   (LibBlkMapA.bmapA_In _ _ _ _ Hk0)). }
       pose proof (Gz_initKitSA.gziA_lbl_ids_nodup AI L RNG3 (ModelA.psa_m st3) LB LBL7 FK m7 AH7) as IDS7.
       assert (LOWd : forall b, In b (map fst (DState.d_blocks d)) -> Z.of_N b < DState.d_alloc_n d).
       { intros b Hb. apply in_map_iff in Hb as (x & Ex & Hx). pose proof X11 as (FAx & _).
         rewrite Forall_forall in FAx. specialize (FAx x Hx). rewrite Ex in FAx. exact FAx. }
       assert (LOWg : forall b, In b (gz_blks g) -> Z.of_N b < DState.d_alloc_n d).
       { intros b Hb. destruct (HIN b Hb) as (k0 & Hk0 & _). exact (LOWd b (Gz_initKitSA.gziA_bmap_in _ _ _ _ Hk0)). }
       assert (DAP7 : forall b k0, In b (gz_def_blks ds) -> bmapA (DState.d_blocks d3) LBL7 b = Some k0 ->
                        LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0 <= p \/ p + 248 <= LibBlkMapA.ab3_addr k0).
       { intros b k0 Hb Hk0.
         assert (NEid : fst (fst k0) <> fst (fst ks7)).
         { intros E. pose proof (Gz_initKitSA.gziA_bmap_id_inj _ _ b (gz_self g) k0 ks7 REL7 IDS7 Hk0 Hks7 E) as Eb.
           destruct (DBLKS b Hb) as ((LOb & _) & _).
           assert (Hsg : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
           pose proof (LOWg _ Hsg) as LS. rewrite <- Eb in LS. clear - LOb LS EA1 EA2. lia. }
         destruct (Gz_initKitSA.gziA_lblk_apart AI L RNG3 (ModelA.psa_m st3) LB LBL7 FK m7 k0 ks7 AH7
                     (LibBlkMapA.bmapA_In _ _ _ _ Hk0) (LibBlkMapA.bmapA_In _ _ _ _ Hks7) NEid) as [H | H];
           clear - H Aks7 Sks7; lia. }
       pose proof DV as (_ & _ & _ & _ & _ & _ & DSK).
        
       unfold GzWriteSA.gz_whandleA.
       split; [exact WMD|].
       split.
       { exact (Gz_initKitSA.gziA_rep_def gz_defrep gz_infrep FDK FIK m7 m8 (bmapA (DState.d_blocks d3) LBL7) k kb p aa a2
                  (gz_want g) g bi bo fi fo (ZIface.zr_strm zr) ds junk junkb eq_refl WMD WW HSZ HD0 Hrep7 AMB7 POS7 MU8
                  WM8 CIN7 C7 CNX8 CSZ8 CNI8 CNO8 CAO8 BLK8 Hki' EKA EKS CBI8 SHI8 KAPi Hkb' EKAb EKSb CBO8 SHO8 KAPo
                  DREP DSK DAP7). }
       split; [exact HHV|].
       split.
       { split.
         - split; [|split].
           + unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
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
           + exact XA.
           + split; [cbn; intros z' ds' H; injection H as <- <-; split; [exact CK | exact DV] | exact XC].
         - intros _. exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)), k.
           split; [reflexivity|]. split; [exact Hki'|]. exact CNI8. }
       

       destruct DEXL as (BN & LN & EBN & _ & _ & EMB).
       pose proof CPd as (_ & _ & NDk7 & _).
       assert (NDd : List.NoDup (gz_def_blks ds)).
       { rewrite EBN, map_app in NDk7. apply Gz_initKitSA.gziA_nodup_app_l in NDk7. rewrite EMB in NDk7.
         eapply Permutation_NoDup; [apply Permutation_sym, Permutation_rev | exact NDk7]. }
       apply (Gz_initKitSA.gziA_heap_def (DState.d_blocks d3) LBL7 g bi bo _ _ (ZIface.zr_strm zr) ds (gz_want g)
                (DState.d_alloc_n d) REL7 IDS7 IN0 OUT0 STR0 HHEAP7 LOWg).
       ++ rewrite Ebi, Z2N.id by lia. lia.
       ++ rewrite Ebi, Ebo, EA1, !Z2N.id by lia. lia.
       ++ intros b Hb. destruct (DBLKS b Hb) as ((LOb & _) & _). rewrite Ebo, EA1, Z2N.id by lia. lia.
       ++ exact NDd.
       ++ intros b [-> | [-> | Hb]].
          ** exists k. split; [exact Hki' | exact INk8].
          ** exists kb. split; [exact Hkb' | exact INkb8].
          ** destruct (DBLKS b Hb) as (_ & Hk). exact Hk.
    --  
       destruct RES as (RCNO & ELBL7 & _ & _ & _ & _). subst LBL7.
        
       assert (LKB2 : ZHooksD.blk_lookup bo (DState.d_blocks d2) = Some (fst (fst kb), gz_want g)).
       { rewrite EB2. cbn [ZHooksD.blk_lookup]. rewrite N.eqb_refl. reflexivity. }
       assert (LKB3 : ZHooksD.blk_lookup bo (DState.d_blocks d3) = Some (fst (fst kb), gz_want g))
         by exact (KPd bo _ LKB2).
       assert (INBb7 : In (GzCallA.to_ablockS kb) (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK)).
       { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
       destruct (LibBlkMapKeepA.lookup_bmapA _ _ bo _ REL7 LKB3) as (kb' & Hkb' & EKb1 & EKb2).
       cbn [fst snd] in EKb1, EKb2.
       assert (EKb : kb' = kb).
       { apply (ID_EQ L RNG3 (ModelA.psa_m st3) (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK) m7 kb' kb AH7);
           [| exact INBb7 | exact EKb1].
         unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
         exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb'). }
       subst kb'.
       pose proof gziD_ra476 as (RO0 & RO2 & RO3).
       assert (URO : bv_unsigned (wz GzInitPfA.GZI_476) = GzInitPfA.GZI_476) by (apply unsigned_lit; lia).
       assert (USP7 : bv_unsigned (wz (bv_unsigned sp - 112)) = bv_unsigned sp - 112) by (apply unsigned_lit; lia).
       assert (UP7 : bv_unsigned (wz p) = p) by (apply unsigned_lit; lia).
        
       cbv beta iota.
       eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG3 unit (Z * gzst) ZHooksD.G0
                 (fun hk => ZHooksS.gh_free hk bo) _ d3 0 0 0 0 ((gz_blks g ++ [bi]) ++ [bo])
                 (fun _ kept => Permutation kept (gz_blks g ++ [bi])) (fun _ => gz_blks g ++ [bi])
                 (fun _ => GzWriteRun.wrel g) st3
                 (gziD_QFo L RNG3 m7 d3 LB (kb :: k :: LBL) FK sp gp tp lo B p bo));
         [exact SWd3 | | | | |].
       ++  
          clear - WW.
          eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
       ++  
          clear - WW W2 W8.
          intros [] kept3 P3.
          eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
            [lia | lia | lia | |].
          ** eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
          ** intros [] kept2 P2. apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact P2].
       ++  
          clear - WW.
          intros [].
          repeat (cbv beta iota zeta;
                  first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                        | intros ?]
                        | GzWriteRunPf.lfr1 ]).
       ++  
          apply gziD_prefix.
          apply (GzInitPf2A.gzi_p456A RNG3 _ p (ZIface.zr_rc zr) a2 (bv_unsigned sp) m7 F fcd (wz GzInitPfA.GZI_456) gp tp
                   t0d t1d t2d ra1d a2d a3d a4d a5d a6d a7d (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) (wz (p + 96))
                   (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) t3d t4d t5d t6d RIMG7 Hp0 BLK7 FPA7 C7 RCR).
          ** intros RZ. exfalso. apply RCNO. exact RZ.
          ** intros _. apply ExecF.evtF_done. cbv beta. unfold GzInitPfA.gzi_ms.
             assert (PREfo : call_preA FREE_DEPTH_A 0 L RNG3 m7 st3 d3 LB (kb :: k :: LBL) FK (wz GzInitPfA.GZI_476)
                               (wz (bv_unsigned sp - 112)) tp fcd lo B).
             { apply (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                        rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH 0 FREE_DEPTH_A 0 L RNG3
                        m7 m7 st3 d3 LB (kb :: k :: LBL) FK ra (wz GzInitPfA.GZI_476) sp tp fcd lo B PRE7 FPOS ltac:(lia)
                        LO112).
               --- lia.
               --- rewrite URO. exact RO2.
               --- exact (Gz_initKitSA.gziA_chg_refl m7 _ _).
               --- exact MI7.
               --- exact ST7c. }
             assert (IDLb : GzCloseCalleeSA.ids_listedA d3 (kb :: k :: LBL) [bo]).
             { split; [constructor; [intros Hn; inversion Hn | constructor] |].
               intros b [<- | []]. split; [rewrite LKB3; discriminate | exists kb; split; [exact Hkb' | left; reflexivity]]. }
             assert (A0Kb : bv_unsigned (wz a2) = LibBlkMapA.ab3_addr kb) by (rewrite unsigned_lit by lia; exact (eq_sym EKAb)).
             pose proof (HFREE (wz GzInitPfA.GZI_476) (wz (bv_unsigned sp - 112)) gp tp t0d t1d t2d (wz p) (wz (p + 44))
                           (wz a2) ra1d a2d a3d a4d a5d a6d a7d (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136))
                           (wz (p + 96)) (wz SHB) (wz (shadow_of p + 5)) (wz (shadow_of p + 7)) (wz (shadow_of p + 6))
                           (wz (shadow_of p + 8)) t3d t4d t5d t6d F fcd L RNG3 m7 st3 d3 LB (kb :: k :: LBL) FK bo kb lo B
                           IDLb Hkb' A0Kb ltac:(rewrite UP7, USP7; lia) ltac:(rewrite URO; exact (H_ROW476 L X13))
                           ltac:(rewrite URO; lia) ltac:(rewrite URO; exact RO3) PREfo) as KF.
             unfold ImplA.implMDA in KF |- *.
             eapply ITreeAU2.implF_epost_mono; [exact KF|]. clear KF.
             intros [[r d'] st'] RNG' ms' H0. unfold gziD_QFo. exact H0.
       ++  
          intros [] d4 st4 RNG4 ms4 HQF. unfold gziD_QFo in HQF.
          destruct HQF as (w0 & w1 & w2 & wa0 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & F4 & fc4
                           & m8 & LBL8 & EM8 & CPf8 & FPf8 & _).
          subst ms4.
          destruct FPf8 as (ED4 & LKD4 & LST4 & BM4).
          assert (ES4 : DState.d_sched32 d4 = DState.d_sched32 d3) by (rewrite ED4; reflexivity).
          assert (EC4 : DState.d_cfg d4 = DState.d_cfg d3) by (rewrite ED4; reflexivity).
          assert (EA4 : DState.d_alloc_n d4 = DState.d_alloc_n d3) by (rewrite ED4; reflexivity).
          assert (ET4 : DState.d_t d4 = DState.d_t d3) by (rewrite ED4; reflexivity).
          assert (SWd4 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d4))) by (rewrite ET4; exact SWd3).
          assert (RP476 : ret_pc (wz GzInitPfA.GZI_476) = wz GzInitPfA.GZI_476) by (apply ret_pc_even; [lia | exact RO2]).
          rewrite RP476.
           
          assert (XKBo : forall a, GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) (kb :: k :: LBL)) [bo] a ->
                           LibBlkMapA.ab3_addr kb <= a < LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb).
          { intros a (b & k0 & Hb & Hk0 & Ha). destruct Hb as [<- | []].
            rewrite Hkb' in Hk0. injection Hk0 as <-. exact Ha. }
           
          assert (FR8 : rw_cells psegsAS m8 (bv_unsigned sp - 112)
                          (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
          { apply (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                     RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW FREE_DEPTH_A sp tp L RNG3 RNG4 LB
                     (kb :: k :: LBL) LBL8 FK (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) (kb :: k :: LBL)) [bo])
                     lo B m7 m8 st4 d4 fc4 (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPf8 X1);
              [lia | lia | unfold GzInitPfA.gzi_frame; cbn; lia | | exact FR7].
            intros a Ha Hx. pose proof (XKBo a Hx) as Hka. clear - Ha Hka KBb2 LOA LO112. lia. }
          pose proof (stk_of_rw_cells psegsAS m8 (bv_unsigned sp - 112) _ FR8) as S8.
          replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
            s11))) with (bv_unsigned sp) in S8 by (unfold GzInitPfA.gzi_frame; cbn; lia).
          pose proof CPf8 as ((_ & MI8 & ST8c & _ & AH8 & REL8 & _) & _). rewrite unsigned_lit in ST8c by lia.
          assert (XSH8 : forall a, bv_unsigned sp - DEPTH <= a < bv_unsigned sp ->
                           ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) (kb :: k :: LBL)) [bo] (shadow_of a)).
          { intros a Ha Hx. pose proof (XKBo _ Hx) as Hr.
            exact (shadow_apart _ _ _ _ a STKA KBb3 ltac:(clear - Ha; lia) Hr). }
          assert (CP8 : call_postA DEPTH sp tp L RNG3 LB (kb :: k :: LBL) FK
                          (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) (kb :: k :: LBL)) [bo]) lo m7 st4 d4 m8 LBL8
                          fc4 B RNG4).
          { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                     errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
                     X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
                     DEPTH 0 FREE_DEPTH_A L RNG3 m7 m7 m8 st3 d3 LB (kb :: k :: LBL) FK ra sp tp fcd fc4 lo B
                     _ _ st4 d4 LBL8 RNG4 PRE7 FPOS ltac:(lia) F8 LO112 (Gz_initKitSA.gziA_chg_refl m7 _ _) CPf8 S8
                     (fun a H => H) XSH8). }
          

          assert (LKIN : forall (x : N) (bl : list (N * (aptrA * Z))) e,
                           ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl)).
          { intros x bl e. induction bl as [|[b' pq] bl IH]; cbn [ZHooksD.blk_lookup map fst]; [discriminate|].
            destruct (N.eqb_spec b' x) as [<- | _]; [intros _; left; reflexivity | intros H; right; exact (IH H)]. }
          assert (FRBo : ~ In bo (map fst (DState.d_blocks d))).
          { intros Hin. apply in_map_iff in Hin as (x & Ex & Hx). pose proof X11 as (FA & _).
            rewrite Forall_forall in FA. specialize (FA x Hx). rewrite Ex, Ebo, EA1 in FA.
            rewrite Z2N.id in FA by (clear - AN0; lia). clear - FA; lia. }
          assert (NBO : forall b, In b (gz_blks g) -> b <> bo).
          { intros b Hb ->. destruct (HIN bo Hb) as (k0 & Hk0 & _).
            exact (FRBo (Gz_initKitSA.gziA_bmap_in _ _ _ _ Hk0)). }
          assert (HB3d : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k0 ->
                           bmapA (DState.d_blocks d3) (kb :: k :: LBL) b = Some k0).
          { intros b k0 Hb Hk0. apply BMK7; [exact Hb|].
            rewrite EB2, Gz_initKitSA.gziA_bmap_old by exact (NBO b Hb).
            rewrite EB1, Gz_initKitSA.gziA_bmap_old by exact (NBI b Hb). exact Hk0. }
           
          pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m7 _ p g Hrep7 IN0 OUT0 STR0) as POS7.
          pose proof PRE7 as [(T7a & _) _].
          assert (BE8 : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d3) (kb :: k :: LBL) b = Some k0 ->
                          bmapA (DState.d_blocks d4) LBL8 b = Some k0 /\ In k0 (kb :: k :: LBL) /\ In k0 LBL8).
          { intros b k0 Hb Hk0.
            assert (Hb4 : bmapA (DState.d_blocks d4) LBL8 b = Some k0).
            { apply BM4; [intros [E | []]; exact (NBO b Hb (eq_sym E)) | exact Hk0]. }
            split; [exact Hb4|]. split; [exact (LibBlkMapA.bmapA_In _ _ _ _ Hk0) | exact (LibBlkMapA.bmapA_In _ _ _ _ Hb4)]. }
          assert (HXB8 : forall b k0 a, In b (gz_blks g) -> bmapA (DState.d_blocks d3) (kb :: k :: LBL) b = Some k0 ->
                           LibBlkMapA.ab3_addr k0 <= a < LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0 ->
                           ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) (kb :: k :: LBL)) [bo] a).
          { intros b k0 a Hb Hk0 Ha Hx. pose proof (XKBo a Hx) as Hka.
            destruct (HIN b Hb) as (k1 & Hk1 & INk1). rewrite (HB3d b k1 Hb Hk1) in Hk0. injection Hk0 as <-.
            destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG2 (ModelA.psa_m st2) LB (k :: LBL) FK m4 kb k1 V5
                        (or_intror INk1)) as (_ & KAP & _ & _).
            clear - Hka Ha KAP. lia. }
          destruct (Gz_initKitSA.gziA_rep_keep_be AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                      RATPA rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP
                      X_OFFH FDK FIK FREE_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG3 RNG4 (ModelA.psa_m st3) LB
                      (kb :: k :: LBL) LBL8 FK (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) (kb :: k :: LBL)) [bo])
                      lo m7 m8 st4 _ _ d4 fc4 B p g T7a CPf8 X1 BE8 Hrep7 HHEAP7 POS7 HXB8)
            as (Hrep8 & HHEAP8).
          pose proof Hrep8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hs8 & _ & _ & _ & _
                               & _ & _ & _ & _ & _ & _ & BLK8).
           
          assert (HXL8 : forall a, GzCallA.gz_locale_fpA LOCPS tp a ->
                           ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) (kb :: k :: LBL)) [bo] a).
          { intros a Hl Hx. pose proof (XKBo a Hx) as Hka.
            apply (X_OFFL L RNG3 _ _ m7 (GzCallA.to_ablockS kb) a T7a INBb7); [| rewrite <- X1; exact Hl].
            clear - Hka. destruct kb as [[pk Ak] nk].
            cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd]
              in Hka |- *. lia. }
          destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                      LP_XSYS E_ZAPART DEPTH 0 DEPTH 0 L RNG3 RNG4 m7 st3 d3 LB (kb :: k :: LBL) FK ra ra sp tp fcd lo B _ st4 d4
                      m8 LBL8 fc4 PRE7 PIN7 CP8 HXL8 ltac:(lia) X3 ES4 EC4 ltac:(lia)
                      ltac:(unfold GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A in TKd; lia))
            as (PRE8 & PIN8).
          destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                      rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG3 RNG4 LB (kb :: k :: LBL) LBL8 FK _ lo m7 m8 st4 d4 fc4 B p
                      (gz_self g) CP8 FP07 ltac:(clear - LOA; lia) Hs8)
            as (FPA8 & FP08).
          pose proof FP08 as (FS8 & FSS8 & RIMG8 & RSH8).
           
          assert (CIN8 : rw_cells psegsAS m8 (p + 48) [C8 (wz aa)]).
          { apply (Gz_initKitSA.gziA_heap_cells_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                     RATPA rt_cellsS glob_shzS aclientS L3 C_APRES C_HEAP X_OFFH FREE_DEPTH_A
                     (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG3 RNG4 (ModelA.psa_m st3) LB (kb :: k :: LBL) LBL8
                     FK (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d3) (kb :: k :: LBL)) [bo]) lo m7 m8 st4 d4 fc4 B ks
                     (p + 48) _ T7a CPf8 X1 (or_intror (or_intror INs)));
              [rewrite Aks; lia | change (Z.of_nat (cells_size [C8 (wz aa)])) with 8; rewrite Aks; lia | | exact CIN7].
            intros a Ha Hx. pose proof (XKBo a Hx) as Hka. cbv beta in Ha.
            change (Z.of_nat (cells_size [C8 (wz aa)])) with 8 in Ha.
            destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG2 (ModelA.psa_m st2) LB (k :: LBL) FK m4 kb ks V5
                        (or_intror INs)) as (_ & KAP & _ & _).
            clear - Ha Hka KAP Aks Sks. lia. }
           
          assert (BNO : bi <> bo).
          { intros E. rewrite Ebo, Ebi, EA1 in E. apply (f_equal Z.of_N) in E.
            rewrite !Z2N.id in E by (clear - AN0; lia). clear - E; lia. }
          assert (LKI2 : ZHooksD.blk_lookup bi (DState.d_blocks d2) = Some (fst (fst k), 2 * gz_want g)).
          { rewrite EB2, EB1. cbn [ZHooksD.blk_lookup].
            replace (N.eqb bo bi) with false by (symmetry; apply N.eqb_neq; intros E; exact (BNO (eq_sym E))).
            rewrite N.eqb_refl. reflexivity. }
          assert (LKI3 : ZHooksD.blk_lookup bi (DState.d_blocks d3) = Some (fst (fst k), 2 * gz_want g))
            by exact (KPd bi _ LKI2).
          assert (INBk7 : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK)).
          { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. right. left.
            reflexivity. }
          destruct (LibBlkMapKeepA.lookup_bmapA _ _ bi _ REL7 LKI3) as (ki' & Hki' & EKi1 & EKi2).
          cbn [fst snd] in EKi1, EKi2.
          assert (EKi : ki' = k).
          { apply (ID_EQ L RNG3 (ModelA.psa_m st3) (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK) m7 ki' k AH7);
              [| exact INBk7 | exact EKi1].
            unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
            exact (LibBlkMapA.bmapA_In _ _ _ _ Hki'). }
          subst ki'.
          assert (LKI4 : ZHooksD.blk_lookup bi (DState.d_blocks d4) = Some (fst (fst k), 2 * gz_want g)).
          { rewrite LKD4. cbn [existsb]. replace (N.eqb bi bo) with false by (symmetry; apply N.eqb_neq; exact BNO).
            cbn [orb]. exact LKI3. }
          assert (BMI4 : bmapA (DState.d_blocks d4) LBL8 bi = Some k).
          { apply BM4; [intros [E | []]; exact (BNO (eq_sym E)) | exact Hki']. }
           
          cbv beta iota.
          eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG4 unit (Z * gzst) ZHooksD.G0
                    (fun hk => ZHooksS.gh_free hk bi) _ d4 0 0 0 0 (gz_blks g ++ [bi])
                    (fun _ kept => Permutation kept (gz_blks g)) (fun _ => gz_blks g)
                    (fun _ => GzWriteRun.wrel g) st4
                    (gziD_QFi L RNG4 m8 d4 LB LBL8 FK sp gp tp lo B p bi));
            [exact SWd4 | | | | |].
          **  
             clear - WW.
             eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
          **  
             clear - WW W2 W8.
             intros [] kept2 P2. apply GzWriteRunPf.init_fail_tail;
               [lia | lia | exact WW | first [apply Permutation_refl | apply Permutation_sym; exact P2]].
          **  
             clear - WW.
             intros [].
             repeat (cbv beta iota zeta;
                     first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                           | intros ?]
                           | GzWriteRunPf.lfr1 ]).
          **  
             apply gziD_prefix.
             apply (GzInitPf2A.gzi_p476A RNG4 _ p aa (bv_unsigned sp) m8 F4 fc4 (wz GzInitPfA.GZI_476) gp tp w0 w1 w2
                      wa0 wa1 wa2 wa3 wa4 wa5 wa6 wa7 (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) (wz (p + 96))
                      (wz (shadow_of p + 7)) (wz (shadow_of p + 8)) w3 w4 w5 w6 RIMG8 Hp0 BLK8 FPA8 CIN8).
             apply ExecF.evtF_done. cbv beta. unfold GzInitPfA.gzi_ms.
             pose proof gziD_ra492 as (RI0 & RI2 & RI3).
             assert (URI : bv_unsigned (wz GzInitPfA.GZI_492) = GzInitPfA.GZI_492) by (apply unsigned_lit; lia).
             assert (PREfi : call_preA FREE_DEPTH_A 0 L RNG4 m8 st4 d4 LB LBL8 FK (wz GzInitPfA.GZI_492)
                               (wz (bv_unsigned sp - 112)) tp fc4 lo B).
             { apply (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                        rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH 0 FREE_DEPTH_A 0 L RNG4
                        m8 m8 st4 d4 LB LBL8 FK ra (wz GzInitPfA.GZI_492) sp tp fc4 lo B PRE8 FPOS ltac:(lia) LO112).
               --- lia.
               --- rewrite URI. exact RI2.
               --- exact (Gz_initKitSA.gziA_chg_refl m8 _ _).
               --- exact MI8.
               --- exact ST8c. }
             assert (IDLi : GzCloseCalleeSA.ids_listedA d4 LBL8 [bi]).
             { split; [constructor; [intros Hn; inversion Hn | constructor] |].
               intros b [<- | []]. split; [rewrite LKI4; discriminate |].
               exists k. split; [exact BMI4 | exact (LibBlkMapA.bmapA_In _ _ _ _ BMI4)]. }
             assert (A0Ki : bv_unsigned (wz aa) = LibBlkMapA.ab3_addr k) by (rewrite unsigned_lit by lia; exact (eq_sym EKA)).
             pose proof (HFREE (wz GzInitPfA.GZI_492) (wz (bv_unsigned sp - 112)) gp tp w0 w1 w2 (wz p) (wz (p + 44))
                           (wz aa) wa1 wa2 wa3 wa4 wa5 wa6 wa7 (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136))
                           (wz (p + 96)) (wz SHB) (wz (shadow_of p + 5)) (wz (shadow_of p + 7)) (wz (shadow_of p + 6))
                           (wz (shadow_of p + 8)) w3 w4 w5 w6 F4 fc4 L RNG4 m8 st4 d4 LB LBL8 FK bi k lo B
                           IDLi BMI4 A0Ki ltac:(rewrite UP7, USP7; lia) ltac:(rewrite URI; exact (H_ROW492 L X13))
                           ltac:(rewrite URI; lia) ltac:(rewrite URI; exact RI3) PREfi) as KF.
             unfold ImplA.implMDA in KF |- *.
             eapply ITreeAU2.implF_epost_mono; [exact KF|]. clear KF.
             intros [[r d'] st'] RNG' ms' H0. unfold gziD_QFi. exact H0.
          **  
             intros [] d5 st5 RNG5 ms5 HQFi. unfold gziD_QFi in HQFi.
             destruct HQFi as (v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & F5 & fc5
                               & m9 & LBL9 & EM9 & CPf9 & FPf9 & _).
             subst ms5.
             destruct FPf9 as (ED5 & LKD5 & LST5 & BM5).
             assert (ES5 : DState.d_sched32 d5 = DState.d_sched32 d4) by (rewrite ED5; reflexivity).
             assert (EC5 : DState.d_cfg d5 = DState.d_cfg d4) by (rewrite ED5; reflexivity).
             assert (EA5 : DState.d_alloc_n d5 = DState.d_alloc_n d4) by (rewrite ED5; reflexivity).
             assert (ET5 : DState.d_t d5 = DState.d_t d4) by (rewrite ED5; reflexivity).
             assert (SWd5 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d5))) by (rewrite ET5; exact SWd4).
             assert (ETK : GzOpenS.GZERROR_TICKS <= 7) by (unfold GzOpenS.GZERROR_TICKS; lia).
             pose proof gziD_ra492 as (RI0 & RI2 & RI3).
             assert (RP492 : ret_pc (wz GzInitPfA.GZI_492) = wz GzInitPfA.GZI_492) by (apply ret_pc_even; [lia | exact RI2]).
             rewrite RP492.
              
             assert (XKBi : forall a, GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d4) LBL8) [bi] a ->
                              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
             { intros a (b & k0 & Hb & Hk0 & Ha). destruct Hb as [<- | []].
               rewrite BMI4 in Hk0. injection Hk0 as <-. exact Ha. }
             destruct (Gz_initKitSA.gziA_lblk AI L RNG2 (ModelA.psa_m st2) LB (kb :: k :: LBL) FK m4 k V5
                         (or_intror (or_introl eq_refl))) as (INBk4 & KK1 & KK2 & KK3).
              
             assert (FR9 : rw_cells psegsAS m9 (bv_unsigned sp - 112)
                             (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
             { apply (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                        RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW FREE_DEPTH_A sp tp L RNG4 RNG5 LB LBL8 LBL9
                        FK (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d4) LBL8) [bi]) lo B m8 m9 st5 d5 fc5
                        (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPf9 X1);
                 [clear - LOA LO112; lia | clear - S47; lia | unfold GzInitPfA.gzi_frame; cbn; lia | | exact FR8].
               intros a Ha Hx. pose proof (XKBi a Hx) as Hka. clear - Ha Hka KK2 LOA LO112. lia. }
             pose proof (stk_of_rw_cells psegsAS m9 (bv_unsigned sp - 112) _ FR9) as S9.
             replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11))) with (bv_unsigned sp) in S9 by (unfold GzInitPfA.gzi_frame; cbn; lia).
             pose proof CPf9 as ((_ & MI9 & ST9c & _) & _). rewrite unsigned_lit in ST9c by lia.
             assert (XSH9 : forall a, bv_unsigned sp - DEPTH <= a < bv_unsigned sp ->
                              ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d4) LBL8) [bi] (shadow_of a)).
             { intros a Ha Hx. pose proof (XKBi _ Hx) as Hr.
               exact (shadow_apart _ _ _ _ a STKA KK3 ltac:(clear - Ha; lia) Hr). }
             assert (CP9 : call_postA DEPTH sp tp L RNG4 LB LBL8 FK
                             (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d4) LBL8) [bi]) lo m8 st5 d5 m9 LBL9 fc5 B RNG5).
             { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                        errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
                        X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
                        DEPTH 0 FREE_DEPTH_A L RNG4 m8 m8 m9 st4 d4 LB LBL8 FK ra sp tp fc4 fc5 lo B
                        _ _ st5 d5 LBL9 RNG5 PRE8 FPOS ltac:(lia) F8 LO112 (Gz_initKitSA.gziA_chg_refl m8 _ _) CPf9 S9
                        (fun a H => H) XSH9). }
              
             assert (HB4d : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k0 ->
                              bmapA (DState.d_blocks d4) LBL8 b = Some k0)
               by (intros b k0 Hb Hk0; exact (proj1 (BE8 b k0 Hb (HB3d b k0 Hb Hk0)))).
             pose proof (Gz_initKitSA.gziA_blks_pos gz_defrep gz_infrep m8 _ p g Hrep8 IN0 OUT0 STR0) as POS8.
             pose proof PRE8 as [(T8a & _) _].
             assert (BE9 : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d4) LBL8 b = Some k0 ->
                             bmapA (DState.d_blocks d5) LBL9 b = Some k0 /\ In k0 LBL8 /\ In k0 LBL9).
             { intros b k0 Hb Hk0.
               assert (Hb5 : bmapA (DState.d_blocks d5) LBL9 b = Some k0).
               { apply BM5; [intros [E | []]; exact (NBI b Hb (eq_sym E)) | exact Hk0]. }
               split; [exact Hb5|].
               split; [exact (LibBlkMapA.bmapA_In _ _ _ _ Hk0) | exact (LibBlkMapA.bmapA_In _ _ _ _ Hb5)]. }
             assert (HXB9 : forall b k0 a, In b (gz_blks g) -> bmapA (DState.d_blocks d4) LBL8 b = Some k0 ->
                              LibBlkMapA.ab3_addr k0 <= a < LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0 ->
                              ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d4) LBL8) [bi] a).
             { intros b k0 a Hb Hk0 Ha Hx. pose proof (XKBi a Hx) as Hka.
               destruct (HIN b Hb) as (k1 & Hk1 & INk1). rewrite (HB4d b k1 Hb Hk1) in Hk0. injection Hk0 as <-.
               destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k k1 Q5 INk1)
                 as (_ & KAP & _ & _).
               clear - Hka Ha KAP. lia. }
             destruct (Gz_initKitSA.gziA_rep_keep_be AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                         RATPA rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSA.gziA_blksh AI) C_HEAP
                         X_OFFH FDK FIK FREE_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 112)) tp L RNG4 RNG5 (ModelA.psa_m st4) LB
                         LBL8 LBL9 FK (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d4) LBL8) [bi])
                         lo m8 m9 st5 _ _ d5 fc5 B p g T8a CPf9 X1 BE9 Hrep8 HHEAP8 POS8 HXB9)
               as (Hrep9 & HHEAP9).
             pose proof Hrep9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hs9 & _).
             pose proof CP9 as ((_ & _ & _ & _ & Y5 & _) & _).
             destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                         rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG4 RNG5 LB LBL8 LBL9 FK _ lo m8 m9 st5 d5 fc5 B p
                         (gz_self g) CP9 FP08 ltac:(clear - LOA; lia) Hs9)
               as (FPA9 & FP09).
             pose proof FP09 as (FS9 & FSS9 & RIMG9 & RSH9).
              
             assert (INBk8 : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL8 FK)).
             { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
               exact (LibBlkMapA.bmapA_In _ _ _ _ BMI4). }
             assert (HXL9 : forall a, GzCallA.gz_locale_fpA LOCPS tp a ->
                              ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d4) LBL8) [bi] a).
             { intros a Hl Hx. pose proof (XKBi a Hx) as Hka.
               apply (X_OFFL L RNG4 _ _ m8 (GzCallA.to_ablockS k) a T8a INBk8); [| rewrite <- X1; exact Hl].
               clear - Hka. destruct k as [[pk Ak] nk].
               cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd]
                 in Hka |- *. lia. }
             destruct (Gz_initKitSA.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                         errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                         LP_XSYS E_ZAPART DEPTH 0 DEPTH GzOpenS.GZERROR_TICKS L RNG4 RNG5 m8 st4 d4 LB LBL8 FK
                         ra ra sp tp fc4 lo B _ st5 d5 m9 LBL9 fc5 PRE8 PIN8 CP9 HXL9
                         ltac:(lia) X3 ES5 EC5 ltac:(lia)
                         ltac:(unfold GzOpenS.GZERROR_TICKS; unfold GzDeflInitCallSA.GZ_DEFLATEINIT2_TICKS_A in TKd; lia))
               as (PRE9 & PIN9).
             pose proof PRE9 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GL9 & _) _].
             pose proof gziD_ra252 as (RE0 & RE2).
             assert (URD : bv_unsigned (wz GzInitPfA.GZI_252) = GzInitPfA.GZI_252) by (apply unsigned_lit; lia).
             assert (PREe : call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG5 m9 st5 d5 LB LBL9 FK
                              (wz GzInitPfA.GZI_252) (wz (bv_unsigned sp - 112)) tp fc5 lo B).
             { apply (Gz_initKitSA.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                        rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH GzOpenS.GZERROR_TICKS
                        GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG5 m9 m9 st5 d5 LB LBL9 FK ra (wz GzInitPfA.GZI_252) sp tp fc5
                        lo B PRE9 EPOS ltac:(lia) LO112).
               --- lia.
               --- rewrite URD. exact RE2.
               --- exact (Gz_initKitSA.gziA_chg_refl m9 _ _).
               --- exact MI9.
               --- exact ST9c. }
              
             assert (HLIT : In (AddrAS.d_gzwrite____str__4, GzWrite_m.MSG_OOM) RoLitSA.gz_ro_lits)
               by (unfold RoLitSA.gz_ro_lits; repeat (first [left; reflexivity | right])).
             assert (HXE : forall x, GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d5) LBL9) p g x -> AddrAS.img_hi <= x).
             { intros x Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL9 p g x HHEAP9 Hs9 Hx) as (k0 & INk0 & Hr & _).
               destruct (Gz_initKitSA.gziA_lblk AI L RNG5 _ LB LBL9 FK m9 k0 Y5 INk0) as (_ & K1 & _).
               clear - Hr K1. lia. }
             destruct (GzErrLitPfA.gz_err_lit_branchA sched_fp errno_addrA sys_fpA glob_shzS str_out K_SOR K_LITSH RNG5 m9
                         aclientS (GzCallA.gz_blocksA LB LBL9 FK) (Z_to_bv 64 (bv_unsigned sp - 112)) tp
                         AddrAS.d_gzwrite____str__4 GzWrite_m.MSG_OOM (bmapA (DState.d_blocks d5) LBL9) p g HLIT MI9 GL9
                         RIMG9 RSH9 HXE)
               as (MC1 & MC2 & MC3 & (slack & MS1 & MS2 & MS3 & MS4 & MS5)).
             assert (UM : bv_unsigned (Z_to_bv 64 AddrAS.d_gzwrite____str__4) = AddrAS.d_gzwrite____str__4)
               by (apply unsigned_lit; lia).
             assert (MATOP : AddrAS.d_gzwrite____str__4 <= ATOP) by (unfold HIGHMEM_LO in *; lia).
              
             apply gziD_prefix.
             apply (GzInitPf2A.gzi_p492A RNG5 _ p (bv_unsigned sp) m9 F5 fc5 (wz GzInitPfA.GZI_492) gp tp v0 v1 v2 va0 va1
                      va2 va3 va4 va5 va6 va7 (wz (p + 56)) (wz (p + 48)) (wz (p + 64)) (wz (p + 136)) (wz (p + 96))
                      (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) v3 v4 v5 v6 RIMG9).
             apply ExecF.evtF_done. cbv beta. unfold GzInitPfA.gzi_ms.
              
             pose proof (HGZE (Z_to_bv 64 GzInitPfA.GZI_252) (Z_to_bv 64 (bv_unsigned sp - 112)) gp tp v0 v1 v2
                           (Z_to_bv 64 p) (Z_to_bv 64 (p + 44)) (Z_to_bv 64 p) (Z_to_bv 64 (-4))
                           (Z_to_bv 64 AddrAS.d_gzwrite____str__4) va3 va4 va5 va6 va7 (wz (p + 56)) (wz (p + 48))
                           (wz (p + 64)) (wz (p + 136)) (wz (p + 96)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of p + 5))
                           (wz (shadow_of p + 7)) (wz (shadow_of p + 6)) (wz (shadow_of p + 8)) v3 v4 v5 v6
                           F5 fc5 L RNG5 m9 st5 d5 LB LBL9 FK p g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) lo B eq_refl UP7 Hp0
                           ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_MEM_ERROR; lia)) as KE.
             specialize (KE ltac:(cbn [GzErrorCaseStmtSA.gzerr_msg_okA]; rewrite UM; split; [exact MC1|]; split; [exact MC2|]; split; [exact MATOP|];
                                  split; [exact MC3|]; exists slack; split; [exact MS1|]; split; [exact MS2|];
                                  split; [exact MS3|];
                                  split; [unfold GzOpenSA.gz_msg_roA; split; apply Z.leb_le; vm_compute; reflexivity|];
                                  split; [exact (K_LITWIN m9 _ _ GL9 HLIT)|]; split; [exact MS4 | exact MS5])
                            XC Hrep9 HHEAP9 PIN9 PREe).
              
             pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) (gz_blks g) XA
                           (Permutation_refl _)) as RL5.
             specialize (RL5 ltac:(intros s Es b; injection Es as <-; apply GzWriteRunPf.req_okT_of_bool;
                                   unfold gz_msg_size; unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in XC;
                                   assert (MLEN : Z.of_nat (length GzWrite_m.MSG_OOM) <= 40)
                                     by (vm_compute; intros HC; discriminate HC);
                                   apply andb_true_intro; split; apply Z.leb_le; lia)).
             destruct (RL5 (ZHooksS.gs0 d5) SWd5) as (a5g & gh5 & es5 & E5g & LG5 & SC5x & CF5x & EV5 & TK5 & NT5 & _ & _
                                                       & SW5 & HR5).
             destruct gh5 as [t5g sc5 cf5 sy5 er5 lg5]. cbn in SC5x, CF5x. subst sc5 cf5.
             refine (ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG5 gzst (Z * gzst) ZHooksD.G0
                       (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                       (fun a _ => ZIface.sret (-1, a)) d5 a5g t5g sy5 er5 lg5 (-1, a5g) t5g sy5 er5 [] st5 _ _ _ E5g
                       (fun l => eq_refl) KE _).
              
             intros d6 st6 RNG6 ms6 (F' & fc' & FREG & (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e
                                                         & t3e & t4e & t5e & t6e & m10 & LBL10 & EMS10 & CPe & BKe & LKe
                                                         & REP10 & HEAP10 & LKP10)).
             apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG6 _ ZHooksD.G0 _ (-1, a5g) d6 st6);
               [reflexivity|].
             assert (RP252 : ret_pc (Z_to_bv 64 GzInitPfA.GZI_252) = Z_to_bv 64 GzInitPfA.GZI_252)
               by (apply ret_pc_even; [lia | exact RE2]).
             rewrite RP252 in EMS10. subst ms6.
              
             pose proof CPe as ((_ & MI10 & ST10c & _) & _). rewrite unsigned_lit in ST10c by lia.
             assert (XFR : forall a, bv_unsigned sp - 112 <= a < bv_unsigned sp ->
                             ~ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d5) LBL9) p g a).
             { intros a Ha Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL9 p g a HHEAP9 Hs9 Hx) as (k0 & INk0 & Hr & _).
               destruct (Gz_initKitSA.gziA_lblk AI L RNG5 _ LB LBL9 FK m9 k0 Y5 INk0) as (_ & _ & K2 & _).
               clear - Ha Hr K2 LOA LO112. lia. }
             assert (FR10 : rw_cells psegsAS m10 (bv_unsigned sp - 112)
                              (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
             { exact (Gz_initKitSA.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                        RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW GZERROR_DEPTH_A sp tp L RNG5 RNG6 LB LBL9
                        LBL10 FK (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d5) LBL9) p g) lo B m9 m10 st6 d6 fc'
                        (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) CPe X1 ltac:(clear - LOA LO112; lia)
                        ltac:(clear - S47; lia) ltac:(unfold GzInitPfA.gzi_frame; cbn; lia) XFR FR9). }
             pose proof (stk_of_rw_cells psegsAS m10 (bv_unsigned sp - 112) _ FR10) as S10.
             replace (bv_unsigned sp - 112 + Z.of_nat (cells_size (GzInitPfA.gzi_frame j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11))) with (bv_unsigned sp) in S10 by (unfold GzInitPfA.gzi_frame; cbn; lia).
             assert (XSH10 : forall a, bv_unsigned sp - DEPTH <= a < bv_unsigned sp ->
                               ~ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d5) LBL9) p g (shadow_of a)).
             { intros a Ha Hx. destruct (Gz_initKitSA.gziA_errx_blk _ LBL9 p g _ HHEAP9 Hs9 Hx) as (k0 & INk0 & Hr & _).
               destruct (Gz_initKitSA.gziA_lblk AI L RNG5 _ LB LBL9 FK m9 k0 Y5 INk0) as (_ & _ & _ & K3).
               exact (shadow_apart _ _ _ _ a STKA K3 ltac:(clear - Ha; lia) Hr). }
             assert (CP10 : call_postA DEPTH sp tp L RNG5 LB LBL9 FK
                              (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d5) LBL9) p g) lo m9 st6 d6 m10 LBL10 fc' B RNG6).
             { exact (Gz_initKitSA.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                        errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
                        X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
                        DEPTH GzOpenS.GZERROR_TICKS GZERROR_DEPTH_A L RNG5 m9 m9 m10 st5 d5 LB LBL9 FK ra sp tp fc5 fc' lo B
                        _ _ st6 d6 LBL10 RNG6 PRE9 EPOS ltac:(lia) E8 LO112 (Gz_initKitSA.gziA_chg_refl m9 _ _) CPe S10
                        (fun a H => H) XSH10). }
             destruct (Gz_initKitSA.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                         rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG5 RNG6 LB LBL9 LBL10 FK _ lo m9 m10 st6 d6 fc' B p
                         (gz_self a5g) CP10 FP09 ltac:(clear - LOA; lia)
                         ltac:(destruct REP10 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                  & HsE & _); exact HsE))
               as (FPA10 & FP010).
             pose proof FP010 as (FS10 & _ & RIMG10 & _).
             apply (GzInitPfA.gzi_p252A RNG6 _ p (bv_unsigned sp) m10 F' fc'); [exact RIMG10|].
             apply (GzInitPfA.gzi_epiA RNG6 _ p (bv_unsigned sp) lo m10 F' fc' j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
               [exact RIMG10 | exact (ExecF.rng_sub RNG6 lo _ (bv_unsigned sp - 112) 112 FS10 ltac:(lia) ltac:(lia))
               | exact MI10 | exact ST10c | lia | lia | exact FR10 |].
             intros ST10. apply ExecF.evtF_done. cbv beta.
              
             assert (HB5 : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k0 ->
                             bmapA (DState.d_blocks d5) LBL9 b = Some k0)
               by (intros b k0 Hb Hk0; exact (proj1 (BE9 b k0 Hb (HB4d b k0 Hb Hk0)))).
             assert (HB5' : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d5) LBL9 b = Some k0 ->
                              bmapA (DState.d_blocks d) LBL b = Some k0).
             { intros b k0 Hb Hk0. destruct (HIN b Hb) as (k1 & Hk1 & _). rewrite (HB5 b k1 Hb Hk1) in Hk0.
               injection Hk0 as <-. exact Hk1. }
              
             assert (INB_up : forall (k1 : ablk3) (L0 : list ablk3) (b : ablock),
                                In b (GzCallA.gz_blocksA LB L0 FK) -> In b (GzCallA.gz_blocksA LB (k1 :: L0) FK)).
             { intros k1 L0 b Hb. unfold GzCallA.gz_blocksA in *. apply in_app_or in Hb. apply in_or_app.
               destruct Hb as [Hb | Hb]; [left | right; exact Hb].
               apply in_map_iff in Hb. destruct Hb as (x & Ex & Hx). apply in_map_iff. exists x. split; [exact Ex|].
               apply in_app_or in Hx. apply in_or_app. destruct Hx as [Hx | Hx]; [left; exact Hx | right; right; exact Hx]. }
             assert (INBk1 : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB (k :: LBL) FK)).
             { unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
             destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG2 (ModelA.psa_m st2) LB (k :: LBL) FK m4 kb ks V5
                         (or_intror INs)) as (IDKb & _ & _ & _).
             assert (KNE : forall k0, In k0 LBL -> k0 <> k).
             { intros k0 Hk0 ->. apply IDK. exact (in_map (fun k3 : ablk3 => fst (fst k3)) LBL k Hk0). }
             assert (KNEb : forall k0, In k0 LBL -> k0 <> kb).
             { intros k0 Hk0 ->. apply IDKb. exact (in_map (fun k3 : ablk3 => fst (fst k3)) (k :: LBL) kb (or_intror Hk0)). }
              
             unfold GzWriteSA.gz_w_postA.
             exists t0e, t1e, t2e, a1e, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, F', fc', m10, LBL10.
             split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
             split.
             { pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                             errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG1 LB LBL
                             (k :: LBL) (k :: LBL) FK _ _ lo B m m2 m3 st1 st1 d1 d1 fc fc CP1 CP2) as CQ2.
               pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                             errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG2 LB LBL
                             (k :: LBL) (kb :: k :: LBL) FK _ _ lo B m m3 m4 st1 st2 d1 d2 fc fc CQ2 CP3) as CQ3.
               pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                             errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG2 RNG2 LB LBL
                             (kb :: k :: LBL) (kb :: k :: LBL) FK _ _ lo B m m4 m6 st2 st2 d2 d2 fc fc CQ3 CPoz) as CQ4.
               pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                             errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG2 RNG3 LB LBL
                             (kb :: k :: LBL) (kb :: k :: LBL) FK _ _ lo B m m6 m7 st2 st3 d2 d3 fc fcd CQ4 CP7) as CQ5.
               pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                             errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG3 RNG4 LB LBL
                             (kb :: k :: LBL) LBL8 FK _ _ lo B m m7 m8 st3 st4 d3 d4 fcd fc4 CQ5 CP8) as CQ6.
               pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                             errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG4 RNG5 LB LBL
                             LBL8 LBL9 FK _ _ lo B m m8 m9 st4 st5 d4 d5 fc4 fc5 CQ6 CP9) as CQ7.
               pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                             errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG5 RNG6 LB LBL
                             LBL9 LBL10 FK _ _ lo B m m9 m10 st5 st6 d5 d6 fc5 fc' CQ7 CP10) as CQ8.
                
               pose proof (Gz_initKitSA.gziA_post_clip AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                             rt_cellsS glob_shzS aclientS A_NONCL DEPTH sp tp L RNG LB LBL FK _
                             (fun a => (p + 48 <= a < p + 248) \/ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d5) LBL9) p g a)
                             lo m st6 d6 m10 LBL10 fc' B RNG6 CQ8) as CQc.
               assert (CQ9 : call_postA DEPTH sp tp L RNG LB LBL FK
                               (fun a => (p + 48 <= a < p + 248) \/ GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d5) LBL9) p g a)
                               lo m st6 d6 m10 LBL10 fc' B RNG6).
               { apply CQc.
                 - intros a Ha.
                   destruct Ha as [[[[[[[[] | H48] | []] | [H56 | H200]] | HD] | HKo] | HKi] | HE].
                   + left. left. clear - H48. lia.
                   + left. left. clear - H56. lia.
                   + left. left. clear - H200. lia.
                   + left. left. unfold GzDeflInitCallSA.gzdi_winA in HD. clear - HD. lia.
                   + right. pose proof (XKBo a HKo) as Hka.
                     apply (A_FRESH L L RNG RNG2 (ModelA.psa_m st) (ModelA.psa_m st2) (GzCallA.gz_blocksA LB LBL FK)
                              (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK) m m4 kb (bv_unsigned sp) a P1 V5 INBb Hka).
                     *** intros (b & Hb & Hab).
                         destruct (Gz_initKitSA.gziA_new_apart_all AI L RNG2 (ModelA.psa_m st2) LB (k :: LBL) FK m4 kb b V5
                                     (INB_up k LBL b Hb)) as [H | H]; clear - H Hab Hka; lia.
                     *** clear - Hka KBb2 LOA LO112. lia.
                   + right. pose proof (XKBi a HKi) as Hka.
                     apply (A_FRESH L L RNG RNG1 (ModelA.psa_m st) (ModelA.psa_m st1) (GzCallA.gz_blocksA LB LBL FK)
                              (GzCallA.gz_blocksA LB (k :: LBL) FK) m m2 k (bv_unsigned sp) a P1 Q5 INBk1 Hka).
                     *** intros (b & Hb & Hab).
                         destruct (Gz_initKitSA.gziA_new_apart_all AI L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k b Q5 Hb)
                           as [H | H]; clear - H Hab Hka; lia.
                     *** clear - Hka KK2 LOA LO112. lia.
                   + left. right. exact HE.
                 - intros k0 a Hk0 Ha HX.
                   destruct HX as [[[[[[[[] | H48] | []] | [H56 | H200]] | HD] | HKo] | HKi] | HE].
                   + left. clear - H48. lia.
                   + left. clear - H56. lia.
                   + left. clear - H200. lia.
                   + left. unfold GzDeflInitCallSA.gzdi_winA in HD. clear - HD. lia.
                   + exfalso. pose proof (XKBo a HKo) as Hka.
                     destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG2 (ModelA.psa_m st2) LB (k :: LBL) FK m4 kb k0 V5
                                 (or_intror Hk0)) as (_ & KAP & _ & _).
                     clear - Hka Ha KAP. lia.
                   + exfalso. pose proof (XKBi a HKi) as Hka.
                     destruct (Gz_initKitSA.gziA_new_apart AI L3 L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k k0 Q5 Hk0)
                       as (_ & KAP & _ & _).
                     clear - Hka Ha KAP. lia.
                   + right. exact HE. }
               eapply (Gz_initKitSA.gziA_post_weaken AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                         rt_cellsS glob_shzS A_MONO); [exact CQ9 |].
               intros a [Ha | Hx]; [left; clear - Ha; lia|].
               destruct (Gz_initKitSA.gziA_errx_blk _ LBL9 p g a HHEAP9 Hs9 Hx) as (k0 & INk0 & Hr & [HcE | (b & Ho & Hb)]);
                 [left; clear - HcE; lia|].
               assert (Hbg : In b (gz_blks g))
                 by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho).
               pose proof (HB5' b k0 Hbg Hb) as Hb0.
               right. exists b, k0. split; [exact Hbg|].
               split; [| split; [exact Hb0 | exact Hr]].
               intros E. subst b. rewrite Hks in Hb0. injection Hb0 as <-.
               pose proof (Hap (gz_self g) ks Ho Hks) as AP. clear - AP Aks Sks. lia. }
             

             assert (LKUP5 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                               x <> bi /\ x <> bo /\ ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e
                               /\ ZHooksD.blk_lookup x (DState.d_blocks d5) = Some e).
             { intros x e Hx.
               assert (NXB : x <> bi) by (intros ->; exact (FRB (LKIN bi _ e Hx))).
               assert (NXO : x <> bo) by (intros ->; exact (FRBo (LKIN bo _ e Hx))).
               assert (Hx2 : ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e).
               { rewrite EB2, EB1. cbn [ZHooksD.blk_lookup].
                 replace (N.eqb bo x) with false by (symmetry; apply N.eqb_neq; intros E; exact (NXO (eq_sym E))).
                 replace (N.eqb bi x) with false by (symmetry; apply N.eqb_neq; intros E; exact (NXB (eq_sym E))).
                 exact Hx. }
               pose proof (KPd x e Hx2) as Hx3.
               assert (Hx4 : ZHooksD.blk_lookup x (DState.d_blocks d4) = Some e).
               { rewrite LKD4. cbn [existsb]. replace (N.eqb x bo) with false by (symmetry; apply N.eqb_neq; exact NXO).
                 cbn [orb]. exact Hx3. }
               assert (Hx5 : ZHooksD.blk_lookup x (DState.d_blocks d5) = Some e).
               { rewrite LKD5. cbn [existsb]. replace (N.eqb x bi) with false by (symmetry; apply N.eqb_neq; exact NXB).
                 cbn [orb]. exact Hx4. }
               split; [exact NXB|]. split; [exact NXO|]. split; [exact Hx2 | exact Hx5]. }
             split.
             {  
               intros x e Hx.
               destruct (LKUP5 x e Hx) as (NXB & NXO & _ & Hx5).
               destruct (BKe x e Hx5) as [Hx6 | H]; [left; exact Hx6 | right].
               intros k0 Hk0 Hid a Ha.
               assert (Hk08 : In k0 LBL8).
               { apply LST4; [right; right; exact Hk0|]. intros b [<- | []] E. rewrite Hkb' in E. injection E as E.
                 exact (KNEb k0 Hk0 (eq_sym E)). }
               assert (Hk09 : In k0 LBL9).
               { apply LST5; [exact Hk08|]. intros b [<- | []] E. rewrite BMI4 in E. injection E as E.
                 exact (KNE k0 Hk0 (eq_sym E)). }
               pose proof (H k0 Hk09 Hid a Ha) as HxE.
               destruct (Gz_initKitSA.gziA_errx_blk _ LBL9 p g a HHEAP9 Hs9 HxE) as (k1 & INk1 & Hr & [HcE | (b & Ho & Hb)]);
                 [left; clear - HcE; lia|].
               assert (Hbg : In b (gz_blks g))
                 by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho).
               pose proof (HB5' b k1 Hbg Hb) as Hb0.
               right. exists b, k1. split; [exact Hbg|].
               split; [| split; [exact Hb0 | exact Hr]].
               intros E. subst b. rewrite Hks in Hb0. injection Hb0 as <-.
               pose proof (Hap (gz_self g) ks Ho Hks) as AP. clear - AP Aks Sks. lia. }
             split.
             {  
               intros x e k0 H1 H2 H3.
               destruct (LKUP5 x e H1) as (NXB & NXO & Hx2 & Hx5).
               assert (H3c : bmapA (DState.d_blocks d2) (kb :: k :: LBL) x = Some k0).
               { rewrite EB2, Gz_initKitSA.gziA_bmap_old by exact NXO.
                 rewrite EB1, Gz_initKitSA.gziA_bmap_old by exact NXB. exact H3. }
               assert (H3d : bmapA (DState.d_blocks d3) (kb :: k :: LBL) x = Some k0).
               { destruct (LibBlkMapKeepA.lookup_bmapA _ _ x _ REL7 (KPd x e Hx2)) as (k' & Hk' & E1 & _).
                 pose proof (LibBlkMapKeepA.bmapA_lookup _ _ x k0 REL6 H3c) as Hl.
                 rewrite Hx2 in Hl. injection Hl as Ee.
                 assert (EF : fst (fst k') = fst (fst k0)) by (rewrite E1, Ee; reflexivity).
                 rewrite Hk'. f_equal.
                 apply (ID_EQ L RNG3 (ModelA.psa_m st3) (GzCallA.gz_blocksA LB (kb :: k :: LBL) FK) m7 k' k0 AH7);
                   [| | exact EF].
                 - unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
                   exact (LibBlkMapA.bmapA_In _ _ _ _ Hk').
                 - unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
                   exact (LibBlkMapA.bmapA_In _ _ _ _ H3c). }
               assert (H34 : bmapA (DState.d_blocks d4) LBL8 x = Some k0).
               { apply BM4; [intros [E | []]; exact (NXO (eq_sym E)) | exact H3d]. }
               assert (H35 : bmapA (DState.d_blocks d5) LBL9 x = Some k0).
               { apply BM5; [intros [E | []]; exact (NXB (eq_sym E)) | exact H34]. }
               exact (LKe x e k0 Hx5 H2 H35). }
              
             destruct HR5 as (_ & alloc & EA5g).
             pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc WW) as WE6.
             rewrite <- EA5g in WE6. pose proof WE6 as ((MDE & _) & _).
             split; [exact MDE|]. split; [exact REP10|]. split; [rewrite EA5g; exact HHV|].
             split; [| exact HEAP10]. split; [exact WE6|].
             intros HS6. exfalso. apply HS6. rewrite EA5g. exact HSZ.
  Qed.
End Gz_initDir0SA.
