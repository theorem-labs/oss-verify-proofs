(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMallocE RMallocTree RMallocRep SchedRepS ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapLawsP GzCallInstS GzReadFrameP RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzRpresLawsP GzTsysLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRewindCaseP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section RwAll.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation PRE := (@GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
                                  LibBlkMap.bmap SCHED RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
                                  GzRepsC.gz_defrepC GzRepsC.gz_infrepC).

   
  Lemma pre_weaken_32 : forall a0 ra m st d LB LBL p g sp tp fc lo B,
    PRE 8208 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
    PRE 32 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B.
  Proof.
    intros a0 ra m st d LB LBL p g sp tp fc lo B H.
    destruct H as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    refine (conj Ha0 (conj Hp (conj Hrep (conj Hheap (conj Hrd (conj Hwr (conj _ Hxpre))))))).
    refine (conj HR0 (conj HL0 (conj HND (conj HAUX (conj HSPB (conj (conj HSYS (conj HSTK (conj _ (conj HMI (conj _ HTP)))))
              (conj (conj HERR (conj _ HSEP3)) (conj HSCH (conj HATL HBRK))))))))).
    - clear - HLOD; lia.
    - clear - HSEP2; lia.
    - clear - HSEP1; unfold errno_addr in *; lia.
  Qed.

   
  Definition in_blks (LB : list block) (a : Z) : Prop := exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition tsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB AddrPS.d_fabsent <= a < SYS_END AddrPS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition xsys (tp : word) (a : Z) : Prop := tsys tp a \/ SchedRepS.sched_fpS a.
  Hypothesis HFREE : @RMallocE.rfree_stmt_e rc.
  Hypothesis HB : forall st LB m k, RMalloc_iface.RHEAP st LB m -> In k LB ->
    0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, RMalloc_iface.RHEAP st LB m -> in_blks LB a -> ~ xsys (Z_to_bv 64 RMallocRep.RATP) a.
  Hypothesis HRT : forall st LB m m', RMalloc_iface.RHEAP st LB m -> wmono psegsS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ in_blks LB (bv_unsigned x) -> ~ tsys (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x) ->
       m' x = m x) -> RMalloc_iface.RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, RMallocTree.rauxv_ok m B -> RMalloc_iface.RHEAP st LB m -> wmono psegsS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ in_blks LB (bv_unsigned x) /\ ~ tsys (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> RMallocTree.rauxv_ok m' B.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    PSpPres.rpres LB sp X m m'.
  Hypothesis HSF : forall m m' d, SCHED m d -> wmono psegsS m m' ->
    (forall x : word, SchedRepS.sched_fpS (bv_unsigned x) -> m' x = m x) -> SCHED m' d.
  Hypothesis HSB : forall a, SchedRepS.sched_fpS a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, SchedRepS.sched_fpS a -> ~ tsys (Z_to_bv 64 RMallocRep.RATP) a.
  Hypothesis HSD : forall m (d d' : DS), SCHED m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> SCHED m d'.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4 <= ATOP.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS GzRepsC.gz_defrepC.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS GzRepsC.gz_infrepC.

   
  Lemma gzrewind_inst :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      PRE 8208 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzrewind_z g d) st
        (GzSeekPS.gz_seek_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzrewind) fc None m (seg_rom psegsS)).
  Proof.
    intros until B. intros Hpre.
    destruct (GzSeekM.gzrewind_ok g) eqn:HOK.
    2: { exact (GzRewindCaseP.gzrewind_refuse ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g lo B HOK Hpre). }
    destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
                SysState.SEEK_SET) as [[r e'] s'] eqn:HLS.
    destruct (Z.eq_dec r (-1)) as [Er|Er].
    - subst r. eapply GzRewindCaseP.gzrewind_lsfail; try eassumption. apply pre_weaken_32. exact Hpre.
    - destruct (gz_msg g) as [|b sm] eqn:Em.
      + eapply GzRewindCaseP.gzrewind_ok_nomsg; try eassumption. apply pre_weaken_32. exact Hpre.
      + eapply GzRewindCaseP.gzrewind_msg; eassumption.
  Qed.
End RwAll.



Section RwClosed.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

  Lemma rw_heap_apart_xsys : forall st LB m a, RMalloc_iface.RHEAP st LB m -> in_blks LB a ->
    ~ xsys (Z_to_bv 64 RMallocRep.RATP) a.
  Proof.
    intros st LB m a HR Hin H. apply (GzRheapLawsP.gz_heap_apart_xsys_P st LB m a HR Hin).
    unfold xsys, tsys, errno_addr in H.
    destruct H as [[H|H]|H]; [left; exact H| right; left; exact H| right; right; exact H].
  Qed.

  Lemma rw_tsys_below : errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4 <= ATOP.
  Proof.
    pose proof (@ATOP_lo rc) as HA.
    pose proof (GzCallInstS.gz_errno_imageS (errno_addr (Z_to_bv 64 RMallocRep.RATP) + 3) ltac:(lia)) as I.
    lia.
  Qed.

  Lemma rw_sched_dstate : forall m (d d' : DS), SCHED m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> SCHED m d'.
  Proof. intros m d d' H E1 E2 E3. exact (@SchedRepS.sched_repS_dstate DslZlibS.zt DslZlibS.zobj m d d' E1 E2 E3 H). Qed.

  Theorem gzrewind_closed :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8208 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzrewind_z g d) st
        (GzSeekPS.gz_seek_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzrewind) fc None m (seg_rom psegsS)).
  Proof.
    intros until B. intros Hpre.
    eapply gzrewind_inst.
    all: first [ exact (@RF_freeE.rfree_spec_e rc)
               | exact GzRheapLawsP.gz_rheap_below_P
               | exact rw_heap_apart_xsys
               | exact GzTsysLawsP.gz_rheap_tsys_P
               | exact GzTsysLawsP.gz_rauxv_tsys_P
               | exact GzRpresLawsP.gz_rpres_xP
               | exact GzCallInstS.gz_sched_frameS
               | exact GzCallInstS.gz_sched_belowS
               | exact GzTsysLawsP.gz_sched_apart_tsys_P
               | exact rw_sched_dstate
               | exact rw_tsys_below
               | exact GzReadFrameP.grf_def_heap_frame_ok
               | exact GzReadFrameP.grf_inf_heap_frame_ok
               | exact Hpre ].
  Qed.

  

  Theorem gzrewind_spec_s : @GzSeekPS.gzrewind_spec_s_stmt rc psegsS AddrPS.d_fabsent AddrPS.f_gzrewind
    RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok
    RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC 8208.
  Proof. unfold GzSeekPS.gzrewind_spec_s_stmt. intros until B. intros Hpre. apply gzrewind_closed. exact Hpre. Qed.
End RwClosed.
