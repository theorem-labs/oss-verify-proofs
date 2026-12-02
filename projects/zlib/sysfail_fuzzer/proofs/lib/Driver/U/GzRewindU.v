(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMallocE RMallocTree RMallocRep SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRheapLawsU GzCallInstSU GzReadFrameU RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzRpresLawsU GzTsysLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzSeekSUK GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRewindCaseU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section RwAll.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation PRE := (@GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel
                                  LibBlkMap.bmap SCHED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0
                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).

   
  Lemma pre_weaken_32 : forall a0 ra m st d LB LBL p g sp tp fc lo B,
    PRE GzSkStackU.GZREWIND_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
    PRE 32 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B.
  Proof.
    intros a0 ra m st d LB LBL p g sp tp fc lo B H.
    destruct H as [H HPU]. split; [| exact HPU].
    rewrite GzSkStackU.GZREWIND_STACK_SU_val in H.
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
    (PLAN_TAB AddrUS.d_fabsent <= a < SYS_END AddrUS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition xsys (tp : word) (a : Z) : Prop := tsys tp a \/ SchedRepSU.sched_fpSU a.
  Hypothesis HFREE : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rfree_stmt_e rc.
  Hypothesis HB : forall st LB m k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> In k LB ->
    0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> in_blks LB a -> ~ xsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a.
  Hypothesis HRT : forall st LB m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ in_blks LB (bv_unsigned x) -> ~ tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x) ->
       m' x = m x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m B -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ in_blks LB (bv_unsigned x) /\ ~ tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m' B.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    USpPres.rpres LB sp X m m'.
  Hypothesis HSF : forall m m' d, SCHED m d -> wmono psegsUS m m' ->
    (forall x : word, SchedRepSU.sched_fpSU (bv_unsigned x) -> m' x = m x) -> SCHED m' d.
  Hypothesis HSB : forall a, SchedRepSU.sched_fpSU a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, SchedRepSU.sched_fpSU a -> ~ tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a.
  Hypothesis HSD : forall m (d d' : DS), SCHED m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> SCHED m d'.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4 <= ATOP.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
   
  Hypothesis HBMI : forall bl LBL x k, LibBlkMap.bmap bl LBL x = Some k -> In k LBL.

   
  Lemma gzrewind_inst :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      PRE GzSkStackU.GZREWIND_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsUS (GzSeekPS.gzrewind_z g d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
  Proof.
    intros until B. intros Hpre.
    destruct (GzSeekM.gzrewind_ok g) eqn:HOK.
    2: { eapply GzRewindCaseU.gzrewind_refuse; first [exact HOK | exact Hpre | eassumption]. }
    destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
                SysState.SEEK_SET) as [[r e'] s'] eqn:HLS.
    destruct (Z.eq_dec r (-1)) as [Er|Er].
    - subst r. eapply GzRewindCaseU.gzrewind_lsfail; try eassumption. apply pre_weaken_32. exact Hpre.
    - destruct (gz_msg g) as [|b sm] eqn:Em.
      + eapply GzRewindCaseU.gzrewind_ok_nomsg; try eassumption. apply pre_weaken_32. exact Hpre.
      + eapply GzRewindCaseU.gzrewind_msg; eassumption.
  Qed.
End RwAll.



Section RwClosed.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

  Lemma rw_heap_apart_xsys : forall st LB m a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> in_blks LB a ->
    ~ xsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a.
  Proof.
    intros st LB m a HR Hin H. apply (GzRheapLawsU.gz_heap_apart_xsys_U st LB m a HR Hin).
    unfold xsys, tsys, errno_addr in H.
    destruct H as [[H|H]|H]; [left; exact H| right; left; exact H| right; right; exact H].
  Qed.

  Lemma rw_tsys_below : errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4 <= ATOP.
  Proof.
    pose proof (@ATOP_lo rc) as HA.
    pose proof (GzCallInstSU.gz_errno_imageSU (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 3) ltac:(lia)) as I.
    lia.
  Qed.

  Lemma rw_sched_dstate : forall m (d d' : DS), SCHED m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> SCHED m d'.
  Proof. intros m d d' H E1 E2 E3. exact (@SchedRepSU.sched_repSU_dstate DslZlibS.zt DslZlibS.zobj m d d' E1 E2 E3 H). Qed.

  Theorem gzrewind_closed :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      @GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        GzSkStackU.GZREWIND_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsUS (GzSeekPS.gzrewind_z g d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
  Proof.
    intros until B. intros Hpre.
    eapply gzrewind_inst.
    all: first [ exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_freeE.rfree_spec_e rc)
               | exact LibBlkMap.bmap_In
               | exact GzRheapLawsU.gz_rheap_below_U
               | exact rw_heap_apart_xsys
               | exact GzTsysLawsU.gz_rheap_tsys_U
               | exact GzTsysLawsU.gz_rauxv_tsys_U
               | exact GzRpresLawsU.gz_rpres_xU
               | exact GzCallInstSU.gz_sched_frameSU
               | exact GzCallInstSU.gz_sched_belowSU
               | exact GzTsysLawsU.gz_sched_apart_tsys_U
               | exact rw_sched_dstate
               | exact rw_tsys_below
               | exact GzReadFrameHU.grfh_def_heap_frame_ok
               | exact GzReadFrameHU.grfh_inf_heap_frame_ok
               | exact Hpre ].
  Qed.

  

  Theorem gzrewind_spec_sK : @GzSeekSUK.gzrewind_spec_sUK_stmt rc psegsUS AddrUS.d_fabsent AddrUS.f_gzrewind
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzSkStackU.GZREWIND_STACK_SU.
  Proof. unfold GzSeekSUK.gzrewind_spec_sUK_stmt. intros until B. intros Hpre. apply gzrewind_closed. exact Hpre. Qed.

   
  Theorem gzrewind_spec_s : @GzSeekSU.gzrewind_spec_sU_stmt rc psegsUS AddrUS.d_fabsent AddrUS.f_gzrewind
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzSkStackU.GZREWIND_STACK_SU.
  Proof. apply GzSeekSUK.gzrewind_sU_of_K. exact gzrewind_spec_sK. Qed.
End RwClosed.
