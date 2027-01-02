From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP MPaths STree Malloc Stdio Driver PState Prog StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg DPImgFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ModelOKD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require EquivD ZArmsModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require NodesA ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA PairA OwnA J3CapSites J3NstepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pHeap AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J3 Require Import RunDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma rsim_ret_l2 {S1 S2 A B} step1 step2 exit1 exit2 Phi1 Phi2 (R : @rel S1 S2)
    (m1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S1 A)
    (m2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S2 B) Q :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 exit1 exit2 Phi1 Phi2 R m1 (Monad.mbind (Monad.mret tt) (fun _ => m2)) Q ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 exit1 exit2 Phi1 Phi2 R m1 m2 Q.
Proof. intros H. exact H. Qed.

Lemma san_lim_source_J3 : 2^31 <= SanitizerBudgets.lim_source.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

#[local] Abbreviation PSEGS := DPImg.psegs.  #[local] Abbreviation PPC := DPImg.p_init_pc.  #[local] Abbreviation PPH := DPImg.p_phdrs.
#[local] Abbreviation PRS := DPImg.PREAD_STAGE.
#[local] Abbreviation LIM := SanitizerBudgets.lim_source.

Definition progA_of `{rc : runConstT} (RESV : list (Z * Z)) (rsA : Z)
    (zstep : N -> MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj Z) (argv : list (list Z))
    : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA Empty_set :=
  Monad.mbind
    (main_modelD (Driver.io_S psa_so set_so_psa) (amallocD RESV) afreeD rsA
       (DslZlibDA.runD_zlibA RESV zstep (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)
          ZArmsModel.ZSD ZArmsModel.ZSI) argv)
    (fun code => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.exit_model (Driver.io_S psa_so set_so_psa) code).

Section J3TopG. Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AMD : arm_model zstepD zkill_def zkill_inf libinv.

  
  Variables (inp : ProcInput) (enS : ExecEntry).
  Variables (mo : Model) (RESV : list (Z * Z)) (rsA : Z) (s0 : PStateA).
  Hypothesis HeS : valid_entry (mkImage PSEGS PPC PPH) enS inp.
  Hypothesis Hi : valid_input_either inp.

  #[local] Notation RXA := (RXP_A (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Notation ARGV := (argv_Z (in_argv inp)).
  #[local] Notation TP := (tP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Notation RUNP := (runDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Notation RUNA := (DslZlibDA.runD_zlibA RESV (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa)
                               (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)
                               ZArmsModel.ZSD ZArmsModel.ZSI).
  #[local] Notation S1_0 := (ps_init (reservedZ PSEGS) (entry_atop enS)).
  #[local] Notation MO1_0 := (mo0 PSEGS LIM enS inp).

  
  Definition progA_at (argv : list (list Z)) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA Empty_set :=
    progA_of RESV rsA (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa) argv.

  
  Definition j3_kitA : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.rsimeq nstep nstep PhiP PhiPA (fun s1 mo1 s2 mo2 => RXA [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
      (main_modelD Prog.io raw_malloc raw_free PRS RUNP ARGV)
      (main_modelD (Driver.io_S psa_so set_so_psa) (amallocD RESV) afreeD rsA RUNA ARGV)
      (fun _ s1 mo1 s2 mo2 => exists X, RXA X s1 mo1 s2 mo2)
    /\ (forall code (Q : Empty_set -> Empty_set -> rel PState PStateA),
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (fun s1 mo1 s2 mo2 => exists X, RXA X s1 mo1 s2 mo2)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.exit_model Prog.io code)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.exit_model (Driver.io_S psa_so set_so_psa) code) Q)
    /\ (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A [] s0 (D17b.ASU.AsanTopDefs.demat mo)
        /\ m_fds MO1_0 = m_fds (D17b.ASU.AsanTopDefs.demat mo) /\ m_fsys MO1_0 = m_fsys (D17b.ASU.AsanTopDefs.demat mo))
    /\ tglob NodesA.nstepA (PhiNR PhiPA) (progA_at (map (map bv_unsigned) (in_argv inp)) s0) (D17b.ASU.AsanTopDefs.demat mo)
    
    /\ psa_so s0 = Stdio.stdout_init.

  Hypothesis KIT : j3_kitA.
  Let MAIN_A := proj1 KIT.
  Let EXIT_A := proj1 (proj2 KIT).
  Let START_A := proj1 (proj2 (proj2 KIT)).
  Let G2A := proj1 (proj2 (proj2 (proj2 KIT))).
  Let SO0 := proj2 (proj2 (proj2 (proj2 KIT))).

  
  Lemma startup_l0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (RXA []) Prog.startup (Monad.mret tt) (fun _ _ => RXA []).
  Proof.
    apply rsim_silent. intros s1 mo1 s2 mo2 (H1 & H2 & Hso & Hfd & Hfs) G1 G2.
    destruct (EquivD.OWN_minv _ _ _ H1) as [Hmi1 Hh1].
    eexists _, _. split; [apply (startup_STOT s1 mo1 Hmi1 Hh1)| split; [apply STOT_ret|]].
    intros [] s1' mo1' [] s2' mo2' (-> & Hvm1 & Hfd1 & Hfs1 & Hmi1' & Hh1') (_ & -> & ->).
    unfold RXP_A. split; [exact (EquivD.OWN_vm _ _ _ _ H1 Hvm1 Hmi1' Hh1')|].
    split; [exact H2|]. split; [exact Hso|]. split; congruence.
  Qed.

  
  Theorem prog_pair_gen : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (fun s1 mo1 s2 mo2 => RXA [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
      (prog_withD zstepD zkill_def zkill_inf zser_def zser_inf PRS ARGV) (progA_at ARGV)
      (fun _ _ _ _ _ _ => False).
  Proof.
    unfold prog_withD, progA_at, progA_of. apply rsim_ret_l2.
    eapply rsim_bind.
    { eapply (rsim_conj1 nstep nstep PhiP PhiPA); [eapply rsim_pre; [apply startup_l0| intros s1 mo1 s2 mo2 [Ho _]; exact Ho]|].
      intros s1 mo1 s2 mo2 [_ HG] HG1 tr a s1' mo1' Hp.
      exact (EquivD.mspecP_glob_tpath _ _ _ s1 mo1 (mspec_mspecP _ _ _ (startup_GI_fd [])) HG HG1 tr a s1' mo1' Hp). }
    intros [] [].
    eapply rsim_bind; [exact MAIN_A|]. intros c1 c2. apply rsim_pure. intros <-. apply EXIT_A.
  Qed.

  
  
  Lemma start_rel_gen : RXA [] S1_0 MO1_0 s0 (D17b.ASU.AsanTopDefs.demat mo) /\ GI [] S1_0 MO1_0
    /\ lowest_fd_none (m_fds MO1_0) = false.
  Proof.
    pose proof START_A as (HO & Hfd & Hfs). pose proof SO0 as HSO.
    
    pose proof (proj2 (EquivD.RXP_init PSEGS PSEGS LIM LIM enS enS inp PPC PPH PPC PPH HeS HeS Hi
                  DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP
                  DPImgFacts.low_dslP DPImgFacts.low_dslP)) as HG.
    split; [| split; [exact HG| vm_compute; reflexivity]].
    unfold RXP_A. split; [eapply OWN_weakG; [exact HG| intros _; exact I]|].
    split; [exact HO|]. split; [rewrite HSO; reflexivity|]. split; [exact Hfd| exact Hfs].
  Qed.

  
  Theorem j3_per_start_gen :
    trace_equiv (tree_traces (TP inp enS) MO1_0)
                (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (progA_at (map (map bv_unsigned) (in_argv inp)) s0)
                   (D17b.ASU.AsanTopDefs.demat mo))
    /\ leaves_unreachable_m NodesA.nstepA (progA_at (map (map bv_unsigned) (in_argv inp)) s0) (D17b.ASU.AsanTopDefs.demat mo).
  Proof using SO0 G2A START_A EXIT_A MAIN_A KIT Hi HeS AMD libinv.
    pose proof (EquivD.tglob_tree zstepD zkill_def zkill_inf zser_def zser_inf libinv AMD PSEGS PPC PPH PRS LIM enS inp
                  DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP DPImgFacts.floor_dslP DPImgFacts.resv_dslP san_lim_source_J3 HeS Hi
                  DPImgFacts.low_dslP) as G1.   
    pose proof (proj1 (model_okD_P zstepD zkill_def zkill_inf zser_def zser_inf libinv AMD LIM enS inp san_lim_source_J3 HeS Hi)) as NL.
    unfold progDsl, progD_itree in G1, NL. apply EquivD.tglob_after_empty in G1.
    destruct (rsim_ttrace nstep NodesA.nstepA nexit NodesA.nexitA PhiP (PhiNR PhiPA)
                (fun s1 mo1 s2 mo2 => RXA [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
                (prog_withD zstepD zkill_def zkill_inf zser_def zser_inf PRS ARGV) (progA_at ARGV)
                (fun _ _ _ _ _ _ => False) S1_0 MO1_0 s0 (D17b.ASU.AsanTopDefs.demat mo)
                (rsim_toA PhiP PhiPA _ _ _ _ prog_pair_gen) start_rel_gen G1 G2A) as [EQ LV].
    - intros tr' r mo' Hp. destruct r as [|[[] ?]]. apply (NL tr' Unr mo'). apply tpath_ebind. left. split; [exact Hp| reflexivity].
    - split; [| exact LV].
      intros tr. unfold tree_traces, ITreeAU2.ptraces, tP, progDsl, progD_itree.
      split; intros (full & Hf & Hpre); exists full; split; [| exact Hpre| | exact Hpre].
      + rewrite EquivD.ttrace_after_empty in Hf. exact (proj1 (EQ full) Hf).
      + rewrite EquivD.ttrace_after_empty. exact (proj2 (EQ full) Hf).
  Qed.
End J3TopG.

Theorem j3_indep : forall {rc : runConstT}
    (zstepD : N -> MD PState bptr zt zobj Z)
    (zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit)
    (zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit)
    (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
    (libinv : dstate bptr zt zobj -> Prop),
  arm_model zstepD zkill_def zkill_inf libinv ->
  forall (inp : ProcInput) (enS : ExecEntry)
         (mo1 : Model) (RESV1 : list (Z * Z)) (rsA1 : Z) (s01 : PStateA)
         (mo2 : Model) (RESV2 : list (Z * Z)) (rsA2 : Z) (s02 : PStateA),
    valid_entry (mkImage PSEGS PPC PPH) enS inp -> valid_input_either inp ->
    j3_kitA zstepD zkill_def zkill_inf zser_def zser_inf inp enS mo1 RESV1 rsA1 s01 ->
    j3_kitA zstepD zkill_def zkill_inf zser_def zser_inf inp enS mo2 RESV2 rsA2 s02 ->
    trace_equiv
      (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (progA_at RESV1 rsA1 (map (map bv_unsigned) (in_argv inp)) s01)
         (D17b.ASU.AsanTopDefs.demat mo1))
      (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (progA_at RESV2 rsA2 (map (map bv_unsigned) (in_argv inp)) s02)
         (D17b.ASU.AsanTopDefs.demat mo2)).
Proof.
  intros rc zstepD zkill_def zkill_inf zser_def zser_inf libinv AMD inp enS mo1 RESV1 rsA1 s01 mo2 RESV2 rsA2 s02 HeS Hi K1 K2.
  pose proof (proj1 (j3_per_start_gen zstepD zkill_def zkill_inf zser_def zser_inf libinv AMD inp enS mo1 RESV1 rsA1 s01 HeS Hi K1)) as E1.
  pose proof (proj1 (j3_per_start_gen zstepD zkill_def zkill_inf zser_def zser_inf libinv AMD inp enS mo2 RESV2 rsA2 s02 HeS Hi K2)) as E2.
  exact (trace_equiv_trans _ _ _ (trace_equiv_sym _ _ E1) E2).
Qed.

Section J3Top. Context {rc : runConstT}.
  
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AMD : arm_model zstepD zkill_def zkill_inf libinv.

  
  Variables (en : ExecEntry) (inp : ProcInput) (V : nat -> Z) (mo : Model) (enS : ExecEntry).
  Hypothesis HeS : valid_entry (mkImage PSEGS PPC PPH) enS inp.
  Hypothesis Hi : valid_input_either inp.

  #[local] Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).
  #[local] Notation RESV := (D17b.ASU.A_j2pHeap.RESV_of LL).
  #[local] Notation RXA := (RXP_A (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Notation ARGV := (argv_Z (in_argv inp)).
  #[local] Notation TP := (tP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Notation RUNP := (runDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Notation RUNA := (DslZlibDA.runD_zlibA RESV (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa)
                               (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)
                               ZArmsModel.ZSD ZArmsModel.ZSI).
  #[local] Notation S1_0 := (ps_init (reservedZ PSEGS) (entry_atop enS)).
  #[local] Notation MO1_0 := (mo0 PSEGS LIM enS inp).

  
  Hypothesis MAIN_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSimProg.rsimeq nstep nstep PhiP PhiPA (fun s1 mo1 s2 mo2 => RXA [] s1 mo1 s2 mo2 /\ GI [] s1 mo1 /\ lowest_fd_none (m_fds mo1) = false)
      (main_modelD Prog.io raw_malloc raw_free PRS RUNP ARGV)
      (main_modelD (Driver.io_S psa_so set_so_psa) (amallocD RESV) afreeD D17b.DUAU.Tr2.Sp.A_mainStmt.A_READ_STAGE RUNA ARGV)
      (fun _ s1 mo1 s2 mo2 => exists X, RXA X s1 mo1 s2 mo2).
  Hypothesis EXIT_A : forall code (Q : Empty_set -> Empty_set -> rel PState PStateA),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim nstep nstep nexit nexit PhiP PhiPA (fun s1 mo1 s2 mo2 => exists X, RXA X s1 mo1 s2 mo2)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.exit_model Prog.io code)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Driver.exit_model (Driver.io_S psa_so set_so_psa) code) Q.
  
  Hypothesis START_A : OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A [] (D17b.ASU.AsanTopDefs.s0A LL) (D17b.ASU.AsanTopDefs.demat mo)
      /\ m_fds MO1_0 = m_fds (D17b.ASU.AsanTopDefs.demat mo) /\ m_fsys MO1_0 = m_fsys (D17b.ASU.AsanTopDefs.demat mo).
  
  Hypothesis G2A : tglob NodesA.nstepA (PhiNR PhiPA) (D17b.ASU.AsanTopDefs.t_start en inp V) (D17b.ASU.AsanTopDefs.demat mo).

  
  Theorem j3_per_start :
    trace_equiv (tree_traces (TP inp enS) MO1_0)
                (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (D17b.ASU.AsanTopDefs.t_start en inp V) (D17b.ASU.AsanTopDefs.demat mo))
    /\ leaves_unreachable_m NodesA.nstepA (D17b.ASU.AsanTopDefs.t_start en inp V) (D17b.ASU.AsanTopDefs.demat mo).
  Proof using G2A START_A EXIT_A MAIN_A Hi HeS AMD libinv.
    exact (j3_per_start_gen zstepD zkill_def zkill_inf zser_def zser_inf libinv AMD inp enS mo RESV
             D17b.DUAU.Tr2.Sp.A_mainStmt.A_READ_STAGE (D17b.ASU.AsanTopDefs.s0A LL) HeS Hi
             (conj MAIN_A (conj EXIT_A (conj START_A (conj G2A eq_refl))))).
  Qed.
End J3Top.
