(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import
  Prelim Monad MSafe MSafeP STree Stdio Driver PState Prog StepB KEv KEvP ModelInv
  EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require NodesA ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA PairA OwnA J3NstepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ProgD SysOkInstD Run27InstD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require J3CapSitesSA RunDSA EquivDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require PlainModel.
Import ListNotations ITree.Exc.
Open Scope Z_scope.

Module PlainEquiv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.
Module PlainTop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZTopDsl.
Module PlainProg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.
Module ModelS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.

#[local] Abbreviation segs := DPSImg.psegsS.
#[local] Abbreviation pc := DPSImg.p_init_pc.
#[local] Abbreviation ph := DPSImg.p_phdrs.
#[local] Abbreviation rs := DPSImg.PREAD_STAGE.
#[local] Abbreviation lim := SanitizerBudgets.lim_source.
#[local] Abbreviation plain_tree := (PlainTop.tP ZS KD KI KG SD SI SG SF).
#[local] Abbreviation plain_program := (PlainProg.prog_withD ZS KD KI KG SD SI SG SF rs).

 
Section Traces.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Variables (inp : ProcInput) (en : ExecEntry).
  Variables (s0 : PStateA) (mo : Model).
  Variable main : Monad.M PStateA Z.
  Hypothesis entry_valid : valid_entry (mkImage segs pc ph) en inp.
  Hypothesis input_valid : valid_input_either inp.

  #[local] Abbreviation own := (OWN_A resv J3CapSitesSA.PRIM_CAP_A RunDSA.ALLOC_CAP_A J3CapSitesSA.CNT_CAP_A).
  #[local] Abbreviation related := (RXP_A own).
  #[local] Abbreviation argv := (argv_Z (in_argv inp)).
  #[local] Abbreviation sP := (ps_init (reservedZ segs) (entry_atop en)).
  #[local] Abbreviation moP := (mo0 segs lim en inp).
  #[local] Abbreviation related_start := (fun s1 m1 s2 m2 =>
    related [] s1 m1 s2 m2 /\ GI [] s1 m1 /\ lowest_fd_none (m_fds m1) = false).

  Definition main_and_exit :=
    Monad.mbind main (Driver.exit_model (Driver.io_S psa_so set_so_psa)).

  Hypothesis mains_agree :
    rsimeq nstep nstep PhiP PhiPA related_start
      (DriverD.main_modelD Prog.io raw_malloc raw_free rs RUNP argv) main
      (fun _ s1 m1 s2 m2 => exists X, related X s1 m1 s2 m2).
  Hypothesis starts_agree :
    own [] s0 mo /\ psa_so s0 = Stdio.stdout_init /\
    m_fds moP = m_fds mo /\ m_fsys moP = m_fsys mo.
  Hypothesis target_safe : tglob NodesA.nstepA (PhiNR PhiPA) (main_and_exit s0) mo.

  Local Lemma startup_agrees :
    rsim nstep nstep nexit nexit PhiP PhiPA (related []) Prog.startup (Monad.mret tt)
      (fun _ _ => related []).
  Proof.
    apply rsim_silent. intros s1 m1 s2 m2 (H1 & H2 & Hso & Hfd & Hfs) G1 G2.
    destruct (PlainEquiv.OWN_minv _ _ _ H1) as [Hmi Hh].
    eexists _, _. split; [exact (startup_STOT s1 m1 Hmi Hh)| split; [apply STOT_ret|]].
    intros [] s1' m1' [] s2' m2' (-> & Hvm & Hfd' & Hfs' & Hmi' & Hh') (_ & -> & ->).
    unfold RXP_A. split; [exact (PlainEquiv.OWN_vm _ _ _ _ H1 Hvm Hmi' Hh')|].
    split; [exact H2|]. split; [exact Hso|]. split; congruence.
  Qed.

  Local Lemma programs_agree :
    rsim nstep nstep nexit nexit PhiP PhiPA related_start (plain_program argv) main_and_exit
      (fun _ _ _ _ _ _ => False).
  Proof.
    unfold PlainProg.prog_withD.
    change main_and_exit with (Monad.mbind (Monad.mret tt) (fun _ => main_and_exit)).
    eapply rsim_bind.
    { eapply (rsim_conj1 nstep nstep PhiP PhiPA).
      - eapply rsim_pre; [apply startup_agrees| intros s1 m1 s2 m2 [H _]; exact H].
      - intros s1 m1 s2 m2 [_ HG] HG1 tr a s1' m1' Hp.
        exact (PlainEquiv.mspecP_glob_tpath _ _ _ s1 m1
          (mspec_mspecP _ _ _ (startup_GI_fd [])) HG HG1 tr a s1' m1' Hp). }
    intros [] []. unfold main_and_exit.
    eapply rsim_bind; [exact mains_agree|]. intros c1 c2. apply rsim_pure. intros <-.
    apply EquivDSA.exit_modelD_pairA.
  Qed.

  Local Lemma entry_related : related_start sP moP s0 mo.
  Proof.
    destruct starts_agree as (HO & HSO & Hfd & Hfs).
    pose proof (proj2 (PlainEquiv.RXP_init segs segs lim lim en en inp pc ph pc ph
      entry_valid entry_valid input_valid DPSImgFacts.top_pos_dslP DPSImgFacts.ceil_dslP
      DPSImgFacts.top_pos_dslP DPSImgFacts.ceil_dslP DPSImgFacts.low_dslP DPSImgFacts.low_dslP)) as HG.
    split; [| split; [exact HG| vm_compute; reflexivity]].
    unfold RXP_A. split; [eapply OWN_weakG; [exact HG| intros _; exact I]|].
    split; [exact HO|]. split; [rewrite HSO; reflexivity|]. split; assumption.
  Qed.

  Theorem trace_equiv_from_main :
    trace_equiv (tree_traces (plain_tree inp en) moP)
      (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (main_and_exit s0) mo)
    /\ leaves_unreachable_m NodesA.nstepA (main_and_exit s0) mo.
  Proof.
    assert (L : 2^31 <= lim) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (PlainEquiv.tglob_tree ZS KD KI KG SD SI SG SF ModelS.libinvS AssembleP.asm_am_P
      (PlainModel.keeps_syscalls SCP) SysOkInstD.KSW27_at SysOkInstD.PS_OF_at
      SysOkInstD.KSWK_def_at SysOkInstD.KSWK_inf_at SysOkInstD.KSWK_gz_at
      (SysOkInstD.KTIE_at SCP) SysOkInstD.KTIE27_at Run27InstD.KRUN27_at
      segs pc ph rs lim en inp DPSImgFacts.top_pos_dslP DPSImgFacts.ceil_dslP
      DPSImgFacts.floor_dslP DPSImgFacts.resv_dslP L entry_valid input_valid DPSImgFacts.low_dslP) as GP.
    pose proof (proj1 (AssembleP.asm_mok_P lim en inp L entry_valid input_valid)) as NL.
    unfold PlainProg.progDsl, PlainProg.progD_itree in GP, NL. apply PlainEquiv.tglob_after_empty in GP.
    destruct (rsim_ttrace nstep NodesA.nstepA nexit NodesA.nexitA PhiP (PhiNR PhiPA)
      related_start (plain_program argv) main_and_exit (fun _ _ _ _ _ _ => False) sP moP s0 mo
      (rsim_toA PhiP PhiPA _ _ _ _ programs_agree) entry_related GP target_safe) as [EQ LV].
    - intros tr r m Hp. destruct r as [|[[] ?]]. apply (NL tr Unr m).
      apply tpath_ebind. left. split; [exact Hp| reflexivity].
    - split; [| exact LV]. intros tr.
      unfold tree_traces, ITreeAU2.ptraces, PlainTop.tP, PlainProg.progDsl, PlainProg.progD_itree.
      split; intros (full & Hf & Hpre); exists full; split; [|exact Hpre| |exact Hpre].
      + rewrite PlainEquiv.ttrace_after_empty in Hf. exact (proj1 (EQ full) Hf).
      + rewrite PlainEquiv.ttrace_after_empty. exact (proj2 (EQ full) Hf).
  Qed.
End Traces.
