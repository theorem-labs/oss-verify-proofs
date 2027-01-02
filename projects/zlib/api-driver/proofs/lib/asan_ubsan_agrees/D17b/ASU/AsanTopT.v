From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad PState Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import TopLevelGenU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require FOStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry MainEntryT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanTailLift.
From LinuxProcessSemantics.LinuxProcessSem Require Import StackLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2s TsafeQA AcctCore ImplFLiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokAstepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pStack A_j2pHeap A_j2pMain AsanTopJS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4a ASpMachI4c ASpMachI5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopJ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim MSafe MSafeP MPaths STree Malloc Stdio Driver
  StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ProgD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ModelOKD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivPP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.
Import ListNotations.
Open Scope Z_scope.

Theorem side_ok_equiv_budgets :
  forall (segsS : list Segment) (pcS : N) (phS : PhdrInfo)
         (segsT : list Segment) (pcT : N) (phT : PhdrInfo) (TS TT : tfam) (limS limT : Z),
    side_ok segsS pcS phS limS TS ->
    side_ok segsT pcT phT limT TT ->
    (forall enS enT inp,
        valid_entry (mkImage segsS pcS phS) enS inp ->
        valid_entry (mkImage segsT pcT phT) enT inp ->
        valid_input_either inp ->
        trace_equiv (TS inp enS) (TT inp enT)) ->
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg limS limT (mkImage segsS pcS phS) (mkImage segsT pcT phT).
Proof.
  intros segsS pcS phS segsT pcT phT TS TT limS limT HS HT HEQ enS enT inp HvS HvT Hvi0 _.
  pose proof (valid_input_either_of_valid_input _ Hvi0) as Hvi.
  destruct (HS enS inp HvS Hvi) as [HtrS HerrS].
  destruct (HT enT inp HvT Hvi) as [HtrT HerrT].
  split; [exact HerrS|]. split; [exact HerrT|].
  eapply trace_equiv_trans; [exact HtrS|].
  eapply trace_equiv_trans; [exact (HEQ enS enT inp HvS HvT Hvi)|].
  apply trace_equiv_sym. exact HtrT.
Qed.

Lemma san_lim_source : 2^31 <= SanitizerBudgets.lim_source.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma san_lim_target : SanitizerBudgets.lim_target = target_alloc_limit.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.

Lemma tsafeQ_fstep_mono : forall nd nstep nsafe f1 f2 astep acct,
  (forall n rsp R R', f1 n rsp R R' -> f2 n rsp R R') ->
  forall X (t : itree nd X) RNG A mo Q,
    TsafeQA.tsafeQ nd nstep nsafe f1 astep acct RNG A t mo Q -> TsafeQA.tsafeQ nd nstep nsafe f2 astep acct RNG A t mo Q.
Proof.
  intros nd nstep nsafe f1 f2 astep acct F X t. induction t as [r|n k IH]; intros RNG A mo Q H;
    cbn [TsafeQA.tsafeQ] in H |- *.
  - exact H.
  - destruct H as (Ha & Hs & Hk). split; [exact Ha|]. split; [exact Hs|].
    intros rsp mo' evs Hn. destruct (Hk rsp mo' evs Hn) as (RNG' & A' & Hf & Has & Ht).
    exists RNG', A'. split; [exact (F _ _ _ _ Hf)|]. split; [exact Has| exact (IH rsp RNG' A' mo' Q Ht)].
Qed.

Section TopT.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  Hypothesis AR : arm_rsim zstepD zkill_def zkill_inf.
  Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
  #[local] Abbreviation TP := (tP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation PSEGS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.psegs.

  Definition canP (en : ExecEntry) : ExecEntry :=
    mkEntry (en_sp en) (Z_to_bv 64 (reserved_top (segments_reserved PSEGS))) (en_mmap_base en) (en_draw en).

  Definition TA : tfam := fun inp en => tree_traces (TP inp (canP en)) (mo0 PSEGS SanitizerBudgets.lim_source (canP en) inp).

  Lemma canP_valid : forall en inp, valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs) en inp ->
    valid_input_either inp -> valid_entry (mkImage PSEGS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs) (canP en) inp.
  Proof.
    intros [sp brk mb dr] inp Hv Hi. unfold canP. cbn [en_sp en_mmap_base en_draw].
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in Hv. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi).
    destruct Hv as (Hsp & _ & Hmb & Hfit). split; [exact Hsp|]. split; [| split; [exact Hmb| exact Hfit]].
    assert (E : bv_unsigned (Z_to_bv 64 (reserved_top (segments_reserved PSEGS))) = reserved_top (segments_reserved PSEGS))
      by (vm_compute; reflexivity).
    unfold valid_brk. rewrite E. split; [lia|]. split.
    - assert (0 <= brk_aslr_max) by (vm_compute; discriminate). lia.
    - vm_compute. reflexivity.
  Qed.

  Lemma EQVA_T : forall enS enT inp,
    valid_entry (mkImage PSEGS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs) enS inp ->
    valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs) enT inp -> valid_input_either inp ->
    trace_equiv (tree_traces (TP inp enS) (mo0 PSEGS SanitizerBudgets.lim_source enS inp)) (TA inp enT).
  Proof.
    intros enS enT inp HeS HeT Hi. unfold TA.
    exact (equivPP zstepD zkill_def zkill_inf zser_def zser_inf libinv AM AR LIBINV_OKH _ _ _ _ inp
             san_lim_source san_lim_source HeS (canP_valid enT inp HeT Hi) Hi).
  Qed.

  Hypothesis PIMPL : plainD_impl_stmt zstepD zkill_def zkill_inf zser_def zser_inf.
  Hypothesis MOKP : model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf PSEGS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.PREAD_STAGE.

  Lemma plain_tree_okD_san : tree_ok PSEGS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs
    SanitizerBudgets.lim_source TP (epost (fun (_ : unit) (_ : machine_state) => True)).
  Proof.
    intros en inp Hen Hinp. split; [exact (PIMPL en inp Hen Hinp)|].
    exact (MOKP SanitizerBudgets.lim_source en inp san_lim_source Hen Hinp).
  Qed.

  Lemma TA_nil : forall en inp, valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs) en inp ->
    valid_input_either inp -> TA inp en [].
  Proof.
    intros en inp Hv Hi.
    pose proof (side_ok_of_tree_ok _ _ _ _ _ _ plain_tree_okD_san (canP en) inp (canP_valid en inp Hv Hi) Hi) as [TR _].
    unfold TA. apply TR. rewrite run_init_config. cbv zeta. cbn [bh_traces]. apply FOStep.obs_trace_cfg_nil.
  Qed.

  Hypothesis MOK1_A : forall `{rc : runConstT} en inp w V m mo, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokA.MOK_A en inp w V m mo.
  Hypothesis FSTEP2 : forall n rsp R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokA.fstepS2 n rsp R R' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AProto.fstepS n rsp R R'.
  Hypothesis J3_A : forall `{rc : runConstT} en inp w V m mo enS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    valid_entry (mkImage PSEGS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs) enS inp ->
    valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs) en inp ->
    valid_input_either inp -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    trace_equiv (tree_traces (TP inp enS) (mo0 PSEGS SanitizerBudgets.lim_source enS inp))
                (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.t_start en inp V) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.demat mo))
    /\ leaves_unreachable_m NodesA.nstepA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.t_start en inp V) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.demat mo).

  Hypothesis PS_zc_libDA : forall `{rc : runConstT} (RESV : list (Z * Z)),
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4a.arm1_I rc RESV) in lazymatch T with ?P -> _ => exact P end).
  Hypothesis DRUN : forall `{rc : runConstT} (RESV : list (Z * Z)),
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI5.HKG_I rc RESV) in lazymatch T with ?P -> _ => exact P end).
  Hypothesis SMFK1 : forall `{rc : runConstT} (RESV : list (Z * Z)),
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI5.HKG_I rc RESV) in lazymatch T with _ -> ?P -> _ => exact P end).
  Hypothesis PS_inflate_stmtA : forall `{rc : runConstT} (RESV : list (Z * Z)),
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4c.arm20_I rc RESV) in lazymatch T with ?P -> _ => exact P end).
  Hypothesis ISYNC : forall `{rc : runConstT} (RESV : list (Z * Z)),
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI5.ST_A22_I rc RESV) in lazymatch T with ?P -> _ => exact P end).
  Hypothesis MCPYM : forall `{rc : runConstT} (RESV : list (Z * Z)),
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI5.PS_zib_I rc RESV) in lazymatch T with ?P -> _ => exact P end).
  Hypothesis SMFK2 : forall `{rc : runConstT} (RESV : list (Z * Z)),
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI5.PS_zib_I rc RESV) in lazymatch T with _ -> ?P -> _ => exact P end).

  Theorem TA_MAIN_T : forall en inp,
    valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs) en inp -> valid_input_either inp ->
    TA inp en [] /\
    forall ms mo, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntryT.amain_atT en inp ms mo ->
      SpinAlgU2.srealizes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntry.runsegs inp en)
        (mkCfg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS.AsanTailLift.msrom
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.PropExec.seg_rom (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntry.runsegs inp en)) ms) mo)
        (TA inp en).
  Proof.
    intros en inp Hv Hi. split; [exact (TA_nil en inp Hv Hi)|].
    intros ms mo [HAM HLIM].
    pose proof Hv as Hv'. destruct en as [sp brk mb dr].
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in Hv'. destruct Hv' as (VSP & _ & _ & Hfit).
    set (rc := run_consts_of (mkEntry sp brk mb dr) (Z_to_bv 64 0) VSP).
    destruct HAM as (w & V & m & Ems & HV & (E0 & E6 & E10 & Esp & E1 & E2 & E3 & E7 & E4 & E5 & E8 & E9)
                     & MF & PF & MI & ST & HID & SH0 & AMO & ACL & AXL).
    assert (J : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.j2at (mkEntry sp brk mb dr) inp w V m mo) by (constructor; assumption).
    assert (HAT : @ATOP rc = bv_unsigned (en_sp (mkEntry sp brk mb dr)) - stack_max_size).
    { unfold rc. rewrite run_consts_of_ATOP. unfold entry_atop. cbn [en_sp]. reflexivity. }
    assert (HSEC : @SECRET rc = entry_secret (mkEntry sp brk mb dr)) by (unfold rc; apply run_consts_of_SECRET).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pStack.launch_of_valid _ _ _ _ _ Hv Hi) as (HSP & LOK).
    assert (HVA : valid_argv (in_argv inp)) by (destruct Hi as (HVA & _); exact HVA).
    assert (HVE : valid_envp (in_envp inp)) by (destruct Hi as (_ & HVE & _); exact HVE).
    destruct (@MOK1_A rc _ inp w V m mo J HAT HSEC HVA Hi HLIM HSP HVE LOK) as (RNG0 & A0 & NMAX & (FPJ & MAT & MINV) & TS0).
    assert (TS : ITreeAU2s.tsafeA2 node NodesA.nstepA (NodesA.nsafeA NMAX) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AProto.fstepS NMAX
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokA.alw_stepA RNG0 A0
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.t_start (mkEntry sp brk mb dr) inp V) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.demat mo))
      by exact (tsafeQ_fstep_mono _ _ _ _ _ _ _ FSTEP2 _ _ _ _ _ _ TS0).
    destruct (@J3_A rc _ inp w V m mo (canP (mkEntry sp brk mb dr)) J HAT HSEC
                (canP_valid _ inp Hv Hi) Hv Hi HLIM) as [EQ LV].
    subst ms.
    eapply SpinAlgU2.srz_conseq.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntry.runsegs. cbn [en_sp en_mmap_base]. unfold run_segments.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS.AsanTailLift.msrom ?r ?x) with (TopLevel.set_rom r x).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntry.am_halted _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.j_mod _ _ _ _ _ _ J)) as HH.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntry.am_mat_nodup _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.j_mod _ _ _ _ _ _ J)) as HND.
      assert (SB : AcctCore.same_but_mat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.demat mo) mo).
      { unfold AcctCore.same_but_mat, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.demat. destruct mo as [fd [mp lzz mt] io fs pr lm tm]; reflexivity. }
      eapply (@ITreeAU2s.implF_srealizes2 node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs ++ vdso_segments (in_kernel inp) sp mb)
                (NodesA.at_nodeA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs ++ vdso_segments (in_kernel inp) sp mb)) NodesA.nstepA NodesA.nexitA
                NodesA.minvA (NodesA.nsafeA NMAX) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AProto.fstepS NMAX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokA.alw_stepA
                (NodesA.nodesA_sound (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs ++ vdso_segments (in_kernel inp) sp mb) NMAX)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA.MokAstepA.astepA_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs ++ vdso_segments (in_kernel inp) sp mb))
                _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.t_start (mkEntry sp brk mb dr) inp V)).
      unfold ITreeAU2s.tree_atA2.
      split.
      { eapply ImplFLiftA.implFA_lift; [exact (TopLevel.vdso_nonexec _ _ _)|].
        pose proof (@PS_zc_libDA rc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.RESV_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp (mkEntry sp brk mb dr))) V OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.A_J2P_U))) as PR_PS_zc_libDA.
        pose proof (@DRUN rc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.RESV_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp (mkEntry sp brk mb dr))) V OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.A_J2P_U))) as PR_DRUN.
        pose proof (@SMFK1 rc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.RESV_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp (mkEntry sp brk mb dr))) V OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.A_J2P_U))) as PR_SMFK1.
        pose proof (@PS_inflate_stmtA rc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.RESV_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp (mkEntry sp brk mb dr))) V OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.A_J2P_U))) as PR_PS_inflate_stmtA.
        pose proof (@ISYNC rc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.RESV_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp (mkEntry sp brk mb dr))) V OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.A_J2P_U))) as PR_ISYNC.
        pose proof (@MCPYM rc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.RESV_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp (mkEntry sp brk mb dr))) V OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.A_J2P_U))) as PR_MCPYM.
        pose proof (@SMFK2 rc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.RESV_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp (mkEntry sp brk mb dr))) V OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.A_J2P_U))) as PR_SMFK2.
        eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopJ.j1_impl rc); eassumption. }
      split; [exact LV|].
      split; [rewrite <- (AcctCore.same_but_mat_halted _ _ SB); exact HH|].
      split; [exact MINV|].
      split; [exact TS|].
      unfold ITreeAU2.mrel. split; [exact SB|].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopDefs.demat; destruct mo as [fd [mp lzz mt] io fs pr lm tm]; reflexivity|].
      split; [exact HND| exact MAT].
    - intros tr. symmetry. exact (EQ tr).
  Qed.

  Theorem zc_dsl_asanT
    (ASOT : forall T : tfam,
      (forall en inp, valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs) en inp -> valid_input_either inp ->
         T inp en [] /\ forall ms mo, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntryT.amain_atT en inp ms mo ->
           SpinAlgU2.srealizes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntry.runsegs inp en)
             (mkCfg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS.AsanTailLift.msrom
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.PropExec.seg_rom (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntry.runsegs inp en)) ms) mo)
             (T inp en)) ->
      side_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs target_alloc_limit T) :
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
      (mkImage PSEGS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs) (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs).
  Proof.
    apply (side_ok_equiv_budgets _ _ _ _ _ _ (fun inp en => tree_traces (TP inp en) (mo0 PSEGS SanitizerBudgets.lim_source en inp)) TA).
    - exact (side_ok_of_tree_ok _ _ _ _ _ _ plain_tree_okD_san).
    - rewrite san_lim_target. exact (ASOT TA TA_MAIN_T).
    - exact EQVA_T.
  Qed.

  Theorem zc_dsl_asanT2 :
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
      (mkImage PSEGS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs) (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs).
  Proof. apply zc_dsl_asanT. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntryT.asan_side_okT. Qed.

  Theorem zc_dsl_asan_srzT :
    exists (R : Type) (t : ProcInput -> ExecEntry -> itree node R) (mo : ProcInput -> ExecEntry -> Model),
       forall (en : ExecEntry) (inp : ProcInput),
         valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs) en inp ->
         valid_input_either inp ->
         SpinAlgU2.srealizes (run_segments OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs inp (en_sp en) (en_mmap_base en))
           (init_config (run_segments OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs inp (en_sp en) (en_mmap_base en)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs
              (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) target_alloc_limit inp)
           (tree_traces (t inp en) (mo inp en)).
  Proof.
    exists _, (fun inp en => TP inp (canP en)), (fun inp en => mo0 PSEGS SanitizerBudgets.lim_source (canP en) inp).
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MainEntryT.asan_side_srzT TA TA_MAIN_T).
  Qed.
End TopT.
