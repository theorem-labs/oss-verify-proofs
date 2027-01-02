(*        (                ),             EDITION s7-r0 of Orig/DUA/Sp/AsanTopT.v AT THE NO-PATCH ASan IMAGE, over round
   o15's bytes                                  (            's r3 text, kept below with its own head), to stand with
         's AsanTopI s8-r3                                   Made by tool (                     , spec
                                    ): every line is o15's but for these FOUR changes:
   (1) the Require line 41-42 no longer names ASpMachI4a (its gsn_paA went with GSN_PA; AsanTopI s8-r3 dropped it
       too) and names, with no Import, the texts whose names [arm13_instA] spells: LibRepA, GlobShzTopA, ASpMachI3,
       ZArmsD, ZArmsGen, ModelA, ZtRepA, ZdRepA, ZiRepA, ArmBudAS;
   (2) NEW, before the Section: [arm13_instA], AsanTopI's Section hypothesis A13B (s8-r3 l.100-101) WORD FOR WORD
       with its Section abbreviations spelled out and RESV free: ASan arm 13 in the record's form
       ArmBudAS.arm_stmtAxTSB at the instance, for every RESV;
   (3) ONE more Section hypothesis, LAST: [A13B : arm13_instA]. WHY IT IS A HYPOTHESIS: arm 13 (deflateResetKeep's
       guard) has NO top at the no-patch image: the model's test for it is not in the no-patch code (ruled by
                     "owed at the delivered image"); the instance (ASpMachI4 s8-r2, AsanTopI s8-r3) takes it as its
       one named arm hypothesis and this text hands it on. At the delivered image a hand row fills it;
   (4) TA_MAIN_T's call of J1 (o15's l.166 `eapply (@AsanTopI.j1_start rc); eassumption.`) hands J1 that
       hypothesis at the start's RESV: `try eassumption. exact (A13B rc _).`
   NOTHING ELSE: no statement of o15's text is changed; [zc_dsl_asanT] / [zc_dsl_asanT2] gain A13B as their last
   premise through the Section. The head below is o15's: its words on GSN_PA_A stand (it is gone since its r3). *)
(*        patch rows, the delivered ASan image: ARM 13 HAS ITS TOP THERE: AsanTopI's j1_start takes no arm hypothesis (      's rows), so [arm13_instA], its seven Require lines and the Section hypothesis A13B are OUT (each stands below as a comment) and TA_MAIN_T's call of J1 is the base's line again: zc_dsl_asanT / zc_dsl_asanT2 have no arm premise *)
(*              (J1's top,           ; r0): ZTopDslA's two ASan-side hypotheses, TA_MAIN and EQVA, discharged
   for ONE trace family:
     TA inp en := the plain tree's traces at the plain entry canP en (en's stack, mmap base and draw; the plain image's
                  own break base), at SanitizerBudgets.lim_source.
   - EQVA: plain traces at any two plain entries agree (EquivPP.equivPP).
   - TA_MAIN, per start: J1 (AsanTopI.j1_start: main's machine run realizes the model program's ptraces) and J3 (the
     per-start equality of those ptraces with the plain traces, g-residue's J3AsanA.j3_asan, here a Section
     hypothesis); TA [] from the plain side's side_ok.
   [zc_dsl_asanT] is the ASan top at SanitizerBudgets, by ZTopDslA.side_ok_equiv_budgets. What stays open is exactly
   its premises: the Section hypotheses (the plain instance's own PIMPL, MOKP, AM, AR, LIBINV_OKH, as in the UBSan
   top; J1's GSN_PA_A (the guard check) and MOK1_A (MODEL-OK at ITreeAU2's tsafeA); J3_A (g-residue's J3AsanC.j3_asanC
   at the P instance)) and the argument ASOT (the start-up certificate at the starts that carry the limit).
   [zc_dsl_asanT2] gives ASOT from unit-d's MainEntryT.asan_side_okT.
   r2 (         ,                 ): MOK1_A is          's MokA.MOK_A word for word (tsafeA2 at MokA.fstepS2 /
   alw_stepA, and HFIT, which TA_MAIN_T supplies); J1 (AsanTopI r5) steps by ITreeAU2s.implF_srealizes2 at
   AProto.fstepS, so the one bridge is FSTEP2 (MokA.fstepS2 within AProto.fstepS). FSTEP2 holds once           's
   NodesA DONTNEED REPLACE (      ) lays: AProto.fstepS then drops the advised range as fstepS2 does.
   r3 (check C', the narrow check at deflateParams): arm 4's guard fact is PROVED inside
   ZdParamsA14 (       's GSN_PA lemma, under the check's premise), so J1 no longer takes GSN_PA and GSN_PA_A is gone. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad PState Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import TopLevelGenU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 ITreeAU2s NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AProto AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require SpinAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require ShapeAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntryT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.FO Require FOStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtA ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI A_mnDiagA A_mnBrB A_j2pBase A_j2pHeap A_j2pMain AsanTopDefs AsanTopI AsanTopJ.
(* s7-r0: no Import: the texts whose names [arm13_instA] spells *)
(*        patch row, the delivered ASan image: these seven Require lines served [arm13_instA] only and are OUT (a comment opens here and closes after the seventh): From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ArmBudAS. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim MSafe MSafeP MPaths STree Malloc Stdio Driver
  StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ModelOKD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZTopDslA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import EquivPP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(*                        (             ): TA_MAIN_T is stated over the run's segment list (ZTopDslA G2's form) and
   J1's derivation is rebuilt there: AsanTailLift (msrom), AS/PropExec (seg_rom, named in full), LibA/ImplFLiftA
   (AsanTopI.j1_impl carried to the run's list), AcctCore and MokAstepA (AsanTopI.j1_start's own proof terms) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanTailLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require AcctCore ImplFLiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokAstepA.
(** r2: tsafeQ is covariant in its footprint step (the successor footprint is an exists) *)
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

(** s7-r0: ASan ARM 13 AT THE INSTANCE, in the record's form, for every RESV: AsanTopI's Section hypothesis A13B
    (s8-r3 l.100-101: `ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZSDA ZSIA LIB LibRepA.hpA AI GSZ EKA 13%N`) word for
    word, its Section abbreviations (ZSA, ZKDA, ZKIA, LIB, AI, GSZ) spelled out, RESV free. It is OWED AT THE
    DELIVERED IMAGE: arm 13 has no top at the no-patch image *)
(*        patch row, the delivered ASan image: the definition stood here (ASan arm 13 has its top at this image; no line names it any more); a comment opens here and closes after its last line: Definition arm13_instA : Prop := forall `{rc : runConstT} (RESV : list (Z * Z)),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ArmBudAS.arm_stmtAxTSB RESV
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.z_stepD_all
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.ModelA.afreeD
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.ModelA.set_so_psa)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsD.zkillD_def
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.ModelA.afreeD)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsD.zkillD_inf
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.ModelA.afreeD)
    ASpMachI3.ZSDA ASpMachI3.ZSIA
    (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA
    (@ASpMachI.AI_I rc) GlobShzTopA.glob_shzTopA ASpMachI3.EKA 13%N. *)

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
  #[local] Abbreviation PSEGS := DPImg.psegs.

  (** the plain entry beside an ASan entry: the same stack, mmap base and draw; the plain image's own break base *)
  Definition canP (en : ExecEntry) : ExecEntry :=
    mkEntry (en_sp en) (Z_to_bv 64 (reserved_top (segments_reserved PSEGS))) (en_mmap_base en) (en_draw en).

  (** THE trace family *)
  Definition TA : tfam := fun inp en => tree_traces (TP inp (canP en)) (mo0 PSEGS SanitizerBudgets.lim_source (canP en) inp).

  Lemma canP_valid : forall en inp, valid_entry (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs) en inp ->
    valid_input_either inp -> valid_entry (mkImage PSEGS DPImg.p_init_pc DPImg.p_phdrs) (canP en) inp.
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

  (** EQVA: the plain traces at any plain entry against TA (EquivPP) *)
  Lemma EQVA_T : forall enS enT inp,
    valid_entry (mkImage PSEGS DPImg.p_init_pc DPImg.p_phdrs) enS inp ->
    valid_entry (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs) enT inp -> valid_input_either inp ->
    trace_equiv (tree_traces (TP inp enS) (mo0 PSEGS SanitizerBudgets.lim_source enS inp)) (TA inp enT).
  Proof.
    intros enS enT inp HeS HeT Hi. unfold TA.
    exact (equivPP zstepD zkill_def zkill_inf zser_def zser_inf libinv AM AR LIBINV_OKH _ _ _ _ inp
             san_lim_source san_lim_source HeS (canP_valid enT inp HeT Hi) Hi).
  Qed.

  (** the plain side's own obligations (as in ZTopDslA's Section TopA) *)
  Hypothesis PIMPL : plainD_impl_stmt zstepD zkill_def zkill_inf zser_def zser_inf.
  Hypothesis MOKP : model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf PSEGS DPImg.p_init_pc DPImg.p_phdrs
    DPImg.PREAD_STAGE.

  Lemma TA_nil : forall en inp, valid_entry (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs) en inp ->
    valid_input_either inp -> TA inp en [].
  Proof.
    intros en inp Hv Hi.
    pose proof (side_ok_of_tree_ok _ _ _ _ _ _
                  (plain_tree_okD_san zstepD zkill_def zkill_inf zser_def zser_inf PIMPL MOKP)
                  (canP en) inp (canP_valid en inp Hv Hi) Hi) as [TR _].
    unfold TA. apply TR. rewrite run_init_config. cbn [bh_traces]. apply FOStep.obs_trace_cfg_nil.
  Qed.

  (** J1's inputs, at every instance and every start (the ASan top's open list on the ASan side) *)
  (** side 2's start facts and model-ok at one start:          's MokA.MOK_A, word for word (r2) *)
  Hypothesis MOK1_A : forall `{rc : runConstT} en inp w V m mo, MokA.MOK_A en inp w V m mo.
  (** r2: MOK_A's footprint step lies within J1's (true once        lays: AProto.fstepS then drops the advised range) *)
  Hypothesis FSTEP2 : forall n rsp R R', MokA.fstepS2 n rsp R R' -> AProto.fstepS n rsp R R'.
  (** J3 per start (g-residue's J3AsanA.j3_asan) *)
  Hypothesis J3_A : forall `{rc : runConstT} en inp w V m mo enS,
    A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    valid_entry (mkImage PSEGS DPImg.p_init_pc DPImg.p_phdrs) enS inp ->
    valid_entry (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs) en inp ->
    valid_input_either inp -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    trace_equiv (tree_traces (TP inp enS) (mo0 PSEGS SanitizerBudgets.lim_source enS inp))
                (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo))
    /\ leaves_unreachable_m NodesA.nstepA (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo).

  (** s7-r0: ASan arm 13 at the instance (see [arm13_instA]): the instance's ONE named arm hypothesis, handed on;
      owed at the delivered image. LAST *)
  (*        patch row, the delivered ASan image: the Section hypothesis `A13B : arm13_instA` stood here, LAST: AsanTopI's j1_start no longer takes an arm hypothesis *)

  (** TA_MAIN at the starts that carry the limit (         's amain_atT) *)
  (*                        (             ): STATEMENT CHANGED to ZTopDslA G2's form (          ; the premise of
     MainEntryT.asan_side_okT): from main's entry the run steps over run_segments (the image ++ the vDSO pair) with that
     list's ROM (AsanTailLift.msrom); was [SpinAlgU2.srealizes AImg.asegs (mkCfg ms mo) (TA inp en)]. J1 gives it over
     the run's list: AsanTopI.j1_start's derivation rebuilt there (LibA/ImplFLiftA) *)
  Theorem TA_MAIN_T : forall en inp, valid_entry (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs) en inp ->
    valid_input_either inp ->
    TA inp en [] /\ forall ms mo, MainEntry.amain_at en inp ms mo -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
      SpinAlgU2.srealizes (run_segments AImg.asegs inp (en_sp en) (en_mmap_base en))
        (mkCfg (AsanTailLift.msrom (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS.PropExec.seg_rom
                  (run_segments AImg.asegs inp (en_sp en) (en_mmap_base en))) ms) mo) (TA inp en).
  Proof.
    intros en inp Hv Hi. split; [exact (TA_nil en inp Hv Hi)|].
    intros ms mo HAM HLIM.
    pose proof Hv as Hv'. destruct en as [sp brk mb dr].
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in Hv'. destruct Hv' as (VSP & _ & _ & Hfit).
    set (rc := run_consts_of (mkEntry sp brk mb dr) (Z_to_bv 64 0) VSP).
    destruct HAM as (w & V & m & Ems & HV & (E0 & E6 & E10 & Esp & E1 & E2 & E3 & E7 & E4 & E5 & E8 & E9)
                     & MF & PF & MI & ST & HID & SH0 & AMO & ACL & AXL).   (*              amain_at's amodel / argv_cells / auxv_cells (G1a), as A_j2pBase.j2at_of *)
    assert (J : A_j2pBase.j2at (mkEntry sp brk mb dr) inp w V m mo) by (constructor; assumption).
    assert (HAT : @ATOP rc = bv_unsigned (en_sp (mkEntry sp brk mb dr)) - stack_max_size).
    { unfold rc. rewrite run_consts_of_ATOP. unfold entry_atop. cbn [en_sp]. reflexivity. }
    assert (HSEC : @SECRET rc = entry_secret (mkEntry sp brk mb dr)) by (unfold rc; apply run_consts_of_SECRET).
    (*                       (K2, MokA.MOK_A at          and AsanTopI's Section J1): A_j2pStack's launch facts from
       the valid entry and input, in place of 11-15's HFIT *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_j2pStack.launch_of_valid _ _ _ _ _ Hv Hi) as (HSP & LOK).
    assert (HVA : valid_argv (in_argv inp)) by (destruct Hi as (HVA & _); exact HVA).
    assert (HVE : valid_envp (in_envp inp)) by (destruct Hi as (_ & HVE & _); exact HVE).
    destruct (@MOK1_A rc _ inp w V m mo J HAT HSEC HVA Hi HLIM HSP HVE LOK) as (RNG0 & A0 & NMAX & (FPJ & MAT & MINV) & TS0).
    assert (TS : ITreeAU2s.tsafeA2 node NodesA.nstepA (NodesA.nsafeA NMAX) AProto.fstepS NMAX MokA.alw_stepA RNG0 A0
                   (AsanTopDefs.t_start (mkEntry sp brk mb dr) inp V) (AsanTopDefs.demat mo))
      by exact (tsafeQ_fstep_mono _ _ _ _ _ _ _ FSTEP2 _ _ _ _ _ _ TS0).
    destruct (@J3_A rc _ inp w V m mo (canP (mkEntry sp brk mb dr)) J HAT HSEC
                (canP_valid _ inp Hv Hi) Hv Hi HLIM) as [EQ LV].
    subst ms.
    eapply SpinAlgU2.srz_conseq.
    - (*                  AsanTopI.j1_start's derivation over the run's list: its proof at run_segments, with
         AsanTopI.j1_impl carried there by ImplFLiftA.implFA_lift (the base's line stood here:
         `eapply (@AsanTopI.j1_start rc); eassumption.`) *)
      cbn [en_sp en_mmap_base]. unfold run_segments.
      change (AsanTailLift.msrom ?r ?x) with (TopLevel.set_rom r x).
      pose proof (MainEntry.am_halted _ _ _ _ (A_j2pBase.j_mod _ _ _ _ _ _ J)) as HH.
      pose proof (MainEntry.am_mat_nodup _ _ _ _ (A_j2pBase.j_mod _ _ _ _ _ _ J)) as HND.
      assert (SB : AcctCore.same_but_mat (AsanTopDefs.demat mo) mo).
      { unfold AcctCore.same_but_mat, AsanTopDefs.demat. destruct mo as [fd [mp lzz mt] io fs pr lm tm]; reflexivity. }
      eapply (@ITreeAU2s.implF_srealizes2 node (AImg.asegs ++ vdso_segments (in_kernel inp) sp mb)
                (NodesA.at_nodeA (AImg.asegs ++ vdso_segments (in_kernel inp) sp mb)) NodesA.nstepA NodesA.nexitA
                NodesA.minvA (NodesA.nsafeA NMAX) AProto.fstepS NMAX MokA.alw_stepA
                (NodesA.nodesA_sound (AImg.asegs ++ vdso_segments (in_kernel inp) sp mb) NMAX)
                (MokAstepA.astepA_ok (AImg.asegs ++ vdso_segments (in_kernel inp) sp mb))
                _ (AsanTopDefs.t_start (mkEntry sp brk mb dr) inp V)).
      unfold ITreeAU2s.tree_atA2.
      split.
      { eapply ImplFLiftA.implFA_lift; [exact (TopLevel.vdso_nonexec _ _ _)|].
        eapply (@AsanTopJ.j1_impl rc); eassumption. }
      split; [exact LV|].
      split; [rewrite <- (AcctCore.same_but_mat_halted _ _ SB); exact HH|].
      split; [exact MINV|].
      split; [exact TS|].
      unfold ITreeAU2.mrel. split; [exact SB|].
      split; [unfold AsanTopDefs.demat; destruct mo as [fd [mp lzz mt] io fs pr lm tm]; reflexivity|].
      split; [exact HND| exact MAT].
    - intros tr. symmetry. exact (EQ tr).
  Qed.

  (** THE ASan TOP at SanitizerBudgets *)
  Theorem zc_dsl_asanT
    (ASOT : forall T : tfam,
      (forall en inp, valid_entry (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs) en inp -> valid_input_either inp ->
         T inp en [] /\ forall ms mo, MainEntry.amain_at en inp ms mo -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
           (*                  STATEMENT CHANGED with TA_MAIN_T (the run's segment list and ROM); was
              [SpinAlgU2.srealizes AImg.asegs (mkCfg ms mo) (T inp en)] *)
           SpinAlgU2.srealizes (run_segments AImg.asegs inp (en_sp en) (en_mmap_base en))
             (mkCfg (AsanTailLift.msrom (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS.PropExec.seg_rom
                       (run_segments AImg.asegs inp (en_sp en) (en_mmap_base en))) ms) mo) (T inp en)) ->
      side_ok AImg.asegs AImg.a_init_pc AImg.a_phdrs target_alloc_limit T) :
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
      (mkImage PSEGS DPImg.p_init_pc DPImg.p_phdrs) (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs).
  Proof.
    apply (side_ok_equiv_budgets _ _ _ _ _ _ (fun inp en => tree_traces (TP inp en) (mo0 PSEGS SanitizerBudgets.lim_source en inp)) TA).
    - exact (side_ok_of_tree_ok _ _ _ _ _ _ (plain_tree_okD_san zstepD zkill_def zkill_inf zser_def zser_inf PIMPL MOKP)).
    - rewrite san_lim_target. exact (ASOT TA TA_MAIN_T).
    - exact EQVA_T.
  Qed.

  (** the same with unit-d's second start-up certificate (MainEntryT.asan_side_okT, starts at amain_atT) *)
  Theorem zc_dsl_asanT2 :
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
      (mkImage PSEGS DPImg.p_init_pc DPImg.p_phdrs) (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs).
  Proof.
    apply zc_dsl_asanT. intros T HT. apply MainEntryT.asan_side_okT. intros en inp Hv Hi.
    destruct (HT en inp Hv Hi) as [N F]. split; [exact N|].
    intros ms mo [A L]. exact (F ms mo A L).
  Qed.

  (**                        (              (b),          's halts form 0(b)): NEW. The ASan run from the launch over
      the run's segment list at target_alloc_limit realizes TA: MainEntryT.asan_side_srzT at TA_MAIN_T (the adaptation
      zc_dsl_asanT2 makes). With TA inp en = tree_traces (TP inp (canP en)) (mo0 PSEGS lim_source (canP en) inp) it is
      the srealizes fact LibA/TopLevelGenU2.side_ok_of_srealizes_run takes, at the plain tree and model family. *)
  Theorem zc_dsl_asanT2_srz : forall en inp,
    valid_entry (mkImage AImg.asegs AImg.a_init_pc AImg.a_phdrs) en inp -> valid_input_either inp ->
    SpinAlgU2.srealizes (run_segments AImg.asegs inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments AImg.asegs inp (en_sp en) (en_mmap_base en)) AImg.a_init_pc AImg.a_phdrs
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) target_alloc_limit inp) (TA inp en).
  Proof.
    apply MainEntryT.asan_side_srzT. intros en inp Hv Hi.
    destruct (TA_MAIN_T en inp Hv Hi) as [N F]. split; [exact N|].
    intros ms mo [A L]. exact (F ms mo A L).
  Qed.
End TopT.
