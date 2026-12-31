(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AMain_asm.v (lines 83-105:
   both_impl, here with the no-return step from ck/PAModel) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothMain.v (lines 78-102 and 107-113:
   both_side_main, here over ck/PAModel's traces, and halts_both's call to both_side_srz_lim, here asan_ubsan_fo), both
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; asan_ubsan_is, both_model, asan_ubsan_fo_16g, asan_ubsan_fo_512g and
   the walk statement lemmas are new, after ck/ARouteW; the module alias APR now names the module AProto of
   lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (was lib/asan_agrees_alloc_forced_only/AsanW/AProto.v), where
   fstepS, the name this file takes through it, moved; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 5
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   2 comments are reworded. *)
(** * ck/ARouteWB: the ASan+UBSan facts from the ASan+UBSan walk statement (W6)

    THE SECTION.  [Section W] takes the ASan+UBSan walk's three facts as
    hypotheses, in the words of [ck/AMainBoth] (over the ASan library's base
    modules):
    - [ADRV]: from [main], the ASan+UBSan image runs the driver tree
      [progA_tree] of the ASan allocator ([adrv_stmt]);
    - [MODEL_OK]: that tree is safe on the model ([progA_model_ok]);
    - [A0_init]: the side fact about the start pages ([A0_init_stmt]).
    From them and the library ([PAModel.progA_nopath_ok],
    [PAModel.progA_model_ok], [PAAsan.asan_laws],
    [PAAsanStartU.asan_start], and the part before [main],
    [AS/MainEntryBoth.both_side_srz_lim]) it proves [both_impl],
    [both_side_main] and [asan_ubsan_fo]: [OGen.side_ok] of the ASan+UBSan build
    at every budget from [AsanInit.LIMIT], so at 16 and 512 GiB.

    THE WALK STATEMENT.  After the Section, [asan_ubsan_walk_stmt] is W6
    ([exists NMAX A0], the three facts), and [asan_ubsan_fo_16g_of_walk],
    [asan_ubsan_fo_512g_of_walk] are the two facts [ck/Tops] reads from it.

    ONE BASE.  The ASan and ASan+UBSan builds share the base modules: the
    allocator laws ([PAAsan]) and the driver lemma ([PAModel]) are the
    ones of the ASan facts ([ck/ARouteW], whose bridge lemmas this file
    uses).  Of the ASan+UBSan library, only its own BImg, MainFactsBoth and
    MainEntryBoth and what they load are loaded.

    No axiom, no parameter, no unfinished proof. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.zlib.checksum_fuzzer Require Images.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF AcctCore TopLevelGen
  ITreeA NodesA AsanMachineSteps_MmapAnswers SysStepF.
Import ExecF AcctCore TopLevelGen ITreeA NodesA AsanMachineSteps_MmapAnswers.ModelX SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame AsanInit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
Import AsanMainEntry.MainExport.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ITreeALift.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Driver Prog ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PAAsanStart PAAsanStartU.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import AMainBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AllocatorLemma_PARead PAAsan ARouteW.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import OTraces OModel OGen OTops.
Import ListNotations.
Import ITree.Exc.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Module SP := AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg.
Module MEB := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS.MainEntryBoth.
Module AI := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanInit.
Module TL := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.TopLevel.
Module LPE := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Module ITAL := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.ITreeALift.
Module MXm := AsanMachineSteps_MmapAnswers.ModelX.
Module BIMG := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.BImg.
Module APR := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.KitCore.AProto.

Lemma asan_ubsan_is : mkImage BIMG.bsegs BIMG.b_init_pc BIMG.b_phdrs = Images.asan_ubsan.
Proof. reflexivity. Qed.

(** ** The driver tree has the one model's traces, from [PAModel.progA_model_ok] *)

Theorem both_model : forall V sp inp mo, valid_input_either inp ->
  bmodel V sp (in_fs inp) mo -> Forall (pfact_ok V) both_pure_facts ->
  t_eq
    (ptraces nstepA nexit (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) ASTAGE (argv_Z (in_argv inp))) (MX mo []))
    (T_fo inp).
Proof.
  intros V sp inp mo Hi HM HP. pose proof Hi as [Hargv _].
  exact (AllocatorLemma_PARead.PAModel.progA_model_ok _ _ _ PAAsan.asan_laws ASTAGE inp _ _ Hargv (proj1
    (PAAsanStartU.asan_start ASTAGE V sp inp mo HM HP))).
Qed.

(** ** The ASan+UBSan facts from the walk's three facts *)

Section W.
  Variable NMAX : nat.
  Variable A0 : (nat -> Z) -> alw.
  Hypothesis ADRV : forall rc : runConstT, @adrv_stmt A0 rc.
  Hypothesis MODEL_OK : forall rc : runConstT, @progA_model_ok NMAX A0 rc.
  Hypothesis A0_init : A0_init_stmt A0.

  (** The ASan+UBSan image runs the driver tree from [main]; "no path returns" is [PAModel.progA_nopath_ok]. *)
  Theorem both_impl : both_impl_stmt ASTAGE.
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]).
    unfold both_impl_stmt. intros en inp w V m ms mo Hv Hi HM.
    set (rc := run_consts_of en (Z_to_bv 64 0) (valid_sp_of_entry en inp Hv Hi)).
    assert (HA : atop_of (en_sp en) = @ATOP rc) by reflexivity.
    exists NMAX, (RNG0 A0 V mo), (A0 V), (epostF TT).
    pose proof HM as (_ & HV & _ & _ & HP & _ & _ & _ & _ & _ & HMOD).
    apply Forall_app in HP as [HP _].
    rewrite HA.
    split; [exact (ADRV rc en inp w V m ms mo Hv Hi HM HA)|].
    split. {
      rewrite <- HA. pose proof Hi as [Hargv _].
      exact (AllocatorLemma_PARead.PAModel.progA_nopath_ok _ _ _ PAAsan.asan_laws ASTAGE inp _ _ Hargv
               (proj1 (PAAsanStartU.asan_start ASTAGE V (en_sp en) inp mo HMOD HP))). }
    split. { rewrite m_halted_MX. exact (bm_halted _ _ _ _ HMOD). }
    split. { apply minvA_std_fds; [rewrite m_fds_MX; exact (bm_fds _ _ _ _ HMOD) | reflexivity | | exact (bm_rdr _ _ _ _ HMOD)].
             rewrite m_vmmaps_MX, (bm_top _ _ _ _ HMOD). pose proof (bm_usp _ _ _ _ HMOD). unfold sp_window_lo, sp_window_hi. lia. }
    split. { exact (MODEL_OK rc en inp w V m ms mo Hv Hi HM HA). }
    change (MX mo []) with (canon mo). apply mrel_canon.
    - exact (bm_mat_nodup _ _ _ _ HMOD).
    - intros p Hp. destruct (bm_mat _ _ _ _ HMOD p Hp) as (Hal & _ & Hallow). apply A0_init; assumption.
  Qed.

  Lemma both_side_main : forall en inp,
    valid_entry (mkImage BIMG.bsegs BIMG.b_init_pc BIMG.b_phdrs) en inp -> valid_input_either inp ->
    T_fo inp [] /\ forall ms mo, MEB.bmain_at en inp ms mo ->
      SP.srealizes (BIMG.bsegs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
        (mkCfg (TL.set_rom (LPE.seg_rom (BIMG.bsegs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))) ms) mo)
        (T_fo inp).
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]).
    intros en inp Hv Hi. split; [apply ARouteW.model_nil |].
    intros ms mo HM.
    apply bmain_at_open in HM as (w & V & m & HM).
    pose proof HM as (_ & _ & _ & _ & HP & _ & _ & _ & _ & _ & HMOD).
    apply Forall_app in HP as [HP _].
    destruct (both_impl en inp w V m ms mo Hv Hi HM) as (NMAX' & RNG & A & Q & HT).
    eapply SP.srz_conseq.
    - exact (ITAL.implF_srealizes_run BIMG.bsegs (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
               APR.fstepS NMAX' _ RNG A Q ms (MXm.MX mo []) mo (TL.vdso_nonexec (in_kernel inp) (en_sp en) (en_mmap_base en)) HT).
    - exact (both_model V (en_sp en) inp mo Hi HMOD HP).
  Qed.

  Theorem asan_ubsan_fo : forall L, (AI.LIMIT <= L)%Z -> side_ok Env.alloc_forced_only Images.asan_ubsan L T_fo.
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]).
    intros L HL. rewrite <- asan_ubsan_is.
    apply (ARouteW.side_of_srz_fam _ _ _ L T_fo (fun inp _ => T_fo inp)).
    intros en inp Hv Hi. split; [apply t_eq_refl |].
    exact (MEB.both_side_srz_lim (fun inp _ => T_fo inp) L HL both_side_main
             en inp Hv (valid_input_either_of_valid_input _ Hi)).
  Qed.

  (** The ASan+UBSan facts at 16 and 512 GiB, as [ck/OTops] reads them. *)
  Theorem asan_ubsan_fo_16g : side_ok Env.alloc_forced_only Images.asan_ubsan Budgets.Standard.lim_source T_fo.
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]). apply
    asan_ubsan_fo. vm_compute. discriminate. Qed.
  Theorem asan_ubsan_fo_512g : side_ok Env.alloc_forced_only Images.asan_ubsan Budgets.Standard.lim_target T_fo.
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]). apply
    asan_ubsan_fo. vm_compute. discriminate. Qed.

End W.

(** ** The ASan+UBSan walk statement (W6) and the two facts [ck/Tops] reads from it *)

Definition asan_ubsan_walk_stmt : Prop :=
  exists (NMAX : nat) (A0 : (nat -> Z) -> alw),
    (forall rc : runConstT, @adrv_stmt A0 rc) /\ (forall rc : runConstT, @progA_model_ok NMAX A0 rc)
    /\ A0_init_stmt A0.

Theorem asan_ubsan_fo_16g_of_walk : asan_ubsan_walk_stmt ->
  side_ok Env.alloc_forced_only Images.asan_ubsan Budgets.Standard.lim_source T_fo.
Proof. intros (NMAX & A0 & ADRV & MODEL_OK & A0_init). exact (asan_ubsan_fo_16g NMAX A0 ADRV MODEL_OK A0_init). Qed.

Theorem asan_ubsan_fo_512g_of_walk : asan_ubsan_walk_stmt ->
  side_ok Env.alloc_forced_only Images.asan_ubsan Budgets.Standard.lim_target T_fo.
Proof. intros (NMAX & A0 & ADRV & MODEL_OK & A0_init). exact (asan_ubsan_fo_512g NMAX A0 ADRV MODEL_OK A0_init). Qed.
