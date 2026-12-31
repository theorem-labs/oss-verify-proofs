(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/TopLevelGen.v (lines 131-153:
   side_ok_of_srealizes and side_ok_of_srealizes_eq, here side_of_srz_fam, at OGen's side_ok with a halting part added),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMain_asm.v (lines 83-105: asan_impl,
   here with the no-return step from ck/PAModel) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanMain.v (lines 81-105 and 110-116:
   asan_side_main, here over ck/PAModel's traces, and halts_asan's call to asan_side_srz_lim, here asan_fo), all at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; t_die_nil, model_nil, asan_is, asan_model, asan_fo_16g, asan_fo_512g and
   the walk statement lemmas are new; removed the Require of AInstance, AInstanceF, AInstanceM and AUri_kit, which it
   does not use; the module alias APR now names the module AProto of lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v
   (was lib/asan_agrees_alloc_forced_only/AsanW/AProto.v), where fstepS, the name this file takes through it, moved;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 5 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   2 comments are reworded. *)
(** * ck/ARouteW: the ASan facts from the ASan walk statement (W5)

    THE SECTION.  [Section W] takes the ASan walk's three facts as
    hypotheses, in the words of [ck/AMain_asm] and [ck/AsanMain] (whose start
    state is [ck/PAAsanStart]'s):
    - [ADRV]: from [main], the ASan image runs the driver tree [progA_tree]
      of the ASan allocator ([adrv_stmt]);
    - [MODEL_OK]: that tree is safe on the model ([progA_model_ok]);
    - [A0_init]: the side fact about the start pages ([A0_init_stmt]).
    From them and the library ([PAModel.progA_nopath_ok],
    [PAModel.progA_model_ok], [PAAsan.asan_laws], [PAAsanStart.asan_start],
    and the part before [main], [AS/MainEntry.asan_side_srz_lim]) it proves
    [asan_impl], [asan_side_main] and [asan_fo]: [OGen.side_ok] of the ASan
    build at every budget from [AsanInit.LIMIT], so at 16 and
    512 GiB ([asan_fo_16g], [asan_fo_512g]).

    THE WALK STATEMENT.  After the Section, [asan_walk_stmt] is W5
    ([exists NMAX A0], the three facts),
    and [asan_fo_16g_of_walk], [asan_fo_512g_of_walk] are the two facts
    [ck/Tops] reads from it.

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
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame ShapeHaltsA AsanInit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanMainEntry MainFactsAsan
  MainEntry.
Import AsanMainEntry.MainExport MainFactsAsan MainEntry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ITreeALift.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Driver Prog ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PAAsanStart.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AImg AProto
  AsanStatementsAndWalkKit AsanOutputAndExit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface AsanOutputAndExit.ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import AsanMain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import AMain_asm.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AllocatorLemma_PARead PAAsan.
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
Module SHA := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeHaltsA.
Module ME := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.MainEntry.
Module AI := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanInit.
Module TL := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.TopLevel.
Module AM := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.AsanMain.
Module LPE := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Module ITAL := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.ITreeALift.
Module MXm := AsanMachineSteps_MmapAnswers.ModelX.
Module AIMG := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg.
Module APR := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.KitCore.AProto.

(** ** Bridge lemmas: [side_of_srz_fam] is LibA/TopLevelGen.v's [side_ok_of_srealizes_eq] at
    [OGen.side_ok], with the halting part added; [t_die_nil], [model_nil] and [asan_is] are this file's own *)

Lemma side_of_srz_fam : forall segs pc ph lim (T : ProcInput -> TSet) (TF : ProcInput -> ExecEntry -> TSet),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
     t_eq (TF inp en) (T inp)
     /\ SP.srealizes (run_segments segs inp (en_sp en) (en_mmap_base en))
          (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph
             (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) (TF inp en)) ->
  side_ok Env.alloc_forced_only (mkImage segs pc ph) lim T.
Proof.
  intros segs pc ph lim T TF H [sp brk mb draw] inp Hen Hi.
  destruct (H _ inp Hen Hi) as [Heq HS]. cbn [en_sp en_brk en_mmap_base en_draw] in HS.
  split; [| split].
  - intros tr. cbn [run_scfg bh_traces].
    pose proof (SP.srealizes_obs_iff _ _ _ HS tr) as E1. pose proof (Heq tr) as E2.
    split; intros X; [apply E2, E1, X | apply E1, E2, X].
  - unfold error_free. cbn [run_scfg bh_errors]. exact (SP.srealizes_no_error _ _ _ HS).
  - intros S HS'. cbn [must_exit_in_scfg].
    apply (SHA.realizes_must_exit_init _ S _ (TF inp (mkEntry sp brk mb draw)) (SP.realizes_of_srealizes _ _ _ HS)).
    + apply (ends_in_t_eq S (T inp)); [apply t_eq_sym; exact Heq | exact HS'].
    + reflexivity.
Qed.

(** The model holds the empty trace. *)
Lemma t_die_nil : forall msg fs, t_die msg fs [].
Proof. intros msg fs. left. apply is_prefix_nil. Qed.

Lemma model_nil : forall o argv fs, model o argv fs [].
Proof.
  intros o argv fs. unfold model, t_main.
  destruct argv as [| a [| path [| b l]]]; cbv beta iota; try apply t_die_nil.
  destruct (4096 <=? length path)%nat; [apply t_die_nil |].
  destruct (list_byte_eqb path []); [apply t_die_nil |].
  destruct (list_byte_eqb path dot_path); [left; apply t_die_nil |].
  destruct (fs_lookup fs path); [left; apply t_die_nil | apply t_die_nil].
Qed.

Lemma asan_is : mkImage AIMG.asegs AIMG.a_init_pc AIMG.a_phdrs = Images.asan.
Proof. reflexivity. Qed.

(** ** The driver tree has the one model's traces, from [PAModel.progA_model_ok] *)

Theorem asan_model : forall V sp inp mo, valid_input_either inp ->
  amodel V sp (in_fs inp) mo -> Forall (pfact_ok V) asan_pure_facts ->
  t_eq
    (ptraces nstepA nexit (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) ASTAGE (argv_Z (in_argv inp))) (MX mo []))
    (T_fo inp).
Proof.
  intros V sp inp mo Hi HM HP. pose proof Hi as [Hargv _].
  exact (AllocatorLemma_PARead.PAModel.progA_model_ok _ _ _ PAAsan.asan_laws ASTAGE inp _ _ Hargv (proj1
    (PAAsanStart.asan_start ASTAGE V sp inp mo HM HP))).
Qed.

(** ** The ASan facts from the walk's three facts *)

Section W.
  Variable NMAX : nat.
  Variable A0 : (nat -> Z) -> alw.
  Hypothesis ADRV : forall rc : runConstT, @adrv_stmt A0 rc.
  Hypothesis MODEL_OK : forall rc : runConstT, @AMain_asm.progA_model_ok NMAX A0 rc.
  Hypothesis A0_init : A0_init_stmt A0.

  (** The ASan image runs the driver tree from [main]; "no path returns" is [PAModel.progA_nopath_ok]. *)
  Theorem asan_impl : asan_impl_stmt ASTAGE.
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]).
    unfold asan_impl_stmt. intros en inp w V m ms mo Hv Hi HM.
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
               (proj1 (PAAsanStart.asan_start ASTAGE V (en_sp en) inp mo HMOD HP))). }
    split. { rewrite m_halted_MX. exact (am_halted _ _ _ _ HMOD). }
    split. { apply minvA_std_fds; [rewrite m_fds_MX; exact (am_fds _ _ _ _ HMOD) | reflexivity | | exact (am_rdr _ _ _ _ HMOD)].
             rewrite m_vmmaps_MX, (am_top _ _ _ _ HMOD). pose proof (am_usp _ _ _ _ HMOD). unfold sp_window_lo, sp_window_hi. lia. }
    split. { exact (MODEL_OK rc en inp w V m ms mo Hv Hi HM HA). }
    change (MX mo []) with (canon mo). apply mrel_canon.
    - exact (am_mat_nodup _ _ _ _ HMOD).
    - intros p Hp. destruct (am_mat _ _ _ _ HMOD p Hp) as (Hal & _ & Hallow). apply A0_init; assumption.
  Qed.

  Lemma asan_side_main : forall en inp,
    valid_entry (mkImage AIMG.asegs AIMG.a_init_pc AIMG.a_phdrs) en inp -> valid_input_either inp ->
    T_fo inp [] /\ forall ms mo, ME.amain_at en inp ms mo ->
      SP.srealizes (AIMG.asegs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
        (mkCfg (TL.set_rom (LPE.seg_rom (AIMG.asegs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))) ms) mo)
        (T_fo inp).
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]).
    intros en inp Hv Hi. split; [apply model_nil |].
    intros ms mo HM.
    apply AM.amain_at_open in HM as (w & V & m & HM).
    pose proof HM as (_ & _ & _ & _ & HP & _ & _ & _ & _ & _ & HMOD).
    apply Forall_app in HP as [HP _].
    destruct (asan_impl en inp w V m ms mo Hv Hi HM) as (NMAX' & RNG & A & Q & HT).
    eapply SP.srz_conseq.
    - exact (ITAL.implF_srealizes_run AIMG.asegs (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))
               APR.fstepS NMAX' _ RNG A Q ms (MXm.MX mo []) mo (TL.vdso_nonexec (in_kernel inp) (en_sp en) (en_mmap_base en)) HT).
    - exact (asan_model V (en_sp en) inp mo Hi HMOD HP).
  Qed.

  Theorem asan_fo : forall L, (AI.LIMIT <= L)%Z -> side_ok Env.alloc_forced_only Images.asan L T_fo.
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]).
    intros L HL. rewrite <- asan_is.
    apply (side_of_srz_fam _ _ _ L T_fo (fun inp _ => T_fo inp)).
    intros en inp Hv Hi. split; [apply t_eq_refl |].
    exact (ME.asan_side_srz_lim (fun inp _ => T_fo inp) L HL asan_side_main
             en inp Hv (valid_input_either_of_valid_input _ Hi)).
  Qed.

  (** The ASan facts at 16 and 512 GiB, as [ck/OTops] reads them. *)
  Theorem asan_fo_16g : side_ok Env.alloc_forced_only Images.asan Budgets.Standard.lim_source T_fo.
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]). apply
    asan_fo. vm_compute. discriminate. Qed.
  Theorem asan_fo_512g : side_ok Env.alloc_forced_only Images.asan Budgets.Standard.lim_target T_fo.
  Proof using NMAX A0 ADRV MODEL_OK A0_init. ltac2:(PinC.pin_clear [@NMAX; @A0; @ADRV; @MODEL_OK; @A0_init]). apply
    asan_fo. vm_compute. discriminate. Qed.

End W.

(** ** The ASan walk statement (W5) and the two facts [ck/Tops] reads from it *)

Definition asan_walk_stmt : Prop :=
  exists (NMAX : nat) (A0 : (nat -> Z) -> alw),
    (forall rc : runConstT, @adrv_stmt A0 rc) /\ (forall rc : runConstT, @AMain_asm.progA_model_ok NMAX A0 rc)
    /\ A0_init_stmt A0.

Theorem asan_fo_16g_of_walk : asan_walk_stmt ->
  side_ok Env.alloc_forced_only Images.asan Budgets.Standard.lim_source T_fo.
Proof. intros (NMAX & A0 & ADRV & MODEL_OK & A0_init). exact (asan_fo_16g NMAX A0 ADRV MODEL_OK A0_init). Qed.

Theorem asan_fo_512g_of_walk : asan_walk_stmt ->
  side_ok Env.alloc_forced_only Images.asan Budgets.Standard.lim_target T_fo.
Proof. intros (NMAX & A0 & ADRV & MODEL_OK & A0_init). exact (asan_fo_512g NMAX A0 ADRV MODEL_OK A0_init). Qed.
