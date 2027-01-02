(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ATsafeMain.v, SHA-256
   5fff8b95e6231f6d9c8f2311185751d9364c67183516db059e29318972a91862; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ATsafeMain.v, SHA-256
   de2b26924125ff7056f3906250f465fac2b2ec1af9f7b2b5a38f11e22ad8e14d; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import
  LiaTuning.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require AcctCore
  StepFAndExecF ITreeA.
Import AcctCore StepFAndExecF.ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  AsanMachineSteps_MmapAnswers.
Import AsanMachineSteps_MmapAnswers.ModelX.
Import AsanMachineSteps_MmapAnswers.MmXfer.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.NodesA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  BackingAlgebraAnd2More.
Import BackingAlgebraAnd2More.BackingAlgebra.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
Import AsanMainEntry.MainExport.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree Harness AsanProgDepsAnd2More AsanCtrl AsanCtrlProps RSimProgAnd5More AsanEmbed AsanInvAnd3More AsanTotal.
Import Prelim StdioAnd5More.Monad STree StdioAnd5More.Stdio
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver AsanProgDepsAnd2More.ProgA
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanCtrlProps
  RSimProgAnd5More.SizeHist AsanEmbed AsanProgDepsAnd2More.AsanProgDeps AsanInvAnd3More.AsanInv AsanTotal.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import AsanOK.
Import RSimProgAnd5More.RSimProg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanHandoff_general.
Import AsanHandoff_general.AsanHandoff.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  AProtoAnd2More.
Import BImg AProtoAnd2More.AProto.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
Import C8_Iface.AProto.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ATsafeCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  ATsafeEv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  ATsafeAlloc
  ATsafeOps ATsafeProgAndAFake_iface ATsafeMainGen.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ATsafeAlloc
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ATsafeOps
  ATsafeProgAndAFake_iface.ATsafeProg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ATsafeMainGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require CRSimAnd7More.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MainEntryBoth_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  AD_handoff0_facts2.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Section CANSEC1. Context {rc : runConstT}.
Definition K0 : Z := 600959 + 31 * ((2^15 + 3) + (2^14 + 2)) + (2^8 + 2).
Definition NMAXZ : Z := K0 + VMAX / 1024.
Definition NMAX : nat := Z.to_nat NMAXZ.

Lemma NMAX_Z : Z.of_nat NMAX = NMAXZ.
Proof. unfold NMAX. apply Z2Nat.id. vm_compute. discriminate. Qed.

Definition win_pages (SB c : Z) : list word :=
  range_pages (shad (SB + c * K_REGION) - 4096) (shlen UWIN + 4096) ++ range_pages (shad (SB + c * K_REGION + K_FREEARR_OFF)) (shlen K_FREEARR_MAX).
Definition ash_pages (V : nat -> Z) : list word :=
  concat (map (win_pages (a_space_beg0 V)) CLASSES) ++ range_pages (shad (a_ptr_array0 V)) (shlen K_PTRARR_RESERVE).

Definition Ahand (V : nat -> Z) : alw := fun p => bv_unsigned p mod 4096 = 0 /\ aallowed (allow_of ASHOFF V both_vis) p.

Definition A0 (V : nat -> Z) : alw := aunion (Ahand V) (ash_pages V).

Theorem A0_init : forall V (p : word), bv_unsigned p mod 4096 = 0 -> aallowed (allow_of ASHOFF V both_vis) p -> A0 V p.
Proof. intros V p Hal Ha. left. split; assumption. Qed.

Lemma shad_div8_loc : forall a, shad a = 2147450880 + a / 8.
Proof. intros. unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma shad_region_lo : forall SB c, 0 <= shad SB -> 1 <= c -> 4096 <= shad (SB + c * K_REGION) - shad SB.
Proof.
  intros SB c Hs Hc. rewrite !shad_div8_loc.
  assert (SB / 8 + 4096 <= (SB + c * K_REGION) / 8); [| lia].
  replace (SB / 8 + 4096) with ((SB + 4096 * 8) / 8) by (rewrite Z.div_add by lia; reflexivity). apply Z.div_le_mono; [lia| unfold K_REGION; lia].
Qed.
Theorem A0_ashc : forall V c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
  shad (a_space_beg0 V + c * K_REGION) - 4096 <= bv_unsigned p < shad (a_space_beg0 V + c * K_REGION) + shlen UWIN ->
  0 <= shad (a_space_beg0 V) -> A0 V p.
Proof.
  intros V c p Hal Hc Hp Hs. right. unfold ash_pages. apply in_app_iff. left.
  apply in_concat. exists (win_pages (a_space_beg0 V) c). split; [apply in_map; apply In_CLASSES; unfold K_NUM_CLASSES in Hc; lia|].
  unfold win_pages. apply in_app_iff. left.
  pose proof (shad_region_lo (a_space_beg0 V) c Hs ltac:(lia)) as LO.
  rewrite <- (ATsafeAlloc.page_base_of_self 0%nat p Hal). apply range_pages_spec; lia.
Qed.


Lemma HLIM : NLK0 + Z.of_nat NMAX * 4096 <= HLIMIT.
Proof. rewrite NMAX_Z. vm_compute. discriminate. Qed.

Lemma shlen_vals : shlen UWIN + 4096 = 2^27 + 4096 /\ shlen K_FREEARR_MAX = 2^26 /\ shlen K_PTRARR_RESERVE = 2^20.
Proof. repeat split; reflexivity. Qed.

Lemma win_pages_length : forall SB c, 0 <= shad SB -> 1 <= c -> 0 <= SB -> Z.of_nat (length (win_pages SB c)) <= (2^15 + 3) + (2^14 + 2).
Proof.
  intros SB c Hs Hc HSB0. unfold win_pages. rewrite length_app, Nat2Z.inj_add. pose proof shlen_vals as (E1 & E2 & _).
  pose proof (shad_region_lo SB c Hs Hc) as LO.
  pose proof (range_pages_length (shad (SB + c * K_REGION) - 4096) (shlen UWIN + 4096) ltac:(lia) ltac:(rewrite E1; lia)) as L1.
  assert (0 <= shad (SB + c * K_REGION + K_FREEARR_OFF)) as Hf.
  { rewrite shad_div8_loc. pose proof (Z.div_pos (SB + c * K_REGION + K_FREEARR_OFF) 8 ltac:(unfold K_REGION, K_FREEARR_OFF; lia) ltac:(lia)). lia. }
  pose proof (range_pages_length (shad (SB + c * K_REGION + K_FREEARR_OFF)) (shlen K_FREEARR_MAX) Hf ltac:(rewrite E2; lia)) as L2.
  rewrite E1, E2 in *. change ((2^27 + 4096) / 4096) with (2^15 + 1) in L1. change (2^26 / 4096) with (2^14) in L2. lia.
Qed.
Lemma concat_map_length_le : forall (f : Z -> list word) (B : Z) l, (forall c, In c l -> Z.of_nat (length (f c)) <= B) ->
  Z.of_nat (length (concat (map f l))) <= Z.of_nat (length l) * B.
Proof.
  intros f B. induction l as [|c l IH]; intros H; [cbn; lia|]. cbn [map concat length]. rewrite length_app, Nat2Z.inj_add, Nat2Z.inj_succ.
  pose proof (H c (or_introl eq_refl)). specialize (IH ltac:(intros c' Hc'; apply H; right; exact Hc')). lia.
Qed.

Section V.
  Variable V : nat -> Z.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HAT : a_usp0 V - 8388608 = ATOP.
  Local Notation SB := (a_space_beg0 V).
  Local Notation PA := (a_ptr_array0 V).

  Local Abbreviation HSB := (AD_handoff0_facts2.ATsafeMain.HSB (rc:=rc) V HP HAT).

  Local Abbreviation HPA := (AD_handoff0_facts2.ATsafeMain.HPA (rc:=rc) V HP HAT).

  Local Abbreviation SB_al := (AD_handoff0_facts2.ATsafeMain.SB_al (rc:=rc) V HP).

  Local Abbreviation PA_al := (AD_handoff0_facts2.ATsafeMain.PA_al V HP).

  Lemma region_al : forall c, (SB + c * K_REGION) mod 4096 = 0 /\ (SB + c * K_REGION + K_FREEARR_OFF) mod 4096 = 0.
  Proof.
    intros c. pose proof SB_al as A. split.
    - replace (c * K_REGION) with (c * 1048576 * 4096) by (unfold K_REGION; lia). rewrite Z_mod_plus_full. exact A.
    - replace (SB + c * K_REGION + K_FREEARR_OFF) with (SB + (c * 1048576 + 917504) * 4096) by (unfold K_REGION, K_FREEARR_OFF; lia). rewrite Z_mod_plus_full. exact A.
  Qed.

  Lemma ABASE_SH : forall z',
    ((exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION) <= z' < shad (SB + c * K_REGION + UWIN))
     \/ (exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION + K_FREEARR_OFF) <= z' < shad (SB + c * K_REGION + K_FREEARR_OFF + K_FREEARR_MAX))
     \/ shad PA <= z' < shad (PA + K_PTRARR_RESERVE)) -> A0 V (page_base_of z').
  Proof.
    intros z' Hz. right. unfold ash_pages. apply in_or_app.
    pose proof HSB as [S1 S2]. pose proof HPA as [P1 P2].
    pose proof (shad_bounds 0%nat SB ltac:(unfold K_SPACE_SIZE in *; lia)) as SH1.
    pose proof (shad_bounds 0%nat PA ltac:(unfold K_PTRARR_RESERVE in *; lia)) as SH2.
    destruct Hz as [(c & Hc & Hz)|[(c & Hc & Hz)|Hz]].
    - left. apply in_concat. exists (win_pages SB c). split; [apply in_map; apply In_CLASSES; exact Hc|]. unfold win_pages. apply in_or_app. left.
      pose proof (shad_region_lo SB c ltac:(lia) ltac:(lia)) as LO. rewrite (shad8 0%nat _ UWIN (proj1 (region_al c))) in Hz.
      apply range_pages_spec; lia.
    - left. apply in_concat. exists (win_pages SB c). split; [apply in_map; apply In_CLASSES; exact Hc|]. unfold win_pages. apply in_or_app. right.
      rewrite (shad8 0%nat _ K_FREEARR_MAX (proj2 (region_al c))) in Hz.
      apply range_pages_spec; [| lia]. rewrite shad_div8_loc.
      pose proof (Z.div_pos (SB + c * K_REGION + K_FREEARR_OFF) 8 ltac:(unfold K_REGION, K_FREEARR_OFF; lia) ltac:(lia)). lia.
    - right. apply range_pages_spec; try lia. rewrite (shad8 0%nat PA K_PTRARR_RESERVE PA_al) in Hz. lia.
  Qed.

  Lemma A0_abud : forall sp fs mo, bmodel V sp fs mo -> abud (A0 V) K0.
  Proof.
    intros sp fs mo HM. unfold A0, K0.
    pose proof HSB as [S1 S2]. pose proof HPA as [P1 P2]. pose proof shlen_vals as (_ & _ & E2).
    pose proof (shad_bounds 0%nat SB ltac:(unfold K_SPACE_SIZE in *; lia)) as SH1.
    pose proof (shad_bounds 0%nat PA ltac:(unfold K_PTRARR_RESERVE in *; lia)) as SH2.
    assert (HL : Z.of_nat (length (ash_pages V)) <= 31 * ((2^15 + 3) + (2^14 + 2)) + (2^8 + 2)).
    { unfold ash_pages. rewrite length_app, Nat2Z.inj_add.
      pose proof (concat_map_length_le (win_pages SB) ((2^15 + 3) + (2^14 + 2)) CLASSES
                    ltac:(intros c Hc; apply In_CLASSES in Hc; apply win_pages_length; lia)) as HW.
      replace (Z.of_nat (length CLASSES)) with 31 in HW by reflexivity.
      pose proof (range_pages_length (shad PA) (shlen K_PTRARR_RESERVE) ltac:(lia) ltac:(rewrite E2; lia)).
      rewrite E2 in *. change (2^20 / 4096) with (2^8) in *. lia. }
    apply (abud_mono _ (600959 + Z.of_nat (length (ash_pages V)))); [apply abud_union| lia].
    destruct (aallowed_fin (allow_of ASHOFF V both_vis) (bm_allow_wf _ _ _ _ HM)) as (L & ND & HLL & HIN).
    exists L. split; [exact ND|]. split; [| intros p [Hal Ha]; apply HIN; assumption].
    pose proof (bm_abytes _ _ _ _ HM) as AB. unfold both_abytes in AB. change MainEntryBoth_general.MainEntryBoth.ASHOFF
      with ASHOFF in AB.
    pose proof (Z.div_le_mono _ _ 4096 ltac:(lia) AB) as AB'. change (2461355008 / 4096) with 600916 in AB'. lia.
  Qed.
End V.
Local Abbreviation HSB := (AD_handoff0_facts2.ATsafeMain.HSB (rc:=rc)).
Local Abbreviation HPA := (AD_handoff0_facts2.ATsafeMain.HPA (rc:=rc)).


Section Main.
  Variable V : nat -> Z.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HAT : a_usp0 V - 8388608 = ATOP.
  Variable sp : word.
  Hypothesis HSP : atop_of sp = ATOP.
  Local Notation SB := (a_space_beg0 V).
  Local Notation PA := (a_ptr_array0 V).

  Theorem progA_tsafeD : forall D rs inp mo, bmodel V sp (in_fs inp) mo ->
    tsafeA nstepA (nsafeA NMAX) fstepS NMAX (fp_ok (m_vm_lazy (MX mo [])) (A0 V)) (A0 V)
           (CRSimAnd7More.ProgAC.progA_treeD AAllocAsan D (aps_init SB PA (resv_of V) (atop_of sp)) rs (argv_Z (in_argv
             inp))) (MX mo []).
  Proof.
    intros D rs inp mo HM. destruct (AI_init V sp (in_fs inp) mo HM HP) as (HAI & _).
    apply (progA_tsafe_genD NMAX SB PA (A0 V) K0 HLIM (ABASE_SH V HP HAT) (HSB V HP HAT) (HPA V HP HAT)).
    - split; [unfold K0; lia|]. rewrite NMAX_Z. unfold NMAXZ. lia.
    - eapply A0_abud; [exact HP| exact HAT| exact HM].
    - exact HAI.
    - exact HSP.
    - reflexivity.
    - reflexivity.
    - unfold QOK. cbn [aps_m aps_init]. rewrite all_chunks_ainit. constructor.
    - cbn [aps_m aps_init]. rewrite acost_ainit. lia.
  Qed.
End Main.

End CANSEC1.
