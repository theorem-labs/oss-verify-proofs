(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/CLogicA.v, SHA-256
   46aee52ec1b3fd9abed24e7004b279a89fffab77e8b15d573d67933ce2088df0 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/CProto.v, SHA-256
   0efe48a6817e68cba5b37e8926ac0b349e8639a48ca74787824a5c40cd391cbd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/CProtoX.v, SHA-256
   3fc046070ff109fc6bea2f4cc3af7dc3504af59bc2fa1470020f1d4fbe9408e2; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/CLogicAAnd2More.v, SHA-256
   98ced3d427757f6ac5bffb99ce75f44ee28fa580f3eee2ee2be114a53a68ac7c; 3 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/CProtoAnd2More.v, SHA-256
   45ec3baa410d49fc7abee43cb81699bc20335f35e51529f20a0ea6b637af4ed3; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them CProtoAnd2More.<module>: CLogicA, CProto,
   CProtoX. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec ITree Nodes Decode CTree ZifyLit Tac MachineStepsAndNumberGoals
  MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require AcctCore
  StepFAndExecF ITreeA AsanMachineSteps_MmapAnswers NodesAAndSysStepF CTreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More
  RSimAnd8More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  MonadFAndAProto
  ATsafeCore AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept Require AProto.

Module CLogicA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode CTree.
Import AcctCore StepFAndExecF.ExecF ITreeA.
Import AsanMachineSteps_MmapAnswers.ModelX.
Import AsanMachineSteps_MmapAnswers.MmXfer.
Import NodesAAndSysStepF.NodesA.
Import StdioAnd5More.Monad RSimAnd8More.CMonad.
Import MonadFAndAProto.AProto
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ATsafeCore.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation M := StdioAnd5More.Monad.M.

Section CANSEC1. Context {rc : runConstT}.
Section CTS.
Context {St : Type}.
Variable NMAX : nat.
Local Notation TS := (TS NMAX).
Local Notation TSM := (TSM NMAX (St:=St)).
Local Notation preT := (preT (St:=St)).
Local Notation postM := (postM (St:=St)).

Lemma TS_hmap : forall {R R'} (g : R -> hist -> R') (t : itree node R) h RNG A mo (Q' : postT R'),
  TS RNG A t mo (fun r RNG' A' mo' => forall h', Q' (g r h') RNG' A' mo') -> TS RNG A (hmap g t h) mo Q'.
Proof.
  intros R R' g t. induction t as [r|n k IH]; intros h RNG A mo Q' H; cbn in H |- *.
  - destruct H as [HA HQ]. split; [exact HA| apply HQ].
  - destruct H as (HA & HS & HK). split; [exact HA|]. split; [exact HS|].
    intros rsp mo' evs Hst. destruct (HK rsp mo' evs Hst) as (RNG' & A' & HF & HL & HT).
    exists RNG', A'. split; [exact HF|]. split; [exact HL|]. apply IH. exact HT.
Qed.

Lemma TSM_mtag {X} (P : preT) (m : M St X) (Q : postM X) h :
  TSM P m Q -> TSM P (mtag m h) (fun ah => Q (fst ah)).
Proof.
  intros H RNG A s mo Hp. unfold mtag. apply TS_hmap. eapply TS_mono; [exact (H _ _ _ _ Hp)|].
  intros [|[x s']] RNG' A' mo' _ H1 h'; cbn in *; [exact I| exact H1].
Qed.

Definition cTSM {X} (P : preT) (mc : MC St X) (Q : postM X) : Prop :=
  forall D h, TSM P (RESX D h mc) (fun ah => Q (fst ah)).

Lemma cTSM_lift {X} (P : preT) (m : M St X) (Q : postM X) : TSM P m Q -> cTSM P (clift m) Q.
Proof. intros H D h. rewrite RESX_lift. apply TSM_mtag. exact H. Qed.

Lemma cTSM_conseq {X} (P P' : preT) (mc : MC St X) (Q Q' : postM X) :
  cTSM P mc Q -> (forall RNG A s mo, P' RNG A s mo -> P RNG A s mo) ->
  (forall x RNG A s mo, acct_ok NMAX RNG A mo -> Q x RNG A s mo -> Q' x RNG A s mo) -> cTSM P' mc Q'.
Proof. intros H HP HQ D h. eapply TSM_conseq; [apply H| exact HP|]. intros ah RNG A s mo. apply HQ. Qed.
Lemma cTSM_pre {X} (P P' : preT) (mc : MC St X) (Q : postM X) :
  cTSM P mc Q -> (forall RNG A s mo, P' RNG A s mo -> P RNG A s mo) -> cTSM P' mc Q.
Proof. intros H HP. eapply cTSM_conseq; [exact H| exact HP| auto]. Qed.
Lemma cTSM_post {X} (P : preT) (mc : MC St X) (Q Q' : postM X) :
  cTSM P mc Q -> (forall x RNG A s mo, acct_ok NMAX RNG A mo -> Q x RNG A s mo -> Q' x RNG A s mo) -> cTSM P mc Q'.
Proof. intros H HQ. eapply cTSM_conseq; [exact H| auto| exact HQ]. Qed.

Lemma cTSM_ret {X} (x : X) (P : preT) (Q : postM X) :
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo /\ Q x RNG A s mo) -> cTSM P (cmret x) Q.
Proof. intros H D h. rewrite RESX_ret. apply TSM_ret. exact H. Qed.

Lemma cTSM_bind {X Y} (P : preT) (mc : MC St X) (fc : X -> MC St Y) (Q1 : postM X) (Q : postM Y) :
  cTSM P mc Q1 -> (forall x, cTSM (fun RNG A s mo => acct_ok NMAX RNG A mo /\ Q1 x RNG A s mo) (fc x) Q) -> cTSM P (cmbind mc fc) Q.
Proof. intros H1 H2 D h. rewrite RESX_bind. eapply TSM_bind; [apply H1|]. intros ah. apply H2. Qed.

Lemma cTSM_bind' {X Y} (P : preT) (mc : MC St X) (fc : X -> MC St Y) (Q1 : postM X) (Q : postM Y) :
  cTSM P mc Q1 -> (forall x, cTSM (Q1 x) (fc x) Q) -> cTSM P (cmbind mc fc) Q.
Proof. intros Hm Hf. eapply cTSM_bind; [exact Hm|]. intros x. eapply cTSM_pre; [apply Hf|]. intros RNG A s mo [_ H]; exact H. Qed.

Lemma cTSM_seq {X Y} (P P1 : preT) (mc : MC St X) (fc : X -> MC St Y) (Q : postM Y) :
  cTSM P mc (fun _ => P1) -> (forall x, cTSM P1 (fc x) Q) -> cTSM P (cmbind mc fc) Q.
Proof. intros Hm Hf. eapply cTSM_bind'; [exact Hm| exact Hf]. Qed.

Lemma cTSM_choice {X} (P : preT) (a b : MC St X) (Q : postM X) : cTSM P a Q -> cTSM P b Q -> cTSM P (cchoice a b) Q.
Proof. intros Ha Hb D h. rewrite RESX_choice. destruct (D h); [apply Ha| apply Hb]. Qed.

Lemma cTSM_pure' {X} (phi : Prop) (Pr : preT) (mc : MC St X) (Q : postM X) :
  (phi -> cTSM Pr mc Q) -> cTSM (fun RNG A s mo => phi /\ Pr RNG A s mo) mc Q.
Proof. intros H D h RNG A s mo [Hphi Hp]. apply (H Hphi D h). exact Hp. Qed.

Lemma cTSM_pure_r {X} (phi : Prop) (Pr : preT) (mc : MC St X) (Q : postM X) :
  (phi -> cTSM Pr mc Q) -> cTSM (fun RNG A s mo => Pr RNG A s mo /\ phi) mc Q.
Proof. intros H D h RNG A s mo [Hp Hphi]. apply (H Hphi D h). exact Hp. Qed.

Lemma cTSM_exI {X T} (P : T -> preT) (mc : MC St X) (Q : postM X) :
  (forall x, cTSM (P x) mc Q) -> cTSM (fun RNG A s mo => exists x, P x RNG A s mo) mc Q.
Proof. intros H D h. apply TSM_exI. intros x. apply H. Qed.

Lemma cTSM_if' {X} (b : bool) (Pr : preT) (m1 m2 : MC St X) (Q : postM X) :
  (b = true -> cTSM Pr m1 Q) -> (b = false -> cTSM Pr m2 Q) -> cTSM Pr (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; [apply H1| apply H2]; reflexivity. Qed.

Lemma cTSM_RES {X} (P : preT) (mc : MC St X) (Q : postM X) :
  cTSM P mc Q -> forall D h, TSM P (RES D h mc) Q.
Proof.
  intros H D h. rewrite RES_RESX. eapply TSM_bind; [apply H|]. intros ah.
  apply TSM_ret. intros RNG A s mo [HA HQ]. split; [exact HA| exact HQ].
Qed.

End CTS.
End CANSEC1.
End CLogicA.

Module CProto.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode CTree.
Import AcctCore StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.NodesA CTreeA.
Import StdioAnd5More.Monad RSimAnd8More.CMonad.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto.
Import STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.AProto.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Lemma rng_le : forall R R' lo len, fp_le R R' -> rng R lo len -> rng R' lo len.
Proof. intros R R' lo len HL H. eapply rng_fp_le; eauto. Qed.

Lemma at_nodeA_mono : forall segs n R R' ms, fp_le R R' -> at_nodeA segs n R ms -> at_nodeA segs n R' ms.
Proof.
  intros segs n R R' ms HL H. destruct n; cbn [at_nodeA] in H |- *.
  all: try (destruct H as [H1 H2]; split; [exact H1|]; cbn [ncov] in H2 |- *; first [exact H2 | eapply rng_le; [exact HL| exact H2]]; fail).
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & iovs & Hi & HF).
  repeat (split; [assumption|]). split; [eapply rng_le; eauto|]. exists iovs. split; [exact Hi|].
  eapply Forall2_impl; [| exact HF]. cbn. intros a b (X1 & X2 & X3 & X4). repeat (split; [assumption|]). eapply rng_le; eauto.
Qed.

Definition fminS (n : node) (rsp : resp) (R : footprint) : footprint :=
  match n with
  | NMmap _ _ _ _ | NMunmap _ _ | NBrk _ | NMprotect _ _ _ =>
      fun b j => forall R1 R1', fp_le R R1 -> fstepS n rsp R1 R1' -> R1' b j
  | _ => R
  end.

Lemma fminS_ok : forall n rsp R R1 R1', fp_le R R1 -> fstepS n rsp R1 R1' ->
  fstepS n rsp R (fminS n rsp R) /\ fp_le (fminS n rsp R) R1'.
Proof.
  intros n rsp R R1 R1' HLE HF.
  assert (LE0 : forall Ra Ra', fp_le R Ra -> fstepS n rsp Ra Ra' -> fp_le R Ra').
  { intros Ra Ra' L1 F1 b j Hb. eapply fstepS_le; [exact F1|]. apply L1. exact Hb. }
  destruct n; cbn [fminS].
  all: try (split; [| intros b j Hb; eapply fstepS_le; [exact HF| apply HLE; exact Hb]];
         destruct HF as [HA HS]; split; [cbn in HA |- *; reflexivity| exact I]; fail).
  all: (split; [| intros b j Hb; exact (Hb R1 R1' HLE HF)]).
  -
    split; [cbn; intros b j Hb Ra Ra' L1 F1; exact (LE0 Ra Ra' L1 F1 b j Hb)| exact I].
  -
    destruct HF as [[HA1 HA2] [HS1 HS2]]. split; [split|split].
    + intros b j Hb Ra Ra' L1 F1. exact (LE0 Ra Ra' L1 F1 b j Hb).
    + intros Hp Hal. destruct (HA2 Hp Hal) as (A1 & A2 & _). split; [exact A1|]. split; [exact A2|].
      intros b j Hb Hj Ra Ra' L1 [[_ FA2] _]. destruct (FA2 Hp Hal) as (_ & _ & FR). apply FR; assumption.
    + intros Hnr Hp Hal. destruct (HS1 Hnr Hp Hal) as (A1 & A2 & _). split; [exact A1|]. split; [exact A2|].
      intros b j Hb Hj Ra Ra' L1 [_ [FS1 _]]. destruct (FS1 Hnr Hp Hal) as (_ & _ & FR). apply FR; assumption.
    + intros b j Hb Hj Hk Ra Ra' L1 F1. pose proof F1 as [_ [_ BW]]. apply BW; [exact Hb| exact Hj|].
      intros k Hlt. exact (Hk k Hlt Ra Ra' L1 F1).
  -
    split; [cbn; intros b j Hb _ Ra Ra' L1 F1; exact (LE0 Ra Ra' L1 F1 b j Hb)
           | intros b j Hb Ra Ra' L1 F1; exact (LE0 Ra Ra' L1 F1 b j Hb)].
  -
    split; [cbn; intros b j Hb Ra Ra' L1 F1; exact (LE0 Ra Ra' L1 F1 b j Hb)| exact I].
Qed.

Section CANSEC1. Context {rc : runConstT}.
Section ImplMAC.
Context {St : Type}.

Definition implMAC {A} (RNG : footprint) (mc : MC St A) (s : St)
    (Q : A -> St -> footprint -> machine_state -> Prop) (ms : machine_state) : Prop :=
  implFC asegs (at_nodeA asegs) fstepS RNG (mc s) (epostF (fun p => Q (fst p) (snd p))) ms.

Lemma implMAC_lift : forall {A} RNG (m : StdioAnd5More.Monad.M St A) s Q ms,
  implS asegs RNG (m s) (epostF (fun p => Q (fst p) (snd p))) ms -> implMAC RNG (clift m) s Q ms.
Proof. intros A RNG m s Q ms H. unfold implMAC, clift. apply implFC_cinj. exact H. Qed.

Lemma implMAC_ret : forall {A} RNG (a : A) s Q ms, evtF asegs RNG (Q a s RNG) ms -> implMAC RNG (cmret a) s Q ms.
Proof. intros A RNG a s Q ms H. exact H. Qed.

Lemma implMAC_bind : forall {A B} RNG (mc : MC St A) (f : A -> MC St B) s
    (Q1 : A -> St -> footprint -> machine_state -> Prop) (Q : B -> St -> footprint -> machine_state -> Prop) ms,
  implMAC RNG mc s Q1 ms ->
  (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMAC RNG' (f a) s' Q ms') ->
  implMAC RNG (cmbind mc f) s Q ms.
Proof.
  intros A B RNG mc f s Q1 Q ms Hm Hf. unfold implMAC, cmbind, cebind in *.
  eapply implFC_bind; [exact Hm|]. intros [|[a s']] RNG' ms' H; cbn in H |- *.
  - apply evtF_done. exact I.
  - apply Hf. exact H.
Qed.

Lemma implMAC_mono : forall {A} RNG (mc : MC St A) s (Q Q' : A -> St -> footprint -> machine_state -> Prop) ms,
  implMAC RNG mc s Q ms -> (forall a s' RNG' ms', Q a s' RNG' ms' -> Q' a s' RNG' ms') -> implMAC RNG mc s Q' ms.
Proof.
  intros A RNG mc s Q Q' ms H HQ. unfold implMAC in *. eapply implFC_mono; [exact H|]. intros [|[a s']] RNG' ms'; cbn; auto.
Qed.

Lemma implMAC_evtF : forall {A} RNG (mc : MC St A) s Q P ms,
  evtF asegs RNG P ms -> (forall ms', P ms' -> implMAC RNG mc s Q ms') -> implMAC RNG mc s Q ms.
Proof. intros A RNG mc s Q P ms H K. unfold implMAC in *. eapply implFC_evtF; eauto. Qed.

Lemma implMAC_choice_l : forall {A} RNG (a b : MC St A) s Q ms, implMAC RNG a s Q ms -> implMAC RNG (cchoice a b) s Q ms.
Proof. intros A RNG a b s Q ms H. unfold implMAC, cchoice. apply implFC_choice_l. exact H. Qed.
Lemma implMAC_choice_r : forall {A} RNG (a b : MC St A) s Q ms, implMAC RNG b s Q ms -> implMAC RNG (cchoice a b) s Q ms.
Proof. intros A RNG a b s Q ms H. unfold implMAC, cchoice. apply implFC_choice_r. exact H. Qed.

Theorem implMAC_RES : forall {A} RNG (mc : MC St A) s (Q : A -> St -> footprint -> machine_state -> Prop) ms,
  (forall a s' R1 R2 ms', fp_le R1 R2 -> Q a s' R1 ms' -> Q a s' R2 ms') ->
  implMAC RNG mc s Q ms ->
  exists D, implS asegs RNG (RES D [] mc s) (epostF (fun p => Q (fst p) (snd p))) ms.
Proof.
  intros A RNG mc s Q ms Qmono H. unfold implMAC in H.
  apply (implFC_res node asegs (at_nodeA asegs) fstepS fminS fminS_ok (at_nodeA_mono asegs) (mc s) RNG _ ms); [| exact H].
  intros [|[a s']] R1 R2 ms' HLE HQ; cbn in *; [exact I| eapply Qmono; eauto].
Qed.

End ImplMAC.
End CANSEC1.
End CProto.

Module CProtoX.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Logic.FunctionalExtensionality.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode CTree.
Import AcctCore StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.NodesA CTreeA.
Import StdioAnd5More.Monad RSimAnd8More.CMonad RSimAnd8More.CMonadX.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto CProtoAnd2More.CProto.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Section CANSEC1. Context {rc : runConstT}.
Section ImplMACX.
Context {St : Type}.
Local Notation postA A := (A -> St -> footprint -> machine_state -> Prop).

Lemma implMAC_from_evtF : forall {A} RNG (mc : MC St A) s (Q : postA A) ms,
  evtF asegs RNG (fun ms' => implMAC RNG mc s Q ms') ms -> implMAC RNG mc s Q ms.
Proof. intros A RNG mc s Q ms H. eapply implMAC_evtF; [exact H|]. intros ms' H'. exact H'. Qed.

Lemma implMAC_lift_bind : forall {A B} RNG (m : StdioAnd5More.Monad.M St A) (f : A -> MC St B) s (Q1 : postA A) (Q :
  postA B) ms,
  implS asegs RNG (m s) (epostF (fun p => Q1 (fst p) (snd p))) ms ->
  (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMAC RNG' (f a) s' Q ms') ->
  implMAC RNG (cmbind (clift m) f) s Q ms.
Proof. intros A B RNG m f s Q1 Q ms Hm Hf. eapply implMAC_bind; [apply implMAC_lift; exact Hm| exact Hf]. Qed.

Lemma implMAC_liftretb : forall {A B} RNG (a : A) (f : A -> MC St B) s (Q : postA B) ms,
  implMAC RNG (f a) s Q ms -> implMAC RNG (cmbind (clift (mret a)) f) s Q ms.
Proof. intros A B RNG a f s Q ms H. exact H. Qed.

Lemma implMAC_bind_assoc : forall {A B C} RNG (m : MC St A) (g : A -> MC St B) (f : B -> MC St C) s (Q : postA C) ms,
  implMAC RNG (cmbind m (fun a => cmbind (g a) f)) s Q ms ->
  implMAC RNG (cmbind (cmbind m g) f) s Q ms.
Proof.
  intros A B C RNG m g f s Q ms H. unfold implMAC, cmbind, cebind in *.
  apply implFC_bind_assoc. eapply implFC_bind_cong; [| exact H].
  intros [|[a s']] RNG' ms'; cbn [cbind fst snd]; intros H'; exact H'.
Qed.

Lemma implMAC_lift_bind_assoc : forall {A B C} RNG (m : StdioAnd5More.Monad.M St A) (g : A -> StdioAnd5More.Monad.M St
  B) (f : B -> MC St C) s (Q : postA C) ms,
  implMAC RNG (cmbind (clift m) (fun a => cmbind (clift (g a)) f)) s Q ms ->
  implMAC RNG (cmbind (clift (mbind m g)) f) s Q ms.
Proof. intros A B C RNG m g f s Q ms H. rewrite clift_mbind. apply implMAC_bind_assoc. exact H. Qed.

Lemma implMAC_of_implMA : forall {A} RNG (c : MC St A) (m : StdioAnd5More.Monad.M St A) s (Q : postA A) ms,
  c = clift m -> implS asegs RNG (m s) (epostF (fun p => Q (fst p) (snd p))) ms -> implMAC RNG c s Q ms.
Proof. intros A RNG c m s Q ms -> H. apply implMAC_lift. exact H. Qed.

End ImplMACX.
End CANSEC1.
End CProtoX.
