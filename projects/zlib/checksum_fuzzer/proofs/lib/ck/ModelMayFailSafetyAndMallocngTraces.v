(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/TargetSafe.v (lines 16-21, 25-28, 31-62),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInv.v (lines 17-26, 35-53, 55-58,
   72-136, 141-182, 190-223, 252-257, 262-266, 273-286, 310-350, 357-385, 390-475, 490-491, 502-522) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelOK.v (lines 17-39 and 41-51:
   prog_model_ok and its two plain instances, here prog_model_ok_mf and prog_model_ok_plain_mf, at every budget and
   without the bounds only never_forced read), all at theorem-labs/oss-verify-proofs@07c9dc0b0c67: the program's model
   invariant over the may-fail node relation, each name with the suffix _mf, mspecP and its rules read as mspec_mf,
   TargetSafe's M written Monad.M, and nstep_exit_none given its arguments in exit_model_spec_mf; prog_model_ok_fo is
   new; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof
   using lines that clear unused section variables on 8 section lemmas; it now imports
   asan_agrees_alloc_forced_only/Spec/KStep.v (for splits), which holds the kept copy; the Requires of MFNodes and
   MFSafe removed, as other Requires of this file already load them (the Imports of MFNodes and MFSafe kept);
   Spec/TargetSafe left out of the Require lines (Spec/TargetSafe.v is deleted). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: in prog_with_GI_mf each premise of the main-model lemma gets its own tactic, in
   order, instead of a search over all of them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/PTotal.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its Require of Spec/RSim made one of ck/PATot (RSim's tglob and
   STOT, word for word), so that it does not load Spec/RSim; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 17
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivPA.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: lines 97-98, 108-115, 156-157, 264-268, 280-281, 305-316, 319-327,
   334-339, 422-427, 430-433, 439 and 442-459, some renamed (PasA, AIP, P_malloc, P_free, treeA here PasM, AIM,
   M_malloc, M_free, progM) and some changed (tglob_prog, AIM_init and the Start section over any image with img_ok, at
   every budget from 2 GiB); the other lemmas are new; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 2 section
   lemmas; a duplicate definition deleted (one copy is kept in asan_agrees_alloc_forced_only/Spec/LB_Raw.v); it now
   imports asan_agrees_alloc_forced_only/Spec/LB_Raw.v (for GT), which holds the kept copy. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 9 comments are reworded in the modules
   MFModel (5), PTotal (2), PAMusl (2); a new comment says what the modules hold; the proofs are the sources' own; the
   sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/MFModel.v,
   sha256 75dd18729b579a294f007bffba92b75561516c0d7d98a8f899157d6f3f4e19f8;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PTotal.v,
   sha256 ab0753945ef4244ba9a37edc0ecc2b519ed3989c8136a7b8976f61172e9a1c57;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAMusl.v,
   sha256 a6ed292178e8a030123e4e726d65b771f45cd9f542a7a36433b80822f19a19de. *)
(* 3 modules, each named after the file that it was; other files name them
   ModelMayFailSafetyAndMallocngTraces.<module>. What they hold:
   - that malloc and free of mallocng's model, where no memory call is forced to fail, end with their result and keep
     the heap invariant: PTotal, the largest of the three, which the name of this file leaves out;
   - the program model's invariant when memory calls may fail, and that the model is safe there: MFModel;
   - that the program over mallocng has the traces of the one program model: PAMusl. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.State LinuxProcessSem.Specs
  LinuxProcessSem.Run LinuxProcessSem.Fs LinuxProcessSem.Checks.ExecutableSpecs LinuxProcessSem.Checks.Progress
  LinuxProcessSem.Checks.Sys.DispatchCompute.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require KStep Prelim Monad MSafe
  STree Malloc Stdio PState ProgramModel Driver Prog KInv KLink KEv ProgramModelAndKernelLedger ImgFacts MPaths
  MallocCtrl Relim StepB EKSim HeapBoundAndBoundSteps_Raw Gap ProgA LB_Main.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes Decode Image
  InitMem MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require MFKEv PATot OTraces OModel AllocatorLemma_PASemAndPALaws
  AllocatorLemma_PARead.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require UImg.

Module MFModel.
(** * MFModel: the program is safe over every may-fail answer

    The program tree is safe over [MFNodes.nstep_mf], where every answer that the system call's specification admits can
    come, and so over [nstep], the forced answers.  No answer is forced out in the first case, so nothing like
    [LB_Main.never_forced] is needed: every lemma is over [MFSafe.mspec_mf].

    - The target's run ([target_run_spec_mf]) and the driver keep any ownership invariant that meets the hypotheses of
      the two sections below; [GI] of [Spec/ProgramModelAndKernelLedger.ModelInv] does.
    - [prog_model_ok_mf]: the program tree over [nstep_mf].  It holds at every budget and asks three bounds of the
      image.
    - [prog_model_ok_fo]: the same over [nstep], as [nstep] is a sub-relation of [nstep_mf].  [PAMusl] reads it.

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import KStep.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Image InitMem.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe STree Malloc
  Stdio PState ProgramModel.Harness ProgramModel.Adapter Driver Prog KInv KLink KEv
  ProgramModelAndKernelLedger.ModelInv ImgFacts.
Import ProgDeps.
Import TopLevel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg.
Import MayFailSetting.MFNodes MayFailSetting.MFSafe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.MFKEv.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(** ** The run of the target over [mspec_mf] *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section TargetSafe.
Context {St ptr : Type}.
Variable raw_malloc : Z -> Monad.M St (option ptr).
Variable raw_free : ptr -> Monad.M St unit.
Variable emit : Z -> Monad.M St unit.
Variable own : list ptr -> assn St.

(* The section reads [Harness.fuzz_one]; [Prog.fuzz_one], imported later, is its [PState] instance. *)
Local Notation fuzz_one := ProgramModel.Harness.fuzz_one.

Hypothesis Hm : forall X n, 0 <= n ->
  mspec_mf (own X) (raw_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hf : forall X p, mspec_mf (own (p :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hemit : forall X v, mspec_mf (own X) (emit v) (fun _ => own X).

Lemma fuzz_one_spec_mf : forall X data,
  mspec_mf (own X) (fuzz_one data) (fun _ => own X).
Proof using St ptr own. ltac2:(PinC.pin_clear [@St; @ptr; @own]). intros X data. unfold fuzz_one. apply mspec_ret_mf.
  intros s mo H; exact H. Qed.


Lemma run_calls_spec_mf : forall X n payload rc,
  mspec_mf (own X) (run_calls fuzz_one emit n payload rc) (fun _ => own X).
Proof using St ptr emit own Hemit. ltac2:(PinC.pin_clear [@St; @ptr; @emit; @own; @Hemit]).
  intros X n. induction n as [|n IH]; intros payload rc; cbn [run_calls].
  - apply mspec_ret_mf. intros s mo H; exact H.
  - eapply mspec_seq_mf; [apply fuzz_one_spec_mf|]. intros rc'.
    eapply mspec_seq_mf; [apply Hemit|]. intros _. apply IH.
Qed.

Theorem target_run_spec_mf : forall X cfg payload, zlength payload <= MAX_INPUT ->
  mspec_mf (own X) (target_run raw_malloc raw_free fuzz_one emit cfg payload) (fun _ => own X).
Proof using St ptr raw_malloc raw_free emit own Hm Hf Hemit. ltac2:(PinC.pin_clear [@St; @ptr; @raw_malloc; @raw_free;
  @emit; @own; @Hm; @Hf; @Hemit; @p]).
  intros X cfg payload Hlen. unfold target_run.
  eapply mspec_bind_mf with (Q1 := fun a s mo => match a with
                                               | None => own X s mo
                                               | Some None => own X s mo
                                               | Some (Some p) => own (p :: X) s mo
                                               end).
  { apply mspec_if_mf; intros _; [apply mspec_ret_mf; intros s mo H; exact H|].
    eapply mspec_bind_mf; [apply Hm; unfold zlength; lia|]. intros [p|]; apply mspec_ret_mf; cbn; [intros s mo [H _]; exact H| intros s mo H; exact H]. }
  intros [[p|]|]; cbn beta iota.
  - eapply mspec_seq_mf; [apply run_calls_spec_mf|]. intros rc. eapply mspec_seq_mf; [apply Hf|]. intros _. apply mspec_ret_mf. intros s mo H; exact H.
  - eapply mspec_seq_mf; [apply run_calls_spec_mf|]. intros rc. eapply mspec_seq_mf; [apply mspec_ret_mf; intros s mo H; exact H|]. intros _. apply mspec_ret_mf. intros s mo H; exact H.
  - apply mspec_ret_mf. intros s mo H; exact H.
Qed.

End TargetSafe.

(** ** [Spec/ProgramModelAndKernelLedger.ModelInv]'s driver section over [mspec_mf]

    [ARG_MAX_LEN], [diag_ok], [rd_meas] and the length lemmas are
    [Spec/ProgramModelAndKernelLedger.ModelInv]'s; [rd_inv] is copied, as it reads the section's [own]. *)

Section DriverSpec.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> Monad.M St (option ptr).
Variable drv_free : ptr -> Monad.M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> Monad.M St unit.
Variable run : Z -> list Z -> Monad.M St Z.
Variable alloc_count : Monad.M St Z.
Variable own : list ptr -> assn St.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspec_mf (own X) (drv_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p, mspec_mf (own (p :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, diag_ok d -> mspec_mf (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspec_mf (own X) (io_exit io) (fun _ => own X).
Hypothesis Hinit : forall X bm, mspec_mf (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspec_mf (own X) alloc_count (fun _ => own X).
Hypothesis Hrun : forall X cfg payload, zlength payload <= MAX_INPUT -> mspec_mf (own X) (run cfg payload) (fun _ => own X).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> own X s mo'.

Lemma own_after_node_mf : forall X s mo n rsp mo' evs,
  own X s mo -> nstep_mf n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> own X s mo'.
Proof using St ptr own Hown_minv Hown_fds. ltac2:(PinC.pin_clear [@St; @ptr; @own; @Hown_minv; @Hown_fds]).
  intros X s mo n rsp mo' evs Ho Hst Hvm. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_mf n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi']. eapply Hown_fds; eauto.
Qed.

Definition rd_inv (X : list ptr) (st : rd_st) : assn St := fun s mo =>
  own (rd_buf st :: X) s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k)).

Lemma read_loop_body_spec_mf : forall X fd path st,
  zlength path <= ARG_MAX_LEN -> 0 <= fd ->
  mspec_mf (rd_inv X st) (read_loop_body io drv_malloc drv_free read_stage fd path st)
        (fun r s mo => match r with
                       | inl st' => rd_inv X st' s mo /\ (rd_meas st' < rd_meas st)%nat
                       | inr RdExit => exists X', own X' s mo
                       | inr (RdDone buf content) => own (buf :: X) s mo /\ zlength content <= MAX_INPUT
                       end).
Proof using St ptr io drv_malloc drv_free read_stage own Hdm Hdf Hperm Hdiag Hown_minv Hown_fds. ltac2:(PinC.pin_clear
  [@St; @ptr; @io; @drv_malloc; @drv_free; @read_stage; @own; @Hdm; @Hdf; @Hperm; @Hdiag; @Hown_minv; @Hown_fds; @p]).
  intros X fd path st Hpath Hfd. unfold read_loop_body.
  eapply mspec_bind_mf with
    (Q1 := fun g s mo => match g with
                         | None => exists X', own X' s mo
                         | Some st1 => rd_inv X st1 s mo /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1
                         end).
  { apply mspec_if_pre_mf.
    - apply mspec_if_pre_mf.
      + eapply mspec_seq_mf; [eapply mspec_pre_mf; [apply Hdiag; exact I|]|].
        { intros s mo [[[Ho _] _] _]. exact Ho. }
        intros _. apply mspec_ret_mf. intros s mo Ho. exists (rd_buf st :: X). exact Ho.
      + apply mspec_pointwise_mf. intros s0 mo0 [[(Ho0 & Hlen & k & Hk & Hcap) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (pow2_le_1024 k Hk) as Hp.
        eapply mspec_bind_mf. { eapply mspec_pre_mf; [apply Hdm; lia|]. intros s mo [-> ->]. exact Ho0. }
        intros [nb|]; cbn beta iota.
        * apply mspec_pure_mf. intros _. eapply mspec_seq_mf.
          { eapply mspec_pre_mf; [apply (Hdf (nb :: X) (rd_buf st))|].
            intros s mo Ho. eapply Hperm; [apply perm_swap| exact Ho]. }
          intros _. apply mspec_ret_mf. intros s mo Ho. cbn. unfold rd_inv. cbn. splits; auto; try lia.
          exists (S k). split; [unfold MAX_INPUT in Hlt; assert (k <> 10)%nat by (intros ->; cbn in Hcap; lia); lia|].
          rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
        * eapply mspec_seq_mf; [apply Hdiag; exact I|]. intros _. apply mspec_ret_mf. intros s mo Ho. exists (rd_buf st :: X). exact Ho.
    - apply mspec_ret_mf. intros s mo [[Ho [Hlen Hk]] Hne]. apply Z.eqb_neq in Hne. split; [|split; [reflexivity|lia]]. split; [exact Ho|]. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply mspec_ret_mf. intros s mo H. exact H. }
  apply mspec_pointwise_mf. intros s1 mo1 ((Ho & Hlen & k & Hk & Hcap) & Hct & Hlt).
  pose proof (pow2_le_1024 k Hk) as Hp.
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 < want <= want0 /\ want <= 65536).
  { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); lia. }
  apply mspec_bind_mf with (Q1 := fun a s mo => s = s1 /\ own (rd_buf st1 :: X) s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= want end).
  { apply mspec_sys_mf. intros s mo [-> ->]. split; [exact I|].
    intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd _ want mo1 rsp mo' evs ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|].
    cbn beta. split; [reflexivity|].
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
    { destruct a as [e|bs]; [destruct Ha as [-> _]; reflexivity|].
      destruct Ha as (p & off & data & _ & _ & _ & ->). reflexivity. }
    split; [eapply own_after_node_mf; eauto|].
    destruct a as [e|bs]; [exact I|]. destruct Ha as (p & off & data & _ & _ & -> & _).
    unfold zlength. pose proof (length_file_read_le_count data off want ltac:(unfold zlength, MAX_INPUT in *; lia)). lia. }
  intros [e|bs]; cbn beta iota.
  - eapply mspec_seq_mf. { eapply mspec_pre_mf; [apply Hdiag; exact Hpath|]. intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspec_ret_mf. intros s mo Ho'. exists (rd_buf st1 :: X). exact Ho'.
  - apply mspec_if_mf; intros C.
    + apply mspec_ret_mf. intros s mo (-> & Ho' & _). split; [exact Ho'|]. rewrite Hct. unfold MAX_INPUT in *. lia.
    + apply mspec_ret_mf. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      split.
      * unfold rd_inv. cbn. split; [exact Ho'|]. rewrite zlength_app, zlength_u8s, Hct. split; [lia|]. exists k. auto.
      * unfold rd_meas. cbn. rewrite zlength_app, zlength_u8s, Hct. unfold MAX_INPUT in *. lia.
Qed.

Lemma read_all_spec_mf : forall X path, zlength path <= ARG_MAX_LEN ->
  mspec_mf (own X) (read_all io drv_malloc drv_free read_stage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own X' s mo
                       | RdDone buf content => own (buf :: X) s mo /\ zlength content <= MAX_INPUT
                       end).
Proof using St ptr io drv_malloc drv_free read_stage own Hdm Hdf Hperm Hdiag Hown_minv Hown_fds. ltac2:(PinC.pin_clear
  [@St; @ptr; @io; @drv_malloc; @drv_free; @read_stage; @own; @Hdm; @Hdf; @Hperm; @Hdiag; @Hown_minv; @Hown_fds]).
  intros X path Hpath. unfold read_all.
  apply mspec_bind_mf with (Q1 := fun r s mo => own X s mo /\ match r with SVal fd => 0 <= fd | SErr _ => True end).
  { apply mspec_sys_mf. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_open _ mo rsp mo' evs Hmi Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|]. cbn beta.
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo).
    { destruct a as [e|fd]; [destruct Ha as [-> _]; reflexivity|]. destruct Ha as (_ & _ & _ & ent & _ & ->). reflexivity. }
    split; [eapply own_after_node_mf; eauto|]. destruct a as [e|fd]; [exact I|]. lia. }
  intros [e|fd]; cbn beta iota.
  - apply mspec_pure_mf. intros _. eapply mspec_seq_mf; [apply Hdiag; exact Hpath|]. intros _. apply mspec_ret_mf. intros s mo Ho. exists X. exact Ho.
  - apply mspec_pure_mf. intros Hfd. eapply mspec_bind_mf; [apply Hdm; lia|]. intros [buf|]; cbn beta iota.
    2:{ eapply mspec_seq_mf; [apply Hdiag; exact I|]. intros _. apply mspec_ret_mf. intros s mo Ho. exists X. exact Ho. }
    apply mspec_pure_mf. intros _.
    eapply mspec_bind_mf.
    + eapply mspec_pre_mf.
      * apply (mspec_loop_mf (read_loop_body io drv_malloc drv_free read_stage fd path) (rd_inv X)
                 (fun r s mo => match r with RdExit => exists X', own X' s mo
                                | RdDone buf content => own (buf :: X) s mo /\ zlength content <= MAX_INPUT end)
                 rd_meas).
        { intros st. eapply mspec_post_mf; [apply read_loop_body_spec_mf; [exact Hpath| exact Hfd]|].
          intros [st'|[|b c]] s mo H; exact H. }
        unfold rd_meas, READ_FUEL. cbn [rd_content]. unfold zlength. cbn [length Z.of_nat]. unfold MAX_INPUT. lia.
      * intros s mo Ho. unfold rd_inv. cbn. split; [exact Ho|]. split; [unfold zlength; cbn; lia|]. exists 0%nat. split; [lia|reflexivity].
    + intros [|buf' content]; cbn beta iota; [apply mspec_ret_mf; intros s mo H; exact H|].
      apply mspec_pointwise_mf. intros s1 mo1 [Ho1 Hlen].
      eapply mspec_bind_mf with (Q1 := fun _ s mo => own (buf' :: X) s mo).
      * apply mspec_sys_mf. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        exists a. split; [exact Hdec|]. cbn beta.
        assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
        { destruct a as [e|v]; [destruct Ha as (_ & -> & _); reflexivity|]. destruct Ha as (_ & _ & ->). reflexivity. }
        eapply own_after_node_mf; eauto.
      * intros _. apply mspec_ret_mf. intros s mo Ho. split; [exact Ho| exact Hlen].
Qed.

Lemma main_model_spec_mf : forall X argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  mspec_mf (own X) (main_model io drv_malloc drv_free read_stage alloc_init run alloc_count argv)
         (fun _ s mo => exists X', own X' s mo).
Proof using St ptr io drv_malloc drv_free read_stage alloc_init run alloc_count own Hdm Hdf Hperm Hdiag Hinit Hcount
  Hrun Hown_minv Hown_fds. ltac2:(PinC.pin_clear [@St; @ptr; @io; @drv_malloc; @drv_free; @read_stage; @alloc_init;
  @run; @alloc_count; @own; @Hdm; @Hdf; @Hperm; @Hdiag; @Hinit; @Hcount; @Hrun; @Hown_minv; @Hown_fds]).
  intros X argv Hargv. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) <= ARG_MAX_LEN).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength, ARG_MAX_LEN; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspec_if_mf; intros _.
  { eapply mspec_seq_mf; [apply Hdiag; cbn; apply Hnth|]. intros _. apply mspec_ret_mf. intros s mo Ho. exists X; exact Ho. }
  eapply mspec_bind_mf; [apply read_all_spec_mf; apply Hnth|].
  intros [|buf content]; cbn beta iota; [apply mspec_ret_mf; intros s mo H; exact H|].
  apply mspec_pure_mf. intros Hlen.
  apply mspec_if_mf; intros _.
  { eapply mspec_seq_mf; [apply Hdiag; exact I|]. intros _. eapply mspec_seq_mf; [apply Hdf|]. intros _. apply mspec_ret_mf. intros s mo Ho; exists X; exact Ho. }
  apply mspec_if_mf; intros _.
  { eapply mspec_seq_mf; [apply Hdiag; exact I|]. intros _. eapply mspec_seq_mf; [apply Hdf|]. intros _. apply mspec_ret_mf. intros s mo Ho; exists X; exact Ho. }
  eapply mspec_seq_mf; [apply Hinit|]. intros _.
  eapply mspec_seq_mf; [apply Hrun; pose proof (zlength_skipn_le (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content); lia|]. intros status.
  eapply mspec_seq_mf with (R := own (buf :: X)).
  { destruct (Z.testbit _ 15); [|apply mspec_ret_mf; intros s mo H; exact H].
    eapply mspec_seq_mf; [apply Hcount|]. intros n. apply mspec_ret_mf. intros s mo H; exact H. }
  intros status'. eapply mspec_seq_mf; [apply Hdf|]. intros _. apply mspec_ret_mf. intros s mo Ho. exists X. exact Ho.
Qed.

Lemma exit_model_spec_mf : forall code,
  mspec_mf (fun s mo => exists X, own X s mo) (exit_model io code) (fun _ _ _ => False).
Proof using St ptr io own Hexit. ltac2:(PinC.pin_clear [@St; @ptr; @io; @own; @Hexit]).
  intros code. unfold exit_model. eapply mspec_seq_mf with (R := fun s mo => exists X, own X s mo).
  - apply mspec_exI_mf. intros X. eapply mspec_post_mf; [apply Hexit|]. intros a s mo Ho. exists X. exact Ho.
  - intros _. apply mspec_sys_mf. intros s mo _. split; [exact I|]. intros rsp mo' evs Hst. destruct (nstep_exit_none code mo rsp mo' evs Hst).
Qed.
End DriverSpec.

(** ** [Spec/ProgramModelAndKernelLedger.ModelInv]'s invariant [GI] over [mspec_mf]

    [GI], [GI_minv], [GI_fds], [GI_perm], [GI_set_so], [GI_so_ok] and the
    stdio length lemmas name no node relation and are [Spec/ProgramModelAndKernelLedger.ModelInv]'s. *)

Lemma GI_after_node_mf : forall X s mo n rsp mo' evs,
  GI X s mo -> nstep_mf n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> GI X s mo'.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hvm. destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved_mf n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi']. eapply GI_fds; eauto.
Qed.

Lemma raw_malloc_GI_mf : forall X n, 0 <= n ->
  mspec_mf (GI X) (raw_malloc n) (fun r s mo => match r with Some p => GI (p :: X) s mo /\ n < 2^63 | None => GI X s mo end).
Proof. intros. apply raw_malloc_spec_mf; [apply frame_ok_Gso| assumption]. Qed.
Lemma raw_free_GI_mf : forall X p, mspec_mf (GI (p :: X)) (raw_free p) (fun _ => GI X).
Proof. intros. apply raw_free_spec_mf. apply frame_ok_Gso. Qed.

Lemma alloc_init_GI_mf : forall X bm, mspec_mf (GI X) (alloc_init bm) (fun _ => GI X).
Proof. intros X bm. unfold alloc_init, ProgramModel.Adapter.target_alloc_init. apply mspec_ret_mf. intros s mo H; exact
  H. Qed.
Lemma alloc_count_GI_mf : forall X, mspec_mf (GI X) alloc_count (fun _ => GI X).
Proof. intros X. unfold alloc_count, ProgramModel.Adapter.target_alloc_count. apply mspec_ret_mf. intros s mo H; exact
  H. Qed.

Lemma startup_GI_mf : forall X, mspec_mf (GI X) startup (fun _ => GI X).
Proof.
  intros X. unfold startup. eapply mspec_seq_mf; [|intros _; apply mspec_ret_mf; intros s mo H; exact H].
  apply mspec_sys_mf. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|]. eapply GI_after_node_mf; [exact Ho| exact Hst|].
  destruct Hmo as [[_ ->]|[_ ->]]; reflexivity.
Qed.

Lemma stdio_write_loop_GI_mf : forall X fd fuel iov,
  (length (concat iov) < fuel)%nat -> Z.of_nat (length (concat iov)) < 2^63 ->
  mspec_mf (GI X) (stdio_write_loop fuel fd iov) (fun _ => GI X).
Proof.
  intros X fd fuel. induction fuel as [|fuel IH]; intros iov Hf Hb; [lia|].
  cbn [stdio_write_loop].
  eapply mspec_bind_mf with (Q1 := fun cnt s mo => GI X s mo /\
     ((length (concat iov) = 0%nat /\ cnt = 0) \/ 1 <= cnt <= Z.of_nat (length (concat iov)))).
  - apply mspec_sys_mf. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
    pose proof (nstep_dec_writev fd (map to_bytes iov) mo rsp mo' evs ltac:(rewrite length_concat_to_bytes; lia) Hst) as (k & Hdec & Hk & -> & _).
    rewrite length_concat_to_bytes in Hdec, Hk. exists k. rewrite iov_total_eq. split; [exact Hdec|]. split; [exact Ho| exact Hk].
  - intros cnt. apply mspec_if_pre_mf.
    + apply mspec_ret_mf. intros s mo [[H _] _]. exact H.
    + apply mspec_pointwise_mf. intros s0 mo0 [[Ho Hk] Hne]. rewrite iov_total_eq in Hne. apply Z.eqb_neq in Hne.
      assert (1 <= cnt /\ (0 < length (concat iov))%nat) as [H1 H2] by (destruct Hk as [[? ?]|?]; lia).
      pose proof (iov_advance_shrinks iov cnt H1 H2).
      eapply mspec_pre_mf; [apply IH; lia|]. intros s mo [-> ->]. exact Ho.
Qed.

Lemma stdio_write_GI_mf : forall X fd buf s, zlength buf + zlength s <= WRITE_MAX ->
  mspec_mf (GI X) (stdio_write fd buf s) (fun _ => GI X).
Proof.
  intros X fd buf s Hlen. unfold stdio_write.
  destruct (Z.ltb_spec WRITE_MAX (zlength buf + zlength s)); [lia|].
  assert (E : length (concat (match buf with [] => [s] | _ :: _ => [buf; s] end)) = (length buf + length s)%nat).
  { destruct buf; cbn; rewrite ?app_nil_r, ?length_app; cbn; lia. }
  apply stdio_write_loop_GI_mf; rewrite E; unfold zlength, WRITE_MAX in *; lia.
Qed.

Lemma upd_so_GI_mf : forall X f,
  mspec_mf (fun s mo => GI X s mo /\ so_ok (f (ps_so s))) (upd_so ps_so set_so_ps f)
        (fun _ s mo => GI X s mo /\ exists so0, ps_so s = f so0).
Proof.
  intros X f. unfold upd_so. apply mspec_upd_mf'. intros s mo [Ho Hok]. split; [apply GI_set_so; [exact Ho| exact Hok]|]. cbn. eauto.
Qed.

Lemma rd_so_GI_mf : forall (X : list bptr) (P : assn PState), mspec_mf P (rd_so ps_so) (fun so s mo => P s mo /\ so = ps_so s).
Proof.
  intros X P. unfold rd_so. eapply mspec_bind_mf; [apply mspec_get_mf|]. intros s0. apply mspec_ret_mf.
  intros s mo [-> Ho]. split; [exact Ho| reflexivity].
Qed.

Lemma stdout_stdio_write_GI_mf : forall X s, zlength s <= PIECE_MAX ->
  mspec_mf (GI X) (stdout_stdio_write ps_so set_so_ps s) (fun _ s mo => GI X s mo /\ so_buf (ps_so s) = []).
Proof.
  intros X s Hs. unfold stdout_stdio_write. eapply mspec_bind_mf; [apply (rd_so_GI_mf X)|]. intros so.
  apply mspec_pointwise_mf. intros s1 mo1 [Ho ->]. pose proof (GI_so_ok _ _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in Hok.
  eapply mspec_seq_mf. { eapply mspec_pre_mf; [apply stdio_write_GI_mf; unfold PIECE_MAX, WRITE_MAX in *; lia|]. intros s' mo' [-> ->]; exact Ho. }
  intros _. eapply mspec_conseq_mf; [apply upd_so_GI_mf| |].
  - intros s' mo' Ho'. split; [exact Ho'|]. unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s' mo' [Ho' [so0 ->]]. split; [exact Ho'| reflexivity].
Qed.

Lemma stdout_writefn_GI_mf : forall X s, zlength s <= PIECE_MAX ->
  mspec_mf (GI X) (stdout_writefn ps_so set_so_ps s) (fun _ s mo => GI X s mo /\ so_buf (ps_so s) = []).
Proof.
  intros X s Hs. unfold stdout_writefn. eapply mspec_bind_mf; [apply (rd_so_GI_mf X)|]. intros so.
  apply mspec_pointwise_mf. intros s1 mo1 [Ho ->].
  eapply mspec_seq_mf with (R := GI X).
  - destruct (so_first (ps_so s1)).
    + eapply mspec_seq_mf.
      { eapply mspec_conseq_mf; [apply upd_so_GI_mf| |]; [intros s' mo' [-> ->]; split; [exact Ho| exact (GI_so_ok _ _ _ Ho)]| intros [] s' mo' [H _]; exact H]. }
      intros _. eapply mspec_bind_mf with (Q1 := fun r s mo => GI X s mo /\ match r with SErr _ => True | SVal _ => False end).
      * apply mspec_sys_mf. intros s' mo' Ho'. split; [exact I|]. intros rsp mo'' evs Hst.
        pose proof (nstep_dec_ioctl 1 TIOCGWINSZ mo' rsp mo'' evs Hst) as (Hdec & -> & _).
        eexists. split; [exact Hdec|]. split; [exact Ho'| exact I].
      * intros [e|v]; [| intros s' mo' [_ []]].
        eapply mspec_conseq_mf; [apply upd_so_GI_mf| |]; [intros s' mo' [H _]; split; [exact H| exact (GI_so_ok _ _ _ H)]| intros [] s' mo' [H _]; exact H].
    + apply mspec_ret_mf. intros s' mo' [-> ->]; exact Ho.
  - intros _. apply stdout_stdio_write_GI_mf. exact Hs.
Qed.

Lemma stdout_towrite_GI_mf : forall X, mspec_mf (GI X) (stdout_towrite ps_so set_so_ps) (fun _ => GI X).
Proof.
  intros X. unfold stdout_towrite. eapply mspec_conseq_mf; [apply upd_so_GI_mf| |].
  - intros s mo Ho. split; [exact Ho|]. pose proof (GI_so_ok _ _ _ Ho) as Hok. destruct (so_active (ps_so s)); [exact Hok|].
    unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s mo [H _]; exact H.
Qed.

Lemma stdout_fwritex_GI_mf : forall X s, zlength s <= PIECE_MAX ->
  mspec_mf (GI X) (stdout_fwritex ps_so set_so_ps s) (fun _ => GI X).
Proof.
  intros X s Hs. unfold stdout_fwritex.
  eapply mspec_seq_mf; [apply stdout_towrite_GI_mf|]. intros _.
  eapply mspec_bind_mf; [apply (rd_so_GI_mf X)|]. intros so.
  apply mspec_pointwise_mf. intros s1 mo1 [Ho ->]. pose proof (GI_so_ok _ _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in Hok.
  apply mspec_if_mf; intros C1.
  { eapply mspec_conseq_mf; [apply stdout_writefn_GI_mf; exact Hs| intros s' mo' [-> ->]; exact Ho| intros [] s' mo' [H _]; exact H]. }
  apply Z.ltb_ge in C1.
  destruct (so_lbf_nl (ps_so s1)).
  - set (i := after_last_nl s).
    eapply mspec_seq_mf with (R := fun s' mo => GI X s' mo /\ zlength (so_buf (ps_so s')) + zlength (skipn (Z.to_nat i) s) <= STDOUT_BUFSIZ).
    + destruct (0 <? i).
      * eapply mspec_conseq_mf; [apply stdout_writefn_GI_mf; pose proof (zlength_firstn_le' (Z.to_nat i) s); lia| intros s' mo' [-> ->]; exact Ho|].
        intros [] s' mo' [H Hb]. split; [exact H|]. rewrite Hb. pose proof (zlength_skipn_le (Z.to_nat i) s). unfold zlength, STDOUT_BUFSIZ in *; cbn; lia.
      * apply mspec_ret_mf. intros s' mo' [-> ->]. split; [exact Ho|]. pose proof (zlength_skipn_le (Z.to_nat i) s). unfold STDOUT_BUFSIZ in *; lia.
    + intros _. eapply mspec_conseq_mf; [apply upd_so_GI_mf| |]; [| intros [] s' mo' [H _]; exact H].
      intros s' mo' [H Hb]. split; [exact H|]. unfold so_ok. cbn. rewrite zlength_app. exact Hb.
  - eapply mspec_conseq_mf; [apply upd_so_GI_mf| |]; [| intros [] s' mo' [H _]; exact H].
    intros s' mo' [-> ->]. split; [exact Ho|]. unfold so_ok. cbn. rewrite zlength_app. unfold STDOUT_BUFSIZ in *; lia.
Qed.

Lemma out_pieces_GI_mf : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec_mf (GI X) (out_pieces ps_so set_so_ps ps) (fun _ => GI X).
Proof.
  intros X ps Hps. induction Hps as [|p ps Hp Hps IH]; cbn [out_pieces].
  - apply mspec_ret_mf. intros s mo H; exact H.
  - eapply mspec_seq_mf; [apply stdout_fwritex_GI_mf; exact Hp|]. intros _. exact IH.
Qed.

Lemma stdout_vprintf_GI_mf : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec_mf (GI X) (stdout_vprintf ps_so set_so_ps ps) (fun _ => GI X).
Proof.
  intros X ps Hps. unfold stdout_vprintf. eapply mspec_seq_mf; [apply stdout_towrite_GI_mf|]. intros _. apply out_pieces_GI_mf. exact Hps.
Qed.

Lemma stdout_exit_flush_GI_mf : forall X, mspec_mf (GI X) (stdout_exit_flush ps_so set_so_ps) (fun _ => GI X).
Proof.
  intros X. unfold stdout_exit_flush. eapply mspec_bind_mf; [apply (rd_so_GI_mf X)|]. intros so.
  apply mspec_pointwise_mf. intros s1 mo1 [Ho ->]. destruct (0 <? _).
  - eapply mspec_conseq_mf; [apply stdout_writefn_GI_mf; unfold zlength, PIECE_MAX; cbn; lia| intros s' mo' [-> ->]; exact Ho| intros [] s' mo' [H _]; exact H].
  - apply mspec_ret_mf. intros s' mo' [-> ->]; exact Ho.
Qed.

Lemma stderr_pieces_GI_mf : forall X ps buf, zlength buf <= INTERNAL_BUFSIZ -> Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec_mf (GI X) (stderr_pieces buf ps) (fun buf' s mo => GI X s mo /\ zlength buf' <= INTERNAL_BUFSIZ).
Proof.
  intros X ps. induction ps as [|p ps IH]; intros buf Hbuf Hps; cbn [stderr_pieces].
  - apply mspec_ret_mf. intros s mo H. auto.
  - inversion Hps; subst. unfold INTERNAL_BUFSIZ, PIECE_MAX in *. apply mspec_if_mf; intros C.
    + eapply mspec_seq_mf; [apply stdio_write_GI_mf; unfold zlength, WRITE_MAX in *; lia|]. intros _. apply IH; [unfold zlength; cbn; lia| assumption].
    + apply Z.ltb_ge in C. apply IH; [rewrite zlength_app; lia| assumption].
Qed.

Lemma stderr_fprintf_GI_mf : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec_mf (GI X) (stderr_fprintf ps) (fun _ => GI X).
Proof.
  intros X ps Hps. unfold stderr_fprintf. eapply mspec_bind_mf; [apply stderr_pieces_GI_mf; [unfold zlength, INTERNAL_BUFSIZ; cbn; lia| exact Hps]|].
  intros buf. apply mspec_pointwise_mf. intros s1 mo1 [Ho Hb]. unfold INTERNAL_BUFSIZ in Hb.
  eapply mspec_pre_mf; [apply stdio_write_GI_mf; unfold zlength, WRITE_MAX in *; cbn; lia|]. intros s mo [-> ->]; exact Ho.
Qed.

Lemma stderr_fwrite_GI_mf : forall X s, zlength s <= PIECE_MAX -> mspec_mf (GI X) (stderr_fwrite s) (fun _ => GI X).
Proof.
  intros X s Hs. unfold stderr_fwrite. apply mspec_if_mf; intros _; [|apply mspec_ret_mf; intros s0 mo H; exact H].
  apply stdio_write_GI_mf. unfold zlength, PIECE_MAX, WRITE_MAX in *; cbn; lia.
Qed.

Lemma stderr_fputs_GI_mf : forall X s, zlength s <= PIECE_MAX -> mspec_mf (GI X) (stderr_fputs s) (fun _ => GI X).
Proof. intros. unfold stderr_fputs. apply stderr_fwrite_GI_mf. assumption. Qed.

Lemma s_diag_GI_mf : forall X d, diag_ok d -> mspec_mf (GI X) (s_diag d) (fun _ => GI X).
Proof.
  intros X d Hd. unfold s_diag. destruct d; cbn in Hd; unfold ARG_MAX_LEN in *.
  all: try (apply stderr_fprintf_GI_mf; repeat constructor; unfold zlength, PIECE_MAX in *; cbn; lia).
  all: apply stderr_fwrite_GI_mf; unfold zlength, PIECE_MAX; cbn; lia.
Qed.

Lemma s_emit_GI_mf : forall X v, mspec_mf (GI X) (s_emit ps_so set_so_ps v) (fun _ => GI X).
Proof. intros X v. unfold s_emit. apply stdout_vprintf_GI_mf. apply pieces_pct_d_short. Qed.

Lemma run_GI_mf : forall X cfg payload, zlength payload <= MAX_INPUT -> mspec_mf (GI X) (run cfg payload) (fun _ => GI X).
Proof.
  intros X cfg payload Hlen. unfold run, fuzz_one.
  apply (target_run_spec_mf raw_malloc raw_free (io_emit io) GI).
  - apply raw_malloc_GI_mf. - apply raw_free_GI_mf.
  - intros X' v. apply s_emit_GI_mf. - exact Hlen.
Qed.

Theorem prog_with_GI_mf : forall rs argv,
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  mspec_mf (GI []) (prog_with rs argv) (fun _ _ _ => False).
Proof.
  intros rs argv Hargv. unfold prog_with.
  eapply mspec_seq_mf; [apply startup_GI_mf|]. intros _.
  eapply mspec_bind_mf.
  - eapply (main_model_spec_mf io raw_malloc raw_free rs alloc_init run alloc_count GI);
      [ apply raw_malloc_GI_mf | apply raw_free_GI_mf | apply GI_perm | (intros; apply s_diag_GI_mf; assumption)
      | apply alloc_init_GI_mf | apply alloc_count_GI_mf | apply run_GI_mf | apply GI_minv | apply GI_fds
      | exact Hargv ].
  - intros code. eapply (exit_model_spec_mf io GI); first [apply stdout_exit_flush_GI_mf | apply GI_minv | apply GI_fds].
Qed.

(** ** The program tree is safe over [nstep_mf]

    At every budget; the three bounds on the image's reserved segments are
    [ModelInv.GI_init]'s. *)
Theorem prog_model_ok_mf : forall segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  leaves_unreachable_m nstep_mf (Prog.prog segs rs inp en) (mo0 segs lim en inp)
  /\ tsafe nstep_mf nsafe (Prog.prog segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros segs rs pc ph lim en inp Hpos Hceil Hlow Hen Hinp.
  assert (Hrd : in_channel_reader inp = true)
    by (destruct Hinp as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
  destruct en as [sp brk0 mbase dr]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hinp) in Hen.
  destruct Hen as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _). destruct Hinp as (Hargv & _ & _ & _).
  unfold Prog.prog, prog_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp].
  apply (mspec_program_mf (GI []) (prog_with rs (argv_Z (in_argv inp)))).
  - apply prog_with_GI_mf. apply argv_Z_short. exact Hargv.
  - eapply GI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hlow| exact Hmb| exact Hrd].
Qed.

(** The same over the forced answers [nstep], at every budget: [nstep] is a sub-relation of
    [nstep_mf]. *)
Theorem prog_model_ok_fo : forall segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  leaves_unreachable_m nstep (Prog.prog segs rs inp en) (mo0 segs lim en inp)
  /\ tsafe nstep nsafe (Prog.prog segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros segs rs pc ph lim en inp Hpos Hceil Hlow Hen Hinp.
  destruct (prog_model_ok_mf segs rs pc ph lim en inp Hpos Hceil Hlow Hen Hinp) as [Hl Hs].
  split; [exact (leaves_mf_leaves _ _ Hl)| exact (tsafe_mf_tsafe _ _ Hs)].
Qed.

Theorem prog_model_ok_plain_mf : forall lim rs en inp,
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
  leaves_unreachable_m nstep_mf (Prog.prog psegs rs inp en) (mo0 psegs lim en inp)
  /\ tsafe nstep_mf nsafe (Prog.prog psegs rs inp en) (mo0 psegs lim en inp).
Proof. intros lim rs en inp He Hi. exact (prog_model_ok_mf psegs rs p_init_pc p_phdrs lim en inp top_pos_plain ceil_plain low_plain He Hi). Qed.
End MFModel.

Module PTotal.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs
  LinuxProcessSemantics.LinuxProcessSem.Checks.Progress.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Image.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe MPaths STree
  Malloc MallocCtrl KInv KStep KLink KEv Relim Prog StepB.
Import PATot.
Import EKSim ProgramModelAndKernelLedger.ModelInv.
Import ProgDeps.
Import FOCore.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Notation M := Monad.M.


Definition PhiP (n : node) (mo : Model) : Prop :=
  minv mo /\ m_halted mo = None /\ nsafe n mo /\ NF n mo.

Lemma nstep_progress_brk : forall req mo, exists rsp mo' evs, nstep (NBrk req) mo rsp mo' evs.
Proof.
  intros req mo. pose proof (receptive (pure_input 214 [Z_to_bv 64 req]) mo) as Hr.
  destruct (syscall_spec_witness (pure_input 214 [Z_to_bv 64 req]) mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply nstep_brk_iff. split; [| exact Hns2].
    rewrite <- (check_syscall_brk (pure_input 214 [Z_to_bv 64 req])) by reflexivity.
    apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_brk (pure_input 214 [Z_to_bv 64 req])) in Hr by reflexivity. cbn [in_arg in_args nth pure_input] in Hr.
    revert Hr. destruct (eff0 (Z_to_bv 64 0)) as [r ws zs us cs ci] eqn:Ee. unfold check_brk.
    destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate]. destruct (_ && _); discriminate.
Qed.

Lemma nstep_progress_mmap : forall addr len prot flags mo,
  nsafe (NMmap addr len prot flags) mo -> mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  exists rsp mo' evs, nstep (NMmap addr len prot flags) mo rsp mo' evs.
Proof.
  intros addr len prot flags mo Hsafe Hnr.
  set (i := pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0]).
  pose proof (receptive i mo) as Hr.
  destruct (syscall_spec_witness i mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply nstep_mmap_iff. split; [split; [exact Hnr|] | exact Hns2].
    rewrite <- (check_syscall_mmap i) by reflexivity.
    apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_mmap i) in Hr by reflexivity. cbn [in_arg in_args nth pure_input i] in Hr.
    (* nsafe at NMmap: mmap_safe_b and the decline guard (Lib/Nodes) *)
    exact (mmap_safe_no_unmodeled _ _ _ _ _ _ _ _ (proj2 Hsafe) (proj1 Hsafe) Hr).
Qed.

Lemma nstep_progress_munmap : forall addr len mo,
  nsafe (NMunmap addr len) mo -> exists rsp mo' evs, nstep (NMunmap addr len) mo rsp mo' evs.
Proof.
  intros addr len mo Hsafe. set (i := pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]).
  pose proof (receptive i mo) as Hr.
  destruct (syscall_spec_witness i mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply nstep_munmap_iff. split; [| exact Hns2].
    rewrite <- (check_syscall_munmap i) by reflexivity. apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_munmap i) in Hr by reflexivity. cbn [in_arg in_args nth pure_input i] in Hr.
    exact (munmap_safe_no_unmodeled _ _ _ _ Hsafe Hr).
Qed.

Lemma nstep_progress_mprotect : forall addr len prot mo,
  nsafe (NMprotect addr len prot) mo -> exists rsp mo' evs, nstep (NMprotect addr len prot) mo rsp mo' evs.
Proof.
  intros addr len prot mo Hsafe. set (i := pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]).
  pose proof (receptive i mo) as Hr.
  destruct (syscall_spec_witness i mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply nstep_mprotect_iff. split; [| exact Hns2].
    rewrite <- (check_syscall_mprotect i) by reflexivity. apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_mprotect i) in Hr by reflexivity. cbn [in_arg in_args nth pure_input i] in Hr.
    (* nsafe at NMprotect: mprotect_safe_b and the vDSO region-free conjunct *)
    exact (mprotect_safe_no_unmodeled _ _ _ _ _ (proj1 Hsafe) (proj2 Hsafe) Hr).
Qed.

Lemma nstep_progress_settid : forall mo, exists rsp mo' evs, nstep NSetTid mo rsp mo' evs.
Proof.
  intros mo. cbn [nstep]. destruct (m_tid mo) as [t0|] eqn:E.
  - exists (eff0 t0), mo, []. split; [reflexivity|]. exists t0. auto.
  - exists (eff0 (Z_to_bv 64 1)), (with_tid (Z_to_bv 64 1) mo), []. split; [reflexivity|]. exists (Z_to_bv 64 1). split; [reflexivity|].
    rewrite unsigned_lit by lia. unfold Fork.PID_MAX_ENVELOPE. split; [lia| reflexivity].
Qed.

Lemma tglob_PhiP_intro : forall {R} (t : itree node R) mo,
  minv mo -> m_halted mo = None -> tsafe nstep nsafe t mo -> tnf t mo -> tglob nstep PhiP t mo.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo Hmi Hh Hs Hn; cbn -[NF]; [exact I|].
  cbn -[NF] in Hs, Hn. destruct Hs as [Hsafe Hs]. destruct Hn as [HNF Hn].
  split; [split; [exact Hmi|]; split; [exact Hh|]; split; [exact Hsafe| exact HNF]|].
  intros rsp mo' evs Hst. pose proof (minv_preserved _ _ _ _ _ Hmi Hh Hst) as [Hh' Hmi'].
  apply IH; [exact Hmi'| exact Hh'| exact (Hs _ _ _ Hst)| exact (Hn _ _ _ Hst)].
Qed.


Definition good_ans (e : Malloc.ev) (z : Z) : Prop :=
  match e with
  | EMmap a len prot flags => Z.land flags MAP_FIXED_Z =? 0 = true -> Malloc.is_err z = false
  | EMprotect _ _ _ => z = 0
  | _ => True
  end.

Fixpoint sgood {R} (P : R -> Prop) (t : stree Malloc.ev Z R) : Prop :=
  match t with
  | SRet r => P r
  | SVis (EUndef _) _ => True
  | SVis (EPeek _ _ _) _ => True
  | SVis e k => forall z, good_ans e z -> sgood P (k z)
  end.

Lemma sgood_vis {R} (P : R -> Prop) e k : (forall z, good_ans e z -> sgood P (k z)) -> sgood P (SVis e k).
Proof. intros H. destruct e; cbn; auto. Qed.

Lemma sgood_bind {A B} (P1 : A -> Prop) (P : B -> Prop) (t : stree Malloc.ev Z A) (f : A -> stree Malloc.ev Z B) :
  sgood P1 t -> (forall a, P1 a -> sgood P (f a)) -> sgood P (sbind t f).
Proof.
  induction t as [r|e k IH]; intros Ht Hf; cbn [sbind].
  - apply Hf. exact Ht.
  - destruct e; cbn in Ht |- *; auto.
Qed.

Lemma sgood_mono {R} (P P' : R -> Prop) (t : stree Malloc.ev Z R) : sgood P t -> (forall r, P r -> P' r) -> sgood P' t.
Proof. induction t as [r|e k IH]; intros Ht HP; cbn in *; [auto|]. destruct e; auto; intros z Hz; apply IH; auto. Qed.

Section Walk.
Context {R : Type}.
Variable P : R -> Prop.
Local Notation sgood := (sgood P).

Ltac sg_leaf := first [ assumption | exact I | apply sgood_vis ].

Lemma guard_sg tag c (k bail : Malloc.M R) : sgood k -> sgood (guard tag c k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). intros Hk. unfold guard. destruct c; [exact Hk| exact I]. Qed.

Lemma bad_answer_sg (bail : Malloc.M R) : sgood (bad_answer bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). exact I. Qed.

Lemma queue_sg h m st (k : mstate -> Malloc.M R) bail : (forall st', sgood (k st')) -> sgood (queue h m st k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). intros Hk. unfold queue. apply guard_sg. apply guard_sg. destruct
  (get_head st h); apply Hk. Qed.

Lemma free_meta_sg m st (k : mstate -> Malloc.M R) bail : (forall st', sgood (k st')) -> sgood (free_meta m st k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). intros Hk. unfold free_meta. apply queue_sg. exact Hk. Qed.

Lemma activate_group_sg m st (k : mstate -> Z -> Malloc.M R) bail : (forall st' z, sgood (k st' z)) -> sgood (activate_group m st k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). intros Hk. unfold activate_group. apply guard_sg. apply Hk. Qed.

Lemma am_take_sg st (k : mstate -> optr -> Malloc.M R) bail : (forall st' m, sgood (k st' (Some m))) -> sgood (am_take st k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). intros Hk. unfold am_take. destruct (c_avail_meta (ctx st)); [apply
  Hk| exact I]. Qed.

Lemma am_carve_sg st p (k : mstate -> optr -> Malloc.M R) bail : (forall st' m, sgood (k st' (Some m))) -> sgood (am_carve st p k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). intros Hk. unfold am_carve. apply am_take_sg. exact Hk. Qed.

Lemma am_finish_sg st nu (k : mstate -> optr -> Malloc.M R) bail : (forall st' m, sgood (k st' (Some m))) -> sgood (am_finish st nu k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]).
  intros Hk. unfold am_finish. destruct (c_avail_meta_areas (ctx st)) as [p|]; [|exact I].
  destruct (if negb (snd p mod PGSZ =? 0) then false else nu); [|apply am_carve_sg; exact Hk].
  cbn -[am_carve]. intros z ->. cbn -[am_carve]. apply am_carve_sg. exact Hk.
Qed.

Lemma am_after_brk_sg st nu (k : mstate -> optr -> Malloc.M R) bail : (forall st' m, sgood (k st' (Some m))) -> sgood (am_after_brk st nu k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]).
  intros Hk. unfold am_after_brk. destruct (c_avail_meta_area_count (ctx st) =? 0); [|apply am_finish_sg; exact Hk].
  cbn -[am_finish new_region Malloc.mmap_answer_ok Malloc.is_err]. intros z Hz. destruct (negb (Malloc.mmap_answer_ok _ _ _ z)); [exact I|].
  rewrite (Hz eq_refl). destruct (new_region RKMeta z _ st) as [st1 rid]. apply am_finish_sg. exact Hk.
Qed.

Ltac sgauto Hk :=
  repeat first
    [ exact I
    | apply Hk
    | apply am_after_brk_sg; [exact Hk]
    | apply am_finish_sg; [exact Hk]
    | apply am_take_sg; [exact Hk]
    | apply guard_sg
    | progress (cbv zeta)
    | lazymatch goal with
      | |- sgood (SVis _ _) => apply sgood_vis; intros ? ?
      | |- sgood (if ?c then _ else _) => destruct c
      | |- sgood (match ?x with _ => _ end) => destruct x
      end ].

Lemma alloc_meta_sg st (k : mstate -> optr -> Malloc.M R) bail : (forall st' m, sgood (k st' (Some m))) -> sgood (alloc_meta st k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]).
  intros Hk. unfold alloc_meta.
  generalize (if c_init_done (ctx st) =? 0 then upd_ctx (fun c : mctx => set_init_done 1 (set_secret (s_secret st) c)) st else st). intros st0.
  sgauto Hk.
Qed.

Lemma ta_fin_sg st m mask (k : mstate -> Z -> Malloc.M R) : (forall st' z, sgood (k st' z)) -> sgood (ta_fin st m mask k).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). intros Hk. unfold ta_fin. apply Hk. Qed.

Lemma try_avail_sg sc st (k : mstate -> Z -> Malloc.M R) bail : (forall st' z, sgood (k st' z)) -> sgood (try_avail sc st k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]).
  intros Hk. unfold try_avail.
  repeat first
    [ exact I
    | apply Hk
    | apply ta_fin_sg; [exact Hk]
    | apply guard_sg
    | apply activate_group_sg; intros ? ?
    | progress (cbv zeta)
    | lazymatch goal with
      | |- sgood (if ?c then _ else _) => destruct c
      | |- sgood (match ?x with _ => _ end) => destruct x
      end ].
Qed.

Lemma ag_tail_sg lay st sc m p cnt ai (k : mstate -> optr -> Malloc.M R) : (forall st' g, sgood (k st' (Some g))) -> sgood (ag_tail lay st sc m p cnt ai k).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]). intros Hk. unfold ag_tail. apply Hk. Qed.

Lemma alloc_group_sg lay (aslot : mstate -> Z -> Z -> (mstate -> Z -> Malloc.M R) -> Malloc.M R -> Malloc.M R) st sc req (k : mstate -> optr -> Malloc.M R) bail :
  (forall st' g, sgood (k st' (Some g))) ->
  (forall st' sc' req' k', (forall st'' idx, 0 <= idx -> sgood (k' st'' idx)) -> sgood (aslot st' sc' req' k' bail)) ->
  sgood (alloc_group R lay aslot st sc req k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]).
  intros Hk Has. unfold alloc_group. apply alloc_meta_sg. intros st1 m.
  repeat first
    [ exact I
    | apply ag_tail_sg; [exact Hk]
    | progress (cbv zeta)
    | lazymatch goal with
      | |- sgood (SVis _ _) => apply sgood_vis; intros ? HANS
      | |- sgood (if Malloc.is_err ?r then _ else _) => rewrite (HANS eq_refl)
      | |- sgood (if ?c then _ else _) => destruct c
      | |- sgood (match ?x with _ => _ end) => destruct x
      | |- sgood (aslot _ _ _ _ _) => apply Has; intros ? idx Hidx; replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia)
      end ].
Qed.

Lemma ctz32_nonneg m : 0 <= ctz32 m.
Proof using . ltac2:(PinC.pin_clear []). unfold ctz32. apply Z.log2_nonneg. Qed.

Lemma alloc_slot_sg lay : forall fuel st sc req (k : mstate -> Z -> Malloc.M R) bail,
  (forall st' idx, 0 <= idx -> sgood (k st' idx)) -> sgood (alloc_slot lay fuel st sc req k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]).
  induction fuel as [|f IH]; intros st sc req k bail Hk; cbn [alloc_slot]; [exact I|].
  apply try_avail_sg. intros st1 first. destruct (negb (first =? 0)); [apply Hk; apply ctz32_nonneg|].
  apply alloc_group_sg.
  - intros st2 g. cbn. apply queue_sg. intros st4. apply Hk. lia.
  - intros st' sc' req' k' Hk'. apply IH. exact Hk'.
Qed.

Lemma malloc_small_ctrl_sg lay st n (k : mstate -> option (aptr * Z) -> Malloc.M R) bail :
  (forall st' g i, sgood (k st' (Some (g, i)))) -> sgood (malloc_small_ctrl lay st n k bail).
Proof using R P. ltac2:(PinC.pin_clear [@R; @P]).
  intros Hk. unfold malloc_small_ctrl. cbn beta iota zeta.
  match goal with |- sgood (match ?g with _ => _ end) => destruct g as [gp|] end;
    [match goal with |- sgood (if ?c then _ else _) => destruct c end; [apply Hk|] |];
    (apply alloc_slot_sg; intros st1 idx Hidx; replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia);
     destruct (active st1 _) as [gp'|]; [apply Hk| exact I]).
Qed.
End Walk.

Lemma malloc_core_sg lay st n : size_overflows n = false ->
  sgood (fun r : mstate * option (aptr * Z) => snd r <> None) (malloc_core lay st n).
Proof.
  intros Hov. unfold malloc_core. rewrite Hov.
  destruct (MMAP_THRESHOLD <=? n).
  - repeat first
      [ exact I
      | progress (cbv zeta)
      | lazymatch goal with
        | |- sgood _ (SRet _) => cbn; discriminate
        | |- sgood _ (Malloc.ret _) => cbn; discriminate
        | |- sgood _ (SVis _ _) => apply sgood_vis; intros ? HANS
        | |- sgood _ (if Malloc.is_err ?r then _ else _) => rewrite (HANS eq_refl)
        | |- sgood _ (if ?c then _ else _) => destruct c
        | |- sgood _ (match ?x with _ => _ end) => destruct x
        | |- sgood _ (alloc_meta _ _ _) => apply alloc_meta_sg; intros ? ?
        end ].
  - apply malloc_small_ctrl_sg. intros st' g i. cbn. discriminate.
Qed.

Lemma cmalloc_sg cs n : size_overflows n = false ->
  sgood (fun r : mstate * option cptr => snd r <> None) (cmalloc cs n).
Proof.
  intros Hov. unfold cmalloc. eapply sgood_bind; [apply malloc_core_sg; exact Hov|].
  intros [st1 [[g idx]|]] H; cbn in H |- *; [discriminate| exfalso; apply H; reflexivity].
Qed.


Lemma is_err_of_addr_ok : forall atop len avoid a, 0 < len -> atop < 2^63 -> mmap_addr_ok atop len avoid a = true -> Malloc.is_err a = false.
Proof.
  intros atop len avoid a Hlen Hat H. apply mmap_addr_ok_true in H as [(_ & Ha & Hc) _].
  pose proof (mmap_len_ge len Hlen). unfold Malloc.is_err, Malloc.TWO64. apply Z.ltb_ge. lia.
Qed.

Lemma tpath_sys_then {St A B} (n : node) (dec : resp -> option A) (k : A -> M St B) (s : St) mo tr x mo' :
  tpath nstep (mbind (msys n dec) k s) mo tr x mo' ->
  exists rsp mo1 evs, nstep n mo rsp mo1 evs /\
    ((x = Unr /\ tr = evs /\ dec rsp = None) \/ (exists a tr2, dec rsp = Some a /\ tpath nstep (k a s) mo1 tr2 x mo' /\ tr = evs ++ tr2)).
Proof.
  intros Hp. apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
  - apply tpath_msys_any in Hp as (rsp & Hst & E). exists rsp, mo', tr. split; [exact Hst|]. left.
    destruct (dec rsp); [discriminate|]. auto.
  - apply tpath_msys_ok in Hp1 as (rsp & Hst & Hd & ->). exists rsp, mo1, tr1. split; [exact Hst|]. right. exists a, tr2. auto.
Qed.

Ltac pure_tail H :=
  repeat first
    [ apply tpath_mret in H as (? & ? & ?)
    | apply tpath_mupd in H as (? & ? & ?)
    | apply tpath_mbind_any in H as [[H ?]|(? & ? & ? & ? & ? & ? & H & ?)]
    | match type of H with tpath _ (match ?a with _ => _ end _) _ _ _ _ => destruct a end ];
  subst.

Lemma ev_step_silent : forall atop e s mo tr x mo', tpath nstep (ev_step atop e s) mo tr x mo' -> tr = [].
Proof.
  intros atop e s mo tr x mo' Hp. destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [ev_step] in Hp.
  - destruct (req =? 0).
    + apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). pose proof (nstep_mm_vm_only (NBrk 0) _ _ _ _ I Hst) as [_ ->].
      destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]. pure_tail Hp; reflexivity.
    + unfold mbind at 1 in Hp. unfold mget in Hp. cbn [ebind ITree.bind fst snd] in Hp.
      apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). pose proof (nstep_mm_vm_only (NBrk req) _ _ _ _ I Hst) as [_ ->].
      destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]. pure_tail Hp; reflexivity.
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)];
      (apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC); pose proof (nstep_mm_vm_only (NMmap addr len prot flags) _ _ _ _ I Hst) as [_ ->];
       destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]; pure_tail Hp; reflexivity).
  - apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). pose proof (nstep_mm_vm_only (NMunmap addr len) _ _ _ _ I Hst) as [_ ->].
    destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]. pure_tail Hp; reflexivity.
  - apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). pose proof (nstep_mm_vm_only (NMprotect addr len prot) _ _ _ _ I Hst) as [_ ->].
    destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]. pure_tail Hp; reflexivity.
  - cbn in Hp. destruct Hp as (_ & _ & ->). reflexivity.
  - cbn in Hp. destruct Hp as (_ & _ & ->). reflexivity.
Qed.

Lemma ev_step_noexit : forall atop e s mo tr, ~ texit nstep nexit (ev_step atop e s) mo tr.
Proof.
  intros atop e s mo tr Hx. destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [ev_step] in Hx.
  - destruct (req =? 0).
    + apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)|].
      apply texit_mbind in Hx as [Hx|(? & ? & ? & ? & ? & ? & Hx & ?)]; [exact (texit_mupd _ _ _ _ Hx)| exact (texit_mret _ _ _ _ Hx)].
    + unfold mbind at 1 in Hx. unfold mget in Hx. cbn [ebind ITree.bind fst snd] in Hx.
      apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)|].
      destruct a; [apply texit_mbind in Hx as [Hx|(? & ? & ? & ? & ? & ? & Hx & ?)]; [exact (texit_mupd _ _ _ _ Hx)| exact (texit_mret _ _ _ _ Hx)]| exact (texit_mret _ _ _ _ Hx)].
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)];
      (apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)| exact (texit_mret _ _ _ _ Hx)]).
  - apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)| exact (texit_mret _ _ _ _ Hx)].
  - apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)| exact (texit_mret _ _ _ _ Hx)].
  - exact Hx.
  - exact Hx.
Qed.

Lemma ev_step_good : forall atop e s mo tr z s' mo',
  atop < 2^63 ->
  match e with EMmap _ len _ _ => 0 < len | _ => True end ->
  tglob nstep PhiP (ev_step atop e s) mo -> tpath nstep (ev_step atop e s) mo tr (Ok (z, s')) mo' -> good_ans e z.
Proof.
  intros atop e s mo tr z s' mo' Hat Hlen HG Hp. destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [good_ans]; auto.
  - cbn [ev_step] in HG, Hp. intros EF. rewrite EF in HG, Hp. cbn [negb] in HG, Hp.
    assert (HNF : NF (NMmap addr len prot flags) mo).
    { destruct (prot =? 0); cbn -[NF PhiP] in HG; (destruct HG as [HP _]; destruct HP as (_ & _ & _ & HNF); exact HNF). }
    destruct (prot =? 0);
      (apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC); destruct HC as [(E & _)|(a & tr2 & Hd & Hp & _)]; [discriminate|];
       apply (proj1 (tpath_mret _ _ _ _ _ _)) in Hp as (E & _ & _)).
    + destruct a as [e|x]; [exfalso; pose proof (dec_mmap_none_err_errno _ _ _ _ _ Hd) as He; rewrite (HNF _ _ _ Hst) in He; discriminate|].
      injection E as -> _. destruct (dec_mmap_none_Some _ _ _ _ _ Hd) as (ci & _ & Hok). eapply is_err_of_addr_ok; [exact Hlen| exact Hat| exact Hok].
    + destruct a as [e|x]; [exfalso; pose proof (dec_mmap_err_errno _ _ _ _ _ Hd) as He; rewrite (HNF _ _ _ Hst) in He; discriminate|].
      injection E as -> _. destruct (dec_mmap_Some _ _ _ _ _ Hd) as (ci & _ & Hok). eapply is_err_of_addr_ok; [exact Hlen| exact Hat| exact Hok].
  - cbn [ev_step] in HG, Hp.
    assert (HNF : NF (NMprotect addr len prot) mo).
    { cbn -[NF PhiP] in HG. destruct HG as [HP _]. destruct HP as (_ & _ & _ & HNF). exact HNF. }
    apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). destruct HC as [(E & _)|(a & tr2 & Hd & Hp & _)]; [discriminate|].
    apply (proj1 (tpath_mret _ _ _ _ _ _)) in Hp as (E & _ & _). injection E as -> _.
    destruct a as [e|b]; [|reflexivity]. exfalso.
    unfold dec_mprotect_rw in Hd. destruct (dec_mprotect addr len rsp) as [[e'|[|]]|] eqn:Hd'; try discriminate.
    pose proof (dec_mprotect_err_errno _ _ _ _ Hd') as He. rewrite (HNF _ _ _ Hst) in He. discriminate.
Qed.

Lemma ev_step_exists : forall atop e s mo,
  match e with
  | EBrk req => True
  | EMmap addr len prot flags => nsafe (NMmap addr len prot flags) mo /\ mmap_noreserve_b (Z_to_bv 64 flags) = false
  | EMunmap addr len => nsafe (NMunmap addr len) mo
  | EMprotect addr len prot => nsafe (NMprotect addr len prot) mo
  | _ => True
  end ->
  exists tr r mo', tpath nstep (ev_step atop e s) mo tr r mo'.
Proof.
  intros atop e s mo He.
  assert (SYS : forall A B (n : node) (dec : resp -> option A) (k : A -> M PState B) rsp mo1 evs,
            nstep n mo rsp mo1 evs ->
            (forall a, exists tr r mo', tpath nstep (k a s) mo1 tr r mo') ->
            exists tr r mo', tpath nstep (mbind (msys n dec) k s) mo tr r mo').
  { intros A B n dec k rsp mo1 evs Hst Hk. destruct (dec rsp) as [a|] eqn:Hd.
    - destruct (Hk a) as (tr & r & mo' & Hp). exists (evs ++ tr), r, mo'. unfold mbind. apply tpath_ebind. right.
      exists evs, (a, s), mo1, tr. split; [| auto]. unfold msys. apply tpath_enode. exists rsp. rewrite Hd. auto.
    - exists evs, Unr, mo1. unfold mbind. apply tpath_ebind. left. split; [| reflexivity]. unfold msys. apply tpath_enode. exists rsp. rewrite Hd. auto. }
  assert (RET : forall A (a : A) (s1 : PState) mo1, exists tr r mo', tpath nstep (mret a s1) mo1 tr r mo').
  { intros A a s1 mo1. exists [], (Ok (a, s1)), mo1. cbn. auto. }
  assert (UPD : forall (f : PState -> PState) (s1 : PState) mo1 B (k : unit -> M PState B),
            (forall s2, exists tr r mo', tpath nstep (k tt s2) mo1 tr r mo') -> exists tr r mo', tpath nstep (mbind (mupd f) k s1) mo1 tr r mo').
  { intros f s1 mo1 B k Hk. destruct (Hk (f s1)) as (tr & r & mo' & Hp). exists tr, r, mo'. unfold mbind, mupd. cbn [ebind ITree.bind fst snd]. exact Hp. }
  destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [ev_step].
  - destruct (req =? 0).
    + destruct (nstep_progress_brk 0 mo) as (rsp & mo1 & evs & Hst). eapply SYS; [exact Hst|]. intros a. apply UPD. intros s2. apply RET.
    + unfold mbind at 1. unfold mget. cbn [ebind ITree.bind fst snd].
      destruct (nstep_progress_brk req mo) as (rsp & mo1 & evs & Hst). eapply SYS; [exact Hst|]. intros [|]; [apply UPD; intros; apply RET| apply RET].
  - destruct He as [Hsafe Hnr]. destruct (nstep_progress_mmap addr len prot flags mo Hsafe Hnr) as (rsp & mo1 & evs & Hst).
    destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)]; (eapply SYS; [exact Hst|]; intros; apply RET).
  - destruct (nstep_progress_munmap addr len mo He) as (rsp & mo1 & evs & Hst). eapply SYS; [exact Hst|]. intros; apply RET.
  - destruct (nstep_progress_mprotect addr len prot mo He) as (rsp & mo1 & evs & Hst). eapply SYS; [exact Hst|]. intros; apply RET.
  - exists [], Unr, mo. cbn. auto.
  - exists [], Unr, mo. cbn. auto.
Qed.


Lemma membed_silent {R} atop (t : stree Malloc.ev Z R) : forall s mo tr x mo', tpath nstep (membed atop t s) mo tr x mo' -> tr = [].
Proof.
  induction t as [r|e k IH]; intros s mo tr x mo' Hp; cbn [membed] in Hp.
  - apply tpath_mret in Hp as (_ & _ & ->). reflexivity.
  - apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & z & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + eapply ev_step_silent. exact Hp.
    + rewrite (ev_step_silent _ _ _ _ _ _ _ Hp1), (IH _ _ _ _ _ _ Hp2). reflexivity.
Qed.

Lemma membed_noexit {R} atop (t : stree Malloc.ev Z R) : forall s mo tr, ~ texit nstep nexit (membed atop t s) mo tr.
Proof.
  induction t as [r|e k IH]; intros s mo tr Hx; cbn [membed] in Hx.
  - exact (texit_mret _ _ _ _ Hx).
  - apply texit_mbind in Hx as [Hx|(tr1 & z & s1 & mo1 & tr2 & _ & Hx & ->)]; [exact (ev_step_noexit _ _ _ _ _ Hx)| exact (IH _ _ _ _ Hx)].
Qed.

Lemma ev_step_nsafe : forall atop e s mo, tglob nstep PhiP (ev_step atop e s) mo ->
  match e with
  | EMmap addr len prot flags => nsafe (NMmap addr len prot flags) mo
  | EMunmap addr len => nsafe (NMunmap addr len) mo
  | EMprotect addr len prot => nsafe (NMprotect addr len prot) mo
  | _ => True
  end.
Proof.
  intros atop e s mo HG. destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; auto; cbn [ev_step] in HG.
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)]; cbn -[NF PhiP nsafe] in HG; destruct HG as [HP _]; destruct HP as (_ & _ & HS & _); exact HS.
  - cbn -[NF PhiP nsafe] in HG. destruct HG as [HP _]. destruct HP as (_ & _ & HS & _). exact HS.
  - cbn -[NF PhiP nsafe] in HG. destruct HG as [HP _]. destruct HP as (_ & _ & HS & _). exact HS.
Qed.

Lemma noreserve_MAPF : mmap_noreserve_b (Z_to_bv 64 MAPF) = false. Proof. vm_compute. reflexivity. Qed.
Lemma noreserve_MAPFX : mmap_noreserve_b (Z_to_bv 64 MAPFX) = false. Proof. vm_compute. reflexivity. Qed.

Lemma membed_stot {R} (t : stree Malloc.ev Z R) : forall Post (G : PState -> Model -> Prop) L s mo (P : R -> Prop),
  frame_ok G -> ctree_ok L t Post -> KL L (ps_brk s) mo -> G s mo -> sgood P t -> tglob nstep PhiP (membed (ld_atop L) t s) mo ->
  (forall tr x mo', tpath nstep (membed (ld_atop L) t s) mo tr x mo' -> match x with Unr => True | Ok (r, _) => P r end)
  /\ (exists x mo', tpath nstep (membed (ld_atop L) t s) mo [] x mo').
Proof.
  induction t as [r|e k IH]; intros Post G L s mo P HG Hok HK HGs Hsg HT; cbn [membed] in HT |- *.
  - split.
    + intros tr x mo' Hp. apply tpath_mret in Hp as (-> & _ & _). exact Hsg.
    + exists (Ok (r, s)), mo. cbn. auto.
  - cbn [ctree_ok] in Hok. destruct Hok as [Hpre Hk].
    assert (NOTUP : match e with EUndef _ | EPeek _ _ _ => False | _ => True end) by (destruct e; cbn in Hpre; auto).
    assert (Hsgk : forall z, good_ans e z -> sgood P (k z)) by (destruct e; cbn in Hsg; auto; destruct NOTUP).
    assert (Hlen : match e with EMmap _ len _ _ => 0 < len | _ => True end).
    { destruct e; auto. cbn in Hpre. destruct Hpre as [(_ & _ & _ & _ & Hl)|(cur & _ & _ & -> & _)]; [lia| unfold PGSZ; lia]. }
    pose proof (tglob_ebind_l nstep PhiP _ _ _ HT) as HTe.
    pose proof (KL_atop_lt _ _ _ HK) as HKat.
    assert (STEP : forall tr1 z s1 mo1, tpath nstep (ev_step (ld_atop L) e s) mo tr1 (Ok (z, s1)) mo1 ->
              tr1 = [] /\ answer_ok L e z = true /\ KL (event_post L e z) (ps_brk s1) mo1 /\ G s1 mo1 /\ good_ans e z
              /\ tglob nstep PhiP (membed (ld_atop L) (k z) s1) mo1).
    { intros tr1 z s1 mo1 Hp1.
      pose proof (ev_step_spec L e G s HG Hpre s mo (conj eq_refl (conj HK HGs))) as W.
      pose proof (twf_tpath _ _ _ _ _ _ W Hp1) as HQ. cbn [fst snd] in HQ. destruct HQ as (Hans & HK1 & HG1 & _).
      split; [exact (ev_step_silent _ _ _ _ _ _ _ Hp1)|]. split; [exact Hans|]. split; [exact HK1|]. split; [exact HG1|].
      split; [exact (ev_step_good _ _ _ _ _ _ _ _ (proj2 HKat) Hlen HTe Hp1)|].
      exact (tglob_ebind_r nstep PhiP _ _ _ _ _ _ HT Hp1). }
    split.
    + intros tr x mo' Hp. apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & z & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)]; [exact I|].
      destruct (STEP _ _ _ _ Hp1) as (-> & Hans & HK1 & HG1 & Hgood & HT1).
      rewrite <- (event_post_atop L e z) in HT1, Hp2.
      exact (proj1 (IH z Post G (event_post L e z) s1 mo1 P HG (Hk z Hans) HK1 HG1 (Hsgk z Hgood) HT1) _ _ _ Hp2).
    + assert (HEX : exists tr x mo', tpath nstep (ev_step (ld_atop L) e s) mo tr x mo').
      { apply ev_step_exists. pose proof (ev_step_nsafe (ld_atop L) e s mo HTe) as HS. destruct e; auto.
        split; [exact HS|]. cbn in Hpre. destruct Hpre as [(_ & _ & -> & _)|(cur & _ & _ & _ & _ & ->)]; [apply noreserve_MAPF| apply noreserve_MAPFX]. }
      destruct HEX as (tr0 & x0 & mo0 & Hp0). pose proof (ev_step_silent _ _ _ _ _ _ _ Hp0) as ->.
      destruct x0 as [|[z s1]].
      * exists Unr, mo0. unfold mbind. apply tpath_ebind. left. auto.
      * destruct (STEP _ _ _ _ Hp0) as (_ & Hans & HK1 & HG1 & Hgood & HT1).
        rewrite <- (event_post_atop L e z) in HT1.
        destruct (proj2 (IH z Post G (event_post L e z) s1 mo0 P HG (Hk z Hans) HK1 HG1 (Hsgk z Hgood) HT1)) as (x & mo' & Hp2).
        rewrite (event_post_atop L e z) in Hp2.
        exists x, mo'. unfold mbind. apply tpath_ebind. destruct x as [|[r s2]].
        -- right. exists [], (z, s1), mo0, []. auto.
        -- right. exists [], (z, s1), mo0, []. auto.
Qed.


Local Notation STOTP := (STOT (St:=PState) nstep (fun R0 => texit (R:=R0) nstep nexit)).

Lemma vm_only_tables : forall mo mo', vm_only mo mo' -> m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo.
Proof. intros mo mo' (Hfd & _ & Hfs & _). unfold m_fds, m_fs. rewrite Hfd, Hfs. auto. Qed.

Definition FRZ (G : PState -> Model -> Prop) (s0 : PState) (mo0 : Model) : PState -> Model -> Prop :=
  fun s mo => G s mo /\ ps_so s = ps_so s0 /\ ps_fa s = ps_fa s0 /\ m_fds mo = m_fds mo0 /\ m_fs mo = m_fs mo0.

Lemma frame_ok_FRZ G s0 mo0 : frame_ok G -> frame_ok (FRZ G s0 mo0).
Proof.
  intros HG s s' mo mo' Hfa Hso Hv (HGs & E1 & E2 & E3 & E4). destruct (vm_only_tables _ _ Hv) as [E5 E6].
  split; [eapply HG; eauto|]. repeat split; congruence.
Qed.

Theorem raw_malloc_STOT : forall X (G : PState -> Model -> Prop) n s mo,
  frame_ok G -> OWN X G s mo -> 0 <= n -> size_overflows n = false ->
  tglob nstep PhiP (raw_malloc n s) mo ->
  STOTP (raw_malloc n s) mo
        (fun r s' mo' => exists p, r = Some p /\ OWN (p :: X) G s' mo' /\ n < 2^63
                         /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo).
Proof.
  intros X G n s mo HG HO Hn Hov HT.
  pose proof (raw_malloc_spec X (FRZ G s mo) n (frame_ok_FRZ G s mo HG) Hn s mo ltac:(eapply OWN_weakG; [exact HO|]; intros; repeat split; auto)) as W.
  destruct HO as [(L & Hcr & HK & Hi) [Hnd HGs]].
  pose proof (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.cmalloc_contract_proof _ _ _ Hcr Hn) as Hok.
  unfold raw_malloc in HT, W |- *. unfold mbind at 1 in HT. unfold mbind at 1 in W. unfold mbind at 1. unfold mget in HT, W |- *. cbn [ebind ITree.bind fst snd] in HT, W |- *.
  rewrite (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.creach_atop _ _ Hcr) in HT, W |- *.
  pose proof (tglob_ebind_l nstep PhiP _ _ _ HT) as HTm.
  destruct (membed_stot (cmalloc (ps_m s) n) _ (FRZ G s mo) L s mo (fun r => snd r <> None) (frame_ok_FRZ G s mo HG) Hok HK
              ltac:(repeat split; auto) (cmalloc_sg _ _ Hov) HTm) as [SOUND (x0 & mo0 & EX)].
  split; [| split].
  - intros tr x mo' Hp. pose proof (twf_tpath _ _ _ _ _ _ W Hp) as HQ. cbn [fst snd] in HQ.
    apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & [st' p] & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)]; [destruct HQ|].
    pose proof (SOUND _ _ _ Hp1) as HS. cbn [snd] in HS. rewrite (membed_silent _ _ _ _ _ _ _ Hp1).
    unfold mbind, mupd in Hp2. cbn [ebind ITree.bind fst snd] in Hp2. apply tpath_mret in Hp2 as (-> & -> & ->). split; [reflexivity|].
    destruct p as [c|]; [| exfalso; apply HS; reflexivity]. cbn [fst snd] in HQ. destruct HQ as [HO' Hn63].
    pose proof (OWN_G _ _ _ _ HO') as (HGs' & Hso & Hfa & Hfds & Hfs).
    eexists _, _. split; [reflexivity|]. exists (c, fresh_off st' c n). split; [reflexivity|]. split; [eapply OWN_weakG; [exact HO'|]; intros [? _]; assumption|]. auto.
  - intros tr Hx. apply texit_mbind in Hx as [Hx|(tr1 & sp & s1 & mo1 & tr2 & _ & Hx & ->)]; [exact (membed_noexit _ _ _ _ _ Hx)|].
    destruct sp as [st' p]. unfold mbind, mupd in Hx. cbn [ebind ITree.bind fst snd] in Hx. exact Hx.
  - destruct x0 as [|[[st' p] s1]].
    +
      exfalso. assert (Hp : tpath nstep (mbind (membed (ld_atop L) (cmalloc (ps_m s) n)) (fun x => let '(st', p) := x in mupd (set_m st') ;;; mret match p with Some slot => Some (slot, fresh_off st' slot n) | None => None end) s) mo [] Unr mo0).
      { unfold mbind at 1. apply tpath_ebind. left. auto. }
      exact (twf_tpath _ _ _ _ _ _ W Hp).
    + eexists _, _. unfold mbind at 1. apply tpath_ebind. right. exists [], (st', p, s1), mo0, []. split; [exact EX|]. split; [| reflexivity].
      cbn. auto.
Qed.

Theorem raw_free_STOT : forall X (G : PState -> Model -> Prop) p s mo,
  frame_ok G -> OWN (p :: X) G s mo ->
  tglob nstep PhiP (raw_free p s) mo ->
  STOTP (raw_free p s) mo
        (fun _ s' mo' => OWN X G s' mo' /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo).
Proof.
  intros X G p s mo HG HO HT.
  pose proof (raw_free_spec X (FRZ G s mo) p (frame_ok_FRZ G s mo HG) s mo ltac:(eapply OWN_weakG; [exact HO|]; intros; repeat split; auto)) as W.
  destruct HO as [(L & Hcr & HK & Hi) [Hnd HGs]].
  assert (Hin : In (fst p) (ld_live L)) by (apply Hi; left; reflexivity).
  pose proof (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.cfree_contract_proof _ _ _ Hcr Hin) as Hok.
  unfold raw_free in HT, W |- *. unfold mbind at 1 in HT. unfold mbind at 1 in W. unfold mbind at 1. unfold mget in HT, W |- *. cbn [ebind ITree.bind fst snd] in HT, W |- *.
  rewrite (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.creach_atop _ _ Hcr) in HT, W |- *.
  pose proof (tglob_ebind_l nstep PhiP _ _ _ HT) as HTm.
  destruct (membed_stot (cfree (ps_m s) (Some (fst p))) _ (FRZ G s mo) L s mo (fun _ => True) (frame_ok_FRZ G s mo HG) Hok HK
              ltac:(repeat split; auto) ltac:(clear; induction (cfree (ps_m s) (Some (fst p))) as [|e k IH]; cbn; [exact I| destruct e; auto]) HTm) as [_ (x0 & mo0 & EX)].
  split; [| split].
  - intros tr x mo' Hp. pose proof (twf_tpath _ _ _ _ _ _ W Hp) as HQ. cbn [fst snd] in HQ.
    apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & st' & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)]; [destruct HQ|].
    rewrite (membed_silent _ _ _ _ _ _ _ Hp1). apply tpath_mupd in Hp2 as (-> & -> & ->). split; [reflexivity|].
    rename HQ into HO'. pose proof (OWN_G _ _ _ _ HO') as (HGs' & Hso & Hfa & Hfds & Hfs).
    eexists _, _. split; [reflexivity|]. split; [eapply OWN_weakG; [exact HO'|]; intros [? _]; assumption|]. auto.
  - intros tr Hx. apply texit_mbind in Hx as [Hx|(tr1 & sp & s1 & mo1 & tr2 & _ & Hx & ->)]; [exact (membed_noexit _ _ _ _ _ Hx)| exact (texit_mupd _ _ _ _ Hx)].
  - destruct x0 as [|[st' s1]].
    + exfalso. assert (Hp : tpath nstep (mbind (membed (ld_atop L) (cfree (ps_m s) (Some (fst p)))) (fun st' => mupd (set_m st')) s) mo [] Unr mo0).
      { unfold mbind. apply tpath_ebind. left. auto. }
      exact (twf_tpath _ _ _ _ _ _ W Hp).
    + eexists _, _. unfold mbind. apply tpath_ebind. right. exists [], (st', s1), mo0, []. split; [exact EX|]. split; [| reflexivity]. cbn. auto.
Qed.

Theorem startup_STOT : forall s mo, minv mo -> m_halted mo = None ->
  STOTP (startup s) mo (fun _ s' mo' => s' = s /\ m_vmmaps mo' = m_vmmaps mo /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ minv mo' /\ m_halted mo' = None).
Proof.
  intros s mo Hmi Hh. unfold startup.
  eapply STOT_bind; [| intros a s' mo' H; exact (STOT_mono _ _ _ _ _ _ (STOT_ret _ _ tt s' mo') ltac:(intros ? ? ? (-> & -> & ->); exact H))].
  apply STOT_sys.
  - intros rsp mo' evs Hst. pose proof (minv_preserved _ _ _ _ _ Hmi Hh Hst) as [Hh' Hmi'].
    pose proof (nstep_dec_set_tid mo _ _ _ Hmi Hst) as (-> & t & Hd & _ & _). split; [reflexivity|]. exists t. split; [exact Hd|].
    cbn [nstep] in Hst. destruct Hst as (_ & t' & -> & Ht). split; [reflexivity|].
    destruct (m_tid mo); [destruct Ht as [_ ->]; auto 6| destruct Ht as [_ ->]]. rewrite m_vmmaps_with_tid, m_fds_with_tid, m_fs_with_tid. auto 6.
  - intros code mo' Hx. exact Hx.
  - apply nstep_progress_settid.
Qed.
End PTotal.

Module PAMusl.
(** * PAMusl: the program is the one model, on the plain and the UBSan image, at every budget from 2 GiB

    [KM]: the musl allocator ([raw_malloc], [raw_free] over [PState]) meets
    the laws [PALaws.AllocLaws] directly, from the allocator's totality ([PTotal.raw_malloc_STOT],
    [raw_free_STOT]) and its ownership invariant ([KEv.OWN]).
    [TP_is_model]: on any image with [img_ok] (the five bounds on its
    reserved segments; [img_ok_plain], [img_ok_ubsan]) and at every budget
    [lim >= 2^31], the program's tree ([Prog.prog]) has the traces of
    [OModel.model o_forced].  [Prog] is the start-up node ([NSetTid]),
    silent and total ([PTotal.startup_STOT]), and then [ProgA] at the musl
    allocator, whose traces [PAModel.progA_model_ok] gives at [KM].  The
    plain and the UBSan build run the same tree on different images, so
    one lemma serves both.

    Safety comes from [MFModel.prog_model_ok_fo], and the totality part of [PhiP] from
    [LB_Main.never_forced].

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import HeapBoundAndBoundSteps_Raw.LB_Raw.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Image InitMem.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe MPaths STree
  Malloc Stdio ProgramModel.Harness ProgramModel.Adapter Driver PState Prog StepB KLink KEv
  ProgramModelAndKernelLedger.ModelInv Gap ImgFacts.
Import PATot PTotal.
Import ProgA LB_Main.
Import ProgDeps.
Import TopLevel.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg.
Import UImg.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

(** ** The musl allocator meets the laws *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition PasM : AAlloc := mkAAlloc PState bptr raw_malloc raw_free (fun _ _ _ _ => mret tt) ptr_addr ps_so set_so_ps.

Lemma frame_ok_GT : frame_ok GT. Proof. intros ? ? ? ? _ _ _ _; exact I. Qed.

Definition AIM (Y : list (bptr * Z)) (s : PState) (mo : Model) : Prop := OWN (map fst Y) GT s mo.

Lemma OWN_minv X s mo : OWN X GT s mo -> minv mo /\ m_halted mo = None.
Proof. intros [(L & _ & HK & _) _]. split; [exact (kl_minv _ _ _ HK)| exact (kl_halt _ _ _ HK)]. Qed.

Lemma OWN_fds X s mo f : OWN X GT s mo -> minv (with_fds f mo) -> m_halted (with_fds f mo) = None -> OWN X GT s (with_fds f mo).
Proof.
  intros [(L & Hc & HK & Hi) [Hnd _]] Hmi Hh. split; [|split; [exact Hnd| exact I]].
  exists L. split; [exact Hc|]. split; [| exact Hi]. eapply KL_fds; [exact HK| apply m_vmmaps_with_fds| exact Hmi| exact Hh].
Qed.

Lemma OWN_vm X s mo mo' : OWN X GT s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> OWN X GT s mo'.
Proof.
  intros [(L & Hc & HK & Hi) [Hnd _]] Hvm Hmi Hh. split; [|split; [exact Hnd| exact I]].
  exists L. split; [exact Hc|]. split; [| exact Hi]. eapply KL_fds; [exact HK| exact Hvm| exact Hmi| exact Hh].
Qed.

Lemma p_get_set : forall v s, ps_so (set_so_ps v s) = v. Proof. intros v [? ? ? ?]; reflexivity. Qed.
Lemma p_set_set : forall v w s, set_so_ps v (set_so_ps w s) = set_so_ps v s. Proof. intros v w [? ? ? ?]; reflexivity. Qed.
Lemma p_set_get : forall s, set_so_ps (ps_so s) s = s. Proof. intros [? ? ? ?]; reflexivity. Qed.

Lemma AIM_perm : forall Y Y' s mo, Permutation Y Y' -> AIM Y s mo -> AIM Y' s mo.
Proof. intros Y Y' s mo HP H. unfold AIM in *. eapply OWN_perm; [apply Permutation_map; exact HP| exact H]. Qed.

Lemma AIM_so : forall Y s mo v, AIM Y s mo -> AIM Y (set_so_ps v s) mo.
Proof. intros Y s mo v H. unfold AIM in *. eapply OWN_other; [exact H| reflexivity| reflexivity| exact I]. Qed.

(** A driver node changes the model in its descriptors only. *)
Lemma drv_fds_only : forall n mo r mo' e, AllocatorLemma_PASemAndPALaws.PALaws.drv_node n -> nstep n mo r mo' e ->
  mo' = mo \/ exists f, mo' = with_fds f mo.
Proof.
  intros n mo r mo' e Hd Hs.
  destruct n; cbn in Hd; try contradiction; cbn [nstep] in Hs; unfold open_result in Hs; cbv zeta in Hs;
    repeat match goal with
    | H : False |- _ => contradiction
    | H : _ /\ _ |- _ => destruct H
    | H : _ \/ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    | H : context [match ?x with _ => _ end] |- _ => destruct x
    end;
    first [left; assumption | right; eexists; eassumption].
Qed.

Lemma AIM_io : forall Y s n mo r mo' e, AllocatorLemma_PASemAndPALaws.PALaws.drv_node n -> AIM Y s mo -> nstep n mo r
  mo' e -> AIM Y s mo'.
Proof.
  intros Y s n mo r mo' e Hd HA Hs.
  destruct (drv_fds_only n mo r mo' e Hd Hs) as [-> | (f & ->)]; [exact HA |].
  destruct (OWN_minv _ _ _ HA) as [Hmi Hh].
  destruct (minv_preserved _ _ _ _ _ Hmi Hh Hs) as [Hh' Hmi'].
  exact (OWN_fds _ _ _ _ HA Hmi' Hh').
Qed.

Definition PCMAXM : Z := AllocatorLemma_PASemAndPALaws.PALaws.CKq 0 10 + OModel.MAX_INPUT + 0.
Lemma PCMAXM_room : AllocatorLemma_PASemAndPALaws.PALaws.CKq 0 10 + OModel.MAX_INPUT + 0 <= PCMAXM. Proof. apply
  Z.le_refl. Qed.

Lemma size_ok n : 0 <= n <= AllocatorLemma_PASemAndPALaws.PALaws.REQMAX -> size_overflows n = false.
Proof. intros Hn. unfold size_overflows, AllocatorLemma_PASemAndPALaws.PALaws.REQMAX in *. apply Z.leb_gt. lia. Qed.

Local Notation STOTP := (STOT (St:=PState) nstep (fun R0 => texit (R:=R0) nstep nexit)).

Lemma M_malloc : forall Y n s mo, AIM Y s mo -> (length Y <= 1)%nat -> 0 <= n <=
  AllocatorLemma_PASemAndPALaws.PALaws.REQMAX ->
  0 + n + 0 <= PCMAXM ->
  tglob nstep PhiP (raw_malloc n s) mo ->
  STOTP (raw_malloc n s) mo
    (fun r s' mo' => exists q, r = Some q /\ AIM ((q, n) :: Y) s' mo'
                     /\ ps_so s' = ps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ 0 <= 0 + n + 0).
Proof.
  intros Y n s mo HA _ Hn _ G.
  eapply STOT_mono; [apply (raw_malloc_STOT (map fst Y) GT n s mo frame_ok_GT HA ltac:(lia) (size_ok n Hn) G)|].
  intros r s' mo' (p & -> & HO & _ & Hso & _ & Hfd & Hfs). exists p. unfold AIM. cbn [map fst].
  split; [reflexivity|]. split; [exact HO|]. split; [exact Hso|]. split; [exact Hfd|]. split; [exact Hfs|]. lia.
Qed.

Lemma M_free : forall Y q n s mo, AIM ((q, n) :: Y) s mo -> 0 <= PCMAXM ->
  tglob nstep PhiP (raw_free q s) mo ->
  STOTP (raw_free q s) mo
    (fun _ s' mo' => AIM Y s' mo' /\ ps_so s' = ps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ 0 <= 0).
Proof.
  intros Y q n s mo HA _ G.
  eapply STOT_mono; [apply (raw_free_STOT (map fst Y) GT q s mo frame_ok_GT HA G)|].
  intros [] s' mo' (HO & Hso & _ & Hfd & Hfs). unfold AIM.
  split; [exact HO|]. split; [exact Hso|]. split; [exact Hfd|]. split; [exact Hfs|]. lia.
Qed.

Definition KM : AllocatorLemma_PASemAndPALaws.PALaws.AllocLaws PasM nstep PhiP :=
  @AllocatorLemma_PASemAndPALaws.PALaws.mkAllocLaws PasM nstep PhiP (fun _ _ _ _ _ _ => iff_refl _)
    p_get_set p_set_set p_set_get
    AIM AIM_perm AIM_so AIM_io
    0 PCMAXM (Z.le_refl 0) PCMAXM_room
    (fun _ => 0) (fun _ _ => eq_refl) M_malloc M_free.

(** ** Trees that end in no return value *)

Lemma ttrace_after_empty {S} (step : node -> Model -> resp -> Model -> list event -> Prop)
      (t : itree node (exc (Empty_set * S))) (f : Empty_set * S -> itree node (exc unit)) mo tr :
  ttrace step nexit (ebind t f) mo tr <-> ttrace step nexit t mo tr.
Proof.
  rewrite !ttrace_split, texit_ebind. split.
  - intros [[Hx|(tr1 & [[] ?] & _)]|(r & mo' & Hp)]; [left; exact Hx|].
    apply tpath_ebind in Hp as [[Hp ->]|(tr1 & [[] ?] & _)]. right. exists Unr, mo'. exact Hp.
  - intros [Hx|(r & mo' & Hp)]; [left; left; exact Hx|]. right. destruct r as [|[[] ?]]. exists Unr, mo'. apply tpath_ebind. left. auto.
Qed.

Lemma tglob_after_empty {S} (step : node -> Model -> resp -> Model -> list event -> Prop) Phi
      (t : itree node (exc (Empty_set * S))) (f : Empty_set * S -> itree node (exc unit)) mo :
  tglob step Phi (ebind t f) mo <-> tglob step Phi t mo.
Proof.
  split; [apply tglob_ebind_l|]. intros H. apply tglob_ebind; [exact H|]. intros tr [[] ?] mo' _.
Qed.

(** ** The plain program at the start *)

(** [Prog] is the start-up node, then [ProgA] at the musl allocator. *)
Definition progM (rs : Z) (s0 : PState) (argv : list (list Z)) : itree node (exc unit) :=
  ebind (mbind startup (fun _ => progA_main PasM rs argv) s0) (fun p => match fst p : Empty_set with end).

Lemma prog_is_progM : forall segs rs inp en,
  prog segs rs inp en = progM rs (ps_init (reservedZ segs) (entry_atop en)) (argv_Z (in_argv inp)).
Proof. reflexivity. Qed.

(** ** The image facts the model side reads

    The five bounds on an image's reserved segments that
    [LB_Main.never_forced] takes; [ModelInv.GI_init] and
    [MFModel.prog_model_ok_fo] take three of them.  [Spec/ImgFacts] proves
    them for the plain image and for the UBSan image; nothing else below
    depends on which image it is. *)
Definition img_ok (segs : list Segment) : Prop :=
  0 < reserved_top (segments_reserved segs)
  /\ reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo
  /\ reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR
  /\ live_bytes (segments_reserved segs) <= 2^30
  /\ reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33.

Lemma img_ok_plain : img_ok psegs.
Proof. exact (conj top_pos_plain (conj ceil_plain (conj floor_plain (conj resv_plain low_plain)))). Qed.

Lemma img_ok_ubsan : img_ok usegs.
Proof. exact (conj top_pos_ubsan (conj ceil_ubsan (conj floor_ubsan (conj resv_ubsan low_ubsan)))). Qed.

(** The program tree is safe on any image with [img_ok], at every budget:
    [MFModel.prog_model_ok_fo]. *)
Lemma prog_model_ok_img : forall segs pc ph lim rs en inp, img_ok segs ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  leaves_unreachable_m nstep (prog segs rs inp en) (mo0 segs lim en inp)
  /\ tsafe nstep nsafe (prog segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros segs pc ph lim rs en inp (Hpos & Hceil & _ & _ & Hlow) He Hi.
  exact (MFModel.prog_model_ok_fo segs rs pc ph lim en inp Hpos Hceil Hlow He Hi).
Qed.

Lemma tglob_prog : forall segs pc ph lim rs en inp, img_ok segs -> 2^31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  tglob nstep PhiP (prog segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros segs pc ph lim rs en inp HI Hlim He Hi. apply tglob_PhiP_intro.
  - unfold mo0. apply minv_init; [| destruct Hi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr].
    destruct en as [sp ? ? ?]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in He.
    destruct He as ((Hsp1 & Hsp2 & _) & _). cbn [en_sp]. split; [exact Hsp1| exact Hsp2].
  - destruct en; reflexivity.
  - exact (proj2 (prog_model_ok_img segs pc ph lim rs en inp HI He Hi)).
  - destruct HI as (Hpos & Hceil & Hfloor & Hresv & Hlow).
    exact (never_forced segs rs pc ph lim en inp Hpos Hceil Hfloor Hresv Hlim He Hi Hlow).
Qed.

(** The musl allocator's invariant holds at the start, with no block live. *)
Lemma AIM_init : forall segs pc ph lim en inp, img_ok segs ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  AIM [] (ps_init (reservedZ segs) (entry_atop en)) (mo0 segs lim en inp).
Proof.
  intros segs pc ph lim en inp (Hpos & Hceil & _ & _ & Hlow) He Hi.
  assert (Hrd : in_channel_reader inp = true)
    by (destruct Hi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
  destruct en as [sp brk0 mbase rnd]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in He.
  destruct He as ((Hsp1 & Hsp2 & _) & Hbrk & (Hmb & _) & _). unfold mo0, entry_atop.
  cbn [en_brk en_mmap_base en_sp]. unfold AIM. cbn [map].
  eapply OWN_weakG; [apply (GI_init segs brk0 mbase sp lim inp _ _ Hbrk Hpos ltac:(split; [exact Hsp1| exact Hsp2]) eq_refl Hceil Hlow Hmb Hrd)|].
  intros _; exact I.
Qed.

Lemma fds_init : forall segs lim en inp, AllocatorLemma_PASemAndPALaws.PALaws.fds_ok (m_fds (mo0 segs lim en inp)).
Proof.
  intros segs lim [sp brk0 mbase rnd] inp. cbn [m_fds mo0]. split.
  - intros z Hz H.
    assert (E : z = 0 \/ z = 1 \/ z = 2) by lia.
    destruct E as [-> | [-> | ->]]; vm_compute in H; discriminate H.
  - vm_compute. reflexivity.
Qed.

Section Start.
Variables (segs : list Segment) (pc : N) (ph : PhdrInfo).
Variables (lim rs : Z) (en : ExecEntry) (inp : ProcInput).
Hypothesis HI : img_ok segs.
Hypothesis Hlim : 2^31 <= lim.
Hypothesis He : valid_entry (mkImage segs pc ph) en inp.
Hypothesis Hi : valid_input_either inp.

Local Notation s0 := (ps_init (reservedZ segs) (entry_atop en)).
Local Notation mo := (mo0 segs lim en inp).
Local Notation argv := (argv_Z (in_argv inp)).

(** [Prog]'s traces are [ProgA]'s after a silent start-up path. *)
Lemma ttrace_prog : forall tr,
  ttrace nstep nexit (prog segs rs inp en) mo tr <->
  exists a mo1, tpath nstep (startup s0) mo [] (Ok a) mo1
    /\ ttrace nstep nexit (progA_tree PasM (snd a) rs argv) mo1 tr.
Proof using segs pc ph lim rs en inp HI He Hi. ltac2:(PinC.pin_clear [@segs; @pc; @ph; @lim; @rs; @en; @inp; @HI; @He;
  @Hi]).
  destruct (OWN_minv _ _ _ (AIM_init segs pc ph lim en inp HI He Hi)) as [Hmi Hh].
  destruct (startup_STOT s0 mo Hmi Hh) as (S1 & S2 & S3).
  intros tr. rewrite prog_is_progM. unfold progM.
  rewrite ttrace_after_empty. unfold mbind. rewrite ttrace_ebind. split.
  - intros [Hx | [(mo' & Hp) | (tr1 & a & mo1 & tr2 & Hp & Ht & ->)]].
    + exfalso. exact (S2 _ Hx).
    + destruct (S1 _ _ _ Hp) as (_ & a & s' & E & _). discriminate E.
    + destruct (S1 _ _ _ Hp) as (-> & _). exists a, mo1. split; [exact Hp |].
      unfold progA_tree. rewrite ttrace_after_empty. exact Ht.
  - intros (a & mo1 & Hp & Ht). right; right. exists [], a, mo1, tr.
    split; [exact Hp |]. split; [| reflexivity].
    unfold progA_tree in Ht. rewrite ttrace_after_empty in Ht. exact Ht.
Qed.

(** After the start-up node, [ProgA] starts in [PALaws.AStart]. *)
Lemma start_after : forall a s' mo1, tpath nstep (startup s0) mo [] (Ok (a, s')) mo1 ->
  s' = s0 /\ m_vmmaps mo1 = m_vmmaps mo /\ m_fds mo1 = m_fds mo /\ m_fs mo1 = m_fs mo /\ minv mo1 /\ m_halted mo1 = None ->
  AllocatorLemma_PASemAndPALaws.PALaws.AStart PasM nstep PhiP KM rs inp s' mo1.
Proof using segs pc ph lim rs en inp HI Hlim He Hi. ltac2:(PinC.pin_clear [@segs; @pc; @ph; @lim; @rs; @en; @inp; @HI;
  @Hlim; @He; @Hi]).
  intros a s' mo1 Hp (-> & Hvm & Hfd & Hfs & Hmi' & Hh').
  pose proof (AIM_init segs pc ph lim en inp HI He Hi) as HA.
  unfold AllocatorLemma_PASemAndPALaws.PALaws.AStart. split; [| split; [| split; [| split; [| split]]]].
  - exact (OWN_vm _ _ _ _ HA Hvm Hmi' Hh').
  - reflexivity.
  - rewrite Hfd. apply fds_init.
  - rewrite Hfs. destruct en; reflexivity.
  - apply Z.le_refl.
  - pose proof (tglob_prog segs pc ph lim rs en inp HI Hlim He Hi) as G.
    rewrite prog_is_progM in G. unfold progM in G. apply tglob_after_empty in G. unfold mbind in G.
    pose proof (tglob_ebind_r nstep PhiP _ _ _ _ _ _ G Hp) as G1.
    unfold progA_tree. apply tglob_after_empty. exact G1.
Qed.

(** ** The program's traces are the one model's

    After [End Start] its arguments are, in this order: [segs pc ph lim rs
    en inp HI Hlim He Hi] (fixed by [Proof using]). *)

Theorem TP_is_model :
  OTraces.t_eq (tree_traces (prog segs rs inp en) mo) (OModel.model OModel.o_forced (in_argv inp) (in_fs inp)).
Proof using segs pc ph lim rs en inp HI Hlim He Hi.
  pose proof Hi as (Hargv & _).
  destruct (OWN_minv _ _ _ (AIM_init segs pc ph lim en inp HI He Hi)) as [Hmi Hh].
  destruct (startup_STOT s0 mo Hmi Hh) as (S1 & S2 & S3).
  intros tr. unfold tree_traces. split.
  - intros (full & Hf & Hpre). apply ttrace_prog in Hf as (a & mo1 & Hp & Hf).
    destruct (S1 _ _ _ Hp) as (_ & a' & s' & E & Hpost). injection E as ->.
    pose proof (AllocatorLemma_PARead.PAModel.progA_model_ok PasM nstep PhiP KM rs inp s' mo1 Hargv (start_after a' s'
      mo1 Hp Hpost)) as HM.
    apply (proj1 (HM tr)). exists full. split; [exact Hf | exact Hpre].
  - intros Hmod. destruct S3 as (r & mo1 & Hp).
    destruct (S1 _ _ _ Hp) as (_ & a' & s' & -> & Hpost).
    pose proof (AllocatorLemma_PARead.PAModel.progA_model_ok PasM nstep PhiP KM rs inp s' mo1 Hargv (start_after a' s'
      mo1 Hp Hpost)) as HM.
    destruct (proj2 (HM tr) Hmod) as (full & Hf & Hpre). exists full. split; [| exact Hpre].
    apply ttrace_prog. exists (a', s'), mo1. split; [exact Hp | exact Hf].
Qed.

End Start.
End PAMusl.
