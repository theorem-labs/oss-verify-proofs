(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentences load AS/CatSim.v and AS/ExitSim.v in place
   of CatSim.v and ExitSim.v, which are deleted; each AS/ file differs from the deleted file of the same name only in a
   comment and, for CatSim and ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 28 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentences load AS/CatSim.v, AS/ExitSim.v and
   AS/SimInv.v in place of CatSim.v, ExitSim.v and SimInv.v, which are deleted; each AS/ file differs from the deleted
   file of the same name only in a comment and, for CatSim and ExitSim, in loading the AS/ files of this group; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines
   that clear unused section variables on 109 section lemmas; a duplicate definition deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Common/PropExec.v). *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentences load AS/CatSim.v, AS/ExitSim.v and
   AS/SimInv.v in place of CatSim.v, ExitSim.v and SimInv.v, which are deleted; each AS/ file differs from the deleted
   file of the same name only in a comment and, for CatSim and ExitSim, in loading the AS/ files of this group; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines
   that clear unused section variables on 26 section lemmas; a duplicate definition that no file uses deleted (one copy
   stays in asan_agrees_alloc_forced_only/AS/ShapeAlg.v); the Require of AllocSim removed, as another of its Requires
   already loads it (the Import of AllocSim kept). *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); a duplicate tactic deleted (one copy is kept in
   asan_agrees_alloc_forced_only/AS/AgentLib.v). *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; a qualified name
   that could also mean another module has more of its path in front; comments that gave a merged file's path give its
   new place; 'this file' in comments is 'this module' now; lines that got too long are broken; 13 comments are reworded
   in the modules ErrEscape (1), FileSim (5), ShapeAlg (7); a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ErrEscape.v,
   sha256 cac36b818adfc4a70954a0d7310cfad4b1ae0e0ad2039bd1352e4fa33c558dca;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FileSim.v,
   sha256 a5a69814d8eb9fbad9d4c8e2c25ce2b3ac84c6aabf2417623c35c2f9b9242570;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ShapeAlg.v,
   sha256 826362737fddc04057853ccb38a78497a627b9aaa65848e6bf01613aef3202aa;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AgentLib.v,
   sha256 ed1352700eb46da881d085db3f60af17ca7bb7ba5ef363db6d03ae871e2d4626. *)
(* 4 modules, each named after the file that it was; other files name them TraceLemmas_Files.<module>. What they
   hold:
   - lemmas about runs, their system calls and their traces: ErrEscape, FileSim, AgentLib;
   - how the set of traces of a run is built, and what it says about the run: ShapeAlg. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence EquivalenceDefinition.OmniEquivalence
  LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.OmniRun Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem
  LinuxProcessSem.Checks.ExecutableSpecs LinuxProcessSem.Vdso LinuxProcessSem.Checks.Sys.DispatchCompute.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StreamExec StreamSim TraceLemmas_MmapAndAllocSim AllocSim2 WallSim StoreOk.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module ErrEscape.
(** * ErrEscape — the SOURCE-ERROR ESCAPE glue.

    TRUST BOUNDARY: image-INDEPENDENT proof library (like ExitSim),
    NOT part of the trusted specification.

    Following the PropExec conventions: the decode hypotheses go through
    [DecodeC.decode_any] with [Instr] [Load] ASTs and encoded-width
    [bv 12] immediates; the faulting address is
    [v_addi (getr regs rs) (bv_signed imm)] (the [step_lbu]/[step_ld]
    address shape), read via [ov_rdn].  The instruction SIZE returned by
    [decode_any] is quantified ([isz : Z], where the healthy load lemmas pin [4%Z]) —
    a faulting load never advances the pc, so the same lemma covers a
    compressed [C.LD] encoding.

    [Equivalence.equiv] contains an escape hatch only if EVERY execution
    of the SOURCE binary reaches the explicit error transition.  This
    module packages that proof for the most common all-error shape: a
    deterministic straight line of ordinary instructions ending in an
    illegal one (e.g. a load from an unmapped address):

    - [step_lbu_fault] / [step_ld_fault]: a byte/double load whose
      address is unreadable (writable overlay AND ROM both miss) is an
      illegal instruction ([MachineFault]);
    - [msteps_illegal_all_traces_error]: an [msteps] run
      (CatSim) into a non-syscall state whose next step is
      [MachineFault] proves [Run.all_traces_error];
    - [err_escape_equiv]: at the [Equivalence] level, such a source run
      discharges [equiv (run source ...) target] for ANY [target]
      behavior — the target need not be analyzed at all.

    The omni reading ([msteps_illegal_exec]) says the same in ONE
    judgment: every execution of the path ends by erroring FROM the
    faulting configuration.  [OmniRun.exec] with that postcondition
    carries both what the escape needs ([Run.all_traces_error], via
    [OmniRun.all_traces_error_iff]) and what keeps the escape honest
    ([Equivalence.modeled], via [OmniRun.coexec_covered] and the fact
    that a [MachineFault] is not the model giving up), so the two
    sections below are corollaries of it, and [err_escape_omni_strong_equiv]
    is the packaged escape in the shape of
    [OmniEquivalence.omni_strong_equiv]. *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.EquivalenceDefinition.OmniEquivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.OmniRun.
Import AsanTraceLemmas_Writes.ExitSim. Import
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec. Import
  AsanTraceLemmas_Writes.CatSim.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Section WithFP1.
Context {fx : FPState}.

(* ================================================================= *)
(* Faulting loads                                                    *)
(* ================================================================= *)

(** A byte load from an unreadable address is an illegal instruction.

    THE vvar PREMISE IS NOT A WEAKENING, it is the vDSO's own rule: the
    four vvar pages are readable on Linux and the model has no term for
    their contents, so a load that MEETS them is
    [RiscvSemantics.MachineUnmodeled] — the model declining — rather
    than the fault an unmapped address gives
    ([RiscvSemantics.range_meets_vvar], and "The vDSO" in
    linux-process-semantics' SCOPE.md).  Without the premise this lemma is false
    at any segment list that carries the pair.  Every caller supplies a binary's
    own segments, where it is [reflexivity]. *)
Lemma step_lbu_fault : forall segs regs pc mem rom w rd rs (imm : bv 12) (isz : Z),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, isz) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 1%nat = None ->
  range_meets_vvar segs (v_addi (getr regs rs) (bv_signed imm)) 1%nat = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) = MachineFault.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros segs regs pc mem rom w rd rs imm isz Hfetch Hecall Hdecode Hread Hvv.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr in Hread, Hvv; rewrite ?bv_eqb0_is_x0 in Hread, Hvv.
  rewrite ov_rdn, b_addsext, Hread, Hvv.
  reflexivity.
Qed.

(** A double load from an unreadable address is an illegal instruction;
    the vvar premise is [step_lbu_fault]'s. *)
Lemma step_ld_fault : forall segs regs pc mem rom w rd rs (imm : bv 12) (isz : Z),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, isz) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 8%nat = None ->
  range_meets_vvar segs (v_addi (getr regs rs) (bv_signed imm)) 8%nat = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) = MachineFault.
Proof using fx. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros segs regs pc mem rom w rd rs imm isz Hfetch Hecall Hdecode Hread Hvv.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr in Hread, Hvv; rewrite ?bv_eqb0_is_x0 in Hread, Hvv.
  rewrite ov_rdn, b_addsext, Hread, Hvv.
  reflexivity.
Qed.

(* ================================================================= *)
(* msteps into an illegal step reaches the error transition          *)
(* ================================================================= *)

Section WithSegs.
Variable segs : list Segment.

(** An [msteps] run is a silent [star] (the model is untouched). *)
Lemma msteps_star_nil : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  star segs (mkCfg ms model) [] (mkCfg ms' model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy H.
  induction H as [ms | ms ms1 ms2 Hsvc Hstep H IH].
  - apply star_refl.
  - change ([] : list event) with (([] : list event) ++ []).
    eapply star_step; [| exact IH].
    apply (sstep_instr segs ms model ms1 model); [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
Qed.

(** Straight line of instructions, then an illegal one: error reached. *)
Lemma msteps_illegal_error : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step segs ms' = MachineFault ->
  reaches_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hm Hsvc Hill.
  exists [], (mkCfg ms' model), [].
  split; [apply msteps_star_nil; assumption |].
  apply sstep_instr_fault; [assumption | assumption |].
  rewrite (mi_account_step_no_lazy segs ms' model Hlazy), Hill. reflexivity.
Qed.

End WithSegs.

(* ================================================================= *)
(* The omni reading: one judgment for the whole escape               *)
(* ================================================================= *)

Section OmniWithSegs.
Variable segs : list Segment.

(** The faulting state: its only transition is the error one, taken
    from itself. *)
Lemma illegal_exec : forall ms model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineFault ->
  OmniRun.exec segs (mkCfg ms model) (fun tr o => tr = [] /\ o = OError (mkCfg ms model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model Hh Hlazy Hsvc Hill.
  apply exec_step; [exact Hh | | |].
  - exists [], SError. apply sstep_instr_fault; [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hill. reflexivity.
  - intros evs Hss. inversion Hss; subst; split; reflexivity.
  - intros evs c' Hnext. exfalso. inversion Hnext; subst; try congruence;
    (* the vDSO arms carry [MachineUnmodeled] where this state is
       [MachineFault], so they close the same way the ordinary
       instruction arm does *)
    match goal with H : mi_account_step segs ms model = _ |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hill in H;
      discriminate
    end.
Qed.

(** One ordinary instruction in front of any omni judgment: the
    transition is unique and silent, so the postcondition is unchanged. *)
Lemma instr_exec : forall ms ms' model (Q : post),
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  OmniRun.exec segs (mkCfg ms' model) Q ->
  OmniRun.exec segs (mkCfg ms model) Q.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Q Hh Hlazy Hsvc Hstep Hex.
  apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
  - apply (sstep_instr segs ms model ms' model); [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  - intros evs st Hss.
    exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
  - eapply exec_conseq; [exact Hex |]. intros tr o H. cbn [app]. exact H.
Qed.

Lemma msteps_exec : forall ms ms' model (Q : post),
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  OmniRun.exec segs (mkCfg ms' model) Q ->
  OmniRun.exec segs (mkCfg ms model) Q.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Q Hh Hlazy Hm Hex.
  induction Hm as [ms0 | ms0 ms1 ms2 Hsvc Hstep Htail IH]; [exact Hex |].
  eapply instr_exec; eauto.
Qed.

(** THE judgment: a deterministic instruction path ending in an illegal
    instruction errors, on every execution, from that instruction's
    configuration. *)
Lemma msteps_illegal_exec : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step segs ms' = MachineFault ->
  OmniRun.exec segs (mkCfg ms model) (fun tr o => tr = [] /\ o = OError (mkCfg ms' model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hm Hsvc Hill.
  eapply msteps_exec; [exact Hh | exact Hlazy | exact Hm |].
  apply illegal_exec; assumption.
Qed.

(** The faulting configuration is covered: the fault is a
    [MachineFault], not the model giving up. *)
Lemma fault_covered_at : forall ms model,
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineFault ->
  ~ unmodeled_at segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model Hlazy Hsvc Hfault
    (_ & [(_ & Hum & _) | [(_ & Hum & _) | (x8 & Hsvc' & _)]]); cbn in *.
  - rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hfault in Hum.
    discriminate.
  - (* the vDSO shape: same [MachineUnmodeled] against this fault *)
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hfault in Hum.
    discriminate.
  - congruence.
Qed.

(** What the one judgment yields: the escape ... *)
Lemma msteps_illegal_errors : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step segs ms' = MachineFault ->
  OmniRun.exec segs (mkCfg ms model) errors.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hm Hsvc Hill.
  eapply exec_conseq; [eapply msteps_illegal_exec; eassumption |].
  intros tr o (_ & ->). exact I.
Qed.

(** ... and coverage, without a separate walk of the path. *)
Lemma msteps_illegal_covered : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step segs ms' = MachineFault ->
  OmniRun.coexec segs (mkCfg ms model) (covered segs).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hm Hsvc Hill.
  apply exec_coexec.
  eapply exec_conseq; [eapply msteps_illegal_exec; eassumption |].
  intros tr o (_ & ->). unfold covered. apply fault_covered_at; assumption.
Qed.

(** Bites: the judgment NAMES the outcome, so the other readings of the
    same path are refuted — it does not exit with any code, and it is not
    error-free. *)
Lemma msteps_illegal_no_exit : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step segs ms' = MachineFault ->
  forall code, ~ OmniRun.exec segs (mkCfg ms model) (exits_with code).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hm Hsvc Hill code Hex.
  destruct (exec_realizes _ _ _ (msteps_illegal_exec _ _ _ Hh Hlazy Hm Hsvc Hill))
    as (tr & o & Hm' & _ & ->).
  exact (exec_sound _ _ _ Hex _ _ Hm').
Qed.

Lemma msteps_illegal_not_never_errors : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step segs ms' = MachineFault ->
  ~ OmniRun.coexec segs (mkCfg ms model) never_errors.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hm Hsvc Hill Hco.
  destruct (exec_realizes _ _ _ (msteps_illegal_exec _ _ _ Hh Hlazy Hm Hsvc Hill))
    as (tr & o & Hm' & _ & ->).
  exact (coexec_sound _ _ _ _ Hm' _ Hco I).
Qed.

End OmniWithSegs.

(* ================================================================= *)
(* Universal error for deterministic instruction paths               *)
(* ================================================================= *)

Section AllErrorWithSegs.
Variable segs : list Segment.

(** An illegal ordinary-instruction state has exactly the error step and
    therefore all of its executions error. *)
Lemma illegal_all_traces_error : forall ms model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineFault ->
  all_traces_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model Hh Hlazy Hsvc Hill.
  constructor.
  - exists [], SError. apply sstep_instr_fault; [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hill. reflexivity.
  - intros evs c' Hnext. inversion Hnext; subst; try congruence;
    match goal with H : mi_account_step segs ms model = _ |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hill in H;
      discriminate
    end.
Qed.

(** Prepending the unique ordinary instruction transition preserves the
    universal error property. *)
Lemma instr_all_traces_error : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  all_traces_error segs (mkCfg ms' model) ->
  all_traces_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hsvc Hstep Hall.
  constructor.
  - exists [], (SNext (mkCfg ms' model)).
    apply (sstep_instr segs ms model ms' model); [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  - intros evs c' Hnext.
    destruct (sstep_instr_inv segs ms model ms' evs (SNext c')
                Hlazy Hsvc Hstep Hnext) as [_ Hto].
    inversion Hto; subst. exact Hall.
Qed.

(** Prepend any deterministic sequence of ordinary instructions to an
    all-error configuration. *)
Lemma msteps_all_traces_error : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  all_traces_error segs (mkCfg ms' model) ->
  all_traces_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hm Hall.
  induction Hm as [ms0 | ms0 ms1 ms2 Hsvc Hstep Htail IH].
  - exact Hall.
  - eapply instr_all_traces_error; eauto.
Qed.

(** A deterministic instruction path ending in an illegal instruction
    has no alternative non-error trace. *)
Lemma msteps_illegal_all_traces_error : forall ms ms' model,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step segs ms' = MachineFault ->
  all_traces_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hh Hlazy Hm Hfinal_svc Hillegal.
  apply all_traces_error_iff. eapply msteps_illegal_errors; eassumption.
Qed.

End AllErrorWithSegs.

(* ================================================================= *)
(* Coverage: the deterministic fault path is MODELED                 *)
(* ================================================================= *)

(** The escape paths are exactly the paths where the source is EXPECTED
    to error, so they are the paths where [Equivalence.modeled] cannot be
    obtained from a [~ reaches_error] proof (there is no such proof —
    the source really does error).  They have to be closed directly, and
    the content of doing so is the whole point of the split: the fault at
    the end of the path is a [MachineFault] — a load from an unmapped
    address, which a real process suffers as SIGSEGV — and every state
    before it is an ordinary [MachineOk] instruction.  Nowhere on the
    path does the MODEL give up, so the run is fully covered even though
    it dies. *)

Section NoUnmodeledWithSegs.
Variable segs : list Segment.

(** A configuration with no [SNext] successor is only [star]-reachable
    from itself. *)
Lemma star_stuck_refl : forall c tr c',
  (forall evs c2, ~ sstep segs c evs (SNext c2)) ->
  star segs c tr c' -> c' = c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c tr c' Hno Hstar. inversion Hstar; subst; [reflexivity|].
  exfalso. eapply Hno; eassumption.
Qed.

(** The faulting state itself is covered: its only transition is the
    error one, and that error is a genuine fault. *)
Lemma fault_no_unmodeled : forall ms model,
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineFault ->
  ~ reaches_unmodeled segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model Hlazy Hsvc Hfault (tr & c & Hstar & Hun).
  assert (Hno : forall evs c2, ~ sstep segs (mkCfg ms model) evs (SNext c2)).
  { intros evs c2 Hss. inversion Hss; subst; try congruence;
    match goal with H : mi_account_step segs ms model = _ |- _ =>
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hfault in H;
      discriminate
    end. }
  rewrite (star_stuck_refl _ tr c Hno Hstar) in Hun.
  destruct Hun as (_ & [(_ & Hum & _) | [(_ & Hum & _) | (x8 & Hsvc' & _)]]);
    cbn in *.
  - rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hfault in Hum.
    discriminate.
  - rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hfault in Hum.
    discriminate.
  - congruence.
Qed.

(** One ordinary instruction in front of a covered configuration. *)
Lemma instr_no_unmodeled : forall ms ms' model,
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  ~ reaches_unmodeled segs (mkCfg ms' model) ->
  ~ reaches_unmodeled segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hlazy Hsvc Hstep Hnext (tr & c & Hstar & Hun).
  inversion Hstar as [| c1 evs c2 tr2 c3 Hss Hrest]; subst.
  - destruct Hun as (_ & [(_ & Hum & _) | [(_ & Hum & _) | (x8 & Hsvc' & _)]]);
      cbn in *.
    + rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep in Hum.
      discriminate.
    + rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep in Hum.
      discriminate.
    + congruence.
  - destruct (sstep_instr_inv segs ms model ms' evs (SNext c2)
                Hlazy Hsvc Hstep Hss)
      as [_ Hc2].
    inversion Hc2; subst. apply Hnext. exists tr2, c. split; assumption.
Qed.

(** A deterministic instruction path ending in a genuine fault never
    reaches a configuration the model does not cover. *)
Lemma msteps_fault_no_unmodeled : forall ms ms' model,
  msteps segs ms ms' ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step segs ms' = MachineFault ->
  ~ reaches_unmodeled segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model Hm Hlazy Hsvc Hfault.
  destruct (m_halted model) as [code |] eqn:Hh.
  - (* a halted model takes no transition, and a halted configuration is
       not one the model declined *)
    intros (tr & c & Hstar & Hun).
    inversion Hstar as [| c1 evs c2 tr2 c3 Hss]; subst.
    + destruct Hun as (Hun & _). cbn in Hun. congruence.
    + pose proof (sstep_from_running segs _ _ _ Hss) as Hrun. cbn in Hrun. congruence.
  - apply coexec_covered. eapply msteps_illegal_covered; eassumption.
Qed.

End NoUnmodeledWithSegs.

(* ================================================================= *)
(* Equivalence-level escape                                          *)
(* ================================================================= *)

(** The omni escape, per run: the source's judgment at any budget ... *)
Lemma err_escape_omni_run :
  forall segs pc ph sp brk0 mb rnd lim inp ms',
  msteps (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step (run_segments segs inp sp mb) ms' = MachineFault ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp errors.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp ms' Hm Hsvc Hill.
  cbn [omni_run]. unfold init_config.
  eapply msteps_illegal_errors; [reflexivity | reflexivity | exact Hm | exact Hsvc | exact Hill].
Qed.

(** ... its coverage ... *)
Lemma err_escape_omni_covered :
  forall segs pc ph sp brk0 mb rnd lim inp ms',
  msteps (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step (run_segments segs inp sp mb) ms' = MachineFault ->
  omni_corun (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp
    (covered (run_segments segs inp sp mb)).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp ms' Hm Hsvc Hill.
  cbn [omni_corun]. unfold init_config.
  eapply msteps_illegal_covered; [reflexivity | reflexivity | exact Hm | exact Hsvc | exact Hill].
Qed.

(** ... [OmniEquivalence.omni_equiv] against ANY target run ... *)
Lemma err_escape_omni_equiv :
  forall segs pc ph sp brk0 mb rnd lim inp T limT et ms',
  msteps (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step (run_segments segs inp sp mb) ms' = MachineFault ->
  omni_equiv (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) T limT et inp.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp T limT et ms' Hm Hsvc Hill.
  left. eapply err_escape_omni_run; eassumption.
Qed.

(** ... and the packaged [OmniEquivalence.omni_strong_equiv]: a source
    that deterministically faults, against any target image and entry. *)
Lemma err_escape_omni_strong_equiv :
  forall segs pc ph sp brk0 mb rnd inp T et ms',
  msteps (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step (run_segments segs inp sp mb) ms' = MachineFault ->
  omni_strong_equiv (mkImage segs pc ph) T (mkEntry sp brk0 mb rnd) et inp.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd inp T et ms' Hm Hsvc Hill.
  split.
  - cbn [img_segments]. eapply err_escape_omni_covered; eassumption.
  - eapply err_escape_omni_equiv; eassumption.
Qed.

(** If the SOURCE deterministically runs into a faulting instruction,
    [equiv] holds against ANY target behavior (the escape in
    [Equivalence.equiv]): the target is freed entirely.  From the omni
    judgment through [OmniRun.bh_all_errors_iff]. *)
Lemma err_escape_equiv :
  forall segs pc ph sp brk0 mb rnd lim inp (target : behavior) ms',
  msteps (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step (run_segments segs inp sp mb) ms' = MachineFault ->
  Equivalence.equiv (run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp) target.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp target ms' Hm Hsvc Hill.
  left. apply bh_all_errors_iff. eapply err_escape_omni_run; eassumption.
Qed.

(** …and the same run is MODELED: it dies, but at a [MachineFault], with
    nothing but ordinary instructions before it.  This is what stops the
    escape from being a way to launder an unmodeled source through the
    theorem.  From the same omni judgment, through
    [OmniEquivalence.modeled_iff]. *)
Lemma err_escape_modeled :
  forall segs pc ph sp brk0 mb rnd lim inp ms',
  msteps (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step (run_segments segs inp sp mb) ms' = MachineFault ->
  Equivalence.modeled (run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp ms' Hm Hsvc Hill.
  apply modeled_iff. cbn [img_segments]. eapply err_escape_omni_covered; eassumption.
Qed.

(** The packaged escape: both clauses of [Equivalence.strong_equiv] for a
    source that deterministically faults, against ANY target. *)
Lemma err_escape_strong_equiv :
  forall segs pc ph sp brk0 mb rnd lim inp (target : behavior) ms',
  msteps (run_segments segs inp sp mb)
    (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) ms' ->
  ms_svc_pending ms' = None ->
  RiscvSemantics.step (run_segments segs inp sp mb) ms' = MachineFault ->
  Equivalence.modeled (run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp)
  /\ Equivalence.equiv (run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp)
       target.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp target ms' Hm Hsvc Hill.
  split; [eapply err_escape_modeled | eapply err_escape_equiv]; eassumption.
Qed.
End WithFP1.
End ErrEscape.

Module FileSim.
(** * FileSim — union-of-resolutions glue for file-copying binaries.

    TRUST BOUNDARY: shared proof library, not the trusted specification.
    Image-INDEPENDENT.

    Conventions:

    - outcomes are [(word * Fs.Fs)] pairs (exit code is a [word]); the
      masked exit code is [bv_and (ms_gpr ms 0) (Z_to_bv 64 255)];
    - syscall numbers are Z-characterized: the pending number [x8] is
      quantified with [bv_unsigned x8 = 56/57/63/64%Z] (mirroring
      CatSim's [tw_write] / StreamSim's [read0_*]);
    - errnos are [Z] ([Te : Z -> _]); fds are [word]s bounded by
      [(bv_unsigned fd < 2^31)%Z]; open-flag arithmetic is [Z.ldiff]
      over [bv_unsigned];
    - the raw-ecall records carry the [ms_resv := None] field and a
      [bvmap 5 word] register file ([reg_get regs 10/11/12] are
      a0/a1/a2, [getr regs 17] is a7); post-syscall states collapse to
      [mkst ... (v_addi pc 4) ...];
    - file offsets/counts are [word]s bridged with [word_to_nat]; the
      read-effect return value is [len_word bs] and offsets advance by
      [bv] addition ([off + len_word bs], the Specs.v spelling).

    A binary whose only observables are its exit code and the FINAL FILE
    SYSTEM (no channel I/O at all: openat/close and file read/write emit
    no trace events) has as behavior a UNION over syscall resolutions of
    (exit code, final fs) outcomes.  This module provides:

    - [to_fout segs ms model U]: from machine state [ms] and model
      [model], the reachable set of (code, fs) outcomes is EXACTLY [U].
      Leaves are exit ecalls; interior nodes are event-free,
      never-halting, never-erroring syscalls branching over every
      admissible resolution ([tfo_sys]).
    - the trace characterization ([fout_obs_iff]): [obs_trace] is
      exactly the prefixes of [[ExitEv code fs]] for the outcomes in
      [U]; plus no-error ([fout_no_error_run]) and the
      [Equivalence.equiv]-level glue ([fout_strong_equiv]).
    - per-syscall decoding through the verified checker for the
      file-system surface: openat (O_RDONLY hit/miss and
      O_WRONLY|O_CREAT|O_TRUNC), file read, file write, close — as
      ergonomic [to_fout] nodes.
    - [read_cstr] bridges (path strings out of argv stack memory),
      fs/fd-table algebra, and [file_read]/[file_write] arithmetic for
      the copy-loop bookkeeping.
    - may-error reachability helpers ([msteps_spec_err_error],
      [reaches_error_star]) plus the stronger universal-error helper
      [msteps_spec_err_all_traces_error] for deterministic Unmodeled paths. *)

Import Stdlib.NArith.NArith Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.EquivalenceDefinition.OmniEquivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.OmniRun.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim. Import
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec. Import
  AsanTraceLemmas_Writes.CatSim. Import WalkBasicsAndTraceLemmas_SeqExec.CatExec TraceLemmas_Files.ErrEscape
  WalkBasicsAndTraceLemmas_SeqExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StreamExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StreamSim.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Sem.

Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Section WithFP1.
Context {fx : FPState}.

(* ========================================================================= *)
(* Model plumbing                                                            *)
(* ========================================================================= *)

Lemma with_fds_fs : forall f m, m_fs (with_fds f m) = m_fs m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_fds_halted : forall f m, m_halted (with_fds f m) = m_halted m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_fds_fds : forall f m, m_fds (with_fds f m) = f.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_fs_fs : forall f m, m_fs (with_fs f m) = f.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_fs_halted : forall f m, m_halted (with_fs f m) = m_halted m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma with_fs_fds : forall f m, m_fds (with_fs f m) = m_fds m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

(** The argument-register index lemmas [arg_reg_0/1/2] live in
    [Common.PropExec] (imported above), so they are shared across the sim and
    exec modules. *)

(** advance-past-svc of a ret-only effect at the raw ecall record. *)
Lemma adv_eff_ret : forall regs pc x8 mem rom r,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := Some x8;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |} (mkEffect r [] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) mem rom.
Proof using fx. ltac2:(PinC.pin_clear [@fx]).
  intros regs pc x8 mem rom r.
  unfold advance_past_svc, apply_effect, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros apply_writes apply_zeros].
  unfold mkst, regupd.
  rewrite b_npc4. reflexivity.
Qed.

(** Copy-in provenance does not change the machine-state transition. *)
Lemma adv_eff_ret_copyins : forall regs pc x8 mem rom r copyins,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := Some x8;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}
    (with_copyins copyins (mkEffect r [] [])))
  = mkst (regupd regs 10 r) (v_addi pc 4) mem rom.
Proof using fx. ltac2:(PinC.pin_clear [@fx]).
  intros regs pc x8 mem rom r copyins.
  unfold with_copyins.
  apply adv_eff_ret.
Qed.

(* ========================================================================= *)
(* sys_input projections                                                     *)
(* ========================================================================= *)

Lemma in_sysno_si : forall segs ms x8, in_sysno (sys_input segs ms x8) = x8.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma in_arg0_si : forall segs ms x8, in_arg (sys_input segs ms x8) 0 = ms_gpr ms 0.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma in_arg1_si : forall segs ms x8, in_arg (sys_input segs ms x8) 1 = ms_gpr ms 1.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma in_arg2_si : forall segs ms x8, in_arg (sys_input segs ms x8) 2 = ms_gpr ms 2.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma in_mem_si : forall segs ms x8, in_mem (sys_input segs ms x8) = ms_read_byte ms.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma in_wmem_si : forall segs ms x8,
  in_wmem (sys_input segs ms x8) = ms_writable_byte segs ms.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

(* ========================================================================= *)
(* fs algebra (fs_set / fs_lookup)                                           *)
(* ========================================================================= *)

Lemma path_eqb_neq : forall p q, p <> q -> path_eqb p q = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros p q Hne. destruct (path_eqb p q) eqn:E; [|reflexivity].
  apply path_eqb_eq in E. congruence.
Qed.

Lemma fs_lookup_set_eq : forall fs p d, fs_lookup (fs_set fs p d) p = Some d.
Proof using . ltac2:(PinC.pin_clear []).
  induction fs as [|[q dq] fs IH]; intros p d; cbn.
  - rewrite path_eqb_refl. reflexivity.
  - destruct (path_ltb p q); cbn.
    + rewrite path_eqb_refl. reflexivity.
    + destruct (path_eqb p q) eqn:E; cbn.
      * rewrite path_eqb_refl. reflexivity.
      * rewrite E. apply IH.
Qed.

Lemma fs_lookup_set_neq : forall fs p d q, q <> p ->
  fs_lookup (fs_set fs p d) q = fs_lookup fs q.
Proof using . ltac2:(PinC.pin_clear []).
  induction fs as [|[r dr] fs IH]; intros p d q Hne; cbn.
  - rewrite path_eqb_neq by exact Hne. reflexivity.
  - destruct (path_ltb p r); cbn.
    + rewrite path_eqb_neq by exact Hne. reflexivity.
    + destruct (path_eqb p r) eqn:E; cbn.
      * apply path_eqb_eq in E. subst r.
        rewrite path_eqb_neq by exact Hne. reflexivity.
      * destruct (path_eqb q r); [reflexivity | apply IH; exact Hne].
Qed.

Lemma path_ltb_irrefl : forall p, path_ltb p p = false.
Proof using . ltac2:(PinC.pin_clear []).
  induction p as [|a p IH]; cbn; [reflexivity|].
  unfold bv_ltu. rewrite Z.ltb_irrefl, bv_eqb_refl, IH. reflexivity.
Qed.

Lemma fs_set_set : forall fs p d d', fs_set (fs_set fs p d) p d' = fs_set fs p d'.
Proof using . ltac2:(PinC.pin_clear []).
  induction fs as [|[q dq] fs IH]; intros p d d'; cbn.
  - rewrite path_ltb_irrefl, path_eqb_refl. reflexivity.
  - destruct (path_ltb p q) eqn:EL; cbn.
    + rewrite path_ltb_irrefl, path_eqb_refl. reflexivity.
    + destruct (path_eqb p q) eqn:EE; cbn.
      * rewrite path_ltb_irrefl, path_eqb_refl. reflexivity.
      * rewrite EL, EE, IH. reflexivity.
Qed.

(* ========================================================================= *)
(* fd-table algebra                                                          *)
(* ========================================================================= *)

Lemma fd_lookup_cons_eq : forall fds fd e, fd_lookup ((fd, e) :: fds) fd = Some e.
Proof using . ltac2:(PinC.pin_clear []). intros. cbn. rewrite bv_eqb_refl. reflexivity. Qed.

Lemma fd_lookup_cons_neq : forall fds k e fd, k <> fd ->
  fd_lookup ((k, e) :: fds) fd = fd_lookup fds fd.
Proof using . ltac2:(PinC.pin_clear []).
  intros fds k e fd Hne. cbn.
  rewrite (bv_eqb_neq k fd Hne). reflexivity.
Qed.

Lemma fd_lookup_cons_None : forall fds k e fd,
  fd_lookup ((k, e) :: fds) fd = None -> k <> fd /\ fd_lookup fds fd = None.
Proof using . ltac2:(PinC.pin_clear []).
  intros fds k e fd H. cbn in H.
  destruct (bv_eqb k fd) eqn:E; [discriminate|].
  split; [|exact H].
  intros ->. rewrite bv_eqb_refl in E. discriminate.
Qed.

Lemma fd_filter_id : forall fds fd,
  fd_lookup fds fd = None ->
  List.filter (fun p => negb (bv_eqb (fst p) fd)) fds = fds.
Proof using . ltac2:(PinC.pin_clear []).
  induction fds as [|[k e] fds IH]; intros fd H; [reflexivity|].
  apply fd_lookup_cons_None in H. destruct H as [Hne H].
  cbn [List.filter fst]. rewrite (bv_eqb_neq k fd Hne). cbn [negb].
  rewrite IH by exact H. reflexivity.
Qed.

Lemma fd_insert_fresh : forall fds fd e,
  fd_lookup fds fd = None -> fd_insert fds fd e = (fd, e) :: fds.
Proof using . ltac2:(PinC.pin_clear []).
  intros fds fd e H. unfold fd_insert. rewrite fd_filter_id by exact H.
  reflexivity.
Qed.

Lemma fd_lookup_filter_neq : forall fds fd fd', fd' <> fd ->
  fd_lookup (List.filter (fun p => negb (bv_eqb (fst p) fd)) fds) fd' = fd_lookup fds fd'.
Proof using . ltac2:(PinC.pin_clear []).
  induction fds as [|[k e] fds IH]; intros fd fd' Hne; [reflexivity|].
  cbn [List.filter fst].
  destruct (bv_eqb k fd) eqn:Hk.
  - apply bv_eqb_eq in Hk. subst k.
    cbn [negb]. rewrite IH by exact Hne. cbn [fd_lookup].
    rewrite bv_eqb_neq by congruence. reflexivity.
  - cbn [negb fd_lookup]. destruct (bv_eqb k fd'); [reflexivity | apply IH; exact Hne].
Qed.

Lemma fd_lookup_insert_eq : forall fds fd e, fd_lookup (fd_insert fds fd e) fd = Some e.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold fd_insert. apply fd_lookup_cons_eq. Qed.

Lemma fd_lookup_insert_neq : forall fds fd e fd', fd' <> fd ->
  fd_lookup (fd_insert fds fd e) fd' = fd_lookup fds fd'.
Proof using . ltac2:(PinC.pin_clear []).
  intros fds fd e fd' Hne. unfold fd_insert.
  rewrite fd_lookup_cons_neq by congruence.
  apply fd_lookup_filter_neq. exact Hne.
Qed.

Lemma fd_lookup_remove_neq : forall fds fd fd', fd' <> fd ->
  fd_lookup (fd_remove fds fd) fd' = fd_lookup fds fd'.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold fd_remove. apply fd_lookup_filter_neq. assumption. Qed.

Lemma fd_lookup_some_none_neq : forall fds a b ea,
  fd_lookup fds a = Some ea -> fd_lookup fds b = None -> a <> b.
Proof using . ltac2:(PinC.pin_clear []). intros fds a b ea Ha Hb ->. congruence. Qed.

(** A concrete free fd after one open over the three standard channels
    (stdin/stdout/stderr already occupied). *)
Lemma free_fd_after_open : forall x y z fdin e,
  exists w, fd_lookup (fd_insert
      [(Z_to_bv 64 0, x); (Z_to_bv 64 1, y); (Z_to_bv 64 2, z)] fdin e) w = None
    /\ (bv_unsigned w < 2 ^ 31)%Z.
Proof using . ltac2:(PinC.pin_clear []).
  intros x y z fdin e.
  destruct (decide (fdin = Z_to_bv 64 3)) as [->|Hne].
  - exists (Z_to_bv 64 4). split.
    + rewrite fd_lookup_insert_neq
        by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
      reflexivity.
    + change (bv_unsigned (Z_to_bv 64 4)) with 4%Z. lia.
  - exists (Z_to_bv 64 3). split.
    + rewrite fd_lookup_insert_neq by congruence. reflexivity.
    + change (bv_unsigned (Z_to_bv 64 3)) with 3%Z. lia.
Qed.

Lemma filter_fd_cons_keep : forall {B} (fds : list (word * B)) k (e : B) fd,
  k <> fd ->
  List.filter (fun p => negb (bv_eqb (fst p) fd)) ((k, e) :: fds)
  = (k, e) :: List.filter (fun p => negb (bv_eqb (fst p) fd)) fds.
Proof using . ltac2:(PinC.pin_clear []).
  intros B fds k e fd Hne. cbn [List.filter fst].
  rewrite (bv_eqb_neq k fd Hne). reflexivity.
Qed.

Lemma filter_fd_cons_drop : forall {B} (fds : list (word * B)) fd (e : B),
  List.filter (fun p => negb (bv_eqb (fst p) fd)) ((fd, e) :: fds)
  = List.filter (fun p => negb (bv_eqb (fst p) fd)) fds.
Proof using . ltac2:(PinC.pin_clear []).
  intros B fds fd e. cbn [List.filter fst]. rewrite bv_eqb_refl. reflexivity.
Qed.

(* ========================================================================= *)
(* file_read / file_write arithmetic                                         *)
(* ========================================================================= *)

Lemma length_file_read : forall data off count,
  length (file_read data off count)
  = Nat.min (word_to_nat count) (length data - word_to_nat off)%nat.
Proof using . ltac2:(PinC.pin_clear []).
  intros data off count. rewrite file_read_unguarded.
  rewrite length_firstn, length_skipn. reflexivity.
Qed.

Lemma file_read_nil : forall data off count,
  (length data <= word_to_nat off)%nat -> file_read data off count = [].
Proof using . ltac2:(PinC.pin_clear []).
  intros data off count H. rewrite file_read_unguarded.
  rewrite skipn_all2 by exact H. apply firstn_nil.
Qed.

(** Appending write: writing at exactly the end of the file. *)
Lemma file_write_append : forall data off bs,
  word_to_nat off = length data -> file_write data off bs = data ++ bs.
Proof using . ltac2:(PinC.pin_clear []).
  intros data off bs Hoff. unfold file_write, file_extend.
  destruct bs as [|b bs]; [now rewrite app_nil_r|]. cbv zeta.
  rewrite Hoff, Nat.sub_diag. cbn [repeat]. rewrite app_nil_r.
  rewrite firstn_all.
  rewrite skipn_all2 by lia.
  rewrite app_nil_r. reflexivity.
Qed.

Lemma firstn_add {A} : forall (l : list A) n m,
  firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|x l IH]; intros n m.
  - rewrite !firstn_nil, skipn_nil, firstn_nil. reflexivity.
  - destruct n as [|n]; [reflexivity|].
    cbn [firstn skipn Nat.add app]. rewrite IH. reflexivity.
Qed.

(** One copy step: current content [firstn (word_to_nat off) data]
    extended by the chunk just read at [off].  The fd offset is a [word],
    and the equation is hypothesis-free. *)
Lemma copy_step : forall data (off count : word),
  firstn (word_to_nat off) data ++ file_read data off count
  = firstn (word_to_nat off
            + Nat.min (word_to_nat count) (length data - word_to_nat off)) data.
Proof using . ltac2:(PinC.pin_clear []).
  intros data off count. rewrite file_read_unguarded.
  rewrite firstn_add. f_equal.
  destruct (Nat.le_ge_cases (word_to_nat count)
              (length data - word_to_nat off)) as [H|H].
  - rewrite Nat.min_l by exact H. reflexivity.
  - rewrite Nat.min_r by exact H.
    rewrite firstn_all2 by (rewrite length_skipn; lia).
    rewrite firstn_all2 by (rewrite length_skipn; lia).
    reflexivity.
Qed.

(* ========================================================================= *)
(* read_cstr bridges (through the rdn merged view)                           *)
(* ========================================================================= *)

Lemma ms_read_byte_mrb : forall segs regs pc mem,
  ms_read_byte (mkst regs pc mem (seg_rom segs)) = mrb segs mem.
Proof using fx. ltac2:(PinC.pin_clear [@fx]). reflexivity. Qed.

Lemma ms_read_byte_rec_mrb : forall segs regs fr pc sv rv fc mem,
  ms_read_byte {| ms_regs := regs; ms_fregs := fr; ms_pc_val := pc; ms_svc_pending := sv;
                  ms_resv := rv; ms_fcsr := fc; ms_mem := mem; ms_rom := seg_rom segs |}
  = mrb segs mem.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

(** The first byte read by [rdn] is exactly the [mrb] value at [a]. *)
Lemma mrb_first : forall segs mem a n b rest,
  rdn segs mem a (S n) = Some (b :: rest) -> mrb segs mem a = Some b.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs mem a n b rest H. unfold mrb. cbn [rdn] in H.
  destruct (match mem a with Some b0 => Some b0 | None => seg_rom segs a end)
    as [b1|]; [|discriminate].
  destruct (rdn segs mem (a + 1) n) as [rest1|]; [|discriminate].
  injection H; intros; subst; congruence.
Qed.

(** The remaining bytes read by [rdn]. *)
Lemma rdn_tail : forall segs mem a n b rest,
  rdn segs mem a (S n) = Some (b :: rest) -> rdn segs mem (a + 1) n = Some rest.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs mem a n b rest H. cbn [rdn] in H.
  destruct (match mem a with Some b0 => Some b0 | None => seg_rom segs a end)
    as [b1|]; [|discriminate].
  destruct (rdn segs mem (a + 1) n) as [rest1|]; [|discriminate].
  injection H; intros; subst; reflexivity.
Qed.

(** THE [TASK_SIZE] PREMISE on the four lemmas below is needed.
    [State.read_cstr_aux] tests [State.access_okb a 1] at every byte it steps,
    and without the premise the lemmas are false exactly where a name's bytes
    sit at or above [TASK_SIZE] — a range [strncpy_from_user] refuses
    (lib/strncpy_from_user.c, [strncpy_from_user]: [max_addr = TASK_SIZE_MAX],
    -EFAULT at or past it; [State.read_cstr_aux] says
    the rest).  Each premise is the weakest that makes its lemma true:
    the last byte the walk steps — the NUL, or the last of [fuel]
    non-NUL bytes — lies below [TASK_SIZE].  Below [TASK_SIZE] the walk's
    [a + 1] does not wrap, so that one bound puts every stepped byte
    there; nothing is assumed about the rest of memory. *)
Lemma read_cstr_aux_of_rdn : forall segs str fuel mem a,
  (length str < fuel)%nat -> ~ In (Z_to_bv 8 0) str ->
  (bv_unsigned a + Z.of_nat (length str) < TASK_SIZE)%Z ->
  rdn segs mem a (length str + 1) = Some (str ++ [Z_to_bv 8 0]) ->
  read_cstr_aux (mrb segs mem) a fuel = CstrOk str.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs str; induction str as [|b str IH]; intros fuel mem a Hf Hnz Hlo Hr.
  - cbn [length] in *. destruct fuel as [|fuel]; [lia|].
    assert (Hb0 : mrb segs mem a = Some (Z_to_bv 8 0))
      by (apply (mrb_first segs mem a 0 (Z_to_bv 8 0) []); exact Hr).
    rewrite read_cstr_aux_accepted
      by (rewrite access_okb_one; apply Z.ltb_lt; lia).
    rewrite Hb0. reflexivity.
  - cbn [length] in *. destruct fuel as [|fuel]; [lia|].
    rewrite read_cstr_aux_accepted
      by (rewrite access_okb_one; apply Z.ltb_lt; lia).
    cbn [app] in Hr.
    assert (Hb : b <> Z_to_bv 8 0) by (intro; apply Hnz; left; auto).
    assert (Hfirst : mrb segs mem a = Some b)
      by (apply (mrb_first segs mem a (length str + 1) b (str ++ [Z_to_bv 8 0]));
          exact Hr).
    assert (Htail : rdn segs mem (a + 1) (length str + 1)
                    = Some (str ++ [Z_to_bv 8 0]))
      by (apply (rdn_tail segs mem a (length str + 1) b (str ++ [Z_to_bv 8 0]));
          exact Hr).
    assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z)
      by (apply bv_unsigned_succ_below_task_size; lia).
    rewrite Hfirst. rewrite (bv_eqb_neq b (Z_to_bv 8 0) Hb).
    rewrite (IH fuel mem (a + 1) ltac:(lia)
               ltac:(intro; apply Hnz; right; assumption) ltac:(lia) Htail).
    reflexivity.
Qed.

Lemma read_cstr_of_rdn : forall segs mem a str,
  (length str <= 4095)%nat -> ~ In (Z_to_bv 8 0) str ->
  (bv_unsigned a + Z.of_nat (length str) < TASK_SIZE)%Z ->
  rdn segs mem a (length str + 1) = Some (str ++ [Z_to_bv 8 0]) ->
  read_cstr (mrb segs mem) a = CstrOk str.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs mem a str Hlen Hnz Hlo Hr.
  unfold read_cstr. apply read_cstr_aux_of_rdn; [|exact Hnz|exact Hlo|exact Hr].
  change path_max with 4096%nat. lia.
Qed.

(** [fuel] readable non-NUL bytes: the scan runs out of bound, which is
    [CstrTooLong] — the -ENAMETOOLONG case, NOT a fault.  The bound
    premise is stated for [fuel <> 0] because at [fuel = 0] the walk
    steps no byte and the lemma holds wherever [a] is. *)
Lemma read_cstr_aux_toolong_of_rdn : forall segs fuel bs mem a,
  length bs = fuel -> ~ In (Z_to_bv 8 0) bs ->
  (fuel <> 0%nat -> (bv_unsigned a + Z.of_nat fuel <= TASK_SIZE)%Z) ->
  rdn segs mem a fuel = Some bs ->
  read_cstr_aux (mrb segs mem) a fuel = CstrTooLong.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs fuel; induction fuel as [|fuel IH]; intros bs mem a Hlen Hnz Hlo Hr;
    [reflexivity|].
  specialize (Hlo ltac:(lia)).
  destruct bs as [|b bs]; [cbn in Hlen; lia|].
  rewrite read_cstr_aux_accepted
    by (rewrite access_okb_one; apply Z.ltb_lt; lia).
  assert (Hb : b <> Z_to_bv 8 0) by (intro; apply Hnz; left; auto).
  assert (Hfirst : mrb segs mem a = Some b)
    by (apply (mrb_first segs mem a fuel b bs); exact Hr).
  assert (Htail : rdn segs mem (a + 1) fuel = Some bs)
    by (apply (rdn_tail segs mem a fuel b bs); exact Hr).
  assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z)
    by (apply bv_unsigned_succ_below_task_size; lia).
  rewrite Hfirst. rewrite (bv_eqb_neq b (Z_to_bv 8 0) Hb).
  rewrite (IH bs mem (a + 1) ltac:(cbn in Hlen; lia)
             ltac:(intro; apply Hnz; right; assumption)
             ltac:(intro; lia) Htail).
  reflexivity.
Qed.

Lemma read_cstr_toolong_of_rdn : forall segs mem a bs,
  length bs = 4096%nat -> ~ In (Z_to_bv 8 0) bs ->
  (bv_unsigned a + 4096 <= TASK_SIZE)%Z ->
  rdn segs mem a 4096%nat = Some bs ->
  read_cstr (mrb segs mem) a = CstrTooLong.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs mem a bs Hlen Hnz Hlo Hr.
  unfold read_cstr. change path_max with 4096%nat.
  eapply read_cstr_aux_toolong_of_rdn; [exact Hlen|exact Hnz| |exact Hr].
  intros _. change (Z.of_nat 4096) with 4096%Z. lia.
Qed.

(* ========================================================================= *)
(* argv strings as NUL-terminated byte runs and prefixes                     *)
(* ========================================================================= *)

Lemma read_argv_cstr_k :
  forall v segs inp mbase ph entry (sp brk : word) draw k,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (k < length (in_argv inp))%nat ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp) k)
      (length (nth k (in_argv inp) []) + 1)
  = Some (nth k (in_argv inp) [] ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros v segs inp mbase ph entry sp brk draw k Hlaunch Hk.
  pose proof (entry_stack_image_no_wrap v inp mbase ph entry sp brk draw Hlaunch)
    as Hnw.
  destruct (bsb_byte_k inp mbase ph entry sp draw k Hk) as [pre [post [E Hlen]]].
  pose proof (read_at_offset_image segs inp mbase ph entry sp draw
    pre (nth k (in_argv inp) [] ++ [Z_to_bv 8 0]) post
    (length (nth k (in_argv inp) []) + 1)) as H.
  rewrite Hlen in H.
  replace (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp)
             (in_execfn inp) k)
    with (sp + nat_to_word
                 (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top draw)
                    (in_argv inp) (in_envp inp) (in_execfn inp)
                  + total_arg_bytes_nat (firstn k (in_argv inp)))).
  2:{ rewrite (cat_argv_ptr_offset _ _ _ _ k Hk),
        (cat_string_base_offset v inp mbase sp brk draw Hlaunch).
      rewrite nat_to_word_add_merge. reflexivity. }
  apply H; [exact E | | exact Hnw].
  rewrite length_app. cbn [length]. lia.
Qed.

Lemma read_argv_prefix_k :
  forall v segs inp mbase ph entry (sp brk : word) draw k n,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (k < length (in_argv inp))%nat ->
  (n <= length (nth k (in_argv inp) []))%nat ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp) k) n
  = Some (firstn n (nth k (in_argv inp) [])).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros v segs inp mbase ph entry sp brk draw k n Hlaunch Hk Hn.
  pose proof (entry_stack_image_no_wrap v inp mbase ph entry sp brk draw Hlaunch)
    as Hnw.
  destruct (bsb_byte_k inp mbase ph entry sp draw k Hk) as [pre [post [E Hlen]]].
  pose proof (read_at_offset_image segs inp mbase ph entry sp draw
    pre (firstn n (nth k (in_argv inp) []))
    ((skipn n (nth k (in_argv inp) []) ++ [Z_to_bv 8 0]) ++ post) n) as H.
  rewrite Hlen in H.
  replace (cat_argv_ptr (ed_top draw) (in_argv inp) (in_envp inp)
             (in_execfn inp) k)
    with (sp + nat_to_word
                 (cat_string_off (kb_rseq (in_kernel inp)) sp (ed_top draw)
                    (in_argv inp) (in_envp inp) (in_execfn inp)
                  + total_arg_bytes_nat (firstn k (in_argv inp)))).
  2:{ rewrite (cat_argv_ptr_offset _ _ _ _ k Hk),
        (cat_string_base_offset v inp mbase sp brk draw Hlaunch).
      rewrite nat_to_word_add_merge. reflexivity. }
  apply H; [| |exact Hnw].
  - rewrite E. rewrite <- !app_assoc.
    rewrite (app_assoc (firstn n (nth k (in_argv inp) []))
               (skipn n (nth k (in_argv inp) []))).
    rewrite firstn_skipn. reflexivity.
  - apply firstn_length_le. exact Hn.
Qed.

(* ========================================================================= *)
(* to_fout: the exact (exit code, final fs) outcome set                      *)
(* ========================================================================= *)

Definition fout_trace (o : word * Fs.Fs) : list event := [ExitEv (fst o) (snd o)].

Section WithSegs.
Variable segs : list Segment.

Inductive to_fout : machine_state -> Model -> ((word * Fs.Fs) -> Prop) -> Prop :=
| tfo_exit : forall ms model x8 (U : (word * Fs.Fs) -> Prop),
    ms_svc_pending ms = Some x8 ->
    is_exit_no x8 ->
    (forall o, U o <-> o = (bv_and (ms_gpr ms 0) (Z_to_bv 64 255), m_fs model)) ->
    to_fout ms model U
| tfo_step : forall ms ms' model U,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_fout ms' model U ->
    to_fout ms model U
| tfo_sys : forall ms model x8
    (T : SyscallEffect -> Model -> (word * Fs.Fs) -> Prop)
    (U : (word * Fs.Fs) -> Prop),
    ms_svc_pending ms = Some x8 ->
    ~ syscall_spec (sys_input segs ms x8) model Unmodeled ->
    (exists eff model' evs,
        syscall_spec (sys_input segs ms x8) model (Ok eff model' evs)) ->
    (forall eff model' evs,
        syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
        evs = [] /\ m_halted model' = None /\ m_vm_lazy model' = []) ->
    (forall eff model' evs,
        syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
        to_fout (advance_past_svc (apply_effect ms eff)) model' (T eff model')) ->
    (forall o, U o <->
       (exists eff model' evs,
          syscall_spec (sys_input segs ms x8) model (Ok eff model' evs)
          /\ T eff model' o)) ->
    to_fout ms model U.

(** Prepend a deterministic instruction run. *)
Lemma tfo_msteps : forall ms ms' model U,
  msteps segs ms ms' -> to_fout ms' model U -> to_fout ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model U H; induction H; [auto|].
  intro Ht. eapply tfo_step; eauto.
Qed.

(** Rewire the outcome set along an extensional equivalence. *)
Lemma tfo_equiv : forall ms model U V,
  to_fout ms model U ->
  (forall o, V o <-> U o) ->
  to_fout ms model V.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U V Hto; revert V.
  induction Hto as
    [ ms model x8 U Hsvc Hx8 HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hne Hrec Hshape Hcont IH HU ];
    intros V HV.
  - apply (tfo_exit ms model x8); [exact Hsvc | exact Hx8 |].
    intro o. rewrite (HV o). apply HU.
  - eapply tfo_step; [exact Hsvc | exact Hstep | apply IH; exact HV].
  - apply (tfo_sys ms model x8 T V);
      [exact Hsvc | exact Hne | exact Hrec | exact Hshape | exact Hcont |].
    intro o. rewrite (HV o). apply HU.
Qed.

(** Every [to_fout] outcome set is inhabited. *)
Lemma to_fout_nonempty : forall ms model U,
  to_fout ms model U -> exists o, U o.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto.
  induction Hto as
    [ ms model x8 U Hsvc Hx8 HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hne Hrec Hshape Hcont IH HU ].
  - exists (bv_and (ms_gpr ms 0) (Z_to_bv 64 255), m_fs model).
    apply HU. reflexivity.
  - exact IH.
  - destruct Hrec as (eff & model' & evs & Hspec).
    destruct (IH eff model' evs Hspec) as [o Ho].
    exists o. apply HU. exists eff, model', evs. auto.
Qed.

(** One-step inversion at a [tfo_sys] ecall. *)
Lemma sstep_fsys_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled ->
  (forall eff model' evs',
      syscall_spec (sys_input segs ms x8) model (Ok eff model' evs') ->
      evs' = [] /\ m_halted model' = None /\ m_vm_lazy model' = []) ->
  sstep segs (mkCfg ms model) evs st ->
  exists eff model',
    syscall_spec (sys_input segs ms x8) model (Ok eff model' []) /\
    evs = [] /\
    st = SNext (mkCfg (advance_past_svc (apply_effect ms eff)) model').
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 evs st Hh Hlazy Hsvc Hne Hshape Hss.
  inversion Hss; subst; try congruence.
  - (* sstep_syscall *)
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0) |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (Hshape eff model' evs0 H3) as (He & _ & Hlazy');
      subst evs0;
      match goal with
      | Hmat : materialize_model_accesses model' _ = Some ?model'' |- _ =>
          rewrite (materialize_model_accesses_no_lazy model' _ Hlazy') in Hmat;
          inversion Hmat; subst model''
      end;
      exists eff, model'; auto
    end.
  - (* sstep_syscall_materialization_fault *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (Hshape eff model' evs0 H3) as (_ & _ & Hlazy');
      rewrite (materialize_model_accesses_no_lazy model' _ Hlazy') in Hmat;
      discriminate
    end.
  - (* sstep_exit: excluded by the never-halts shape *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (Hshape eff model' evs0 H3) as (_ & Hm & _);
      congruence
    end.
  - (* sstep_killed: the same shape excludes it, through
       [State.m_killed_of_m_halted_none] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (Hshape eff model' evs0 H3) as (_ & Hm & _);
      assert (Hhn : m_halted model' = None) by congruence;
      rewrite (m_killed_of_m_halted_none _ Hhn) in H6; discriminate
    end.
Qed.

(* ------------------------------------------------------------------------- *)
(* Trace characterization.                                                    *)
(* ------------------------------------------------------------------------- *)

(** The omni reading of a file-copying run: every execution halts with
    one of the outcomes, having emitted exactly its exit event.  One
    induction over [to_fout]; at a syscall node the successors are
    exactly the admissible resolutions ([sstep_fsys_inv]), each covered
    by the induction hypothesis at its post-model. *)
Definition fout_post (U : (word * Fs.Fs) -> Prop) : post :=
  fun tr o => exists out, U out /\ tr = fout_trace out /\ exits_with (fst out) tr o.

Lemma to_fout_exec : forall ms model U,
  to_fout ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  OmniRun.exec segs (mkCfg ms model) (fout_post U).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto.
  induction Hto as
    [ ms model x8 U Hsvc Hx8 HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hne Hrec Hshape Hcont IH HU ];
    intros Hh Hlazy.
  - (* tfo_exit *)
    apply (exec_step_only segs _ _
             [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)]
             (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))).
    + replace [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)]
        with ([] ++ [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
                       (m_fs (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))])
        by (cbn; reflexivity).
      apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
               (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model) []
               (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))).
      * exact Hh.
      * exact Hsvc.
      * apply (exit_dispatch_ok (sys_input segs ms x8) model).
        rewrite in_sysno_si. exact Hx8.
      * cbn. reflexivity.
      * apply m_killed_with_halted.
    + intros evs st Hss. exact (sstep_exit_inv segs ms model x8 evs st Hh Hsvc Hx8 Hss).
    + apply exec_halt.
      * cbn. rewrite m_halted_with_halted. discriminate.
      * unfold fout_post. cbn beta.
        exists (bv_and (ms_gpr ms 0) (Z_to_bv 64 255), m_fs model).
        split; [apply HU; reflexivity |].
        split; [unfold fout_trace; cbn [fst snd app]; reflexivity |].
        cbn [exits_with cfg_model fst]. split;
          [ rewrite m_halted_with_halted; reflexivity
          | apply m_killed_with_halted ].
  - (* tfo_step *)
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hh Hlazy) |]. intros tr o H. cbn [app]. exact H.
  - (* tfo_sys: every admissible resolution is a successor *)
    apply exec_step; [exact Hh | | |].
    + destruct Hrec as (eff & model' & evs & Hspec).
      destruct (Hshape eff model' evs Hspec) as (-> & Hh' & Hlazy').
      eexists; eexists.
      apply (sstep_syscall segs ms model x8 eff model' model' []); try assumption.
      rewrite (materialize_model_accesses_no_lazy model' _ Hlazy'). reflexivity.
    + intros evs Hss.
      destruct (sstep_fsys_inv ms model x8 evs SError Hh Hlazy Hsvc Hne Hshape Hss)
        as (eff & model' & _ & _ & Habs). discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_fsys_inv ms model x8 evs (SNext c') Hh Hlazy Hsvc Hne Hshape Hss)
        as (eff & model' & Hspec & -> & Hc'). injection Hc' as ->.
      destruct (Hshape eff model' [] Hspec) as (_ & Hh' & Hlazy').
      eapply exec_conseq; [exact (IH eff model' [] Hspec Hh' Hlazy') |].
      intros tr o (out & Hout & Heq & Hx). exists out.
      split; [apply HU; exists eff, model', []; split; [exact Hspec | exact Hout] |].
      split; [cbn [app]; exact Heq | exact Hx].
Qed.

Lemma to_fout_star_only : forall ms model U,
  to_fout ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  forall tr c, star segs (mkCfg ms model) tr c ->
    exists o, U o /\ is_prefix tr (fout_trace o).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto Hh Hlazy tr c Hstar.
  destruct (exec_realizes _ _ _ (exec_star _ _ _ _ _ (to_fout_exec ms model U Hto Hh Hlazy) Hstar))
    as (tr' & o & _ & (out & Hout & Heq & _)).
  exists out. split; [exact Hout |]. rewrite <- Heq. apply is_prefix_app.
Qed.

Lemma to_fout_star_admits : forall ms model U,
  to_fout ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  forall o, U o ->
    exists c, star segs (mkCfg ms model) (fout_trace o) c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto.
  induction Hto as
    [ ms model x8 U Hsvc Hx8 HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hne Hrec Hshape Hcont IH HU ];
    intros Hh Hlazy o Ho.
  - (* tfo_exit *)
    apply HU in Ho. subst o. unfold fout_trace; cbn [fst snd].
    exists (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model)).
    apply star_one.
    replace [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)]
      with ([] ++ [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
                     (m_fs (with_halted
                              (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))])
      by (cbn; reflexivity).
    apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
             (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model) []
             (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))).
    + exact Hh.
    + exact Hsvc.
    + apply (exit_dispatch_ok (sys_input segs ms x8) model).
      rewrite in_sysno_si. exact Hx8.
    + cbn. reflexivity.
    + apply m_killed_with_halted.
  - (* tfo_step *)
    destruct (IH Hh Hlazy o Ho) as [c Hstar].
    exists c.
    replace (fout_trace o) with ([] ++ fout_trace o) by reflexivity.
    eapply star_step; [|exact Hstar].
    apply (sstep_instr segs ms model ms' model); try assumption.
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  - (* tfo_sys *)
    apply HU in Ho.
    destruct Ho as (eff & model' & evs & Hspec & Ht).
    destruct (Hshape eff model' evs Hspec) as (He & Hh' & Hlazy'). subst evs.
    destruct (IH eff model' [] Hspec Hh' Hlazy' o Ht) as [c Hstar].
    exists c.
    replace (fout_trace o) with ([] ++ fout_trace o) by reflexivity.
    eapply star_step; [|exact Hstar].
    apply (sstep_syscall segs ms model x8 eff model' model' []); try assumption.
    rewrite (materialize_model_accesses_no_lazy model' _ Hlazy'). reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* No-error characterization.                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma to_fout_progress : forall ms model U,
  to_fout ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  forall evs st, sstep segs (mkCfg ms model) evs st ->
  exists ms' model', st = SNext (mkCfg ms' model') /\
    (m_halted model' <> None \/
     (m_halted model' = None /\ m_vm_lazy model' = [] /\
      exists U', to_fout ms' model' U')).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto Hh Hlazy evs st Hss.
  revert evs st Hss.
  induction Hto as
    [ ms model x8 U Hsvc Hx8 HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hne Hrec Hshape Hcont IH HU ];
    intros evs st Hss.
  - (* tfo_exit *)
    destruct (sstep_exit_inv segs ms model x8 evs st Hh Hsvc Hx8 Hss)
      as [_ Hst]. subst st.
    do 2 eexists. split; [reflexivity|]. left. cbn. discriminate.
  - (* tfo_step *)
    destruct (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss)
      as [_ Hst]. subst st.
    do 2 eexists. split; [reflexivity|]. right.
    repeat split; try assumption. exists U. exact Hto.
  - (* tfo_sys *)
    destruct (sstep_fsys_inv ms model x8 evs st Hh Hlazy Hsvc Hne Hshape Hss)
      as (eff & model' & Hspec & _ & Hst). subst st.
    destruct (Hshape eff model' [] Hspec) as (_ & Hh' & Hlazy').
    do 2 eexists. split; [reflexivity|]. right.
    repeat split; try assumption.
    exists (T eff model'). exact (Hcont eff model' [] Hspec).
Qed.

Definition fon_path (c : config) : Prop :=
  (m_halted (cfg_model c) = None
   /\ m_vm_lazy (cfg_model c) = []
   /\ exists U, to_fout (cfg_ms c) (cfg_model c) U)
  \/ m_halted (cfg_model c) <> None.

Lemma fon_path_step : forall c evs c',
  fon_path c -> sstep segs c evs (SNext c') -> fon_path c'.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros [ms model] evs [ms' model'] Hop Hss.
  unfold fon_path in *; cbn in Hop |- *.
  destruct Hop as [(Hh & Hlazy & U & Hto) | Hh].
  - destruct (to_fout_progress ms model U Hto Hh Hlazy evs _ Hss)
      as (ms'' & model'' & Hst & Hcase).
    inversion Hst; subst.
    destruct Hcase as [Hhz | (Hhz & Hlazy' & U' & Hto')].
    + right. exact Hhz.
    + left. repeat split; try assumption. exists U'; exact Hto'.
  - exfalso. inversion Hss; subst; cbn in Hh; congruence.
Qed.

Lemma fon_path_no_error : forall c evs, fon_path c -> ~ sstep segs c evs SError.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros [ms model] evs Hop Hss.
  unfold fon_path in Hop; cbn in Hop.
  destruct Hop as [(Hh & Hlazy & U & Hto) | Hh].
  - destruct (to_fout_progress ms model U Hto Hh Hlazy evs _ Hss)
      as (ms'' & model'' & Hst & _). discriminate.
  - inversion Hss; subst; cbn in Hh; congruence.
Qed.

Lemma star_fon_path : forall c tr c',
  fon_path c -> star segs c tr c' -> fon_path c'.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). exact (star_inv segs fon_path fon_path_step). Qed.

Lemma to_fout_no_error : forall ms model U,
  to_fout ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ~ reaches_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model U Hto Hh Hlazy. apply exec_no_error.
  eapply exec_conseq; [exact (to_fout_exec ms model U Hto Hh Hlazy) |].
  intros tr o (out & _ & _ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(* ------------------------------------------------------------------------- *)
(* Escape plumbing: reach a syscall-Unmodeled through a star with silent syscalls.  *)
(* ------------------------------------------------------------------------- *)

Lemma star_syscall_nil : forall ms model x8 eff model',
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' []) ->
  m_halted model' = None ->
  m_vm_lazy model' = [] ->
  star segs (mkCfg ms model) []
       (mkCfg (advance_past_svc (apply_effect ms eff)) model').
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 eff model' Hh Hsvc Hspec Hh' Hlazy.
  apply star_one.
  apply (sstep_syscall segs ms model x8 eff model' model' []); try assumption.
  rewrite (materialize_model_accesses_no_lazy model' _ Hlazy). reflexivity.
Qed.

Lemma reaches_error_star : forall c tr c',
  star segs c tr c' -> reaches_error segs c' -> reaches_error segs c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c tr c' Hstar (tr2 & c2 & evs & Hstar2 & Hss).
  exists (tr ++ tr2), c2, evs. split; [eapply star_trans; eauto | exact Hss].
Qed.

Lemma spec_err_error : forall ms model x8,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  syscall_spec (sys_input segs ms x8) model Unmodeled ->
  reaches_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 Hh Hsvc Hspec.
  exists [], (mkCfg ms model), []. split; [apply star_refl|].
  eapply sstep_syscall_unmodeled; eassumption.
Qed.

Lemma msteps_spec_err_error : forall ms ms' model x8,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = Some x8 ->
  syscall_spec (sys_input segs ms' x8) model Unmodeled ->
  reaches_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model x8 Hh Hlazy Hm Hsvc Hspec.
  eapply reaches_error_star.
  - apply msteps_star_nil; eassumption.
  - eapply spec_err_error; eassumption.
Qed.

(** A syscall configuration whose relational spec is [Unmodeled] has no
    successful successor.  Completeness of the executable checker makes
    that exclusion explicit: [CheckUnmodeled] for every proposed effect cannot
    simultaneously be [CheckOk]. *)
Lemma spec_err_all_traces_error : forall ms model x8,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  syscall_spec (sys_input segs ms x8) model Unmodeled ->
  all_traces_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 Hh Hsvc Hspec.
  assert (Hno_ok : forall eff model' events,
      ~ syscall_spec (sys_input segs ms x8) model
          (Ok eff model' events)).
  { intros eff model' events Hok.
    pose proof Hspec as Herr.
    apply (check_syscall_complete_unmodeled _ _ eff) in Herr.
    apply check_syscall_complete_ok in Hok.
    rewrite Herr in Hok. discriminate Hok. }
  constructor.
  - exists [], SError. eapply sstep_syscall_unmodeled; eassumption.
  - intros evs c' Hnext. inversion Hnext; subst; try congruence.
    all: exfalso;
      match goal with
      | Hno : forall (eff0 : SyscallEffect) (model0 : Model)
                       (events0 : list event),
          ~ syscall_spec (sys_input ?segs0 ?ms0 ?expected) ?m0
              (Ok eff0 model0 events0),
        Hexpected : ms_svc_pending ?ms0 = Some ?expected,
        Hactual : ms_svc_pending ?ms0 = Some ?actual,
        Hok : syscall_spec (sys_input ?segs0 ?ms0 ?actual) ?m0
                (Ok ?eff ?model' ?events) |- _ =>
          assert (actual = expected) by congruence; subst actual;
          exact (Hno eff model' events Hok)
      end.
Qed.

(** Deterministic ordinary instructions followed by a syscall-spec Unmodeled
    prove the universal source escape, not merely existential
    reachability. *)
Lemma msteps_spec_err_all_traces_error : forall ms ms' model x8,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  ms_svc_pending ms' = Some x8 ->
  syscall_spec (sys_input segs ms' x8) model Unmodeled ->
  all_traces_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model x8 Hh Hlazy Hm Hsvc Hspec.
  eapply msteps_all_traces_error; [exact Hh | exact Hlazy | exact Hm |].
  eapply spec_err_all_traces_error; eassumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* Ergonomic nodes.                                                           *)
(* ------------------------------------------------------------------------- *)

(** Exit leaf with a small literal code. *)
Lemma tfo_exit_code : forall ms model x8 code,
  ms_svc_pending ms = Some x8 ->
  is_exit_no x8 ->
  ms_gpr ms 0 = code ->
  bv_and code (Z_to_bv 64 255) = code ->
  to_fout ms model (fun o => o = (code, m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 code Hsvc Hx8 Hg Hland.
  apply (tfo_exit ms model x8); [exact Hsvc | exact Hx8 |].
  intro o. rewrite Hg, Hland. tauto.
Qed.

(** A syscall with a UNIQUE admissible outcome (file read/write, close,
    open-ENOENT): sequential composition. *)
Lemma tfo_sys_det : forall ms model x8 eff model' U,
  ms_svc_pending ms = Some x8 ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' []) ->
  (forall eff2 m2 evs2,
      syscall_spec (sys_input segs ms x8) model (Ok eff2 m2 evs2) ->
      eff2 = eff /\ m2 = model' /\ evs2 = []) ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled ->
  m_halted model' = None ->
  m_vm_lazy model' = [] ->
  to_fout (advance_past_svc (apply_effect ms eff)) model' U ->
  to_fout ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 eff model' U Hsvc Hok Huniq Hne Hh' Hlazy' Hcont.
  apply (tfo_sys ms model x8 (fun _ _ => U) U); [exact Hsvc | exact Hne | | | |].
  - exists eff, model', []. exact Hok.
  - intros eff2 m2 evs2 Hs.
    destruct (Huniq eff2 m2 evs2 Hs) as (_ & -> & ->).
    repeat split; assumption.
  - intros eff2 m2 evs2 Hs.
    destruct (Huniq eff2 m2 evs2 Hs) as (-> & -> & _). exact Hcont.
  - intro o. split.
    + intro Ho. exists eff, model', []. auto.
    + intros (e2 & m2 & ev2 & _ & Ht). exact Ht.
Qed.

End WithSegs.

(* ========================================================================= *)
(* Syscall decoding through the verified checker                             *)
(* ========================================================================= *)

(* ----- dispatch (Z-characterized syscall numbers) ----- *)

Lemma check_syscall_56 : forall segs ms x8 eff m,
  bv_unsigned x8 = 56%Z ->
  check_syscall (sys_input segs ms x8) eff m
  = check_openat (sys_input segs ms x8) (fd32 (ms_gpr ms 0)) (ms_gpr ms 1)
                 (ms_gpr ms 2) eff m.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 eff m Hno.
  unfold check_syscall. rewrite in_sysno_si, Hno. reflexivity.
Qed.

Lemma check_syscall_57 : forall segs ms x8 eff m,
  bv_unsigned x8 = 57%Z ->
  check_syscall (sys_input segs ms x8) eff m
  = check_close (fd32 (ms_gpr ms 0)) eff m.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 eff m Hno.
  unfold check_syscall. rewrite in_sysno_si, Hno. reflexivity.
Qed.

Lemma check_syscall_63 : forall segs ms x8 eff m,
  bv_unsigned x8 = 63%Z ->
  check_syscall (sys_input segs ms x8) eff m
  = check_read (sys_input segs ms x8) (fd32 (ms_gpr ms 0)) (ms_gpr ms 1)
               (ms_gpr ms 2) eff m.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 eff m Hno.
  unfold check_syscall. rewrite in_sysno_si, Hno. reflexivity.
Qed.

Lemma check_syscall_64 : forall segs ms x8 eff m,
  bv_unsigned x8 = 64%Z ->
  check_syscall (sys_input segs ms x8) eff m
  = check_write (sys_input segs ms x8) (fd32 (ms_gpr ms 0)) (ms_gpr ms 1)
                (ms_gpr ms 2) eff m.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 eff m Hno.
  unfold check_syscall. rewrite in_sysno_si, Hno. reflexivity.
Qed.

(* ----- open-result algebra ----- *)

(** An in-range fd is never an error-encoded return. *)
Lemma fd_not_error : forall fd : word,
  (bv_unsigned fd < 2 ^ 31)%Z -> addr_is_error_b fd = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros fd H. unfold addr_is_error_b, two_pow_64. apply Z.ltb_ge. lia.
Qed.

(** Recover the errno from an errno-encoded return value. *)
Lemma errno_ret_recover : forall e,
  (1 <= e)%Z -> (e <= 4095)%Z ->
  (two_pow_64 - bv_unsigned (errno_ret e))%Z = e.
Proof using . ltac2:(PinC.pin_clear []).
  intros e H1 H2. rewrite (errno_ret_unsigned e H1 H2). lia.
Qed.

(** Membership and range facts for openat's injectable errno set. *)
Lemma ENOMEM_in_openat_errnos : In ENOMEM openat_errnos.
Proof using . ltac2:(PinC.pin_clear []). left. reflexivity. Qed.

Lemma openat_errno_range : forall e,
  In e openat_errnos -> (1 <= e)%Z /\ (e <= 4095)%Z.
Proof using . ltac2:(PinC.pin_clear []). intros e HIn. exact (errnos_ok_range openat_errnos e eq_refl HIn). Qed.

Lemma check_open_result_never_unmodeled : forall eff m mk,
  check_open_result eff m mk <> CheckUnmodeled.
Proof using . ltac2:(PinC.pin_clear []).
  intros [ret ws zs us cs copyins] m mk.
  unfold check_open_result, check_new_fd_result.
  destruct ws as [|? ?]; destruct zs as [|? ?]; destruct us as [|? ?];
    destruct cs as [|? ?];
    destruct copyins as [|? ?];
    try discriminate.
  destruct (errno_ret_in openat_errnos ret); [discriminate|].
  destruct (fd_lookup (m_fds m) ret); [discriminate|].
  destruct (bv_eqb ret (alloc_fd (m_fds m))); discriminate.
Qed.

Lemma check_open_result_ok_iff : forall eff m (mk : word -> Model) m' evs,
  check_open_result eff m mk = CheckOk m' evs <->
  ((exists e, In e openat_errnos /\ eff = mkEffect (errno_ret e) [] []
              /\ m' = m /\ evs = [])
   \/ (exists fd, fd_lookup (m_fds m) fd = None /\ fd = alloc_fd (m_fds m)
                  /\ eff = mkEffect fd [] [] /\ m' = mk fd /\ evs = [])).
Proof using . ltac2:(PinC.pin_clear []).
  intros [ret ws zs us cs copyins] m mk m' evs.
  unfold check_open_result, check_new_fd_result. split.
  - intro H.
    destruct ws as [|? ?]; [|discriminate].
    destruct zs as [|? ?]; [|discriminate].
    destruct us as [|? ?]; [|discriminate].
    destruct cs as [|? ?]; [|discriminate].
    destruct copyins as [|? ?]; [|discriminate].
    destruct (errno_ret_in openat_errnos ret) eqn:Herr; try rewrite Herr in H.
    + inversion H; subst.
      apply errno_ret_in_true in Herr. destruct Herr as (e & HIn & ->).
      left. exists e. auto.
    + destruct (fd_lookup (m_fds m) ret) eqn:Hlk; try rewrite Hlk in H;
        [discriminate|].
      destruct (bv_eqb ret (alloc_fd (m_fds m))) eqn:Heq; try rewrite Heq in H;
        [|discriminate].
      inversion H; subst.
      right. exists ret. apply bv_eqb_eq in Heq. auto.
  - intros [ (e & HIn & Heff & -> & ->)
           | (fd & Hlk & Heq & Heff & -> & ->) ].
    + inversion Heff; subst.
      rewrite (errno_ret_in_intro _ e HIn). reflexivity.
    + inversion Heff; subst.
      rewrite errno_ret_in_alloc_fd by reflexivity.
      rewrite Hlk, bv_eqb_refl. reflexivity.
Qed.

Definition open_copyins (ms : machine_state) : list (word * nat) :=
  [(ms_gpr ms 1,
    cstr_access_len_aux (ms_read_byte ms) (ms_gpr ms 1) path_max)].

Definition check_open_result_copyins (reads : list (word * nat))
    (eff : SyscallEffect) (m : Model) (mk : word -> Model) : check_result :=
  check_copyins reads eff (check_open_result (clear_copyins eff) m mk).

Lemma effect_from_copyins_and_clear : forall eff reads core,
  eff_copyins eff = reads -> clear_copyins eff = core ->
  eff = with_copyins reads core.
Proof using . ltac2:(PinC.pin_clear []).
  intros [ret ws zs us cs copyins] reads core Hreads Hcore.
  cbn [eff_copyins] in Hreads. subst copyins.
  unfold clear_copyins, with_copyins in Hcore |- *.
  cbn [eff_ret eff_writes eff_zeros eff_unmaps eff_copies] in Hcore |- *.
  inversion Hcore. reflexivity.
Qed.

Lemma check_open_result_copyins_never_unmodeled : forall reads eff m mk,
  check_open_result_copyins reads eff m mk <> CheckUnmodeled.
Proof using . ltac2:(PinC.pin_clear []).
  intros reads eff m mk.
  unfold check_open_result_copyins, check_copyins.
  destruct (access_ranges_eqb (eff_copyins eff) reads);
    [apply check_open_result_never_unmodeled|discriminate].
Qed.

Lemma check_open_result_copyins_ok_iff :
  forall reads eff m (mk : word -> Model) m' evs,
  check_open_result_copyins reads eff m mk = CheckOk m' evs <->
  ((exists e, In e openat_errnos /\
      eff = with_copyins reads (mkEffect (errno_ret e) [] []) /\
      m' = m /\ evs = [])
   \/ (exists fd, fd_lookup (m_fds m) fd = None /\
      fd = alloc_fd (m_fds m) /\
      eff = with_copyins reads (mkEffect fd [] []) /\
      m' = mk fd /\ evs = [])).
Proof using . ltac2:(PinC.pin_clear []).
  intros reads eff m mk m' evs.
  unfold check_open_result_copyins, check_copyins.
  destruct (access_ranges_eqb (eff_copyins eff) reads) eqn:Hreads.
  - apply access_ranges_eqb_eq in Hreads.
    rewrite check_open_result_ok_iff. split.
    + intros [(e & HIn & Hcore & -> & ->)
             | (fd & Hlk & Heq & Hcore & -> & ->)].
      * left. exists e. repeat split; try assumption.
        eapply effect_from_copyins_and_clear; eassumption.
      * right. exists fd. repeat split; try assumption.
        eapply effect_from_copyins_and_clear; eassumption.
    + intros [(e & HIn & Heff & -> & ->)
             | (fd & Hlk & Heq & Heff & -> & ->)].
      * left. exists e. repeat split; try assumption.
        rewrite Heff. reflexivity.
      * right. exists fd. repeat split; try assumption.
        rewrite Heff. reflexivity.
  - split; [discriminate|].
    intros [(e & _ & Heff & _)
           | (fd & _ & _ & Heff & _)].
    all: rewrite Heff in Hreads; cbn [eff_copyins with_copyins] in Hreads;
      pose proof (proj2 (access_ranges_eqb_eq reads reads) eq_refl) as Htrue;
      congruence.
Qed.

Lemma check_copyins_after_ret_only : forall reads eff r m evs,
  Prelude.check_copyins_after reads eff
      (check_ret_only (clear_copyins eff) r m evs) =
  check_ret_only_copyins reads eff r m evs.
Proof using . ltac2:(PinC.pin_clear []).
  intros reads eff r m evs.
  unfold Prelude.check_copyins_after, check_ret_only_copyins.
  destruct (check_ret_only (clear_copyins eff) r m evs) eqn:Hresult.
  - reflexivity.
  - unfold check_copyins.
    destruct (access_ranges_eqb (eff_copyins eff) reads); reflexivity.
  - exfalso. now apply check_ret_only_no_unmodeled in Hresult.
Qed.

(** The two modeled open shapes reduce the checker to
    [check_open_result] with the respective success-model builder. *)
Lemma openat_rd_check : forall segs ms x8 model p d,
  bv_unsigned x8 = 56%Z ->
  ms_gpr ms 0 = AT_FDCWD ->
  read_cstr (ms_read_byte ms) (ms_gpr ms 1) = CstrOk p ->
  path_eqb p [] = false ->
  Z.ldiff (bv_unsigned (ms_gpr ms 2)) open_ignored_flags = 0%Z ->
  openat_plain_name p = true ->
  fs_lookup (m_fs model) p = Some d ->
  forall eff,
    check_syscall (sys_input segs ms x8) eff model
    = check_open_result_copyins (open_copyins ms) eff model
        (fun fd => with_fds (fd_insert (m_fds model) fd
                               (FdFile p (Z_to_bv 64 0))) model).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model p d Hno Hdirfd Hpath Hpe Hfl Hdot Hfs eff.
  pose proof (openat_plain_name_noslash _ Hdot) as Hunw.
  apply openat_plain_name_nodirref in Hdot.
  rewrite (check_syscall_56 segs ms x8 eff model Hno). unfold check_openat.
  rewrite (modeled_open_flags_rd _ Hfl). cbn [negb]. cbv beta iota.
  unfold Prelude.check_copyins_after, Open.check_openat_body.
  rewrite in_mem_si, Hpath. cbv beta iota zeta.
  rewrite Hpe. cbv beta iota.
  rewrite Hdirfd; norm_fd32; rewrite bv_eqb_refl. cbn [negb]. cbv beta iota.
  unfold Open.check_openat_resolved.
  rewrite Hunw. cbv beta iota.
  rewrite Hfl, Z.eqb_refl. cbv beta iota.
  unfold Open.check_openat_read.
  rewrite ?Hdot, ?Hfs.
  unfold check_open_result_copyins, open_copyins.
  destruct (check_open_result (clear_copyins eff) model
    (fun fd : word =>
       with_fds
         (fd_insert (m_fds model) fd (FdFile p (Z_to_bv 64 0))) model))
    eqn:Hresult.
  - reflexivity.
  - reflexivity.
  - exfalso. now apply check_open_result_never_unmodeled in Hresult.
Qed.

(** The write-create open of a plain name NOTHING LIVES UNDER: the
    branch set of a create.  The [fs_under] premise is the image-side
    half of what [openat_plain_name] says about the path: a plain name
    some key lives under is an implied directory, and the create arm
    answers it -EISDIR instead ([openat_wr_isdir_check] below). *)
Lemma openat_wr_check : forall segs ms x8 model p,
  bv_unsigned x8 = 56%Z ->
  ms_gpr ms 0 = AT_FDCWD ->
  read_cstr (ms_read_byte ms) (ms_gpr ms 1) = CstrOk p ->
  path_eqb p [] = false ->
  Z.ldiff (bv_unsigned (ms_gpr ms 2)) open_ignored_flags = wr_create_flags ->
  openat_plain_name p = true ->
  fs_under (m_fs model) p = false ->
  forall eff,
    check_syscall (sys_input segs ms x8) eff model
    = check_open_result_copyins (open_copyins ms) eff model
        (fun fd => with_fds (fd_insert (m_fds model) fd
                               (FdFileW p (Z_to_bv 64 0)))
                     (with_fs (fs_set (m_fs model) p []) model)).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model p Hno Hdirfd Hpath Hpe Hfl Hdot Hun eff.
  pose proof (openat_plain_name_noslash _ Hdot) as Hunw.
  apply openat_plain_name_nodirref in Hdot.
  rewrite (check_syscall_56 segs ms x8 eff model Hno). unfold check_openat.
  rewrite (modeled_open_flags_wr _ Hfl). cbn [negb]. cbv beta iota.
  unfold Prelude.check_copyins_after, Open.check_openat_body.
  rewrite in_mem_si, Hpath. cbv beta iota zeta.
  rewrite Hpe. cbv beta iota.
  rewrite Hdirfd; norm_fd32; rewrite bv_eqb_refl. cbn [negb]. cbv beta iota.
  unfold Open.check_openat_resolved.
  rewrite Hunw. cbv beta iota.
  rewrite Hfl.
  change (wr_create_flags =? 0)%Z with false. cbv beta iota.
  rewrite Z.eqb_refl. cbv beta iota.
  unfold Open.check_openat_create, check_create_wronly.
  rewrite Hdot, Hun. rewrite orb_false_l. cbv beta iota.
  unfold check_open_result_copyins, open_copyins.
  destruct (check_open_result (clear_copyins eff) model
    (fun fd : word =>
       with_fds
         (fd_insert (m_fds model) fd (FdFileW p (Z_to_bv 64 0)))
         (with_fs (fs_set (m_fs model) p []) model)))
    eqn:Hresult.
  - reflexivity.
  - reflexivity.
  - exfalso. now apply check_open_result_never_unmodeled in Hresult.
Qed.

(** The write-create open of a plain name SOME KEY LIVES UNDER: the
    checker reduces to the deterministic -EISDIR return, and the model
    is untouched.  linux-process-semantics' [Open.openat_create_spec] carries
    the derivation ([do_open]'s [d_is_dir] on the positive dentry the lookup
    finds, fs/namei.c, Linux v6.18.46); this is the proof-side handle on it,
    the twin of [openat_wr_check] for the image the other cannot take. *)
Lemma openat_wr_isdir_check : forall segs ms x8 model p,
  bv_unsigned x8 = 56%Z ->
  ms_gpr ms 0 = AT_FDCWD ->
  read_cstr (ms_read_byte ms) (ms_gpr ms 1) = CstrOk p ->
  path_eqb p [] = false ->
  Z.ldiff (bv_unsigned (ms_gpr ms 2)) open_ignored_flags = wr_create_flags ->
  openat_plain_name p = true ->
  fs_under (m_fs model) p = true ->
  forall eff,
    check_syscall (sys_input segs ms x8) eff model
    = check_ret_only_copyins (open_copyins ms) eff
        (errno_ret EISDIR) model [].
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model p Hno Hdirfd Hpath Hpe Hfl Hdot Hun eff.
  pose proof (openat_plain_name_noslash _ Hdot) as Hunw.
  apply openat_plain_name_nodirref in Hdot.
  rewrite (check_syscall_56 segs ms x8 eff model Hno). unfold check_openat.
  rewrite (modeled_open_flags_wr _ Hfl). cbn [negb]. cbv beta iota.
  unfold Prelude.check_copyins_after, Open.check_openat_body.
  rewrite in_mem_si, Hpath. cbv beta iota zeta.
  rewrite Hpe. cbv beta iota.
  rewrite Hdirfd; norm_fd32; rewrite bv_eqb_refl. cbn [negb]. cbv beta iota.
  unfold Open.check_openat_resolved.
  rewrite Hunw. cbv beta iota.
  rewrite Hfl.
  change (wr_create_flags =? 0)%Z with false. cbv beta iota.
  rewrite Z.eqb_refl. cbv beta iota.
  unfold Open.check_openat_create.
  rewrite Hdot, Hun. rewrite orb_false_l. cbv beta iota.
  apply check_copyins_after_ret_only.
Qed.

(** An over-PATH_MAX path reduces the checker to the deterministic
    -ENAMETOOLONG return, with NO dirfd hypothesis: [openat_spec] fetches
    the pathname before it resolves the dirfd, exactly as Linux's
    [getname()] runs before [path_init]'s [fdget_raw].  The FLAG word is
    still required, because [build_open_flags()] runs BEFORE [getname()]:
    a combination the model does not interpret is declined before the
    pathname is ever looked at. *)
Lemma openat_toolong_check : forall segs ms x8 model,
  bv_unsigned x8 = 56%Z ->
  modeled_open_flags (ms_gpr ms 2) = true ->
  read_cstr (ms_read_byte ms) (ms_gpr ms 1) = CstrTooLong ->
  forall eff,
    check_syscall (sys_input segs ms x8) eff model
    = check_ret_only_copyins (open_copyins ms) eff
        (errno_ret ENAMETOOLONG) model [].
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms x8 model Hno Hfl Hpath eff.
  rewrite (check_syscall_56 segs ms x8 eff model Hno). unfold check_openat.
  rewrite Hfl. cbn [negb]. cbv beta iota.
  unfold Prelude.check_copyins_after, Open.check_openat_body.
  rewrite in_mem_si, Hpath.
  unfold check_ret_only_copyins, open_copyins.
  destruct (check_ret_only (clear_copyins eff) (errno_ret ENAMETOOLONG)
    model []) eqn:Hresult.
  - reflexivity.
  - unfold check_copyins.
    destruct (access_ranges_eqb (eff_copyins eff)
      [(ms_gpr ms 1,
        cstr_access_len_aux (ms_read_byte ms) (ms_gpr ms 1) path_max)]);
      reflexivity.
  - exfalso. now apply check_ret_only_no_unmodeled in Hresult.
Qed.

Section OpenNodes.
Variable segs : list Segment.

(** Core open node over an abstract success-model builder [mk].  Errnos
    are [Z] ([Te : Z -> _]); fds are [word]s below [2^31]. *)
Lemma tfo_open_core : forall ms model (mk : word -> Model) x8 reads
    (Te : Z -> (word * Fs.Fs) -> Prop) (Ts : word -> (word * Fs.Fs) -> Prop) U,
  ms_svc_pending ms = Some x8 ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  (forall eff, check_syscall (sys_input segs ms x8) eff model
               = check_open_result_copyins reads eff model mk) ->
  (forall fd, m_halted (mk fd) = None /\ m_vm_lazy (mk fd) = []) ->
  (forall e, In e openat_errnos ->
     to_fout segs (advance_past_svc
                     (apply_effect ms
                       (with_copyins reads (mkEffect (errno_ret e) [] []))))
             model (Te e)) ->
  (forall fd, fd_lookup (m_fds model) fd = None -> fd = alloc_fd (m_fds model) ->
     to_fout segs (advance_past_svc
                    (apply_effect ms (with_copyins reads (mkEffect fd [] []))))
             (mk fd) (Ts fd)) ->
  (forall o, U o <->
     ((exists e, In e openat_errnos /\ Te e o)
      \/ (exists fd, fd_lookup (m_fds model) fd = None
                     /\ fd = alloc_fd (m_fds model) /\ Ts fd o))) ->
  to_fout segs ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model mk x8 reads Te Ts U Hsvc Hh Hlazy Hchk Hmk Herr Hok HU.
  apply (tfo_sys segs ms model x8
    (fun eff model' =>
       if addr_is_error_b (eff_ret eff)
       then Te ((two_pow_64 - bv_unsigned (eff_ret eff))%Z)
       else Ts (eff_ret eff)) U); [exact Hsvc | | | | |].
  - (* no Unmodeled *)
    intro Hspec.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] []))
      in Hspec.
    rewrite Hchk in Hspec.
    exact (check_open_result_copyins_never_unmodeled _ _ _ _ Hspec).
  - (* receptive: ENOMEM *)
    exists (with_copyins reads (mkEffect (errno_ret ENOMEM) [] [])), model, [].
    apply check_syscall_ok_iff. rewrite Hchk.
    apply check_open_result_copyins_ok_iff. left. exists ENOMEM.
    repeat split; try reflexivity. apply ENOMEM_in_openat_errnos.
  - (* shape *)
    intros eff model' evs Hspec.
    apply check_syscall_ok_iff in Hspec. rewrite Hchk in Hspec.
    apply check_open_result_copyins_ok_iff in Hspec.
    destruct Hspec as [ (e & _ & -> & -> & ->)
                      | (fd & _ & _ & -> & -> & ->) ].
    + repeat split; assumption.
    + destruct (Hmk fd) as [Hhalt Hlazy']. repeat split; assumption.
  - (* continuations *)
    intros eff model' evs Hspec.
    apply check_syscall_ok_iff in Hspec. rewrite Hchk in Hspec.
    apply check_open_result_copyins_ok_iff in Hspec.
    destruct Hspec as [ (e & HIn & -> & -> & _)
                      | (fd & Hlk & Heq & -> & -> & _) ].
    + destruct (openat_errno_range e HIn) as [He1 He2].
      cbn [eff_ret with_copyins].
      rewrite (errno_ret_error_b e He1 He2).
      rewrite (errno_ret_recover e He1 He2).
      apply Herr; assumption.
    + cbn [eff_ret with_copyins].
      assert (Hne : addr_is_error_b fd = false)
        by (rewrite Heq; apply alloc_fd_not_error_b).
      rewrite Hne.
      apply Hok; assumption.
  - (* outcome set *)
    intro o. rewrite HU. split.
    + intros [ (e & HIn & Ht) | (fd & Hlk & Heq & Ht) ].
      * destruct (openat_errno_range e HIn) as [He1 He2].
        exists (with_copyins reads (mkEffect (errno_ret e) [] [])), model, [].
        split.
        { apply check_syscall_ok_iff. rewrite Hchk.
          apply check_open_result_copyins_ok_iff. left. exists e. auto. }
        { cbn [eff_ret with_copyins]. rewrite (errno_ret_error_b e He1 He2).
          rewrite (errno_ret_recover e He1 He2). exact Ht. }
      * exists (with_copyins reads (mkEffect fd [] [])), (mk fd), [].
        split.
        { apply check_syscall_ok_iff. rewrite Hchk.
          apply check_open_result_copyins_ok_iff. right. exists fd. auto. }
        { cbn [eff_ret with_copyins].
          assert (Hne : addr_is_error_b fd = false)
            by (rewrite Heq; apply alloc_fd_not_error_b).
          rewrite Hne. exact Ht. }
    + intros (eff & model' & evs & Hspec & Ht).
      apply check_syscall_ok_iff in Hspec. rewrite Hchk in Hspec.
      apply check_open_result_copyins_ok_iff in Hspec.
      destruct Hspec as [ (e & HIn & -> & -> & _)
                        | (fd & Hlk & Heq & -> & -> & _) ].
      * destruct (openat_errno_range e HIn) as [He1 He2].
        cbn [eff_ret with_copyins] in Ht.
        rewrite (errno_ret_error_b e He1 He2) in Ht.
        rewrite (errno_ret_recover e He1 He2) in Ht.
        left. exists e. auto.
      * cbn [eff_ret with_copyins] in Ht.
        assert (Hne : addr_is_error_b fd = false)
          by (rewrite Heq; apply alloc_fd_not_error_b).
        rewrite Hne in Ht.
        right. exists fd. auto.
Qed.

(** A concrete successful open resolution (used by the escape path). *)
Lemma open_ok_fd : forall ms model (mk : word -> Model) x8 reads fd,
  (forall eff, check_syscall (sys_input segs ms x8) eff model
               = check_open_result_copyins reads eff model mk) ->
  fd_lookup (m_fds model) fd = None -> fd = alloc_fd (m_fds model) ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (with_copyins reads (mkEffect fd [] [])) (mk fd) []).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model mk x8 reads fd Hchk Hlk Hlt.
  apply check_syscall_ok_iff. rewrite Hchk.
  apply check_open_result_copyins_ok_iff. right. exists fd. auto.
Qed.

(** An over-PATH_MAX pathname: deterministic -ENAMETOOLONG, whatever the
    dirfd is, for any flag word the model interprets.  The model says what
    Linux says. *)
Lemma tfo_openat_toolong : forall ms model x8 U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 56%Z ->
  modeled_open_flags (ms_gpr ms 2) = true ->
  read_cstr (ms_read_byte ms) (ms_gpr ms 1) = CstrTooLong ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs (advance_past_svc
                  (apply_effect ms
                    (with_copyins (open_copyins ms)
                      (mkEffect (errno_ret ENAMETOOLONG) [] []))))
          model U ->
  to_fout segs ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 U Hsvc Hno Hfl Hpath Hh Hlazy Hcont.
  pose proof (openat_toolong_check segs ms x8 model Hno Hfl Hpath) as Hchk.
  apply (tfo_sys_det segs ms model x8
           (with_copyins (open_copyins ms)
             (mkEffect (errno_ret ENAMETOOLONG) [] [])) model U);
    [exact Hsvc | | | | exact Hh | exact Hlazy | exact Hcont].
  - apply check_syscall_ok_iff. rewrite Hchk.
    apply check_ret_only_copyins_ok_iff. auto.
  - intros eff2 m2 evs2 Hs.
    apply check_syscall_ok_iff in Hs. rewrite Hchk in Hs.
    apply check_ret_only_copyins_ok_iff in Hs. exact Hs.
  - intro Hs.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] [])) in Hs.
    rewrite Hchk in Hs.
    exact (check_ret_only_copyins_no_unmodeled _ _ _ _ _ Hs).
Qed.

(** O_RDONLY open of an absent file: deterministic -ENOENT. *)
Lemma tfo_openat_enoent : forall ms model x8 p U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 56%Z ->
  ms_gpr ms 0 = AT_FDCWD ->
  read_cstr (ms_read_byte ms) (ms_gpr ms 1) = CstrOk p ->
  Z.ldiff (bv_unsigned (ms_gpr ms 2)) open_ignored_flags = 0%Z ->
  openat_plain_name p = true ->
  fs_lookup (m_fs model) p = None ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs (advance_past_svc
                  (apply_effect ms
                    (with_copyins (open_copyins ms)
                      (mkEffect (errno_ret ENOENT) [] []))))
          model U ->
  to_fout segs ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 p U Hsvc Hno Hdirfd Hpath Hfl Hdot Hfs Hh Hlazy Hcont.
  pose proof (openat_plain_name_noslash _ Hdot) as Hunw.
  apply openat_plain_name_nodirref in Hdot.
  assert (Hchk : forall eff, check_syscall (sys_input segs ms x8) eff model
                 = check_ret_only_copyins (open_copyins ms) eff
                     (errno_ret ENOENT) model []).
  { intro eff. rewrite (check_syscall_56 segs ms x8 eff model Hno).
    unfold check_openat.
    rewrite (modeled_open_flags_rd _ Hfl). cbn [negb]. cbv beta iota.
    unfold Prelude.check_copyins_after, Open.check_openat_body.
    rewrite in_mem_si, Hpath. cbv beta iota zeta.
    (* the empty path is -ENOENT by fiat, any other by the absent lookup *)
    destruct (path_eqb p []) eqn:Hpe; cbv beta iota.
    - apply check_copyins_after_ret_only.
    - rewrite Hdirfd; norm_fd32; rewrite bv_eqb_refl. cbn [negb]. cbv beta iota.
      unfold Open.check_openat_resolved.
      rewrite Hunw. cbv beta iota.
      rewrite Hfl, Z.eqb_refl. cbv beta iota.
      unfold Open.check_openat_read. rewrite Hdot, Hfs.
      apply check_copyins_after_ret_only. }
  apply (tfo_sys_det segs ms model x8
           (with_copyins (open_copyins ms) (mkEffect (errno_ret ENOENT) [] []))
           model U);
    [exact Hsvc | | | | exact Hh | exact Hlazy | exact Hcont].
  - apply check_syscall_ok_iff. rewrite Hchk.
    apply check_ret_only_copyins_ok_iff. auto.
  - intros eff2 m2 evs2 Hs.
    apply check_syscall_ok_iff in Hs. rewrite Hchk in Hs.
    apply check_ret_only_copyins_ok_iff in Hs. exact Hs.
  - intro Hs.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] [])) in Hs.
    rewrite Hchk in Hs.
    exact (check_ret_only_copyins_no_unmodeled _ _ _ _ _ Hs).
Qed.

(* ----- file read (63) ----- *)

Lemma tfo_read_file : forall ms model x8 p off data w U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 63%Z ->
  fd_lookup (m_fds model) (ms_gpr ms 0) = Some (FdFile p off) ->
  fd32 (ms_gpr ms 0) = ms_gpr ms 0 ->
  fs_lookup (m_fs model) p = Some data ->
  read_bytes_map (ms_writable_byte segs ms) (ms_gpr ms 1) (ms_gpr ms 2) = Some w ->
  (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z ->
  (0 < bv_unsigned (ms_gpr ms 2))%Z ->
  (* the range passes [access_ok]: [vfs_read] tests it before the file
     is consulted *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs
    (advance_past_svc (apply_effect ms
       (mkEffect (len_word (file_read data off (ms_gpr ms 2)))
                 (delivered_writes (ms_gpr ms 1)
                    (file_read data off (ms_gpr ms 2))) [])))
    (with_fds
       (fd_insert (m_fds model) (ms_gpr ms 0)
          (FdFile p (off + len_word (file_read data off (ms_gpr ms 2)))))
       model)
    U ->
  to_fout segs ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 p off data w U Hsvc Hno Hfd Hfd32 Hfs Hw Hcnt Hpos Haok Hh Hlazy Hcont.
  set (bs := file_read data off (ms_gpr ms 2)).
  assert (HL : (bv_unsigned (len_word (file_read data off (ms_gpr ms 2)))
                <= bv_unsigned (ms_gpr ms 2))%Z).
  { unfold len_word. rewrite Z_to_bv_unsigned, bv_wrap64_mod.
    pose proof (u64_range (ms_gpr ms 2)) as Hc.
    rewrite length_file_read, Nat2Z.inj_min.
    unfold word_to_nat.
    rewrite Z.mod_small; lia. }
  assert (Hchk : forall eff m' evs,
    check_syscall (sys_input segs ms x8) eff model = CheckOk m' evs <->
    (eff = mkEffect (len_word bs) (delivered_writes (ms_gpr ms 1) bs) []
     /\ m' = with_fds (fd_insert (m_fds model) (ms_gpr ms 0)
               (FdFile p (off + len_word bs))) model
     /\ evs = [])).
  { intros eff m' evs.
    rewrite (check_syscall_63 segs ms x8 eff model Hno). unfold check_read.
    rewrite Hfd32, Hfd. cbv beta iota.
    rewrite Haok. cbn [negb]. cbv beta iota.
    rewrite (rw_count_clamp_of_rw _ Hcnt), Z_to_bv_bv_unsigned.
    rewrite Hfs. cbv beta iota zeta.
    rewrite in_wmem_si.
    rewrite (read_bytes_map_prefix _ _ _ _ _ HL Hw). cbv beta iota.
    unfold bs.
    destruct (file_read data off (ms_gpr ms 2)) as [|b bsr].
    - (* zero-byte read (at or past end-of-file) *)
      cbv beta iota.
      rewrite check_ret_only_ok_iff. cbn [delivered_writes length].
      tauto.
    - destruct eff as [ret ws zs us cs copyins]. split.
      + intro H.
        destruct ws as [|[a bs'] [|? ?]]; try discriminate.
        destruct zs as [|? ?]; [|discriminate].
        destruct us as [|? ?]; [|discriminate].
        destruct cs as [|? ?]; [|discriminate].
        destruct copyins as [|? ?]; [|discriminate].
        destruct (bv_eqb a (ms_gpr ms 1) && listN_eqb bs' (b :: bsr)
                  && bv_eqb ret (len_word (b :: bsr)))
          eqn:Hb; try rewrite Hb in H; [|discriminate].
        apply andb_true_iff in Hb as [Hb Hr].
        apply andb_true_iff in Hb as [Ha Hbs].
        apply bv_eqb_eq in Ha. apply bv_eqb_eq in Hr. apply listN_eqb_eq in Hbs.
        inversion H; subst. cbn [delivered_writes].
        repeat split; congruence.
      + intros (Heff & -> & ->). cbn [delivered_writes] in Heff.
        inversion Heff; subst.
        rewrite bv_eqb_refl.
        rewrite (proj2 (listN_eqb_eq _ _) eq_refl).
        rewrite bv_eqb_refl. cbn [andb]. reflexivity. }
  apply (tfo_sys_det segs ms model x8
           (mkEffect (len_word bs) (delivered_writes (ms_gpr ms 1) bs) [])
           (with_fds (fd_insert (m_fds model) (ms_gpr ms 0)
              (FdFile p (off + len_word bs))) model) U);
    [exact Hsvc | | | | exact Hh | exact Hlazy | exact Hcont].
  - apply check_syscall_ok_iff. apply Hchk. auto.
  - intros eff2 m2 evs2 Hs.
    apply check_syscall_ok_iff in Hs. apply Hchk in Hs. exact Hs.
  - intro Hs.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] [])) in Hs.
    rewrite (check_syscall_63 segs ms x8 _ model Hno) in Hs.
    unfold check_read in Hs.
    rewrite Hfd32, Hfd in Hs. cbv beta iota in Hs.
    rewrite Haok in Hs. cbn [negb] in Hs. cbv beta iota in Hs.
    rewrite (rw_count_clamp_of_rw _ Hcnt), Z_to_bv_bv_unsigned in Hs.
    rewrite Hfs in Hs. cbv beta iota zeta in Hs.
    rewrite in_wmem_si in Hs.
    rewrite (read_bytes_map_prefix _ _ _ _ _ HL Hw) in Hs.
    cbv beta iota in Hs.
    revert Hs.
    destruct (file_read data off (ms_gpr ms 2)) as [|b0 bsr]; intro Hs.
    + exact (check_ret_only_no_unmodeled _ _ _ _ Hs).
    + discriminate.
Qed.

(* ----- file write (64) ----- *)

Lemma tfo_write_file : forall ms model x8 p off data bs U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  fd_lookup (m_fds model) (ms_gpr ms 0) = Some (FdFileW p off) ->
  fd32 (ms_gpr ms 0) = ms_gpr ms 0 ->
  read_bytes_map (ms_read_byte ms) (ms_gpr ms 1) (ms_gpr ms 2) = Some bs ->
  (* The range that [vfs_write]'s [access_ok] accepts: the [FdFileW] arm asks
     [access_ok] on the named count before it reads the source.  Where the
     buffer leaves the user address space, the answer is -EFAULT and the file
     is not written. *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z ->
  fs_lookup (m_fs model) p = Some data ->
  (* the guard itself, not the inequality that implies it: a zero-length
     write opens no hole and is judged at ANY offset ([modeled_file_gap]),
     and this premise says exactly that much and no more *)
  negb (modeled_file_gap data off bs) = false ->
  (* a positive count really reads the buffer, so the copy-in ledger is the
     singleton range the readable prefix came from.  A zero-length write
     reads no user byte and carries an empty ledger instead; that is
     [tfo_write_file_zero] *)
  w_is0 (ms_gpr ms 2) = false ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs
    (advance_past_svc (apply_effect ms
      (with_copyins [(ms_gpr ms 1, length bs)]
        (mkEffect (ms_gpr ms 2) [] []))))
    (with_fds (fd_insert (m_fds model) (ms_gpr ms 0)
                 (FdFileW p (off + ms_gpr ms 2)))
       (with_fs (fs_set (m_fs model) p (file_write data off bs)) model))
    U ->
  to_fout segs ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 p off data bs U Hsvc Hno Hfd Hfd32 Hrd Hok Hcnt Hfs Hgap Hnz Hh Hlazy Hcont.
  assert (Hrb : read_bytes_map (in_mem (sys_input segs ms x8))
                  (ms_gpr ms 1) (ms_gpr ms 2) = Some bs).
  { rewrite in_mem_si. exact Hrd. }
  assert (Hchk : forall eff,
    check_syscall (sys_input segs ms x8) eff model
    = check_ret_only_copyins [(ms_gpr ms 1, length bs)] eff (ms_gpr ms 2)
        (with_fds (fd_insert (m_fds model) (ms_gpr ms 0)
                     (FdFileW p (off + ms_gpr ms 2)))
           (with_fs (fs_set (m_fs model) p (file_write data off bs)) model)) []).
  { intro eff.
    rewrite (check_syscall_64 segs ms x8 eff model Hno). unfold check_write.
    rewrite Hfd32, Hfd. cbv beta iota.
    rewrite (rw_range_in_range _ _ Hcnt). cbv beta iota zeta.
    rewrite Hok. cbn [negb]. cbv beta iota.
    rewrite (write_source_of_rw _ _ _ Hcnt), (readable_bytes_full _ _ _ _ Hrb).
    pose proof (read_bytes_map_length _ _ _ _ Hrb) as Hlen.
    assert (Hret : len_word bs = ms_gpr ms 2).
    { unfold len_word. rewrite Hlen. apply Z_to_bv_bv_unsigned. }
    assert (Hgate : (negb (w_is0 (ms_gpr ms 2)) && (length bs =? 0)%nat) = false).
    { destruct (negb (w_is0 (ms_gpr ms 2)) && (length bs =? 0)%nat) eqn:Hg'; [|reflexivity].
      exfalso. apply andb_prop in Hg' as [Hnz' Hz].
      apply Nat.eqb_eq in Hz. apply negb_true_iff in Hnz'.
      rewrite Hz in Hlen. cbn in Hlen.
      assert (Hzero : ms_gpr ms 2 = Z_to_bv 64 0).
      { rewrite <- (Z_to_bv_bv_unsigned 64 (ms_gpr ms 2)). rewrite <- Hlen. reflexivity. }
      unfold w_is0 in Hnz'. rewrite Hzero, bv_eqb_refl in Hnz'. discriminate. }
    rewrite Hgate. cbv beta iota.
    rewrite Hfs. cbv beta iota.
    rewrite Hgap. cbv beta iota.
    rewrite Hret.
    rewrite Hnz. reflexivity. }
  apply (tfo_sys_det segs ms model x8
           (with_copyins [(ms_gpr ms 1, length bs)]
             (mkEffect (ms_gpr ms 2) [] []))
           (with_fds (fd_insert (m_fds model) (ms_gpr ms 0)
                        (FdFileW p (off + ms_gpr ms 2)))
              (with_fs (fs_set (m_fs model) p (file_write data off bs)) model)));
    [exact Hsvc | | | | exact Hh | exact Hlazy | exact Hcont].
  - apply check_syscall_ok_iff. rewrite Hchk.
    apply check_ret_only_copyins_ok_iff. auto.
  - intros eff2 m2 evs2 Hs.
    apply check_syscall_ok_iff in Hs. rewrite Hchk in Hs.
    apply check_ret_only_copyins_ok_iff in Hs. exact Hs.
  - intro Hs.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] [])) in Hs.
    rewrite Hchk in Hs.
    exact (check_ret_only_copyins_no_unmodeled _ _ _ _ _ Hs).
Qed.

(** The [count = 0] half of [tfo_write_file]: no user byte is read, so the
    effect carries no copy-in range at all (the checker rejects a singleton
    zero-length one), and [access_ok]'s range verdict is the whole of what
    the write does; see [Uaccess.access_ok_zero]. *)
Lemma tfo_write_file_zero : forall ms model x8 p off data bs U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  fd_lookup (m_fds model) (ms_gpr ms 0) = Some (FdFileW p off) ->
  fd32 (ms_gpr ms 0) = ms_gpr ms 0 ->
  read_bytes_map (ms_read_byte ms) (ms_gpr ms 1) (ms_gpr ms 2) = Some bs ->
  (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z ->
  fs_lookup (m_fs model) p = Some data ->
  (* the guard itself, not the inequality that implies it: a zero-length
     write opens no hole and is judged at ANY offset ([modeled_file_gap]) *)
  negb (modeled_file_gap data off bs) = false ->
  w_is0 (ms_gpr ms 2) = true ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs
    (advance_past_svc (apply_effect ms (mkEffect (ms_gpr ms 2) [] [])))
    (with_fds (fd_insert (m_fds model) (ms_gpr ms 0)
                 (FdFileW p (off + ms_gpr ms 2)))
       (with_fs (fs_set (m_fs model) p (file_write data off bs)) model))
    U ->
  to_fout segs ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 p off data bs U Hsvc Hno Hfd Hfd32 Hrd Hcnt Hfs Hgap Hz Hok Hh Hlazy Hcont.
  assert (Hrb : read_bytes_map (in_mem (sys_input segs ms x8))
                  (ms_gpr ms 1) (ms_gpr ms 2) = Some bs).
  { rewrite in_mem_si. exact Hrd. }
  assert (Hchk : forall eff,
    check_syscall (sys_input segs ms x8) eff model
    = check_ret_only eff (ms_gpr ms 2)
        (with_fds (fd_insert (m_fds model) (ms_gpr ms 0)
                     (FdFileW p (off + ms_gpr ms 2)))
           (with_fs (fs_set (m_fs model) p (file_write data off bs)) model)) []).
  { intro eff.
    rewrite (check_syscall_64 segs ms x8 eff model Hno). unfold check_write.
    rewrite Hfd32, Hfd. cbv beta iota.
    rewrite (rw_range_in_range _ _ Hcnt). cbv beta iota zeta.
    rewrite Hok. cbn [negb]. cbv beta iota.
    rewrite (write_source_of_rw _ _ _ Hcnt), (readable_bytes_full _ _ _ _ Hrb).
    pose proof (read_bytes_map_length _ _ _ _ Hrb) as Hlen.
    assert (Hret : len_word bs = ms_gpr ms 2).
    { unfold len_word. rewrite Hlen. apply Z_to_bv_bv_unsigned. }
    assert (Hgate : (negb (w_is0 (ms_gpr ms 2)) && (length bs =? 0)%nat) = false).
    { rewrite Hz. reflexivity. }
    rewrite Hgate. cbv beta iota.
    rewrite Hfs. cbv beta iota.
    rewrite Hgap. cbv beta iota.
    rewrite Hret.
    rewrite Hz. cbv beta iota.
    unfold check_access_ok_zero. rewrite Hok. reflexivity. }
  apply (tfo_sys_det segs ms model x8
           (mkEffect (ms_gpr ms 2) [] [])
           (with_fds (fd_insert (m_fds model) (ms_gpr ms 0)
                        (FdFileW p (off + ms_gpr ms 2)))
              (with_fs (fs_set (m_fs model) p (file_write data off bs)) model)));
    [exact Hsvc | | | | exact Hh | exact Hlazy | exact Hcont].
  - apply check_syscall_ok_iff. rewrite Hchk.
    apply check_ret_only_ok_iff. auto.
  - intros eff2 m2 evs2 Hs.
    apply check_syscall_ok_iff in Hs. rewrite Hchk in Hs.
    apply check_ret_only_ok_iff in Hs. exact Hs.
  - intro Hs.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] [])) in Hs.
    rewrite Hchk in Hs.
    exact (check_ret_only_no_unmodeled _ _ _ _ Hs).
Qed.

(* ----- close (57) ----- *)

Lemma tfo_close : forall ms model x8 e U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 57%Z ->
  fd_lookup (m_fds model) (ms_gpr ms 0) = Some e ->
  fd32 (ms_gpr ms 0) = ms_gpr ms 0 ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs
    (advance_past_svc (apply_effect ms (mkEffect (Z_to_bv 64 0) [] [])))
    (with_fds (fd_remove (m_fds model) (ms_gpr ms 0)) model)
    U ->
  to_fout segs ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 e U Hsvc Hno Hfd Hfd32 Hh Hlazy Hcont.
  assert (Hchk : forall eff,
    check_syscall (sys_input segs ms x8) eff model
    = check_ret_only eff (Z_to_bv 64 0)
        (with_fds (fd_remove (m_fds model) (ms_gpr ms 0)) model) []).
  { intro eff.
    rewrite (check_syscall_57 segs ms x8 eff model Hno). unfold check_close.
    rewrite Hfd32, Hfd. reflexivity. }
  apply (tfo_sys_det segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
           (with_fds (fd_remove (m_fds model) (ms_gpr ms 0)) model));
    [exact Hsvc | | | | exact Hh | exact Hlazy | exact Hcont].
  - apply check_syscall_ok_iff. rewrite Hchk.
    apply check_ret_only_ok_iff. auto.
  - intros eff2 m2 evs2 Hs.
    apply check_syscall_ok_iff in Hs. rewrite Hchk in Hs.
    apply check_ret_only_ok_iff in Hs. exact Hs.
  - intro Hs.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] [])) in Hs.
    rewrite Hchk in Hs.
    exact (check_ret_only_no_unmodeled _ _ _ _ Hs).
Qed.

(* ========================================================================= *)
(* Ergonomic "at the raw ecall record" wrappers around the [tfo_*] core       *)
(* nodes above: unpack a record's [ms_regs]/[ms_svc_pending] fields once      *)
(* via [record_gpr], so per-binary proofs don't reprove the [ms_gpr]          *)
(* projections at every fd/read/write/open/close/exit call site.  The        *)
(* records carry the ecall post-state shape [step_ecall] leaves:             *)
(* [ms_svc_pending := Some (getr regs 17)], [ms_resv := None]; register      *)
(* hypotheses are [reg_get regs 10/11/12] (a0/a1/a2), and the syscall        *)
(* number is Z-characterized ([bv_unsigned (getr regs 17) = ...%Z]).         *)
(* ========================================================================= *)

Lemma record_gpr : forall regs fr pc sv rv fc mem rom k,
  ms_gpr {| ms_regs := regs; ms_fregs := fr; ms_pc_val := pc; ms_svc_pending := sv;
            ms_resv := rv; ms_fcsr := fc; ms_mem := mem; ms_rom := rom |} k
  = reg_get regs (Z_to_bv 5 (10 + Z.of_nat k)).
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

(** Exit leaf. *)
Lemma tfo_exit_rec : forall regs pc mem rom model code fsv,
  bv_unsigned (getr regs 17) = 93%Z ->
  reg_get regs 10 = code -> (bv_unsigned code < 256)%Z ->
  m_fs model = fsv ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}
          model (fun o => o = (code, fsv)).
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem rom model code fsv H17 H10 Hc Hfs.
  subst fsv.
  eapply (tfo_exit segs _ model (getr regs 17)).
  - cbn [ms_svc_pending]. reflexivity.
  - left. exact H17.
  - intro o. rewrite record_gpr, arg_reg_0.
    rewrite H10, (land_255_small code Hc). tauto.
Qed.

(** File read of [cnt] bytes: deterministic, fills the buffer, advances
    the offset. *)
Lemma tfo_read_rec : forall regs pc mem rom model fdv p off data buf cnt U,
  bv_unsigned (getr regs 17) = 63%Z ->
  reg_get regs 10 = fdv -> reg_get regs 11 = buf -> reg_get regs 12 = cnt ->
  fd_lookup (m_fds model) fdv = Some (FdFile p off) ->
  fd32 fdv = fdv ->
  fs_lookup (m_fs model) p = Some data ->
  wseg_ok segs buf (word_to_nat cnt) = true ->
  (bv_unsigned cnt <= rw_bytes_max)%Z ->
  (0 < bv_unsigned cnt)%Z ->
  (* the range passes [access_ok]: passed straight through to
     [tfo_read_file] *)
  access_okb buf (bv_unsigned cnt) = true ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs
    (mkst (regupd regs 10 (len_word (file_read data off cnt))) (v_addi pc 4)
          (write_to_mem mem buf (file_read data off cnt)) rom)
    (with_fds (fd_insert (m_fds model) fdv
        (FdFile p (off + len_word (file_read data off cnt)))) model)
    U ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |} model U.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem rom model fdv p off data buf cnt U
    H17 H10 H11 H12 Hfd Hfd32 Hfs Hwseg Hcnt Hpos Haok Hh Hlazy Hcont.
  set (ms := {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                ms_svc_pending := Some (getr regs 17);
                ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}).
  assert (Hg0 : ms_gpr ms 0 = fdv)
    by (unfold ms; rewrite record_gpr, arg_reg_0; exact H10).
  assert (Hg1 : ms_gpr ms 1 = buf)
    by (unfold ms; rewrite record_gpr, arg_reg_1; exact H11).
  assert (Hg2 : ms_gpr ms 2 = cnt)
    by (unfold ms; rewrite record_gpr, arg_reg_2; exact H12).
  destruct (wseg_ok_wdef segs buf cnt ms Hwseg) as [w Hw].
  apply (tfo_read_file ms model (getr regs 17) p off data w U).
  - unfold ms. cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - rewrite Hg0. exact Hfd.
  - rewrite Hg0. exact Hfd32.
  - exact Hfs.
  - rewrite Hg1, Hg2. exact Hw.
  - rewrite Hg2. exact Hcnt.
  - rewrite Hg2. exact Hpos.
  - rewrite Hg1, Hg2. exact Haok.
  - exact Hh.
  - exact Hlazy.
  - rewrite Hg0, Hg1, Hg2. unfold ms.
    rewrite adv_apply_delivered. exact Hcont.
Qed.

(** File write: deterministic full write of the readable buffer bytes. *)
Lemma tfo_write_rec : forall regs pc mem model fdv p off data bs buf cnt U,
  bv_unsigned (getr regs 17) = 64%Z ->
  reg_get regs 10 = fdv -> reg_get regs 11 = buf -> reg_get regs 12 = cnt ->
  fd_lookup (m_fds model) fdv = Some (FdFileW p off) ->
  fd32 fdv = fdv ->
  rdn segs mem buf (word_to_nat cnt) = Some bs ->
  (bv_unsigned cnt <= rw_bytes_max)%Z ->
  fs_lookup (m_fs model) p = Some data ->
  (* the guard itself, not the inequality that implies it: a zero-length
     write opens no hole and is judged at ANY offset ([modeled_file_gap]),
     and this premise says exactly that much and no more *)
  negb (modeled_file_gap data off bs) = false ->
  (* the range [vfs_write]'s [access_ok] accepts, on EVERY count: the
     [FdFileW] arm asks [access_ok] on the named count before it reads a byte;
     see [tfo_write_file]. *)
  access_okb buf (bv_unsigned cnt) = true ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs (mkst (regupd regs 10 cnt) (v_addi pc 4) mem (seg_rom segs))
    (with_fds (fd_insert (m_fds model) fdv (FdFileW p (off + cnt)))
       (with_fs (fs_set (m_fs model) p (file_write data off bs)) model)) U ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}
          model U.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem model fdv p off data bs buf cnt U
    H17 H10 H11 H12 Hfd Hfd32 Hrd Hcnt Hfs Hgap Hok Hh Hlazy Hcont.
  set (ms := {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                ms_svc_pending := Some (getr regs 17);
                ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}).
  assert (Hg0 : ms_gpr ms 0 = fdv)
    by (unfold ms; rewrite record_gpr, arg_reg_0; exact H10).
  assert (Hg1 : ms_gpr ms 1 = buf)
    by (unfold ms; rewrite record_gpr, arg_reg_1; exact H11).
  assert (Hg2 : ms_gpr ms 2 = cnt)
    by (unfold ms; rewrite record_gpr, arg_reg_2; exact H12).
  destruct (w_is0 cnt) eqn:Hz.
  - (* count = 0: no user byte is read, so the effect carries no copy-in
       range and [access_ok]'s verdict is all that is checked *)
    apply (tfo_write_file_zero ms model (getr regs 17) p off data bs U).
    + unfold ms. cbn [ms_svc_pending]. reflexivity.
    + exact H17.
    + rewrite Hg0. exact Hfd.
    + rewrite Hg0. exact Hfd32.
    + rewrite Hg1, Hg2.
      rewrite read_bytes_map_read_byte.
      rewrite (ms_read_bytes_rdn segs ms) by reflexivity.
      exact Hrd.
    + rewrite Hg2. exact Hcnt.
    + exact Hfs.
    + exact Hgap.
    + rewrite Hg2. exact Hz.
    + rewrite Hg1, Hg2. exact Hok.
    + exact Hh.
    + exact Hlazy.
    + rewrite Hg0, Hg2. unfold ms.
      rewrite adv_eff_ret. exact Hcont.
  - (* positive count: the delivered bytes are the copy-in ledger *)
    apply (tfo_write_file ms model (getr regs 17) p off data bs U).
    + unfold ms. cbn [ms_svc_pending]. reflexivity.
    + exact H17.
    + rewrite Hg0. exact Hfd.
    + rewrite Hg0. exact Hfd32.
    + rewrite Hg1, Hg2.
      rewrite read_bytes_map_read_byte.
      rewrite (ms_read_bytes_rdn segs ms) by reflexivity.
      exact Hrd.
    + rewrite Hg1, Hg2. exact Hok.
    + rewrite Hg2. exact Hcnt.
    + exact Hfs.
    + exact Hgap.
    + rewrite Hg2. exact Hz.
    + exact Hh.
    + exact Hlazy.
    + rewrite Hg0, Hg2. unfold ms.
      rewrite adv_eff_ret_copyins. exact Hcont.
Qed.

(** close: deterministic, removes the fd. *)
Lemma tfo_close_rec : forall regs pc mem rom model fdv e U,
  bv_unsigned (getr regs 17) = 57%Z ->
  reg_get regs 10 = fdv ->
  fd_lookup (m_fds model) fdv = Some e ->
  fd32 fdv = fdv ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs (mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4) mem rom)
    (with_fds (fd_remove (m_fds model) fdv) model) U ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |} model U.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem rom model fdv e U H17 H10 Hfd Hfd32 Hh Hlazy Hcont.
  set (ms := {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                ms_svc_pending := Some (getr regs 17);
                ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}).
  assert (Hg0 : ms_gpr ms 0 = fdv)
    by (unfold ms; rewrite record_gpr, arg_reg_0; exact H10).
  apply (tfo_close ms model (getr regs 17) e U).
  - unfold ms. cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - rewrite Hg0. exact Hfd.
  - rewrite Hg0. exact Hfd32.
  - exact Hh.
  - exact Hlazy.
  - rewrite Hg0. unfold ms. rewrite adv_eff_ret. exact Hcont.
Qed.

(** O_RDONLY openat of an absent file: deterministic -ENOENT. *)
Lemma tfo_open_enoent_rec : forall regs pc mem model p U,
  bv_unsigned (getr regs 17) = 56%Z ->
  reg_get regs 10 = AT_FDCWD -> reg_get regs 12 = Z_to_bv 64 0 ->
  read_cstr (mrb segs mem) (reg_get regs 11) = CstrOk p ->
  openat_plain_name p = true ->
  fs_lookup (m_fs model) p = None ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs (mkst (regupd regs 10 (errno_ret ENOENT)) (v_addi pc 4)
                     mem (seg_rom segs))
          model U ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}
          model U.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem model p U H17 H10 H12 Hpath Hdot Hfs Hh Hlazy Hcont.
  set (ms := {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                ms_svc_pending := Some (getr regs 17);
                ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}).
  apply (tfo_openat_enoent ms model (getr regs 17) p U).
  - unfold ms. cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold ms. rewrite record_gpr, arg_reg_0. exact H10.
  - unfold ms. rewrite record_gpr, arg_reg_1.
    rewrite (ms_read_byte_rec_mrb segs). exact Hpath.
  - unfold ms. rewrite record_gpr, arg_reg_2. rewrite H12.
    vm_compute. reflexivity.
  - exact Hdot.
  - exact Hfs.
  - exact Hh.
  - exact Hlazy.
  - unfold ms. rewrite adv_eff_ret_copyins. exact Hcont.
Qed.

(** O_RDONLY openat of a present file: errno branch or the lowest free
    fd. *)
Lemma tfo_open_rd_rec : forall regs pc mem model p d
    (Te : Z -> (word * Fs.Fs) -> Prop) (Ts : word -> (word * Fs.Fs) -> Prop) U,
  bv_unsigned (getr regs 17) = 56%Z ->
  reg_get regs 10 = AT_FDCWD -> reg_get regs 12 = Z_to_bv 64 0 ->
  read_cstr (mrb segs mem) (reg_get regs 11) = CstrOk p ->
  path_eqb p [] = false ->
  openat_plain_name p = true ->
  fs_lookup (m_fs model) p = Some d ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  (forall e, In e openat_errnos ->
     to_fout segs (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4)
                        mem (seg_rom segs))
             model (Te e)) ->
  (forall fd, fd_lookup (m_fds model) fd = None -> fd = alloc_fd (m_fds model) ->
     to_fout segs (mkst (regupd regs 10 fd) (v_addi pc 4) mem (seg_rom segs))
             (with_fds (fd_insert (m_fds model) fd
                          (FdFile p (Z_to_bv 64 0))) model) (Ts fd)) ->
  (forall o, U o <->
     ((exists e, In e openat_errnos /\ Te e o)
      \/ (exists fd, fd_lookup (m_fds model) fd = None
                     /\ fd = alloc_fd (m_fds model) /\ Ts fd o))) ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}
          model U.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem model p d Te Ts U
    H17 H10 H12 Hpath Hpe Hdot Hfs Hh Hlazy Herr Hok HU.
  set (ms := {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                ms_svc_pending := Some (getr regs 17);
                ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}).
  apply (tfo_open_core ms model
           (fun fd => with_fds (fd_insert (m_fds model) fd
                                  (FdFile p (Z_to_bv 64 0))) model)
           (getr regs 17) (open_copyins ms) Te Ts U).
  - unfold ms. cbn [ms_svc_pending]. reflexivity.
  - exact Hh.
  - exact Hlazy.
  - intro eff. apply (openat_rd_check segs ms (getr regs 17) model p d).
    + exact H17.
    + unfold ms. rewrite record_gpr, arg_reg_0. exact H10.
    + unfold ms. rewrite record_gpr, arg_reg_1.
      rewrite (ms_read_byte_rec_mrb segs). exact Hpath.
    + exact Hpe.
    + unfold ms. rewrite record_gpr, arg_reg_2. rewrite H12.
      vm_compute. reflexivity.
    + exact Hdot.
    + exact Hfs.
  - intro fd. split; [rewrite with_fds_halted; exact Hh | exact Hlazy].
  - intros e HIn.
    unfold ms. rewrite adv_eff_ret_copyins. apply Herr; assumption.
  - intros fd Hlk Hlt.
    unfold ms. rewrite adv_eff_ret_copyins. apply Hok; assumption.
  - exact HU.
Qed.

(** O_WRONLY|O_CREAT|O_TRUNC openat of a plain name nothing lives
    under: errno branch or create-empty at the lowest free fd.  The
    [fs_under] premise selects this node over [tfo_open_wr_isdir_rec]:
    a proof that reaches a create on an argv-derived name splits on it,
    because [Fs.valid_fs] admits an image whose keys live under that
    name. *)
Lemma tfo_open_wr_rec : forall regs pc mem model p
    (Te : Z -> (word * Fs.Fs) -> Prop) (Ts : word -> (word * Fs.Fs) -> Prop) U,
  bv_unsigned (getr regs 17) = 56%Z ->
  reg_get regs 10 = AT_FDCWD -> reg_get regs 12 = Z_to_bv 64 577 ->
  read_cstr (mrb segs mem) (reg_get regs 11) = CstrOk p ->
  path_eqb p [] = false ->
  openat_plain_name p = true ->
  fs_under (m_fs model) p = false ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  (forall e, In e openat_errnos ->
     to_fout segs (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4)
                        mem (seg_rom segs))
             model (Te e)) ->
  (forall fd, fd_lookup (m_fds model) fd = None -> fd = alloc_fd (m_fds model) ->
     to_fout segs (mkst (regupd regs 10 fd) (v_addi pc 4) mem (seg_rom segs))
             (with_fds (fd_insert (m_fds model) fd (FdFileW p (Z_to_bv 64 0)))
                (with_fs (fs_set (m_fs model) p []) model)) (Ts fd)) ->
  (forall o, U o <->
     ((exists e, In e openat_errnos /\ Te e o)
      \/ (exists fd, fd_lookup (m_fds model) fd = None
                     /\ fd = alloc_fd (m_fds model) /\ Ts fd o))) ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}
          model U.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem model p Te Ts U
    H17 H10 H12 Hpath Hpe Hdot Hun Hh Hlazy Herr Hok HU.
  set (ms := {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                ms_svc_pending := Some (getr regs 17);
                ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}).
  apply (tfo_open_core ms model
           (fun fd => with_fds (fd_insert (m_fds model) fd
                                  (FdFileW p (Z_to_bv 64 0)))
                        (with_fs (fs_set (m_fs model) p []) model))
           (getr regs 17) (open_copyins ms) Te Ts U).
  - unfold ms. cbn [ms_svc_pending]. reflexivity.
  - exact Hh.
  - exact Hlazy.
  - intro eff. apply (openat_wr_check segs ms (getr regs 17) model p).
    + exact H17.
    + unfold ms. rewrite record_gpr, arg_reg_0. exact H10.
    + unfold ms. rewrite record_gpr, arg_reg_1.
      rewrite (ms_read_byte_rec_mrb segs). exact Hpath.
    + exact Hpe.
    + unfold ms. rewrite record_gpr, arg_reg_2. rewrite H12.
      vm_compute. reflexivity.
    + exact Hdot.
    + exact Hun.
  - intro fd. split.
    + rewrite with_fds_halted, with_fs_halted. exact Hh.
    + exact Hlazy.
  - intros e HIn.
    unfold ms. rewrite adv_eff_ret_copyins. apply Herr; assumption.
  - intros fd Hlk Hlt.
    unfold ms. rewrite adv_eff_ret_copyins. apply Hok; assumption.
  - exact HU.
Qed.

(** O_WRONLY|O_CREAT|O_TRUNC openat of a plain name SOME KEY LIVES
    UNDER: the deterministic -EISDIR continuation, model untouched.
    The lane [tfo_open_wr_rec]'s premise excludes; together they cover
    every image [Fs.valid_fs] admits for a plain name. *)
Lemma tfo_open_wr_isdir_rec : forall regs pc mem model p U,
  bv_unsigned (getr regs 17) = 56%Z ->
  reg_get regs 10 = AT_FDCWD -> reg_get regs 12 = Z_to_bv 64 577 ->
  read_cstr (mrb segs mem) (reg_get regs 11) = CstrOk p ->
  path_eqb p [] = false ->
  openat_plain_name p = true ->
  fs_under (m_fs model) p = true ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs (mkst (regupd regs 10 (errno_ret EISDIR)) (v_addi pc 4)
                     mem (seg_rom segs))
          model U ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}
          model U.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem model p U H17 H10 H12 Hpath Hpe Hdot Hun Hh Hlazy Hcont.
  set (ms := {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                ms_svc_pending := Some (getr regs 17);
                ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}).
  assert (Hchk : forall eff,
      check_syscall (sys_input segs ms (getr regs 17)) eff model
      = check_ret_only_copyins (open_copyins ms) eff
          (errno_ret EISDIR) model []).
  { intro eff. apply (openat_wr_isdir_check segs ms (getr regs 17) model p).
    - exact H17.
    - unfold ms. rewrite record_gpr, arg_reg_0. exact H10.
    - unfold ms. rewrite record_gpr, arg_reg_1.
      rewrite (ms_read_byte_rec_mrb segs). exact Hpath.
    - exact Hpe.
    - unfold ms. rewrite record_gpr, arg_reg_2. rewrite H12.
      vm_compute. reflexivity.
    - exact Hdot.
    - exact Hun. }
  apply (tfo_sys_det segs ms model (getr regs 17)
           (with_copyins (open_copyins ms)
             (mkEffect (errno_ret EISDIR) [] [])) model U).
  - unfold ms. cbn [ms_svc_pending]. reflexivity.
  - apply check_syscall_ok_iff. rewrite Hchk.
    apply check_ret_only_copyins_ok_iff. auto.
  - intros eff2 m2 evs2 Hs.
    apply check_syscall_ok_iff in Hs. rewrite Hchk in Hs.
    apply check_ret_only_copyins_ok_iff in Hs. exact Hs.
  - intro Hs.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] [])) in Hs.
    rewrite Hchk in Hs.
    exact (check_ret_only_copyins_no_unmodeled _ _ _ _ _ Hs).
  - exact Hh.
  - exact Hlazy.
  - unfold ms. rewrite adv_eff_ret_copyins. exact Hcont.
Qed.

(** openat on a path with no NUL within PATH_MAX: -ENAMETOOLONG in a0,
    independent of the dirfd, for any open mode the model interprets
    ([modeled_open_flags] — the kernel validates the flags before it
    fetches the pathname).  The record-shaped counterpart of
    [tfo_openat_toolong], for the symbolic-execution scripts. *)
Lemma tfo_open_toolong_rec : forall regs pc mem model U,
  bv_unsigned (getr regs 17) = 56%Z ->
  modeled_open_flags (reg_get regs 12) = true ->
  read_cstr (mrb segs mem) (reg_get regs 11) = CstrTooLong ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  to_fout segs (mkst (regupd regs 10 (errno_ret ENAMETOOLONG)) (v_addi pc 4)
                     mem (seg_rom segs))
          model U ->
  to_fout segs {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                  ms_svc_pending := Some (getr regs 17);
                  ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}
          model U.
Proof using fx segs. ltac2:(PinC.pin_clear [@fx; @segs]).
  intros regs pc mem model U H17 Hfl Hpath Hh Hlazy Hcont.
  set (ms := {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                ms_svc_pending := Some (getr regs 17);
                ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := seg_rom segs |}).
  apply (tfo_openat_toolong ms model (getr regs 17) U).
  - unfold ms. cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold ms. rewrite record_gpr, arg_reg_2. exact Hfl.
  - unfold ms. rewrite record_gpr, arg_reg_1.
    rewrite (ms_read_byte_rec_mrb segs). exact Hpath.
  - exact Hh.
  - exact Hlazy.
  - unfold ms. rewrite adv_eff_ret_copyins. exact Hcont.
Qed.

End OpenNodes.

(* ========================================================================= *)
(* Run-level packaging and the equivalence glue                              *)
(* ========================================================================= *)

(** The run-level omni judgment of a file-copying run. *)
Lemma fout_omni_run : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_fout (run_segments segs inp sp mb)
          (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
          (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
             (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  omni_run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp (fout_post U).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp U Hto.
  cbn [omni_run]. unfold init_config.
  exact (to_fout_exec (run_segments segs inp sp mb) _ _ U Hto eq_refl eq_refl).
Qed.

Lemma fout_obs_iff : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_fout (run_segments segs inp sp mb)
          (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
          (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
             (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  forall tr, obs_trace (run_segments segs inp sp mb)
               (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) tr
    <-> exists o, U o /\ is_prefix tr (fout_trace o).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp U Hto tr.
  unfold init_config.
  set (ms := init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp) in *.
  set (m0 := with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
               (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) in *.
  assert (Hh : m_halted m0 = None) by reflexivity.
  assert (Hlazy : m_vm_lazy m0 = []) by reflexivity.
  split.
  - intros (tr' & c & Hstar & Hp).
    destruct (to_fout_star_only (run_segments segs inp sp mb) ms _ U Hto Hh Hlazy tr' c Hstar)
      as (o & Ho & Hp').
    exists o. split; [exact Ho | eapply is_prefix_trans; eauto].
  - intros (o & Ho & Hp).
    destruct (to_fout_star_admits (run_segments segs inp sp mb) ms _ U Hto Hh Hlazy o Ho)
      as [c Hstar].
    exists (fout_trace o), c. split; assumption.
Qed.

Lemma fout_no_error_run : forall segs pc ph sp brk0 mb rnd lim inp U,
  to_fout (run_segments segs inp sp mb)
          (init_machine_state (run_segments segs inp sp mb) pc ph sp mb rnd inp)
          (with_vdso (Vdso.vdso_run_init (ed_vdso rnd))
             (init_model (segments_reserved (run_segments segs inp sp mb)) brk0 mb sp lim inp)) U ->
  ~ reaches_error (run_segments segs inp sp mb)
      (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp U Hto. apply exec_no_error.
  eapply exec_conseq; [exact (fout_omni_run segs pc ph sp brk0 mb rnd lim inp U Hto) |].
  intros tr o (out & _ & _ & Hx). exact (exits_with_never_errors _ _ _ Hx).
Qed.

(** The omni equivalence for two file-copying binaries with the SAME
    outcome set [U], at the two role budgets. *)
Lemma fout_omni_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd U inp,
  to_fout (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso rrnd))
       (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp
          source_alloc_limit inp)) U ->
  to_fout (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso arnd))
       (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp
          target_alloc_limit inp)) U ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof using . ltac2:(PinC.pin_clear []).
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd U inp
    Hsource Htarget.
  split.
  { cbn [img_segments].
    eapply coexec_conseq;
      [apply exec_coexec;
       exact (fout_omni_run source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp U Hsource) |].
    intros tr o (out & _ & _ & Hx).
    exact (never_errors_covered _ _ _ (exits_with_never_errors _ _ _ Hx)). }
  right. split.
  - apply trace_equiv_iff_omni. intro tr. cbn.
    rewrite (fout_obs_iff source_segs rpc rph rsp rbrk rmb rrnd source_alloc_limit inp U Hsource tr).
    rewrite (fout_obs_iff target_segs apc aph asp abrk amb arnd target_alloc_limit inp U Htarget tr).
    reflexivity.
  - apply bh_errors_iff. cbn.
    apply (fout_no_error_run target_segs apc aph asp abrk amb arnd target_alloc_limit inp U Htarget).
Qed.

(** The [Equivalence]-level equivalence for two file-copying binaries with
    the SAME outcome set [U]. *)
Lemma fout_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim U inp,
  to_fout (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso rrnd))
       (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp
          rlim inp)) U ->
  to_fout (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    (with_vdso (Vdso.vdso_run_init (ed_vdso arnd))
       (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp
          alim inp)) U ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof using . ltac2:(PinC.pin_clear []).
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim U inp
    Hsource Htarget.
  split.
  { apply no_error_run_modeled.
    apply (fout_no_error_run source_segs rpc rph rsp rbrk rmb rrnd rlim inp U Hsource). }
  right. split.
  - intro tr. cbn.
    rewrite (fout_obs_iff source_segs rpc rph rsp rbrk rmb rrnd rlim inp U Hsource tr).
    rewrite (fout_obs_iff target_segs apc aph asp abrk amb arnd alim inp U Htarget tr).
    reflexivity.
  - cbn. apply (fout_no_error_run target_segs apc aph asp abrk amb arnd alim inp U Htarget).
Qed.

(** SOURCE-ERROR ESCAPE at the Equivalence level.  The premise is
    deliberately universal: a chosen [star]/[reaches_error] witness is
    insufficient when another source resolution avoids error. *)
Lemma spec_err_escape_equiv :
  forall segs pc ph sp brk0 mb rnd lim inp (target : behavior),
  all_traces_error (run_segments segs inp sp mb)
    (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) ->
  Equivalence.equiv (run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp) target.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs pc ph sp brk0 mb rnd lim inp target Hall.
  left. exact Hall.
Qed.
End WithFP1.
End FileSim.

Module ShapeAlg.
(** * ShapeAlg — a COMPOSITIONAL behavior-shape algebra

    TRUST BOUNDARY: image-INDEPENDENT proof library, like the other shape modules.
    Nothing here is part of the trusted specification.

    ** The problem

    Each other shape module ([CatSim], [StreamSim], [DrainSim], [AllocSim],
    [MmapSim], [FileSim], ...) defines its OWN inductive characterization of
    reachable behavior and hand-proves its own trio ([*_obs_iff], [*_no_error],
    [*_strong_equiv]).  Those relations do not compose: putting an allocation
    prologue in front of a write-list tail requires a NEW module gluing two
    relations together ([AllocSim2] is exactly that, for one combination).

    ** The design

    Two layers, connected by one generic theorem.

    - LAYER 1 (semantics of shapes).  A shape denotes a [TSet], a
      PREFIX-CLOSED set of finite event traces — the same object
      [Run.obs_trace] is, and the same object [Equivalence.trace_equiv]
      compares.  Prefix closure is baked into the denotation rather than
      applied as a closure operator on a set of maximal traces, so a
      never-terminating behavior (an unbounded stdin stream, which has no
      maximal trace) is still an ordinary inhabitant of the type.
      Combinators: [t_nil], [t_emit] (emit a block, then continue),
      [t_alt] (indexed nondeterministic choice).  Everything else
      ([t_exit], [t_writes_pick], [t_alt2]) is derived.

    - LAYER 2 (realization).  ONE reachability relation, [realizes c T],
      "configuration [c] realizes shape [T]", replacing every per-shape
      inductive.  It has exactly three constructors:

        [rz_node]   — an I-indexed syscall/instruction node whose
                      admissible transitions are EXACTLY
                      { (evs i, nx i) | i : I }, with a continuation
                      shape per resolution;
        [rz_halt]   — the model is halted; nothing more happens;
        [rz_conseq] — replace the shape by an extensionally equal one.

      The node interface is [node_ok]: a soundness half (every [sstep]
      from here is one of the resolutions) and a completeness half (every
      resolution is an admissible [sstep]).  That is PRECISELY the
      [sstep_*_inv] / [*_ok] lemma pair each of those shape modules proves per
      syscall.  An ordinary instruction step is the [unit]-indexed silent node;
      an [exit] is the [unit]-indexed node emitting one [ExitEv] into a halted
      config; [mmap] is the two-summand node.

    ** The master theorem

    Proved ONCE, by induction on [realizes] (never on a shape):

      [realizes_obs_iff]  : obs_trace segs c tr <-> T tr     (both directions)
      [realizes_no_error] : realizes c T -> ~ reaches_error segs c
      [shape_strong_equiv]: source and target realizing the SAME [T]
                            gives [Equivalence.modeled] + [Equivalence.equiv]

    Note that [realizes_obs_iff] is a plain [iff] with no closure operator
    on either side: because [T] is already prefix-closed, shape equality
    IS trace-prefix-set equality.

    ** Composition

    Every combinator is a CONTINUATION-POLYMORPHIC introduction lemma for
    [realizes] — "given [realizes c' T] for the continuation, [realizes c
    (t_emit evs T)]" — so blocks compose by plugging derivations into each
    other, with no glue module and no new master theorem.  [rz_alloc_writes]
    below is one example, "silent nondeterministic allocation prologue, then
    a deterministic write-list-then-exit tail", derived from the mmap node
    combinator and the [CatSim] and [MmapSim] bridges.

    ** Sanity: the shapes of [CatSim] and [MmapSim] are instances

    [cat_realizes] and [twm_realizes]/[tmw_realizes] translate [CatSim]'s
    [to_wexit] and [MmapSim]'s [twm]/[tmw] into [realizes], and
    [cat_strong_equiv_alg] / [mmap_strong_equiv_alg] re-derive
    [CatSim.cat_strong_equiv_te] and [MmapSim.mmap_strong_equiv_te] from the
    single master theorem. *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.EquivalenceDefinition.OmniEquivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Vdso LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.LinuxProcessSem.OmniRun.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim AsanTraceLemmas_Writes.CatSim.
Import TraceLemmas_MmapAndAllocSim.MmapSim
  TraceLemmas_MmapAndAllocSim.AllocSim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AllocSim2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.WallSim.

Import ListNotations.
Open Scope bv_scope.

(* =========================================================================
   Prefix lemmas
   ========================================================================= *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(asan_agrees_alloc_forced_only.PropExec.lia_noncert).
Lemma is_prefix_app_r {A} : forall (l m a : list A),
  is_prefix a l -> is_prefix a (l ++ m).
Proof.
  induction l as [|x l IH]; intros m a H.
  - destruct a; [apply is_prefix_nil | cbn in H; contradiction].
  - destruct a as [|y a]; cbn in *; [exact I|].
    destruct H as [-> H]. split; [reflexivity | apply IH; exact H].
Qed.

Lemma is_prefix_app_split {A} : forall (l a b : list A),
  is_prefix b (l ++ a) ->
  is_prefix b l \/ exists b', b = l ++ b' /\ is_prefix b' a.
Proof.
  induction l as [|x l IH]; intros a b H.
  - right. exists b. split; [reflexivity | exact H].
  - destruct b as [|y b]; cbn in H; [left; exact I|].
    destruct H as [-> H]. destruct (IH a b H) as [Hp | (b' & -> & Hp)].
    + left. cbn. split; [reflexivity | exact Hp].
    + right. exists b'. split; [reflexivity | exact Hp].
Qed.

Lemma is_prefix_nil_r {A} : forall (a : list A), is_prefix a [] -> a = [].
Proof. destruct a; cbn; [reflexivity | contradiction]. Qed.

(* =========================================================================
   LAYER 1 — shapes: prefix-closed trace sets and their combinators
   ========================================================================= *)

(** A shape.  Intended invariant (established for every shape a
    configuration realizes, see [realizes_nonempty] / [realizes_pclosed]):
    nonempty and prefix-closed. *)
Definition TSet := list event -> Prop.

Definition t_eq (T T' : TSet) : Prop := forall tr, T tr <-> T' tr.

Lemma t_eq_refl : forall T, t_eq T T. Proof. firstorder. Qed.
Lemma t_eq_sym : forall T T', t_eq T T' -> t_eq T' T. Proof. firstorder. Qed.
Lemma t_eq_trans : forall T1 T2 T3, t_eq T1 T2 -> t_eq T2 T3 -> t_eq T1 T3.
Proof. firstorder. Qed.

(** The terminated shape: only the empty trace. *)
Definition t_nil : TSet := fun tr => tr = [].

(** Emit a fixed block of events, then continue as [T].  The left
    disjunct is what keeps the result prefix-closed: a run may be
    observed part-way through the block. *)
Definition t_emit (evs : list event) (T : TSet) : TSet :=
  fun tr => is_prefix tr evs \/ exists tr', tr = evs ++ tr' /\ T tr'.

(** Indexed nondeterministic choice. *)
Definition t_alt {I : Type} (f : I -> TSet) : TSet := fun tr => exists i, f i tr.

(** Binary choice. *)
Definition t_alt2 (A B : TSet) : TSet := fun tr => A tr \/ B tr.

(** Terminating leaf: exit with [code], final file system [fs]. *)
Definition t_exit (code : word) (fs : Fs.Fs) : TSet :=
  t_emit [ExitEv code fs] t_nil.

(** The index type of a single channel write's resolutions: the
    delivered length, any nonempty prefix of the buffer.  (For an empty
    buffer the type is EMPTY — the model EFAULTs an empty readable
    prefix, so no realized shape ever contains one.) *)
Definition wr_index (buf : list byte) : Type :=
  {n : nat | (1 <= n)%nat /\ (n <= length buf)%nat}.

Definition wr_full (buf : list byte) (Hnb : (1 <= length buf)%nat)
    : wr_index buf :=
  exist _ (length buf) (conj Hnb (Nat.le_refl _)).

(** A single [write(ch, ...)] of buffer [buf]: the environment delivers
    a chosen nonempty prefix, then the continuation. *)
Definition t_write_ch (ch : word) (buf : list byte) (T : TSet) : TSet :=
  t_alt (fun i : wr_index buf =>
           t_emit (map (WriteEv ch) (firstn (proj1_sig i) buf)) T).

(** A list of [write(1, ...)] buffers, then the continuation. *)
Definition t_writes_pick (bufs : list (list byte)) (T : TSet) : TSet :=
  fold_right (t_write_ch (Z_to_bv 64 1)) T bufs.

(** A shape prefixed by no events is that shape (given nonemptiness, which
    every realized shape has). *)
Lemma t_emit_nil_eq : forall T, T [] -> t_eq (t_emit [] T) T.
Proof.
  intros T H0 tr. unfold t_emit. split.
  - intros [Hp | (tr' & -> & HT)];
      [apply is_prefix_nil_r in Hp; subst tr; exact H0 | exact HT].
  - intro HT. right. exists tr. split; [reflexivity | exact HT].
Qed.

Lemma t_writes_pick_nil : forall T, t_writes_pick [] T = T. Proof. reflexivity. Qed.
Lemma t_writes_pick_cons : forall buf bufs T,
  t_writes_pick (buf :: bufs) T = t_write_ch (Z_to_bv 64 1) buf (t_writes_pick bufs T).
Proof. reflexivity. Qed.

(* -------------------------------------------------------------------------
   The FULL-DELIVERY write combinators: the shape of a write realized
   through a put-style retry loop, whose trace contribution is the whole
   buffer regardless of the environment's chunking (WallSim's nodes).
   ------------------------------------------------------------------------- *)

Definition t_writes_ch (ch : word) (bufs : list (list byte)) (T : TSet) : TSet :=
  fold_right (fun buf acc => t_emit (map (WriteEv ch) buf) acc) T bufs.

Definition t_writes (bufs : list (list byte)) (T : TSet) : TSet :=
  t_writes_ch (Z_to_bv 64 1) bufs T.

Lemma t_writes_nil : forall T, t_writes [] T = T. Proof. reflexivity. Qed.
Lemma t_writes_cons : forall buf bufs T,
  t_writes (buf :: bufs) T
  = t_emit (map (WriteEv (Z_to_bv 64 1)) buf) (t_writes bufs T).
Proof. reflexivity. Qed.
Lemma t_writes_ch_cons : forall ch buf bufs T,
  t_writes_ch ch (buf :: bufs) T
  = t_emit (map (WriteEv ch) buf) (t_writes_ch ch bufs T).
Proof. reflexivity. Qed.

(** Every emit-chain shape contains the empty trace. *)
Lemma t_emit_has_nil : forall e T, t_emit e T [].
Proof. intros e T. left. apply is_prefix_nil. Qed.

Lemma t_writes_ch_exit_has_nil : forall ch bufs code fs,
  t_writes_ch ch bufs (t_exit code fs) [].
Proof.
  intros ch [|b bs] code fs; cbn [t_writes_ch fold_right];
    apply t_emit_has_nil.
Qed.

(** The bridge to the hand-written shapes' spelling of the same set:
    [CatSim]'s "prefixes of [wevents bufs ++ [ExitEv code fs]]". *)
Lemma t_writes_ch_exit_iff : forall ch bufs code fs tr,
  t_writes_ch ch bufs (t_exit code fs) tr
  <-> is_prefix tr (wevents_ch ch bufs ++ [ExitEv code fs]).
Proof.
  intros ch bufs; induction bufs as [|buf bufs IH]; intros code fs tr.
  - cbn [wevents_ch app]. unfold t_writes_ch, fold_right, t_exit, t_emit, t_nil.
    split.
    + intros [H | (tr' & -> & ->)]; [exact H | rewrite app_nil_r; apply is_prefix_refl].
    + intro H. left. exact H.
  - rewrite t_writes_ch_cons. cbn [wevents_ch]. rewrite <- app_assoc.
    unfold t_emit at 1. split.
    + intros [H | (tr' & -> & Hc)].
      * apply is_prefix_app_r; exact H.
      * apply is_prefix_app_mono. apply IH. exact Hc.
    + intro H. apply is_prefix_app_split in H as [H | (tr' & -> & H)].
      * left; exact H.
      * right. exists tr'. split; [reflexivity | apply IH; exact H].
Qed.

Lemma t_writes_exit_iff : forall bufs code fs tr,
  t_writes bufs (t_exit code fs) tr
  <-> is_prefix tr (wevents bufs ++ [ExitEv code fs]).
Proof.
  intros bufs code fs tr. unfold t_writes.
  rewrite t_writes_ch_exit_iff, wevents_ch_fd1. reflexivity.
Qed.

(** A single retry-loop write node collapses to one [t_emit] of the
    whole buffer: the per-delivery alternatives denote the same set. *)
Lemma t_alt_wall : forall (ch : word) (rest : list byte) (T : TSet),
  T [] -> (1 <= length rest)%nat ->
  t_eq (t_alt (fun i : wr_index rest =>
          t_emit (map (WriteEv ch) (firstn (proj1_sig i) rest))
                 (t_emit (map (WriteEv ch) (skipn (proj1_sig i) rest)) T)))
       (t_emit (map (WriteEv ch) rest) T).
Proof.
  intros ch rest T HT Hnb tr. split.
  - intros [[n [Hn1 Hn2]] Hi]. cbn [proj1_sig] in Hi.
    destruct Hi as [Hp | (tr1 & -> & Hi)].
    + left. eapply is_prefix_trans; [exact Hp|].
      rewrite <- (firstn_skipn n rest) at 2. rewrite map_app.
      apply is_prefix_app_r. apply is_prefix_refl.
    + destruct Hi as [Hp | (tr2 & -> & Ht)].
      * left.
        rewrite <- (firstn_skipn n rest) at 2. rewrite map_app.
        apply is_prefix_app_mono. exact Hp.
      * right. exists tr2. split; [|exact Ht].
        rewrite app_assoc, <- map_app, firstn_skipn. reflexivity.
  - intros [Hp | (tr' & -> & Ht)].
    + exists (wr_full rest Hnb). unfold wr_full. cbn [proj1_sig].
      rewrite firstn_all. left. exact Hp.
    + exists (wr_full rest Hnb). unfold wr_full. cbn [proj1_sig].
      rewrite firstn_all, skipn_all. right.
      exists tr'. split; [reflexivity|].
      cbn [map]. right. exists tr'. split; [reflexivity | exact Ht].
Qed.

(** The bridge to the hand-written shapes' spelling of the same set:
    [CatSim]'s "prefixes of [full ++ [ExitEv code fs]] over the delivery
    choices [wpick ch bufs full]".  Nonemptiness of every buffer (which
    every realized shape has, [CatSim.to_wexit_bufs_nonempty]) is what
    makes the two spellings agree: an empty buffer empties BOTH sides
    from that point on.

    This is what [t_writes_ch_pick] DENOTES, and it is the per-delivery
    twin of [t_writes_ch_exit_iff] above.  The algebra states what each of its
    shapes means: that one is about the full-delivery shape, this one about the
    shape with short writes.  [realizes_obs_iff] reaches the same set without
    it. *)
Lemma t_writes_ch_pick_exit_iff : forall ch bufs code fs tr,
  Forall (fun b => (1 <= length b)%nat) bufs ->
  (fold_right (t_write_ch ch) (t_exit code fs) bufs tr
   <-> exists full, wpick ch bufs full /\
       is_prefix tr (full ++ [ExitEv code fs])).
Proof.
  intros ch bufs code fs tr Hall; revert tr;
    induction Hall as [|buf bufs Hnb Hall IH]; intros tr.
  - cbn [fold_right]. unfold t_exit, t_emit, t_nil.
    split.
    + intros [H | (tr' & -> & ->)].
      * exists []. split; [apply wp_nil | exact H].
      * exists []. split; [apply wp_nil|].
        rewrite app_nil_r. cbn [app]. apply is_prefix_refl.
    + intros (full & Hw & Hp). inversion Hw; subst full.
      left. exact Hp.
  - cbn [fold_right]. unfold t_write_ch at 1, t_alt at 1.
    split.
    + intros [[n [Hn1 Hn2]] Hi]. cbn [proj1_sig] in Hi.
      destruct Hi as [H | (tr' & -> & Hc)].
      * exists (map (WriteEv ch) (firstn n buf) ++ wevents_ch ch bufs).
        split; [apply wp_cons; [exact Hn1 | exact Hn2 | apply wpick_wevents; exact Hall]|].
        rewrite <- app_assoc.
        eapply is_prefix_trans; [exact H | apply is_prefix_app_r; apply is_prefix_refl].
      * apply IH in Hc. destruct Hc as (full & Hw & Hp).
        exists (map (WriteEv ch) (firstn n buf) ++ full).
        split; [apply wp_cons; assumption|].
        rewrite <- app_assoc. apply is_prefix_app_mono. exact Hp.
    + intros (full & Hw & Hp).
      inversion Hw as [|buf' bufs' n tr0 Hn1 Hn2 Hw0]; subst.
      rewrite <- app_assoc in Hp.
      apply is_prefix_app_split in Hp as [Hp | (tr' & -> & Hp)].
      * exists (exist _ n (conj Hn1 Hn2)). cbn [proj1_sig]. left. exact Hp.
      * exists (exist _ n (conj Hn1 Hn2)). cbn [proj1_sig]. right.
        exists tr'. split; [reflexivity|].
        apply IH. exists tr0. split; assumption.
Qed.

Lemma t_writes_pick_exit_iff : forall bufs code fs tr,
  Forall (fun b => (1 <= length b)%nat) bufs ->
  (t_writes_pick bufs (t_exit code fs) tr
   <-> exists full, wpick (Z_to_bv 64 1) bufs full /\
       is_prefix tr (full ++ [ExitEv code fs])).
Proof. intros. apply t_writes_ch_pick_exit_iff. assumption. Qed.

(** [MmapSim.two_traces] is the binary alternative of two write-then-exit
    shapes (on all-nonempty buffer lists). *)
Lemma two_traces_t_alt2 : forall bf cf bs cs fs tr,
  t_alt2 (t_writes bf (t_exit cf fs)) (t_writes bs (t_exit cs fs)) tr
  <-> TraceLemmas_MmapAndAllocSim.MmapSim.two_traces bf cf bs cs fs tr.
Proof.
  intros. unfold t_alt2, TraceLemmas_MmapAndAllocSim.MmapSim.two_traces.
  rewrite !t_writes_exit_iff. reflexivity.
Qed.

(* =========================================================================
   LAYER 2 — realization
   ========================================================================= *)

Section WithSegs.
Variable segs : list Segment.

(** The syscall/step boundary interface.  A node at configuration [c] is
    characterized by an index type [I] of RESOLUTIONS, the events each
    resolution emits, and the successor configuration each resolution
    reaches.  [node_ok] says the set of admissible transitions is EXACTLY
    that — which in particular rules out [SError], and hence rules out
    both faults and unmodeled configurations, at this node.

    This is the ONLY thing a per-binary proof (symbolic executor, Hoare
    logic, hand-written [step_*] chain) must supply about a syscall: the
    [*_ok] lemma is clause 1, the [sstep_*_inv] lemma is clause 2. *)
Definition node_ok (c : config) (I : Type)
    (evs : I -> list event) (nx : I -> config) : Prop :=
  (forall i, sstep segs c (evs i) (SNext (nx i)))
  /\ (forall e st, sstep segs c e st -> exists i, e = evs i /\ st = SNext (nx i)).

(** The one reachability relation. *)
Inductive realizes : config -> TSet -> Prop :=
| rz_node : forall c (I : Type) (evs : I -> list event) (nx : I -> config)
                   (T : I -> TSet) (i0 : I),
    node_ok c I evs nx ->
    (forall i, realizes (nx i) (T i)) ->
    realizes c (t_alt (fun i => t_emit (evs i) (T i)))
| rz_halt : forall c,
    m_halted (cfg_model c) <> None ->
    realizes c t_nil
| rz_conseq : forall c T T',
    realizes c T -> t_eq T T' -> realizes c T'.

(* -------------------------------------------------------------------------
   Structural facts: every realized shape is nonempty and prefix-closed.
   ------------------------------------------------------------------------- *)

Lemma realizes_nonempty : forall c T, realizes c T -> T [].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq].
  - exists i0. left. apply is_prefix_nil.
  - reflexivity.
  - apply Heq. exact IH.
Qed.

Lemma realizes_pclosed : forall c T, realizes c T ->
  forall tr tr', T tr -> is_prefix tr' tr -> T tr'.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr tr' HT Hp.
  - destruct HT as [i [Hpre | (tr0 & -> & HT0)]]; exists i.
    + left. eapply is_prefix_trans; eauto.
    + apply is_prefix_app_split in Hp as [Hp | (tr0' & -> & Hp)].
      * left. exact Hp.
      * right. exists tr0'. split; [reflexivity | eapply IH; eauto].
  - unfold t_nil in *. subst tr. apply is_prefix_nil_r in Hp. exact Hp.
  - apply Heq. eapply IH; [apply Heq; exact HT | exact Hp].
Qed.

(* -------------------------------------------------------------------------
   Soundness: every reachable trace is in the shape.
   ------------------------------------------------------------------------- *)

Lemma realizes_star_only : forall c T, realizes c T ->
  forall tr c', star segs c tr c' -> T tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr c' Hstar.
  - inversion Hstar as [|c1 e c2 tr2 c3 Hss Hstar2]; subst.
    + exists i0. left. apply is_prefix_nil.
    + destruct Hnode as [_ Hsound].
      destruct (Hsound e (SNext c2) Hss) as (i & -> & Heq2).
      inversion Heq2; subst c2.
      exists i. right. exists tr2. split; [reflexivity | eapply IH; exact Hstar2].
  - destruct (star_halted_nil segs c tr c' Hh Hstar) as [-> _]. reflexivity.
  - apply Heq. eapply IH; exact Hstar.
Qed.

(* -------------------------------------------------------------------------
   Completeness: every trace in the shape is admitted.
   ------------------------------------------------------------------------- *)

Lemma realizes_admits : forall c T, realizes c T ->
  forall tr, T tr -> obs_trace segs c tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr HT.
  - destruct Hnode as [Hcomp _].
    destruct HT as [i [Hpre | (tr0 & -> & HT0)]].
    + exists (evs i), (nx i). split; [apply star_one; apply Hcomp | exact Hpre].
    + destruct (IH i tr0 HT0) as (tr'' & c'' & Hstar & Hp).
      exists (evs i ++ tr''), c''.
      split; [eapply star_step; [apply Hcomp | exact Hstar] | apply is_prefix_app_mono; exact Hp].
  - unfold t_nil in HT; subst tr. apply obs_trace_nil.
  - apply IH. apply Heq. exact HT.
Qed.

(** The master observation theorem: shape membership IS trace-prefix-set
    membership, with no closure operator on either side. *)
Theorem realizes_obs_iff : forall c T, realizes c T ->
  forall tr, obs_trace segs c tr <-> T tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H tr. split.
  - intros (tr' & c' & Hstar & Hp).
    eapply realizes_pclosed; [exact H | eapply realizes_star_only; eauto | exact Hp].
  - apply realizes_admits; exact H.
Qed.

(* -------------------------------------------------------------------------
   No error.
   ------------------------------------------------------------------------- *)

Lemma sstep_halted_none : forall c e st,
  sstep segs c e st -> m_halted (cfg_model c) = None.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros c e st H; inversion H; subst; cbn; assumption. Qed.

Lemma realizes_step : forall c T e c',
  realizes c T -> sstep segs c e (SNext c') -> exists T', realizes c' T'.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T e c' H; revert e c';
  induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros e c' Hss.
  - destruct Hnode as [_ Hsound].
    destruct (Hsound e (SNext c') Hss) as (i & _ & Heq2).
    inversion Heq2; subst c'. exists (T i). apply Hcont.
  - exfalso. apply Hh. eapply sstep_halted_none; exact Hss.
  - eapply IH; exact Hss.
Qed.

Lemma realizes_no_sserror : forall c T e,
  realizes c T -> ~ sstep segs c e SError.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T e H; revert e;
  induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros e Hss.
  - destruct Hnode as [_ Hsound].
    destruct (Hsound e SError Hss) as (i & _ & Hbad). discriminate.
  - apply Hh. eapply sstep_halted_none; exact Hss.
  - eapply IH; exact Hss.
Qed.

(* -------------------------------------------------------------------------
   The omni reading of [realizes]
   ------------------------------------------------------------------------- *)

(** [realizes] is already an exact omni judgment — [node_ok] says the
    admissible transitions are EXACTLY the indexed family — so both
    coinductive judgments of [OmniRun] fall out of one induction over
    the shape: every finite prefix is in the shape ([cosafe], from
    [realizes_star_only] through [OmniRun.star_cosafe]) and every
    execution that ends halts with its trace in the shape ([coexec],
    by induction over the shape).  The "admits" half,
    [realizes_admits], is the existential one and stays as it is. *)
Lemma realizes_cosafe : forall c T, realizes c T -> cosafe segs c T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H. apply star_cosafe.
  intros tr c' Hstar. exact (realizes_star_only c T H tr c' Hstar).
Qed.

Theorem realizes_coexec : forall c T, realizes c T ->
  OmniRun.coexec segs c (fun tr o => T tr /\ ~ is_error o).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H.
  induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq].
  - apply coexec_step.
    + destruct Hnode as [Hcomp _]. eapply sstep_halted_none. apply (Hcomp i0).
    + intros e Hss. exfalso. destruct Hnode as [_ Hsound].
      destruct (Hsound e SError Hss) as (i & _ & Hbad). discriminate Hbad.
    + intros e c' Hss. destruct Hnode as [_ Hsound].
      destruct (Hsound e (SNext c') Hss) as (i & -> & Heq2).
      inversion Heq2; subst c'.
      eapply coexec_conseq; [exact (IH i) |].
      intros tr o (HT & Hno). split; [| exact Hno].
      exists i. right. exists tr. split; [reflexivity | exact HT].
  - apply coexec_halt; [exact Hh | split; [reflexivity | exact (fun h => h)]].
  - eapply coexec_conseq; [exact IH |].
    intros tr o (HT & Hno). split; [apply Heq; exact HT | exact Hno].
Qed.

Theorem realizes_no_error : forall c T, realizes c T -> ~ reaches_error segs c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H. apply coexec_no_error.
  eapply coexec_conseq; [exact (realizes_coexec c T H) |].
  intros tr o (_ & Hno). exact Hno.
Qed.

(** Bites.  A realised shape never takes the escape: [OmniRun.exec … errors]
    is refuted, because the one execution it would be realised by
    ([OmniRun.exec_realizes]) ends in an error and [realizes_coexec] says
    no ending execution does. *)
Lemma realizes_not_errors : forall c T, realizes c T -> ~ OmniRun.exec segs c errors.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H Hex.
  destruct (exec_realizes _ _ _ Hex) as (tr & o & Hm & Herr).
  exact (proj2 (coexec_sound _ _ _ _ Hm _ (realizes_coexec c T H)) Herr).
Qed.

(** ... and every trace of the shape is really produced, so a prefix
    postcondition that excludes one of them — prefix-closed, hence a
    candidate for [OmniEquivalence.omni_trace_equiv] — is refuted. *)
Lemma realizes_refutes_excluding : forall c T tr,
  realizes c T -> T tr -> ~ cosafe segs c (fun tr' => ~ is_prefix tr tr').
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T tr H HT Hc.
  destruct (realizes_admits c T H tr HT) as (tr' & c' & Hstar & Hp).
  exact (cosafe_star _ _ _ _ _ Hc Hstar Hp).
Qed.

(* =========================================================================
   Combinators — every one is continuation-polymorphic
   ========================================================================= *)

Lemma t_alt_unit : forall (f : unit -> TSet), t_eq (t_alt f) (f tt).
Proof using . ltac2:(PinC.pin_clear []).
  intros f tr. split; [intros [[] Hf]; exact Hf | intro Hf; exists tt; exact Hf].
Qed.

(** A silent [unit]-indexed node collapses to its continuation. *)
Lemma rz_silent1 : forall c c' T,
  node_ok c unit (fun _ => []) (fun _ => c') ->
  realizes c' T ->
  realizes c T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c c' T Hnode Hc.
  apply (rz_conseq c (t_alt (fun _ : unit => t_emit [] T))).
  - apply (rz_node c unit (fun _ => []) (fun _ => c') (fun _ => T) tt Hnode).
    intros []; exact Hc.
  - eapply t_eq_trans;
      [ apply (t_alt_unit (fun _ : unit => t_emit [] T))
      | apply t_emit_nil_eq; eapply realizes_nonempty; exact Hc ].
Qed.

(** A silent node whose every resolution continues as the SAME shape.
    [rz_silent1] is the [unit] case; a node whose resolutions a program
    cannot tell apart — an [munmap] that answers -ENOMEM beside the cut,
    with the same output either way — needs this one. *)
Lemma rz_silent_all : forall c (I : Type) (nx : I -> config) (T : TSet) (i0 : I),
  node_ok c I (fun _ => []) nx ->
  (forall i, realizes (nx i) T) ->
  realizes c T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c I nx T i0 Hnode HT.
  assert (HT0 : T []) by (eapply realizes_nonempty; apply (HT i0)).
  apply (rz_conseq c (t_alt (fun _ : I => t_emit [] T))).
  - apply (rz_node c I (fun _ => []) nx (fun _ => T) i0 Hnode).
    intros i; exact (HT i).
  - intro tr. split.
    + intros [i Hi]. exact (proj1 (t_emit_nil_eq T HT0 tr) Hi).
    + intro H. exists i0. exact (proj2 (t_emit_nil_eq T HT0 tr) H).
Qed.

(** A [unit]-indexed node emitting a block. *)
Lemma rz_emit1 : forall c c' e T,
  node_ok c unit (fun _ => e) (fun _ => c') ->
  realizes c' T ->
  realizes c (t_emit e T).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c c' e T Hnode Hc.
  apply (rz_conseq c (t_alt (fun _ : unit => t_emit e T))).
  - apply (rz_node c unit (fun _ => e) (fun _ => c') (fun _ => T) tt Hnode).
    intros []; exact Hc.
  - apply t_alt_unit.
Qed.

(** A SILENT two-way nondeterministic node: the resolutions split into two
    groups, each group's members all continuing as the same shape.  This is
    the mmap/brk pattern. *)
Lemma rz_alt2 : forall c (IA IB : Type) (nx : IA + IB -> config) (A B : TSet)
                       (a0 : IA) (b0 : IB),
  node_ok c (IA + IB) (fun _ => []) nx ->
  (forall i, realizes (nx (inl i)) A) ->
  (forall i, realizes (nx (inr i)) B) ->
  realizes c (t_alt2 A B).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c IA IB nx A B a0 b0 Hnode HA HB.
  assert (HA0 : A []) by (eapply realizes_nonempty; apply (HA a0)).
  assert (HB0 : B []) by (eapply realizes_nonempty; apply (HB b0)).
  apply (rz_conseq c
    (t_alt (fun i : IA + IB =>
              t_emit [] (match i with inl _ => A | inr _ => B end)))).
  - apply (rz_node c (IA + IB) (fun _ => []) nx
             (fun i => match i with inl _ => A | inr _ => B end) (inl a0) Hnode).
    intros [i|i]; [apply HA | apply HB].
  - intro tr. unfold t_alt2. split.
    + intros [[i|i] Hi];
        [ left; exact (proj1 (t_emit_nil_eq A HA0 tr) Hi)
        | right; exact (proj1 (t_emit_nil_eq B HB0 tr) Hi) ].
    + intros [H | H];
        [ exists (inl a0); exact (proj2 (t_emit_nil_eq A HA0 tr) H)
        | exists (inr b0); exact (proj2 (t_emit_nil_eq B HB0 tr) H) ].
Qed.

(* -------------------------------------------------------------------------
   Concrete nodes: instruction step, write(1), exit, munmap, mmap.
   ------------------------------------------------------------------------- *)

Lemma node_instr : forall ms model ms',
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  node_ok (mkCfg ms model) unit (fun _ => []) (fun _ => mkCfg ms' model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model ms' Hh Hlazy Hsvc Hstep. split.
  - intros []. apply (sstep_instr segs ms model ms' model);
      [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  - intros e st Hss.
    destruct (sstep_instr_inv segs ms model ms' e st Hlazy Hsvc Hstep Hss) as [-> ->].
    exists tt. split; reflexivity.
Qed.

Lemma rz_step : forall ms model ms' T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  realizes (mkCfg ms' model) T ->
  realizes (mkCfg ms model) T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model ms' T Hh Hlazy Hsvc Hstep Hc.
  eapply rz_silent1; [apply node_instr; eassumption | exact Hc].
Qed.

Lemma rz_msteps : forall ms ms' model T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  realizes (mkCfg ms' model) T ->
  realizes (mkCfg ms model) T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model T Hh Hlazy Hms;
    induction Hms as [ms | ms ms1 ms2 Hsvc Hstep Hms IH];
    intro Hc; [exact Hc|].
  eapply rz_step; [exact Hh | exact Hlazy | exact Hsvc | exact Hstep
                  | apply IH; exact Hc].
Qed.

(** The [write(1, buf, len)] node: one resolution per delivered length
    (any nonempty prefix of the buffer). *)
Lemma node_write1 : forall ms model x8 buf,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  (* the range [vfs_write]'s [access_ok] accepts; see [CatSim.write1_check_n] *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= length buf)%nat ->
  node_ok (mkCfg ms model) (wr_index buf)
          (fun i => map (WriteEv (Z_to_bv 64 1)) (firstn (proj1_sig i) buf))
          (fun i => mkCfg (advance_past_svc
                             (set_gpr0 ms (len_word (firstn (proj1_sig i) buf))))
                          model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 buf Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hbm Hnb. split.
  - intros [n [Hn1 Hn2]]. cbn [proj1_sig].
    rewrite <- (apply_effect_copyins_no_write ms (len_word (firstn n buf))
                  [(ms_gpr ms 1, n)]).
    apply (sstep_syscall segs ms model x8
             (with_copyins [(ms_gpr ms 1, n)]
                (mkEffect (len_word (firstn n buf)) [] [])) model
             model (map (WriteEv (Z_to_bv 64 1)) (firstn n buf))).
    + exact Hh.
    + exact Hsvc.
    + apply write1_ok_n; assumption.
    + exact Hh.
    + apply materialize_model_accesses_no_lazy. exact Hlazy.
  - intros e st Hss.
    destruct (sstep_write_inv segs ms model x8 buf e st
                Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hbm Hnb Hss)
      as (n & Hn1 & Hn2 & -> & ->).
    exists (exist _ n (conj Hn1 Hn2)). split; reflexivity.
Qed.

Lemma rz_write1 : forall ms model x8 buf T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= length buf)%nat ->
  (forall n, (1 <= n)%nat -> (n <= length buf)%nat ->
     realizes (mkCfg (advance_past_svc (set_gpr0 ms (len_word (firstn n buf)))) model) T) ->
  realizes (mkCfg ms model) (t_write_ch (Z_to_bv 64 1) buf T).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 buf T Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hbm Hnb Hc.
  unfold t_write_ch.
  apply (rz_node (mkCfg ms model) (wr_index buf)
           (fun i => map (WriteEv (Z_to_bv 64 1)) (firstn (proj1_sig i) buf))
           (fun i => mkCfg (advance_past_svc
                              (set_gpr0 ms (len_word (firstn (proj1_sig i) buf))))
                           model)
           (fun _ => T) (wr_full buf Hnb)).
  - apply (node_write1 ms model x8 buf); assumption.
  - intros [n [Hn1 Hn2]]. cbn [proj1_sig]. apply Hc; assumption.
Qed.

(** The [exit] leaf. *)
Lemma rz_exit : forall ms model x8,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  is_exit_no x8 ->
  realizes (mkCfg ms model)
           (t_exit (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 Hh Hsvc Hx8.
  set (code := bv_and (ms_gpr ms 0) (Z_to_bv 64 255)).
  unfold t_exit.
  eapply (rz_emit1 (mkCfg ms model) (mkCfg ms (with_halted code model))).
  - split.
    + intros []. cbn.
      replace [ExitEv code (m_fs model)]
        with ([] ++ [ExitEv code (m_fs (with_halted code model))]) by reflexivity.
      apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
               (with_halted code model) [] code);
        [exact Hh | exact Hsvc
         | apply (exit_dispatch_ok (sys_input segs ms x8) model);
           rewrite in_sysno_sys_input; exact Hx8
         | reflexivity
         | apply m_killed_with_halted ].
    + intros e st Hss.
      destruct (sstep_exit_inv segs ms model x8 e st Hh Hsvc Hx8 Hss) as [-> ->].
      exists tt. split; reflexivity.
  - apply rz_halt. cbn. discriminate.
Qed.

(** The [munmap] node (silent, model-changing), with the two answers its
    arm admits: a refusal from [munmap_errnos], which changes nothing,
    and the cut.  Both continue as the same shape: a program whose
    output differs between them is not described by this node. *)
Lemma rz_munmap : forall ms model x8 T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  (forall e, In e munmap_errnos ->
     realizes (mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model) T) ->
  realizes (mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                  (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)) T ->
  realizes (mkCfg ms model) T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 T Hh Hlazy Hsvc Hno Hargs HA HB.
  apply (rz_silent_all (mkCfg ms model) ({e : Z | In e munmap_errnos} + unit)
           (fun i => match i with
              | inl (exist _ e _) =>
                  mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model
              | inr _ =>
                  mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                        (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)
              end) T (inr tt)).
  - split.
    + intros [[e He] | []]; cbn.
      * rewrite <- (apply_effect_no_write ms (errno_ret e)).
        apply (sstep_syscall segs ms model x8 (mkEffect (errno_ret e) [] [])
                 model model []).
        -- exact Hh.
        -- exact Hsvc.
        -- apply munmap_fail_ok; assumption.
        -- exact Hh.
        -- apply materialize_model_accesses_no_lazy. exact Hlazy.
      * apply (sstep_syscall segs ms model x8 (munmap_eff ms)
                 (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)
                 (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []).
        -- exact Hh.
        -- exact Hsvc.
        -- apply munmap_ok; assumption.
        -- rewrite munmap_model_halted; exact Hh.
        -- apply materialize_model_accesses_no_lazy.
           exact (munmap_model_no_lazy _ _ _ Hlazy).
    + intros e st Hss.
      destruct (sstep_munmap_inv segs ms model x8 e st Hh Hlazy Hsvc Hno Hargs Hss)
        as [-> [(er & Her & ->) | ->]].
      * exists (inl (exist _ er Her)). split; reflexivity.
      * exists (inr tt). split; reflexivity.
  - intros [[e He] | []]; cbn; [exact (HA e He) | exact HB].
Qed.

(** The [mmap] node: the two-resolution silent nondeterministic node.
    Failure resolutions (an errno from [mmap_errnos]) continue as [A];
    success resolutions (a grantable address) continue as [B]. *)
Lemma rz_mmap : forall ms model x8 A B,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  (forall e, In e mmap_errnos ->
     realizes (mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model) A) ->
  (forall a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
     realizes (mkCfg (advance_past_svc
                       (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
                     (mmap_model a (page_round_up (ms_gpr ms 1)) model)) B) ->
  (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true) ->
  realizes (mkCfg ms model) (t_alt2 A B).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 A B Hh Hlazy Hsvc Hno Hargs Hdecl HA HB Hex.
  set (n := page_round_up (ms_gpr ms 1)).
  set (nZ := page_round_up_Z (bv_unsigned (ms_gpr ms 1))).
  destruct Hex as [a0 Ha0].
  pose (IA := {e : Z | In e mmap_errnos}).
  pose (IB := {a : word | grant_ok (ms_gpr ms 0) model a nZ = true}).
  pose (nx := fun (i : IA + IB) =>
    match i with
    | inl (exist _ e _) => mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model
    | inr (exist _ a _) =>
        mkCfg (advance_past_svc (apply_effect ms (mkEffect a [] [(a, n)])))
              (mmap_model a n model)
    end).
  apply (rz_alt2 (mkCfg ms model) IA IB nx A B
           (exist _ ENOMEM ENOMEM_in_mmap_errnos) (exist _ a0 Ha0)).
  - split.
    + intros [[e He] | [a Ha]]; cbn.
      * rewrite <- (apply_effect_no_write ms (errno_ret e)).
        apply (sstep_syscall segs ms model x8 (mkEffect (errno_ret e) [] [])
                 model model []).
        -- exact Hh.
        -- exact Hsvc.
        -- apply mmap_fail_ok; assumption.
        -- exact Hh.
        -- apply materialize_model_accesses_no_lazy. exact Hlazy.
      * apply (sstep_syscall segs ms model x8 (mkEffect a [] [(a, n)])
                 (mmap_model a n model) (mmap_model a n model) []).
        -- exact Hh.
        -- exact Hsvc.
        -- apply mmap_succ_ok; assumption.
        -- rewrite mmap_model_halted; exact Hh.
        -- apply materialize_model_accesses_no_lazy.
           exact (eq_trans (mmap_model_lazy _ _ _) Hlazy).
    + intros e st Hss.
      destruct (sstep_mmap_inv segs ms model x8 e st Hh Hlazy Hsvc Hno Hargs Hdecl Hss)
        as [-> [(er & Her & ->) | (a & Ha & ->)]].
      * exists (inl (exist _ er Her)). split; reflexivity.
      * exists (inr (exist _ a Ha)). split; reflexivity.
  - intros [e He]; cbn. apply HA; exact He.
  - intros [a Ha]; cbn. apply HB; exact Ha.
Qed.

End WithSegs.

(* =========================================================================
   The master equivalence theorem
   ========================================================================= *)

(** A source and a target realizing the SAME shape are equivalent, and the
    source is covered by the model.  It stands for the
    [*_strong_equiv] lemma of each other shape module: there is one theorem, and the
    shape is the only thing the two per-binary proofs must agree on. *)
(** The omni ingredients of the master theorem, one per conjunct. *)
Lemma shape_omni_corun :
  forall segs pc ph sp brk0 mb rnd (lim : Z) (T : TSet) (inp : ProcInput),
  realizes (run_segments segs inp sp mb) (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) T ->
  omni_corun (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp
    (fun tr o => T tr /\ ~ is_error o).
Proof. intros. cbn [omni_corun]. apply realizes_coexec; assumption. Qed.

Lemma shape_omni_cosafe :
  forall segs pc ph sp brk0 mb rnd (lim : Z) (T : TSet) (inp : ProcInput),
  realizes (run_segments segs inp sp mb) (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) T ->
  omni_cosafe (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp T.
Proof. intros. cbn [omni_cosafe]. apply realizes_cosafe; assumption. Qed.

(** Two realisations of the same shape agree on every prefix-closed
    postcondition: the refinement pair, each side's trace set being the
    shape. *)
Lemma shape_omni_trace_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd (rlim : Z)
         target_segs apc aph asp abrk amb arnd (alim : Z)
         (T : TSet) (inp : ProcInput),
  realizes (run_segments source_segs inp rsp rmb)
    (init_config (run_segments source_segs inp rsp rmb) rpc rph rsp rbrk rmb rrnd rlim inp) T ->
  realizes (run_segments target_segs inp asp amb)
    (init_config (run_segments target_segs inp asp amb) apc aph asp abrk amb arnd alim inp) T ->
  omni_trace_equiv (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd)
                   (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    T inp Hsource Htarget.
  apply omni_trace_equiv_refinement. cbn [run bh_traces omni_cosafe]. split.
  - apply (cosafe_obs_iff _ _ _ (obs_trace_is_prefix_closed _ _)).
    intros tr Hobs. apply (realizes_obs_iff _ _ _ Htarget).
    apply (realizes_obs_iff _ _ _ Hsource). exact Hobs.
  - apply (cosafe_obs_iff _ _ _ (obs_trace_is_prefix_closed _ _)).
    intros tr Hobs. apply (realizes_obs_iff _ _ _ Hsource).
    apply (realizes_obs_iff _ _ _ Htarget). exact Hobs.
Qed.

Lemma shape_omni_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd (rlim : Z)
         target_segs apc aph asp abrk amb arnd (alim : Z)
         (T : TSet) (inp : ProcInput),
  realizes (run_segments source_segs inp rsp rmb)
    (init_config (run_segments source_segs inp rsp rmb) rpc rph rsp rbrk rmb rrnd rlim inp) T ->
  realizes (run_segments target_segs inp asp amb)
    (init_config (run_segments target_segs inp asp amb) apc aph asp abrk amb arnd alim inp) T ->
  omni_equiv (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd)
             (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    T inp Hsource Htarget.
  right. split.
  - eapply shape_omni_trace_equiv; eassumption.
  - eapply coexec_conseq; [apply (shape_omni_corun _ _ _ _ _ _ _ _ _ _ Htarget) |].
    intros tr o (_ & Hno). exact Hno.
Qed.

(** The master theorem in omni shape: at the two role budgets, a source
    and a target realizing the SAME shape satisfy
    [OmniEquivalence.omni_strong_equiv]. *)
Theorem shape_omni_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
         (T : TSet) (inp : ProcInput),
  realizes (run_segments source_segs inp rsp rmb)
    (init_config (run_segments source_segs inp rsp rmb) rpc rph rsp rbrk rmb rrnd
       source_alloc_limit inp) T ->
  realizes (run_segments target_segs inp asp amb)
    (init_config (run_segments target_segs inp asp amb) apc aph asp abrk amb arnd
       target_alloc_limit inp) T ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd T inp
    Hsource Htarget.
  split.
  - cbn [image_run_segments img_segments en_sp en_mmap_base].
    eapply coexec_conseq; [apply (shape_omni_corun _ _ _ _ _ _ _ _ _ _ Hsource) |].
    intros tr o (_ & Hno). exact (never_errors_covered _ _ _ Hno).
  - eapply shape_omni_equiv; eassumption.
Qed.

(** A source and a target realizing the SAME shape are equivalent, and the
    source is covered by the model.  It stands for the
    [*_strong_equiv] lemma of each other shape module: there is one theorem, and the
    shape is the only thing the two per-binary proofs must agree on.
    From the omni ingredients above through the compat [iff]s. *)
Theorem shape_strong_equiv :
  forall source_segs rpc rph rsp rbrk rmb rrnd (rlim : Z)
         target_segs apc aph asp abrk amb arnd (alim : Z)
         (T : TSet) (inp : ProcInput),
  realizes (run_segments source_segs inp rsp rmb)
    (init_config (run_segments source_segs inp rsp rmb) rpc rph rsp rbrk rmb rrnd rlim inp) T ->
  realizes (run_segments target_segs inp asp amb)
    (init_config (run_segments target_segs inp asp amb) apc aph asp abrk amb arnd alim inp) T ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    T inp Hsource Htarget.
  split.
  - apply modeled_iff. cbn [image_run_segments img_segments en_sp en_mmap_base].
    eapply coexec_conseq; [apply (shape_omni_corun _ _ _ _ _ _ _ _ _ _ Hsource) |].
    intros tr o (_ & Hno). exact (never_errors_covered _ _ _ Hno).
  - apply equiv_iff. eapply shape_omni_equiv; eassumption.
Qed.

(* =========================================================================
   Sanity: the shapes of [CatSim] and [MmapSim] are instances
   ========================================================================= *)

(** [CatSim.to_wexit] realizes [t_writes_pick bufs (t_exit code fs)]. *)
Lemma cat_realizes : forall segs ms model bufs code,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  to_wexit segs ms bufs code ->
  bufs_modeled bufs ->
  realizes segs (mkCfg ms model) (t_writes_pick bufs (t_exit code (m_fs model))).
Proof.
  intros segs ms model bufs code Hh Hlazy Hfd Hte. revert model Hh Hlazy Hfd.
  induction Hte as
    [ms x8 Hsvc Hx8
    | ms x8 buf bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH
    | ms ms' bufs code Hsvc Hstep Hte IH];
    intros model Hh Hlazy Hfd Hbm.
  - rewrite t_writes_pick_nil. eapply rz_exit; eassumption.
  - apply Forall_cons_iff in Hbm as [Hb Hbs].
    rewrite t_writes_pick_cons. eapply rz_write1; try eassumption.
    intros n Hn1 Hn2. apply IH; assumption.
  - eapply rz_step; try eassumption. apply IH; assumption.
Qed.

(** [MmapSim.twm] (writes / munmap / exit) realizes the same shape. *)
(* -------------------------------------------------------------------------
   Wall nodes: a put-style retry loop collapses to ONE [t_emit] of the
   full buffer.
   ------------------------------------------------------------------------- *)

(** The exit straight line realizes the exit leaf (no fd needed). *)
Lemma exitline_realizes_aux : forall segs ms bufs code model,
  to_wexit segs ms bufs code -> bufs = [] ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  realizes segs (mkCfg ms model) (t_exit code (m_fs model)).
Proof.
  intros segs ms bufs code model Hte.
  induction Hte as
    [ms x8 Hsvc Hx8
    | ms x8 buf bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH
    | ms ms' bufs code Hsvc Hstep Hte IH]; intros Hbufs Hh;
    [| discriminate Hbufs |]; intro Hlazy.
  - eapply rz_exit; eassumption.
  - eapply rz_step; [exact Hh | exact Hlazy | exact Hsvc | exact Hstep |].
    apply IH; [solve [assumption | reflexivity] | exact Hh | exact Hlazy].
Qed.

Lemma exitline_realizes : forall segs ms code model,
  to_wexit segs ms [] code ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  realizes segs (mkCfg ms model) (t_exit code (m_fs model)).
Proof.
  intros segs ms code model Hte Hh Hlazy.
  exact (exitline_realizes_aux segs ms [] code model Hte eq_refl Hh Hlazy).
Qed.

Lemma rz_wall1_mut : forall segs model,
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  (forall ms rest k, to_wall segs (Z_to_bv 64 1) ms rest k ->
     buf_modeled rest ->
     forall T : TSet, T [] ->
     (forall ms', k ms' -> realizes segs (mkCfg ms' model) T) ->
     realizes segs (mkCfg ms model)
       (t_emit (map (WriteEv (Z_to_bv 64 1)) rest) T))
  /\ (forall ms rest k, to_wall_tail segs (Z_to_bv 64 1) ms rest k ->
     buf_modeled rest ->
     forall T : TSet, T [] ->
     (forall ms', k ms' -> realizes segs (mkCfg ms' model) T) ->
     realizes segs (mkCfg ms model)
       (t_emit (map (WriteEv (Z_to_bv 64 1)) rest) T)).
Proof.
  intros segs model Hh Hlazy Hfd.
  apply (to_wall_mutind segs (Z_to_bv 64 1)
    (fun ms rest k => buf_modeled rest -> forall T : TSet, T [] ->
       (forall ms', k ms' -> realizes segs (mkCfg ms' model) T) ->
       realizes segs (mkCfg ms model)
         (t_emit (map (WriteEv (Z_to_bv 64 1)) rest) T))
    (fun ms rest k => buf_modeled rest -> forall T : TSet, T [] ->
       (forall ms', k ms' -> realizes segs (mkCfg ms' model) T) ->
       realizes segs (mkCfg ms model)
         (t_emit (map (WriteEv (Z_to_bv 64 1)) rest) T))).
  - (* twl_write *)
    intros ms x8 rest k Hsvc Hno Hg Hr Hok Hnb Hcont IH Hbm T HT Hk.
    eapply rz_conseq.
    { apply (rz_node segs (mkCfg ms model) (wr_index rest)
        (fun i => map (WriteEv (Z_to_bv 64 1)) (firstn (proj1_sig i) rest))
        (fun i => mkCfg (advance_past_svc
                           (set_gpr0 ms (len_word (firstn (proj1_sig i) rest))))
                        model)
        (fun i => t_emit (map (WriteEv (Z_to_bv 64 1))
                              (skipn (proj1_sig i) rest)) T)
        (wr_full rest Hnb)).
      - apply (node_write1 segs ms model x8 rest); assumption.
      - intros [n [Hn1 Hn2]]. cbn [proj1_sig].
        apply (IH n Hn1 Hn2 (buf_modeled_skipn n rest Hbm) T HT Hk). }
    apply t_alt_wall; [exact HT | exact Hnb].
  - (* twt_done *)
    intros ms k Hk Hbm T HT Hcont.
    eapply rz_conseq; [apply Hcont; exact Hk|].
    cbn [map]. apply t_eq_sym. apply t_emit_nil_eq. exact HT.
  - (* twt_more *)
    intros ms rest k Hnb Hw IH Hbm T HT Hk. exact (IH Hbm T HT Hk).
  - (* twt_step *)
    intros ms ms' rest k Hsvc Hstep Ht IH Hbm T HT Hk.
    eapply rz_step; [exact Hh | exact Hlazy | exact Hsvc | exact Hstep
                    | exact (IH Hbm T HT Hk)].
Qed.

(** [WallSim.to_wallexit] realizes the FULL-DELIVERY write-list shape,
    [t_writes]. *)
Lemma wall_realizes : forall segs ms model bufs code,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  to_wallexit segs (Z_to_bv 64 1) bufs code ms ->
  bufs_modeled bufs ->
  realizes segs (mkCfg ms model) (t_writes bufs (t_exit code (m_fs model))).
Proof.
  intros segs ms model bufs code Hh Hlazy Hfd Hw Hbm. revert ms Hw Hbm.
  induction bufs as [|buf rest IH]; intros ms Hw Hbm.
  - exact (exitline_realizes segs ms code model Hw Hh Hlazy).
  - destruct Hw as [Hnb Ht]. apply Forall_cons_iff in Hbm as [Hb Hbs].
    rewrite t_writes_cons.
    eapply (proj2 (rz_wall1_mut segs model Hh Hlazy Hfd)).
    + exact Ht.
    + exact Hb.
    + unfold t_writes. apply t_writes_ch_exit_has_nil.
    + intros ms' Hk. apply IH; [exact Hk | exact Hbs].
Qed.

(** [MmapSim.twm] (retry-loop writes / munmap / exit) realizes the same
    FULL-DELIVERY shape.  The wall structure here is [twm]'s own mutual
    pend/tail pair, so the collapse is replayed over [twm_mutind]. *)
Lemma twm_realizes_mut : forall segs,
  (forall ms model bufs code, TraceLemmas_MmapAndAllocSim.MmapSim.twm segs ms model bufs code ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model -> bufs_modeled bufs ->
     realizes segs (mkCfg ms model) (t_writes bufs (t_exit code (m_fs model))))
  /\ (forall ms model rest bufs code, TraceLemmas_MmapAndAllocSim.MmapSim.twm_pend segs ms model rest bufs code ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
     buf_modeled rest -> bufs_modeled bufs ->
     realizes segs (mkCfg ms model)
       (t_emit (map (WriteEv (Z_to_bv 64 1)) rest)
               (t_writes bufs (t_exit code (m_fs model)))))
  /\ (forall ms model rest bufs code, TraceLemmas_MmapAndAllocSim.MmapSim.twm_tail segs ms model rest bufs code ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
     buf_modeled rest -> bufs_modeled bufs ->
     realizes segs (mkCfg ms model)
       (t_emit (map (WriteEv (Z_to_bv 64 1)) rest)
               (t_writes bufs (t_exit code (m_fs model))))).
Proof.
  intros segs.
  apply (TraceLemmas_MmapAndAllocSim.MmapSim.twm_mutind segs
    (fun ms model bufs code =>
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model -> bufs_modeled bufs ->
       realizes segs (mkCfg ms model) (t_writes bufs (t_exit code (m_fs model))))
    (fun ms model rest bufs code =>
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
       buf_modeled rest -> bufs_modeled bufs ->
       realizes segs (mkCfg ms model)
         (t_emit (map (WriteEv (Z_to_bv 64 1)) rest)
                 (t_writes bufs (t_exit code (m_fs model)))))
    (fun ms model rest bufs code =>
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
       buf_modeled rest -> bufs_modeled bufs ->
       realizes segs (mkCfg ms model)
         (t_emit (map (WriteEv (Z_to_bv 64 1)) rest)
                 (t_writes bufs (t_exit code (m_fs model)))))).
  - (* twm_exit *)
    intros ms model x8 Hsvc Hx8 Hh Hlazy Hfd Hbm. eapply rz_exit; eassumption.
  - (* twm_write *)
    intros ms model buf bufs code Hnb Hp IH Hh Hlazy Hfd Hbm.
    apply Forall_cons_iff in Hbm as [Hb Hbs].
    rewrite t_writes_cons. exact (IH Hh Hlazy Hfd Hb Hbs).
  - (* twm_munmap *)
    intros ms model x8 bufs code Hsvc Hno Hargs Hfail IHfail Hcut IH Hh Hlazy Hfd Hbm.
    eapply rz_munmap;
      [exact Hh | exact Hlazy | exact Hsvc | exact Hno | exact Hargs | | ].
    + intros e He. exact (IHfail e He Hh Hlazy Hfd Hbm).
    + rewrite <- (munmap_model_fs (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model).
      apply IH; [rewrite munmap_model_halted; exact Hh
                | exact (munmap_model_no_lazy _ _ _ Hlazy)
                | apply munmap_model_fd1chan; exact Hfd | exact Hbm].
  - (* twm_step *)
    intros ms ms' model bufs code Hsvc Hstep Hte IH Hh Hlazy Hfd Hbm.
    eapply rz_step; try eassumption. apply IH; assumption.
  - (* twmp_write *)
    intros ms model x8 rest bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH Hh Hlazy Hfd Hbr Hbm.
    eapply rz_conseq.
    { apply (rz_node segs (mkCfg ms model) (wr_index rest)
        (fun i => map (WriteEv (Z_to_bv 64 1)) (firstn (proj1_sig i) rest))
        (fun i => mkCfg (advance_past_svc
                           (set_gpr0 ms (len_word (firstn (proj1_sig i) rest))))
                        model)
        (fun i => t_emit (map (WriteEv (Z_to_bv 64 1))
                              (skipn (proj1_sig i) rest))
                         (t_writes bufs (t_exit code (m_fs model))))
        (wr_full rest Hnb)).
      - apply (node_write1 segs ms model x8 rest); assumption.
      - intros [n [Hn1 Hn2]]. cbn [proj1_sig].
        apply (IH n Hn1 Hn2 Hh Hlazy Hfd (buf_modeled_skipn n rest Hbr) Hbm). }
    apply t_alt_wall;
      [unfold t_writes; apply t_writes_ch_exit_has_nil | exact Hnb].
  - (* twmt_done *)
    intros ms model bufs code Hte IH Hh Hlazy Hfd Hbr Hbm.
    eapply rz_conseq; [apply IH; assumption|].
    cbn [map]. apply t_eq_sym. apply t_emit_nil_eq.
    unfold t_writes. apply t_writes_ch_exit_has_nil.
  - (* twmt_more *)
    intros ms model rest bufs code Hnb Hp IH Hh Hlazy Hfd Hbr Hbm.
    exact (IH Hh Hlazy Hfd Hbr Hbm).
  - (* twmt_step *)
    intros ms ms' model rest bufs code Hsvc Hstep Ht IH Hh Hlazy Hfd Hbr Hbm.
    eapply rz_step; try eassumption. exact (IH Hh Hlazy Hfd Hbr Hbm).
Qed.

Lemma twm_realizes : forall segs ms model bufs code,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  TraceLemmas_MmapAndAllocSim.MmapSim.twm segs ms model bufs code ->
  bufs_modeled bufs ->
  realizes segs (mkCfg ms model) (t_writes bufs (t_exit code (m_fs model))).
Proof.
  intros segs ms model bufs code Hh Hlazy Hfd Hte.
  exact (proj1 (twm_realizes_mut segs) ms model bufs code Hte Hh Hlazy Hfd).
Qed.

(** [MmapSim.tmw] (deterministic prefix, then the branching mmap) realizes
    the binary alternative of two write-then-exit shapes. *)
Lemma tmw_realizes : forall segs ms model bf cf bs cs,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  TraceLemmas_MmapAndAllocSim.MmapSim.tmw segs ms model bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  realizes segs (mkCfg ms model)
    (t_alt2 (t_writes bf (t_exit cf (m_fs model)))
            (t_writes bs (t_exit cs (m_fs model)))).
Proof.
  intros segs ms model bf cf bs cs Hh Hlazy Hfd Hte. revert Hh Hlazy Hfd.
  induction Hte as
    [ms model x8 bf cf bs cs Hsvc Hno Hargs Hdecl Hfail Hsucc Hex
    | ms ms' model bf cf bs cs Hsvc Hstep Hte IH]; intros Hh Hlazy Hfd Hbf Hbs.
  - eapply rz_mmap; try eassumption.
    + intros e He. apply twm_realizes;
        [exact Hh | exact Hlazy | exact Hfd | apply Hfail; exact He | exact Hbf].
    + intros a Ha.
      rewrite <- (mmap_model_fs a (page_round_up (ms_gpr ms 1)) model).
      apply twm_realizes;
        [rewrite mmap_model_halted; exact Hh
        | exact (eq_trans (mmap_model_lazy _ _ _) Hlazy)
        | apply mmap_model_fd1chan; exact Hfd
        | apply Hsucc; exact Ha | exact Hbs].
  - eapply rz_step; try eassumption. apply IH; assumption.
Qed.


(** [CatSim.cat_strong_equiv_te], re-derived from the single master
    theorem, on a launch with a reader on stdout (the realizations below
    take [CatSim.fd1chan], because a reader-gone write KILLS the
    process). *)
Theorem cat_strong_equiv_alg :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
         bufs code (inp : ProcInput),
  to_wexit (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    bufs code ->
  to_wexit (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    bufs code ->
  bufs_modeled bufs ->
  in_channel_reader inp = true ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    bufs code inp Hs Ht Hbm Hr.
  apply (shape_strong_equiv source_segs rpc rph rsp rbrk rmb rrnd rlim
           target_segs apc aph asp abrk amb arnd alim
           (t_writes_pick bufs (t_exit code (in_fs inp))) inp).
  - unfold init_config.
    apply (cat_realizes (run_segments source_segs inp rsp rmb)
             (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
             (with_vdso (vdso_run_init (ed_vdso rrnd))
                (init_model (segments_reserved (run_segments source_segs inp rsp rmb))
                   rbrk rmb rsp rlim inp))
             bufs code eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments source_segs inp rsp rmb))
                rbrk rmb rsp rlim inp Hr) Hs Hbm).
  - unfold init_config.
    apply (cat_realizes (run_segments target_segs inp asp amb)
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             (with_vdso (vdso_run_init (ed_vdso arnd))
                (init_model (segments_reserved (run_segments target_segs inp asp amb))
                   abrk amb asp alim inp))
             bufs code eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments target_segs inp asp amb))
                abrk amb asp alim inp Hr) Ht Hbm).
Qed.

(** The same, in the shape of [OmniEquivalence.omni_strong_equiv], at the
    two role budgets. *)
Theorem cat_omni_strong_equiv_alg :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
         bufs code (inp : ProcInput),
  to_wexit (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    bufs code ->
  to_wexit (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    bufs code ->
  bufs_modeled bufs ->
  in_channel_reader inp = true ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
    bufs code inp Hs Ht Hbm Hr.
  apply (shape_omni_strong_equiv source_segs rpc rph rsp rbrk rmb rrnd
           target_segs apc aph asp abrk amb arnd
           (t_writes_pick bufs (t_exit code (in_fs inp))) inp).
  - unfold init_config.
    apply (cat_realizes (run_segments source_segs inp rsp rmb)
             (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
             (with_vdso (vdso_run_init (ed_vdso rrnd))
                (init_model (segments_reserved (run_segments source_segs inp rsp rmb))
                   rbrk rmb rsp source_alloc_limit inp))
             bufs code eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments source_segs inp rsp rmb))
                rbrk rmb rsp source_alloc_limit inp Hr) Hs Hbm).
  - unfold init_config.
    apply (cat_realizes (run_segments target_segs inp asp amb)
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             (with_vdso (vdso_run_init (ed_vdso arnd))
                (init_model (segments_reserved (run_segments target_segs inp asp amb))
                   abrk amb asp target_alloc_limit inp))
             bufs code eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments target_segs inp asp amb))
                abrk amb asp target_alloc_limit inp Hr) Ht Hbm).
Qed.

(** [MmapSim.mmap_strong_equiv_te], re-derived from the same theorem, on
    a launch with a reader on stdout. *)
Theorem mmap_strong_equiv_alg :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
         bf cf bs cs (inp : ProcInput),
  TraceLemmas_MmapAndAllocSim.MmapSim.tmw (run_segments source_segs inp rsp rmb)
      (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
      (with_vdso (vdso_run_init (ed_vdso rrnd))
         (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp
            rlim inp)) bf cf bs cs ->
  TraceLemmas_MmapAndAllocSim.MmapSim.tmw (run_segments target_segs inp asp amb)
      (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
      (with_vdso (vdso_run_init (ed_vdso arnd))
         (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp
            alim inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    bf cf bs cs inp Hs Ht Hbf Hbs Hr.
  apply (shape_strong_equiv source_segs rpc rph rsp rbrk rmb rrnd rlim
           target_segs apc aph asp abrk amb arnd alim
           (t_alt2 (t_writes bf (t_exit cf (in_fs inp))) (t_writes bs (t_exit cs (in_fs inp))))
           inp).
  - unfold init_config.
    apply (tmw_realizes (run_segments source_segs inp rsp rmb)
             (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
             (with_vdso (vdso_run_init (ed_vdso rrnd))
                (init_model (segments_reserved (run_segments source_segs inp rsp rmb))
                   rbrk rmb rsp rlim inp))
             bf cf bs cs eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments source_segs inp rsp rmb))
                rbrk rmb rsp rlim inp Hr) Hs Hbf Hbs).
  - unfold init_config.
    apply (tmw_realizes (run_segments target_segs inp asp amb)
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             (with_vdso (vdso_run_init (ed_vdso arnd))
                (init_model (segments_reserved (run_segments target_segs inp asp amb))
                   abrk amb asp alim inp))
             bf cf bs cs eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments target_segs inp asp amb))
                abrk amb asp alim inp Hr) Ht Hbf Hbs).
Qed.

(** The same, in the shape of [OmniEquivalence.omni_strong_equiv], at the
    two role budgets. *)
Theorem mmap_omni_strong_equiv_alg :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
         bf cf bs cs (inp : ProcInput),
  TraceLemmas_MmapAndAllocSim.MmapSim.tmw (run_segments source_segs inp rsp rmb)
      (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
      (with_vdso (vdso_run_init (ed_vdso rrnd))
         (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp
            source_alloc_limit inp)) bf cf bs cs ->
  TraceLemmas_MmapAndAllocSim.MmapSim.tmw (run_segments target_segs inp asp amb)
      (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
      (with_vdso (vdso_run_init (ed_vdso arnd))
         (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp
            target_alloc_limit inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
    bf cf bs cs inp Hs Ht Hbf Hbs Hr.
  apply (shape_omni_strong_equiv source_segs rpc rph rsp rbrk rmb rrnd
           target_segs apc aph asp abrk amb arnd
           (t_alt2 (t_writes bf (t_exit cf (in_fs inp))) (t_writes bs (t_exit cs (in_fs inp))))
           inp).
  - unfold init_config.
    apply (tmw_realizes (run_segments source_segs inp rsp rmb)
             (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
             (with_vdso (vdso_run_init (ed_vdso rrnd))
                (init_model (segments_reserved (run_segments source_segs inp rsp rmb))
                   rbrk rmb rsp source_alloc_limit inp))
             bf cf bs cs eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments source_segs inp rsp rmb))
                rbrk rmb rsp source_alloc_limit inp Hr) Hs Hbf Hbs).
  - unfold init_config.
    apply (tmw_realizes (run_segments target_segs inp asp amb)
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             (with_vdso (vdso_run_init (ed_vdso arnd))
                (init_model (segments_reserved (run_segments target_segs inp asp amb))
                   abrk amb asp target_alloc_limit inp))
             bf cf bs cs eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments target_segs inp asp amb))
                abrk amb asp target_alloc_limit inp Hr) Ht Hbf Hbs).
Qed.

(* =========================================================================
   The allocation-prologue composition, DERIVED
   ========================================================================= *)

(** "Silent nondeterministic allocation prologue, then a deterministic
    write-list-then-exit tail."

    Without this lemma, this composition needs a new hand-written shape
    module per allocator/tail combination.  Here it is one short proof: the mmap
    node combinator with the [CatSim] tail bridge ([cat_realizes]) plugged into
    the continuation of a refused mmap and the [MmapSim] one ([twm_realizes])
    into that of a granted mmap.  Nothing about it is specific to [to_wexit] — any
    [realizes] derivation may be plugged in, including one produced by a
    reflective symbolic executor. *)
Corollary rz_alloc_writes : forall segs ms0 ms model x8 bf cf bs cs,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  msteps segs ms0 ms ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  (forall e, In e mmap_errnos ->
     to_wexit segs (advance_past_svc (set_gpr0 ms (errno_ret e))) bf cf) ->
  (forall a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
     TraceLemmas_MmapAndAllocSim.MmapSim.twm segs
       (advance_past_svc
          (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
       (mmap_model a (page_round_up (ms_gpr ms 1)) model) bs cs) ->
  (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true) ->
  bufs_modeled bf -> bufs_modeled bs ->
  realizes segs (mkCfg ms0 model)
    (t_alt2 (t_writes_pick bf (t_exit cf (m_fs model)))
            (t_writes bs (t_exit cs (m_fs model)))).
Proof.
  intros segs ms0 ms model x8 bf cf bs cs Hh Hlazy Hfd Hms Hsvc Hno Hargs Hdecl Hfail Hsucc Hex
    Hbf Hbs.
  eapply rz_msteps; [exact Hh | exact Hlazy | exact Hms |].
  eapply rz_mmap; try eassumption.
  - intros e He. apply cat_realizes;
      [exact Hh | exact Hlazy | exact Hfd | apply Hfail; exact He | exact Hbf].
  - intros a Ha.
    rewrite <- (mmap_model_fs a (page_round_up (ms_gpr ms 1)) model).
    apply twm_realizes;
      [rewrite mmap_model_halted; exact Hh
      | exact (eq_trans (mmap_model_lazy _ _ _) Hlazy)
      | apply mmap_model_fd1chan; exact Hfd
      | apply Hsucc; exact Ha | exact Hbs].
Qed.

(* =========================================================================
   Bridge: AllocSim's brk-branching shape
   ========================================================================= *)

(** The trace set an [AllocSim.to_outcomes] outcome SET denotes: the
    prefixes of the candidate traces of each outcome, over the
    per-buffer delivery choices [wpick].  This is exactly the right-hand
    side of [AllocSim.alloc_obs_iff]. *)
Definition t_outcomes (fs : Fs.Fs)
    (U : (list (list byte) * word) -> Prop) : TSet :=
  fun tr => exists o, U o /\ is_prefix tr (TraceLemmas_MmapAndAllocSim.AllocSim.outcome_trace fs o).

Lemma t_alt_emit_nil : forall (I : Type) (f : I -> TSet),
  (forall i, f i []) -> t_eq (t_alt (fun i => t_emit [] (f i))) (t_alt f).
Proof.
  intros I f H tr. split.
  - intros [i Hi]. exists i. exact (proj1 (t_emit_nil_eq (f i) (H i) tr) Hi).
  - intros [i Hi]. exists i. exact (proj2 (t_emit_nil_eq (f i) (H i) tr) Hi).
Qed.

(** [AllocSim.to_outcomes] realizes [t_outcomes].  The brk node is an
    [rz_node] indexed by the admissible syscall resolutions; receptivity
    ([AllocSim.brk_receptive]) supplies the inhabitant [rz_node] needs. *)
Lemma outcomes_realizes : forall segs ms model U,
  TraceLemmas_MmapAndAllocSim.AllocSim.to_outcomes segs ms model U ->
  m_halted model = None ->
  m_vm_lazy model = [] ->
  realizes segs (mkCfg ms model) (t_outcomes (m_fs model) U).
Proof.
  intros segs ms model U Hto.
  induction Hto as
    [ ms model bufs code U Hfd Hte Hbm HU
    | ms ms' model U Hsvc Hstep Hto IH
    | ms model x8 T U Hsvc Hno Hcont IH HU ];
    intros Hh Hlazy.
  - (* tou_wexit: the retry-loop write-list tail *)
    eapply rz_conseq;
      [apply (wall_realizes segs ms model bufs code Hh Hlazy Hfd Hte Hbm)|].
    intro tr. rewrite t_writes_exit_iff.
    unfold t_outcomes, TraceLemmas_MmapAndAllocSim.AllocSim.outcome_trace. split.
    + intro Hp. exists (bufs, code). split; [apply HU; reflexivity | exact Hp].
    + intros (o & Ho & Hp). apply HU in Ho. subst o. exact Hp.
  - (* tou_step *)
    eapply rz_step; [exact Hh | exact Hlazy | exact Hsvc | exact Hstep
                    | apply IH; assumption].
  - (* tou_brk: the indexed nondeterministic node *)
    pose (P := fun p : SyscallEffect * Model =>
                 syscall_spec (sys_input segs ms x8) model (Ok (fst p) (snd p) [])).
    pose (nx := fun (i : sig P) =>
                  mkCfg (advance_past_svc (apply_effect ms (fst (proj1_sig i))))
                        (snd (proj1_sig i))).
    pose (Ti := fun (i : sig P) =>
                  t_outcomes (m_fs model) (T (fst (proj1_sig i)) (snd (proj1_sig i)))).
    destruct (TraceLemmas_MmapAndAllocSim.AllocSim.brk_receptive segs ms x8 model Hno)
      as (eff0 & model0 & Hspec0).
    assert (Hcont' : forall i : sig P, realizes segs (nx i) (Ti i)).
    { intros [[eff model'] Hspec]. cbn in Hspec. unfold nx, Ti; cbn.
      destruct (TraceLemmas_MmapAndAllocSim.AllocSim.brk_step_shape segs ms x8 model eff model' [] Hh Hlazy Hno Hspec)
        as (_ & Hh' & Hfs & _ & Hlazy').
      rewrite <- Hfs. apply (IH eff model' []);
        [exact Hspec | exact Hh' | exact (eq_trans Hlazy' Hlazy)]. }
    eapply rz_conseq.
    { apply (rz_node segs (mkCfg ms model) (sig P) (fun _ => []) nx Ti
               (exist P (eff0, model0) Hspec0)); [| exact Hcont'].
      split.
      - intros [[eff model'] Hspec]. cbn in Hspec. unfold nx; cbn.
        destruct (TraceLemmas_MmapAndAllocSim.AllocSim.brk_step_shape segs ms x8 model eff model' [] Hh Hlazy Hno Hspec)
          as (_ & Hh' & _ & _ & Hlazy').
        apply (sstep_syscall segs ms model x8 eff model' model' []); try assumption.
        apply materialize_model_accesses_no_lazy. exact (eq_trans Hlazy' Hlazy).
      - intros e st Hss.
        destruct (TraceLemmas_MmapAndAllocSim.AllocSim.sstep_brk_inv segs ms model x8 e st
                    Hh Hlazy Hsvc Hno Hss)
          as (eff & model' & Hspec & -> & ->).
        exists (exist P (eff, model') Hspec). split; reflexivity. }
    eapply t_eq_trans;
      [apply t_alt_emit_nil; intro i; eapply realizes_nonempty; apply Hcont'|].
    intro tr. unfold t_alt, Ti, t_outcomes; cbn. split.
    + intros ([[eff model'] Hspec] & o & Ho & Hp). cbn in Ho, Hspec.
      exists o. split; [apply HU; exists eff, model', []; auto | exact Hp].
    + intros (o & Ho & Hp). apply HU in Ho.
      destruct Ho as (eff & model' & evs & Hspec & Ht).
      destruct (TraceLemmas_MmapAndAllocSim.AllocSim.brk_step_shape segs ms x8 model eff model' evs Hh Hlazy Hno Hspec)
        as (-> & _ & _ & _).
      exists (exist P (eff, model') Hspec). cbn.
      exists o. split; [exact Ht | exact Hp].
Qed.

(** The two-element outcome set of [AllocSim2] is the binary alternative
    of two write-then-exit shapes — the SAME [TSet] a [tmw] target lands
    on.  That equality is the whole content of the mixed-allocator glue. *)
Lemma t_outcomes_two_alt2 : forall fs bf cf bs cs,
  t_eq (t_outcomes fs (AllocSim2.two_outcomes bf cf bs cs))
       (t_alt2 (t_writes bf (t_exit cf fs)) (t_writes bs (t_exit cs fs))).
Proof.
  intros fs bf cf bs cs tr.
  unfold t_outcomes, AllocSim2.two_outcomes, TraceLemmas_MmapAndAllocSim.AllocSim.outcome_trace, t_alt2.
  rewrite !t_writes_exit_iff. split.
  - intros (o & [-> | ->] & Hp); cbn [fst snd] in Hp; [left | right]; exact Hp.
  - intros [Hp | Hp]; [exists (bf, cf) | exists (bs, cs)]; cbn [fst snd]; auto.
Qed.

(** [AllocSim2.alloc_mmap_strong_equiv], re-derived from the master
    theorem: a brk-allocating source and an mmap-allocating target that
    realize the SAME shape, on a launch with a reader on stdout (the
    target's [tmw] realization takes [CatSim.fd1chan]). *)
Theorem alloc_mmap_strong_equiv_alg :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
         bf cf bs cs (inp : ProcInput),
  TraceLemmas_MmapAndAllocSim.AllocSim.to_outcomes (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    (with_vdso (vdso_run_init (ed_vdso rrnd))
       (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp
          rlim inp))
    (AllocSim2.two_outcomes bf cf bs cs) ->
  TraceLemmas_MmapAndAllocSim.MmapSim.tmw (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    (with_vdso (vdso_run_init (ed_vdso arnd))
       (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp
          alim inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    bf cf bs cs inp Hs Ht Hbf Hbs Hr.
  apply (shape_strong_equiv source_segs rpc rph rsp rbrk rmb rrnd rlim
           target_segs apc aph asp abrk amb arnd alim
           (t_alt2 (t_writes bf (t_exit cf (in_fs inp))) (t_writes bs (t_exit cs (in_fs inp))))
           inp).
  - unfold init_config.
    eapply rz_conseq;
      [apply outcomes_realizes; [exact Hs | reflexivity | reflexivity]|].
    apply t_outcomes_two_alt2.
  - unfold init_config.
    apply (tmw_realizes (run_segments target_segs inp asp amb)
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             (with_vdso (vdso_run_init (ed_vdso arnd))
                (init_model (segments_reserved (run_segments target_segs inp asp amb))
                   abrk amb asp alim inp))
             bf cf bs cs eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments target_segs inp asp amb))
                abrk amb asp alim inp Hr) Ht Hbf Hbs).
Qed.

(** The same, in the shape of [OmniEquivalence.omni_strong_equiv], at the
    two role budgets. *)
Theorem alloc_mmap_omni_strong_equiv_alg :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
         bf cf bs cs (inp : ProcInput),
  TraceLemmas_MmapAndAllocSim.AllocSim.to_outcomes (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    (with_vdso (vdso_run_init (ed_vdso rrnd))
       (init_model (segments_reserved (run_segments source_segs inp rsp rmb)) rbrk rmb rsp
          source_alloc_limit inp))
    (AllocSim2.two_outcomes bf cf bs cs) ->
  TraceLemmas_MmapAndAllocSim.MmapSim.tmw (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    (with_vdso (vdso_run_init (ed_vdso arnd))
       (init_model (segments_reserved (run_segments target_segs inp asp amb)) abrk amb asp
          target_alloc_limit inp)) bf cf bs cs ->
  bufs_modeled bf -> bufs_modeled bs ->
  in_channel_reader inp = true ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
    bf cf bs cs inp Hs Ht Hbf Hbs Hr.
  apply (shape_omni_strong_equiv source_segs rpc rph rsp rbrk rmb rrnd
           target_segs apc aph asp abrk amb arnd
           (t_alt2 (t_writes bf (t_exit cf (in_fs inp))) (t_writes bs (t_exit cs (in_fs inp))))
           inp).
  - unfold init_config.
    eapply rz_conseq;
      [apply outcomes_realizes; [exact Hs | reflexivity | reflexivity]|].
    apply t_outcomes_two_alt2.
  - unfold init_config.
    apply (tmw_realizes (run_segments target_segs inp asp amb)
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             (with_vdso (vdso_run_init (ed_vdso arnd))
                (init_model (segments_reserved (run_segments target_segs inp asp amb))
                   abrk amb asp target_alloc_limit inp))
             bf cf bs cs eq_refl eq_refl
             (init_model_fd1chan (segments_reserved (run_segments target_segs inp asp amb))
                abrk amb asp target_alloc_limit inp Hr) Ht Hbf Hbs).
Qed.


(* =========================================================================
   CHANNEL-PARAMETRIC SHAPE

   [t_writes_pick] and [cat_realizes] above are hardwired to channel 1.  These
   are their (fd, channel)-parametric twins, built on [CatSim]'s
   [to_wexit_ch]; [t_writes_ch_pick_1] and [cat_strong_equiv_alg] exhibit the
   channel-1 development as the instance.  A stderr-reporting binary uses
   [cat_ch_strong_equiv_alg] at [fd = ch = 2].
   ========================================================================= *)

Definition t_writes_ch_pick (ch : word) (bufs : list (list byte)) (T : TSet) : TSet :=
  fold_right (t_write_ch ch) T bufs.

Lemma t_writes_ch_pick_1 : forall bufs T, t_writes_ch_pick (Z_to_bv 64 1) bufs T = t_writes_pick bufs T.
Proof. reflexivity. Qed.

Lemma t_writes_ch_pick_cons : forall ch buf bufs T,
  t_writes_ch_pick ch (buf :: bufs) T = t_write_ch ch buf (t_writes_ch_pick ch bufs T).
Proof. reflexivity. Qed.

Lemma node_write_ch : forall segs ms model fd ch x8 buf,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fdchan fd ch model -> fd32 fd = fd ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = fd ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= length buf)%nat ->
  node_ok segs (mkCfg ms model) (wr_index buf)
          (fun i => map (WriteEv ch) (firstn (proj1_sig i) buf))
          (fun i => mkCfg (advance_past_svc
                             (set_gpr0 ms (len_word (firstn (proj1_sig i) buf))))
                          model).
Proof.
  intros segs ms model fd ch x8 buf Hh Hlazy Hfdc H32 Hsvc Hno Hg Hr Hok Hbm Hnb. split.
  - intros [n [Hn1 Hn2]]. cbn [proj1_sig].
    rewrite <- (apply_effect_copyins_no_write ms (len_word (firstn n buf))
                  [(ms_gpr ms 1, n)]).
    apply (sstep_syscall segs ms model x8
             (with_copyins [(ms_gpr ms 1, n)]
                (mkEffect (len_word (firstn n buf)) [] [])) model
             model (map (WriteEv ch) (firstn n buf))).
    + exact Hh.
    + exact Hsvc.
    + eapply write_ch_ok_n; eassumption.
    + exact Hh.
    + apply materialize_model_accesses_no_lazy. exact Hlazy.
  - intros e st Hss.
    destruct (sstep_write_ch_inv segs fd ch H32 ms model x8 buf e st
                Hh Hlazy Hfdc Hsvc Hno Hg Hr Hok Hbm Hnb Hss)
      as (n & Hn1 & Hn2 & -> & ->).
    exists (exist _ n (conj Hn1 Hn2)). split; reflexivity.
Qed.

Lemma rz_write_ch : forall segs ms model fd ch x8 buf T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fdchan fd ch model -> fd32 fd = fd ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = fd ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= length buf)%nat ->
  (forall n, (1 <= n)%nat -> (n <= length buf)%nat ->
     realizes segs
       (mkCfg (advance_past_svc (set_gpr0 ms (len_word (firstn n buf)))) model) T) ->
  realizes segs (mkCfg ms model) (t_write_ch ch buf T).
Proof.
  intros segs ms model fd ch x8 buf T Hh Hlazy Hfdc H32 Hsvc Hno Hg Hr Hok Hbm Hnb Hc.
  unfold t_write_ch.
  apply (rz_node segs (mkCfg ms model) (wr_index buf)
           (fun i => map (WriteEv ch) (firstn (proj1_sig i) buf))
           (fun i => mkCfg (advance_past_svc
                              (set_gpr0 ms (len_word (firstn (proj1_sig i) buf))))
                           model)
           (fun _ => T) (wr_full buf Hnb)).
  - eapply node_write_ch; eassumption.
  - intros [n [Hn1 Hn2]]. cbn [proj1_sig]. apply Hc; assumption.
Qed.

Lemma cat_realizes_ch : forall segs fd ch ms model bufs code,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fdchan fd ch model -> fd32 fd = fd ->
  to_wexit_ch segs fd ms bufs code ->
  bufs_modeled bufs ->
  realizes segs (mkCfg ms model) (t_writes_ch_pick ch bufs (t_exit code (m_fs model))).
Proof.
  intros segs fd ch ms model bufs code Hh Hlazy Hfdc H32 Hte.
  revert model Hh Hlazy Hfdc.
  induction Hte as
    [ms x8 Hsvc Hx8
    | ms x8 buf bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH
    | ms ms' bufs code Hsvc Hstep Hte IH];
    intros model Hh Hlazy Hfdc Hbm.
  - eapply rz_exit; eassumption.
  - apply Forall_cons_iff in Hbm as [Hb Hbs].
    rewrite t_writes_ch_pick_cons. eapply rz_write_ch; try eassumption.
    intros n Hn1 Hn2. apply IH; assumption.
  - eapply rz_step; try eassumption. apply IH; assumption.
Qed.

(** The channel-parametric [cat_strong_equiv_alg], on a launch with a
    reader on the far end of [fd]: the delivery shape this builds on is
    the reader-present one, because a reader-gone write KILLS the process
    (see [CatSim.fd1chan]). *)
Theorem cat_ch_strong_equiv_alg :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
         (fd ch : word) bufs code (inp : ProcInput),
  fd32 fd = fd ->
  (forall reserved brk0 mb1 sp1 lim1 inp1,
     in_channel_reader inp1 = true ->
     fdchan fd ch (init_model reserved brk0 mb1 sp1 lim1 inp1)) ->
  in_channel_reader inp = true ->
  to_wexit_ch (run_segments source_segs inp rsp rmb) fd
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    bufs code ->
  to_wexit_ch (run_segments target_segs inp asp amb) fd
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    bufs code ->
  bufs_modeled bufs ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
    fd ch bufs code inp H32 Hinit Hrdr Hs Ht Hbm.
  apply (shape_strong_equiv source_segs rpc rph rsp rbrk rmb rrnd rlim
           target_segs apc aph asp abrk amb arnd alim
           (t_writes_ch_pick ch bufs (t_exit code (in_fs inp))) inp).
  - unfold init_config.
    apply (cat_realizes_ch (run_segments source_segs inp rsp rmb) fd ch
             (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
             (with_vdso (vdso_run_init (ed_vdso rrnd))
                (init_model (segments_reserved (run_segments source_segs inp rsp rmb))
                   rbrk rmb rsp rlim inp))
             bufs code eq_refl eq_refl
             (Hinit (segments_reserved (run_segments source_segs inp rsp rmb))
                rbrk rmb rsp rlim inp Hrdr) H32 Hs Hbm).
  - unfold init_config.
    apply (cat_realizes_ch (run_segments target_segs inp asp amb) fd ch
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             (with_vdso (vdso_run_init (ed_vdso arnd))
                (init_model (segments_reserved (run_segments target_segs inp asp amb))
                   abrk amb asp alim inp))
             bufs code eq_refl eq_refl
             (Hinit (segments_reserved (run_segments target_segs inp asp amb))
                abrk amb asp alim inp Hrdr) H32 Ht Hbm).
Qed.

(** The same, in the shape of [OmniEquivalence.omni_strong_equiv], at the
    two role budgets. *)
Theorem cat_ch_omni_strong_equiv_alg :
  forall source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
         (fd ch : word) bufs code (inp : ProcInput),
  fd32 fd = fd ->
  (forall reserved brk0 mb1 sp1 lim1 inp1,
     in_channel_reader inp1 = true ->
     fdchan fd ch (init_model reserved brk0 mb1 sp1 lim1 inp1)) ->
  in_channel_reader inp = true ->
  to_wexit_ch (run_segments source_segs inp rsp rmb) fd
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    bufs code ->
  to_wexit_ch (run_segments target_segs inp asp amb) fd
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    bufs code ->
  bufs_modeled bufs ->
  omni_strong_equiv (mkImage source_segs rpc rph) (mkImage target_segs apc aph)
                    (mkEntry rsp rbrk rmb rrnd) (mkEntry asp abrk amb arnd) inp.
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd target_segs apc aph asp abrk amb arnd
    fd ch bufs code inp H32 Hinit Hrdr Hs Ht Hbm.
  apply (shape_omni_strong_equiv source_segs rpc rph rsp rbrk rmb rrnd
           target_segs apc aph asp abrk amb arnd
           (t_writes_ch_pick ch bufs (t_exit code (in_fs inp))) inp).
  - unfold init_config.
    apply (cat_realizes_ch (run_segments source_segs inp rsp rmb) fd ch
             (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
             (with_vdso (vdso_run_init (ed_vdso rrnd))
                (init_model (segments_reserved (run_segments source_segs inp rsp rmb))
                   rbrk rmb rsp source_alloc_limit inp))
             bufs code eq_refl eq_refl
             (Hinit (segments_reserved (run_segments source_segs inp rsp rmb))
                rbrk rmb rsp source_alloc_limit inp Hrdr) H32 Hs Hbm).
  - unfold init_config.
    apply (cat_realizes_ch (run_segments target_segs inp asp amb) fd ch
             (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
             (with_vdso (vdso_run_init (ed_vdso arnd))
                (init_model (segments_reserved (run_segments target_segs inp asp amb))
                   abrk amb asp target_alloc_limit inp))
             bufs code eq_refl eq_refl
             (Hinit (segments_reserved (run_segments target_segs inp asp amb))
                abrk amb asp target_alloc_limit inp Hrdr) H32 Ht Hbm).
Qed.

(** ... and the fd-1 theorem is its instance, on a launch with a reader. *)
Corollary cat_strong_equiv_alg_via_ch :
  forall source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim
         bufs code (inp : ProcInput),
  in_channel_reader inp = true ->
  to_wexit (run_segments source_segs inp rsp rmb)
    (init_machine_state (run_segments source_segs inp rsp rmb) rpc rph rsp rmb rrnd inp)
    bufs code ->
  to_wexit (run_segments target_segs inp asp amb)
    (init_machine_state (run_segments target_segs inp asp amb) apc aph asp amb arnd inp)
    bufs code ->
  bufs_modeled bufs ->
  Equivalence.modeled (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.equiv (run (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
                       (run (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp).
Proof.
  intros. eapply (cat_ch_strong_equiv_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    (Z_to_bv 64 1) (Z_to_bv 64 1));
    [ reflexivity
    | intros; apply fd1chan_fdchan; apply init_model_fd1chan; assumption
    | eassumption
    | apply to_wexit_ch_1; eassumption
    | apply to_wexit_ch_1; eassumption
    | eassumption ].
Qed.
End ShapeAlg.

Module AgentLib.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. Import AsanTraceLemmas_Writes.CatSim. Import
    WalkBasicsAndTraceLemmas_SeqExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StreamExec TraceLemmas_Files.FileSim
  TraceLemmas_Files.ShapeAlg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Lemma t_emit_app : forall (a b : list event) (T : TSet),
  t_eq (t_emit (a ++ b) T) (t_emit a (t_emit b T)).
Proof.
  intros a b T tr. unfold t_emit. split.
  - intros [Hp | (tr' & -> & HT)].
    + apply is_prefix_app_split in Hp as [Hp | (b' & -> & Hp)].
      * left. exact Hp.
      * right. exists b'. split; [reflexivity | left; exact Hp].
    + right. exists (b ++ tr'). split; [rewrite app_assoc; reflexivity|].
      right. exists tr'. auto.
  - intros [Hp | (tr' & -> & [Hp | (tr'' & -> & HT)])].
    + left. apply is_prefix_app_r. exact Hp.
    + left. apply is_prefix_app_mono. exact Hp.
    + right. exists tr''. rewrite app_assoc. auto.
Qed.

Lemma t_emit_congr : forall (e : list event) (T T' : TSet),
  t_eq T T' -> t_eq (t_emit e T) (t_emit e T').
Proof.
  intros e T T' H tr. unfold t_emit. split.
  - intros [Hp | (tr' & -> & HT)]; [left; exact Hp | right; exists tr'; split; [reflexivity | apply H; exact HT]].
  - intros [Hp | (tr' & -> & HT)]; [left; exact Hp | right; exists tr'; split; [reflexivity | apply H; exact HT]].
Qed.

Lemma t_alt2_congr : forall A A' B B' : TSet,
  t_eq A A' -> t_eq B B' -> t_eq (t_alt2 A B) (t_alt2 A' B').
Proof. intros A A' B B' HA HB tr. unfold t_alt2. rewrite (HA tr), (HB tr). reflexivity. Qed.

Lemma t_emit_nil_l : forall (T : TSet), T [] -> t_eq (t_emit [] T) T.
Proof. exact t_emit_nil_eq. Qed.

Lemma rz_eq : forall segs c (T T' : TSet),
  t_eq T' T -> realizes segs c T' -> realizes segs c T.
Proof. intros segs c T T' Heq H. eapply rz_conseq; [exact H | exact Heq]. Qed.

Lemma t_emit_app3 : forall (a b c : list event) (T : TSet),
  t_eq (t_emit a (t_emit b (t_emit c T))) (t_emit (a ++ b ++ c) T).
Proof.
  intros a b c T. apply t_eq_sym.
  eapply t_eq_trans; [apply t_emit_app|].
  apply t_emit_congr. apply t_emit_app.
Qed.

Lemma map_app3 {A B} (f : A -> B) (a b c : list A) :
  map f (a ++ b ++ c) = map f a ++ map f b ++ map f c.
Proof. rewrite !map_app. reflexivity. Qed.


Lemma readable_bytes_aux_of_rdn : forall segs mem n (a : word) bs,
  rdn segs mem a n = Some bs -> readable_bytes_aux (mrb segs mem) a n = bs.
Proof.
  intros segs mem n; induction n as [|n IH]; intros a bs H.
  - cbn in H. injection H; intros <-. reflexivity.
  - destruct bs as [|b rest].
    + exfalso. pose proof (rdn_length segs mem (S n) a [] H) as HL. cbn in HL. lia.
    + cbn [readable_bytes_aux].
      rewrite (mrb_first segs mem a n b rest H).
      rewrite (IH (a + 1) rest (rdn_tail segs mem a n b rest H)). reflexivity.
Qed.

Lemma readable_bytes_of_rdn : forall segs mem n (a : word) bs,
  rdn segs mem a n = Some bs -> (Z.of_nat n < 2 ^ 64)%Z ->
  readable_bytes (mrb segs mem) a (Z_to_bv 64 (Z.of_nat n)) = bs.
Proof.
  intros segs mem n a bs H Hn. rewrite readable_bytes_eq. unfold word_to_nat.
  rewrite Z_to_bv_small by (unfold bv_modulus; lia). rewrite Nat2Z.id.
  apply readable_bytes_aux_of_rdn. exact H.
Qed.

Lemma len_word_of_nat : forall (bs : list byte),
  len_word bs = Z_to_bv 64 (Z.of_nat (length bs)).
Proof. reflexivity. Qed.

Lemma read_bytes_map_of_store_ok : forall segs mem (a : word) (n : nat),
  store_ok segs mem a n = true -> (Z.of_nat n < 2 ^ 64)%Z ->
  exists w, read_bytes_map (wview segs mem) a (Z_to_bv 64 (Z.of_nat n)) = Some w.
Proof.
  intros segs mem a n H Hn. rewrite read_bytes_map_eq. unfold word_to_nat.
  rewrite Z_to_bv_small by (unfold bv_modulus; lia). rewrite Nat2Z.id.
  apply store_ok_read_aux. exact H.
Qed.


Lemma fd_insert_head_same : forall fds (fd : word) e e',
  fd_insert ((fd, e) :: fds) fd e' = fd_insert fds fd e'.
Proof.
  intros fds fd e e'. unfold fd_insert. cbn [List.filter fst].
  rewrite bv_eqb_refl. cbn [negb]. reflexivity.
Qed.

Lemma filter_fd_id : forall (fds : list (word * FdEntry)) (fd : word),
  fd_lookup fds fd = None ->
  List.filter (fun p => negb (bv_eqb (fst p) fd)) fds = fds.
Proof.
  induction fds as [|[k e] r IH]; intros fd H; [reflexivity|].
  cbn [List.filter fst fd_lookup] in *.
  destruct (bv_eqb k fd) eqn:E; [discriminate|]. cbn [negb].
  rewrite (IH fd H). reflexivity.
Qed.

Lemma fd_insert_fresh_eq : forall fds (fd : word) e,
  fd_lookup fds fd = None -> fd_insert fds fd e = (fd, e) :: fds.
Proof. intros fds fd e H. unfold fd_insert. rewrite (filter_fd_id fds fd H). reflexivity. Qed.


Lemma u64_lit : forall z, (0 <= z < 2 ^ 64)%Z -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. apply Z_to_bv_small. unfold bv_modulus. lia. Qed.

Lemma v_add_lit : forall a b, (0 <= a)%Z -> (0 <= b)%Z -> (a + b < 2 ^ 64)%Z ->
  v_add (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a + b).
Proof.
  intros a b Ha Hb Hab. unfold v_add. rewrite !u64_lit by lia. reflexivity.
Qed.

Lemma v_sub_lit : forall a b, (0 <= b <= a)%Z -> (a < 2 ^ 64)%Z ->
  v_sub (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a - b).
Proof.
  intros a b Hab Ha. unfold v_sub. rewrite !u64_lit by lia. reflexivity.
Qed.

Lemma v_addi_lit : forall a i, (0 <= a < 2 ^ 64)%Z ->
  v_addi (Z_to_bv 64 a) i = Z_to_bv 64 (a + i).
Proof. intros a i Ha. unfold v_addi. rewrite u64_lit by lia. reflexivity. Qed.

Lemma Z_to_bv_64_mod : forall z, Z_to_bv 64 z = Z_to_bv 64 (z mod 2 ^ 64).
Proof.
  intro z. apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod.
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma c_ltu_lit : forall a b, (0 <= a < 2 ^ 64)%Z -> (0 <= b < 2 ^ 64)%Z ->
  c_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b)%Z.
Proof. intros a b Ha Hb. unfold c_ltu, bv_ltu. rewrite !u64_lit by lia. reflexivity. Qed.

Lemma c_eq_lit : forall a b, (0 <= a < 2 ^ 64)%Z -> (0 <= b < 2 ^ 64)%Z ->
  c_eq (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b)%Z.
Proof. intros a b Ha Hb. unfold c_eq, bv_eqb. rewrite !u64_lit by lia. reflexivity. Qed.

Lemma bv_signed_small : forall z, (0 <= z < 2 ^ 63)%Z -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_signed. unfold bv_swrap.
  unfold bv_wrap, bv_half_modulus, bv_modulus.
  replace (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z by reflexivity.
  replace (2 ^ 64 `div` 2)%Z with (2 ^ 63)%Z by reflexivity.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma bv_signed_neg : forall e, (0 < e <= 2 ^ 63)%Z -> bv_signed (Z_to_bv 64 (- e)) = (- e)%Z.
Proof.
  intros e He. rewrite Z_to_bv_signed. unfold bv_swrap.
  unfold bv_wrap, bv_half_modulus, bv_modulus.
  replace (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z by reflexivity.
  replace (2 ^ 64 `div` 2)%Z with (2 ^ 63)%Z by reflexivity.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma c_lts_zero_nonneg : forall z, (0 <= z < 2 ^ 63)%Z ->
  c_lts (Z_to_bv 64 z) (Z_to_bv 64 0) = false.
Proof.
  intros z Hz. unfold c_lts, bv_lts. rewrite !bv_signed_small by lia. apply Z.ltb_ge. lia.
Qed.

Lemma c_lts_zero_errno : forall e, (0 < e <= 2 ^ 63)%Z ->
  c_lts (Z_to_bv 64 (- e)) (Z_to_bv 64 0) = true.
Proof.
  intros e He. unfold c_lts, bv_lts. rewrite bv_signed_neg by lia.
  rewrite bv_signed_small by lia. apply Z.ltb_lt. lia.
Qed.

Lemma errno_ret_lit : forall e, errno_ret e = Z_to_bv 64 (- e).
Proof. reflexivity. Qed.

Lemma rdn_addr_eq : forall segs m (a b : word) n r,
  a = b -> rdn segs m b n = r -> rdn segs m a n = r.
Proof. intros segs m a b n r -> H. exact H. Qed.

Ltac rdn_at b :=
  apply (rdn_addr_eq _ _ _ b);
  [ first [ f_equal; lia
          | lazymatch goal with |- ?g => WalkBasicsAndTraceLemmas_StepTac.StepTac.check_closed_term g end;
            apply bv_eq; vm_compute; reflexivity ]
  | ].


Fixpoint zall (n : nat) (f : Z -> bool) (z : Z) : bool :=
  match n with
  | O => true
  | S n' => if f z then zall n' f (z + 1)%Z else false
  end.

Lemma zall_spec : forall n f z,
  zall n f z = true -> forall x, (z <= x < z + Z.of_nat n)%Z -> f x = true.
Proof.
  induction n as [|n IH]; intros f z H x Hx; [lia|].
  cbn [zall] in H. destruct (f z) eqn:E; [|discriminate].
  destruct (Z.eq_dec x z) as [->|Hne]; [exact E|].
  apply (IH f (z + 1)%Z H). lia.
Qed.

Lemma zallN_spec : forall (n : N) f,
  zall (N.to_nat n) f 0%Z = true -> forall x, (0 <= x < Z.of_N n)%Z -> f x = true.
Proof. intros n f H x Hx. apply (zall_spec (N.to_nat n) f 0%Z H). rewrite N_nat_Z. lia. Qed.

Ltac rdn_at_hyp Hb :=
  lazymatch type of Hb with
  | rdn _ _ ?b _ = _ => rdn_at b; exact Hb
  end.
End AgentLib.
