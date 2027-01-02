(* Copyright (c) 2026 Theorem Labs, PBC *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-11: its module paths changed; from linux-process-semantics theories/Common/DivergeSim.v at 1a1828e5835d *)
(* Modified by Theorem Labs, 2026-12: removed spin_c, spin_c_to_spin, the tactics prove_to_spin and div_vm_refl, and
   the module SelfJumpImage, with the comments that described them, and reworded the header to match; PropExec loads
   from Common/, not AS/; lia first runs ZArithSel's hypothesis selection (a Local redefinition of Lia.lia after the
   Require of ZArithSel); Proof using lines on its 36 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: comments that gave a merged file's path give its new place; 3 comments are
   reworded. *)
(* AS/DivergeSim: theories/Common/DivergeSim.v of linux-process-semantics, its Common require pointing to Common/ *)
(** * DivergeSim — reusable trace-semantics infrastructure for a
      SILENTLY DIVERGING branch: execution reaches a machine state from
      which it loops forever without issuing another effectful step.

    TRUST BOUNDARY: image-INDEPENDENT proof library (like ExitSim).
    Generic over the loaded segments [segs].

    WHY THIS EXISTS.  The sealed ASan runtime answers an internal
    allocation failure with a tight infinite loop that makes NO further
    syscalls (typically a single self-jump, [j .] = [jal x0, 0], or an
    equivalent closed loop over a few PCs).  An equivalence proof over
    the spec's failure-anytime mmap nondeterminism must show, at each
    refusal case-split, that the diverging resolution contributes no new
    complete trace and only already-covered prefixes: from the loop
    state, [Run.star] can emit nothing further, so [Run.obs_trace] gains
    only prefixes of the events already emitted (which the prefix
    closure of [bh_traces] contributes anyway), the branch can never
    take the explicit error transition (nothing lands in [bh_errors]),
    and — because the loop is an infinite non-erroring execution — the
    branch also REFUTES [bh_all_errors], so the source-vacuity escape of
    [Equivalence.equiv] cannot fire through it.

    NO COINDUCTION IS NEEDED.  [bh_traces] holds only FINITE prefixes of
    finite [star] derivations, [bh_errors] is a finite reach, and
    [bh_all_errors] is inductive (accessibility), so "loops forever" is
    consumed purely inductively: a set of configurations closed under
    the one deterministic silent step absorbs every finite derivation
    that enters it.  Consequently every lemma here is [Qed] with no
    axioms beyond the baseline.

    STRUCTURE (two layers, from general to the reach predicate):

    - [silent_loop P]: a SET of configurations, each un-halted, with no
      pending syscall, whose accounted instruction step ([Run.
      mi_account_step]) succeeds and stays in the set.  This is the
      finite-cycle predicate in its most general, model-threading form
      ([silent_loop_cycle] shows the literal finite-set instance is
      definitional).  Core results: a [star] from a [silent_loop] state
      emits [] ([silent_loop_star]); no error transition is reachable
      ([silent_loop_no_error]); the observation set is exactly {[]}
      ([silent_loop_obs_iff]); and [all_traces_error] is refuted
      ([silent_loop_not_all_errors]).
    - [to_spin ms model]: "this machine state deterministically runs a
      straight line of silent instruction steps into a one-step
      FIXPOINT" — the reach-style predicate an example proof
      establishes at the post-refusal state, mirroring [ExitSim.to_exit]
      (which reaches an exit ecall where this reaches a self-jump).
      The base case is an accounted-step fixpoint; smart constructors
      cover the two ways proofs actually meet it: an instruction with
      an EMPTY access report ([ts_spin_no_access] — any model, lazy
      mappings included, so post-mmap ASan states are covered) and the
      no-lazy raw-step idiom the sim modules use
      ([ts_spin_no_lazy]/[ts_step_no_lazy] compose with the [PropExec.step_*]
      lemmas over [mkst]).  [ts_spin_of_step_j] enters the spin on the literal
      self-jump instruction (a decoded
      [Jal rd imm] with [rd = x0] and [bv_signed imm = 0] — both the
      4-byte [j .] and the compressed [c.j .] expand to exactly that).

    HOW A SIM PROOF INVOKES IT.  At an mmap-refusal case-split the
    derivation stands at the post-refusal configuration [mkCfg ms model]
    with some emitted prefix [P] behind it.  Establish
    [to_spin ms model] (by chaining [ts_step_no_lazy] over [PropExec]
    step lemmas into [ts_spin_of_step_j]); then

    - in the FORWARD direction of a [*_obs_iff] proof, the tail [star]
      of the refusal branch collapses by [spin_star_nil] (so the branch
      trace is [P ++ [] = P], a prefix of the already-covered complete
      trace);
    - in a [*_no_error] proof, the refusal branch's error reach is
      refuted by [spin_no_error_run] (and, at the split configuration
      itself, [spin_no_sstep_error]);
    - the BACKWARD direction needs nothing new: prefixes of [P] are already contributed by the derivation that reaches
      the split ([obs_trace_of_star]). *)

From Stdlib Require Import ZArith NArith List Lia Bool String PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  PropExec.
Import ListNotations.
Open Scope bv_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section WithFP1.
Context {fx : FPState}.

(* ================================================================= *)
(* Prefix-order helpers                                              *)
(* ================================================================= *)

Lemma is_prefix_nil_inv {A} : forall (tr : list A),
  is_prefix tr [] -> tr = [].
Proof using . ltac2:(PinC.pin_clear []). destruct tr; [reflexivity | contradiction]. Qed.

Lemma is_prefix_app_mono {A} : forall (e a b : list A),
  is_prefix a b -> is_prefix (e ++ a) (e ++ b).
Proof using . ltac2:(PinC.pin_clear []). induction e; cbn; auto. Qed.

(* ================================================================= *)
(* Accounted-step plumbing (segment-generic, outside the section     *)
(* only because nothing here mentions [segs])                        *)
(* ================================================================= *)

(** An instruction that touches no memory materializes nothing: the
    accounting layer is the identity on the model, WHATEVER the lazy
    ledger holds.  This is [State.materialize_model_accesses_no_lazy]'s
    dual, and it is what frees the loop lemmas from any [m_vm_lazy]
    hypothesis — the ASan spin runs long after MAP_NORESERVE mappings
    have populated the lazy ledger. *)
Lemma materialize_model_accesses_nil : forall m,
  materialize_model_accesses m [] = Some m.
Proof using . ltac2:(PinC.pin_clear []).
  intros [fd [maps lazy materialized] io fs proc lim].
  unfold materialize_model_accesses; cbn.
  unfold materialize_accesses, newly_materialized_pages; cbn.
  reflexivity.
Qed.

(** Read an accounted step off a raw access report. *)
Lemma mi_account_step_of_accesses : forall segs ms model ms' ranges,
  RiscvSemantics.step_accesses segs ms = MachineOk (@mkAccessReport machine_state ms' ranges) ->
  mi_account_step segs ms model =
    match materialize_model_accesses model ranges with
    | Some model' => MachineOk (ms', model')
    | None => MachineFault
    end.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms model ms' ranges Hstep.
  unfold mi_account_step. rewrite Hstep. reflexivity.
Qed.

(** An access-free instruction steps the machine and leaves the model
    alone — no lazy hypothesis. *)
Lemma mi_account_step_no_access : forall segs ms model ms',
  RiscvSemantics.step_accesses segs ms = MachineOk (@mkAccessReport machine_state ms' []) ->
  mi_account_step segs ms model = MachineOk (ms', model).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms model ms' Hstep.
  rewrite (mi_account_step_of_accesses segs ms model ms' [] Hstep).
  rewrite materialize_model_accesses_nil. reflexivity.
Qed.

(** An accounted instruction step preserves haltedness (it can only
    charge lazy pages; [m_proc] is framed). *)
Lemma mi_account_step_halted : forall segs ms model ms' model',
  mi_account_step segs ms model = MachineOk (ms', model') ->
  m_halted model' = m_halted model.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms model ms' model' Hacc.
  destruct (mi_account_step_model_frame segs ms model ms' model' Hacc)
    as (_ & _ & _ & _ & _ & Hproc & _).
  unfold m_halted. rewrite Hproc. reflexivity.
Qed.

(* ================================================================= *)
(* The self-jump instruction: the accounted one-step fixpoint         *)
(* ================================================================= *)

(** [v_addi a 0 = a]. *)
Lemma v_addi_0 : forall a : word, v_addi a 0 = a.
Proof using . ltac2:(PinC.pin_clear []).
  intro a. unfold v_addi. rewrite Z.add_0_r. apply Z_to_bv_bv_unsigned.
Qed.

(** A decoded [Jal x0 imm] with [bv_signed imm = 0] — the expansion of
    both [j .] (4 bytes, 0x0000006f) and [c.j .] (2 bytes) — is a
    one-step fixpoint of the machine semantics WITH AN EMPTY ACCESS
    REPORT, for an ARBITRARY machine state with no pending syscall (no
    [mkst] shape required: the spin state inherits whatever registers,
    reservation and fcsr the crashing runtime left behind). *)
Lemma self_jump_step_accesses : forall segs ms w (rd : reg) (imm : bv 21) sz,
  ms_svc_pending ms = None ->
  fetch_word segs (ms_pc ms) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (Jal rd imm, sz) ->
  is_x0 rd = true ->
  bv_signed imm = 0%Z ->
  RiscvSemantics.step_accesses segs ms = MachineOk (@mkAccessReport machine_state ms []).
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs ms w rd imm sz Hsvc Hfetch Hecall Hdecode Hx0 Himm.
  unfold RiscvSemantics.step_accesses.
  rewrite Hfetch.
  unfold RiscvSemantics.decode_exec_accesses.
  rewrite Hecall. cbv beta iota.
  rewrite Hdecode. cbv beta iota.
  cbv beta iota zeta delta
    [RiscvSemantics.interp_eff_accesses Sem.exec
     Sem.rget Sem.rset Sem.with_regs Sem.with_pc
     Sem.c_regs Sem.c_fregs Sem.c_pc Sem.c_fcsr Sem.c_resv].
  rewrite Hx0. cbv beta iota.
  rewrite b_addsext, Himm, v_addi_0.
  destruct ms; cbn in Hsvc; subst; reflexivity.
Qed.

Section WithSegs.
Variable segs : list Segment.

(* ================================================================= *)
(* silent_loop: a step-closed set of effect-free configurations       *)
(* ================================================================= *)

(** [P] is a set of configurations, each of which is un-halted, has no
    pending syscall, and whose accounted instruction step succeeds and
    lands back in [P].  Execution entering [P] therefore runs forever,
    emits no event, and never reaches the error transition.  This is
    the "closed loop over a few PCs" predicate in its most general
    form: the loop body may even keep materializing fresh lazy pages
    forever, as long as every accounted step succeeds. *)
Definition silent_loop (P : config -> Prop) : Prop :=
  forall c, P c ->
    m_halted (cfg_model c) = None /\
    ms_svc_pending (cfg_ms c) = None /\
    exists ms' model',
      mi_account_step segs (cfg_ms c) (cfg_model c) = MachineOk (ms', model') /\
      P (mkCfg ms' model').

(** The finite-cycle instance is DEFINITIONAL: a concrete list of
    configurations, each stepping to a member, is a [silent_loop]. *)
Lemma silent_loop_cycle : forall (cs : list config),
  (forall c, In c cs ->
     m_halted (cfg_model c) = None /\
     ms_svc_pending (cfg_ms c) = None /\
     exists ms' model',
       mi_account_step segs (cfg_ms c) (cfg_model c) = MachineOk (ms', model') /\
       In (mkCfg ms' model') cs) ->
  silent_loop (fun c => In c cs).
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros cs H c. exact (H c). Qed.

(** From a [silent_loop] configuration the ONLY transition is the
    silent instruction step, and it stays in the loop. *)
Lemma silent_loop_sstep : forall P c evs to,
  silent_loop P -> P c -> sstep segs c evs to ->
  evs = [] /\ exists c', to = SNext c' /\ P c'.
Proof using segs. ltac2:(PinC.pin_clear [@segs; @P; @Hloop]).
  intros P c evs to Hloop HP Hstep.
  destruct (Hloop c HP) as (Hh & Hsvc & ms' & model' & Hacc & HP').
  destruct c as [ms model]; cbn in Hh, Hsvc, Hacc.
  inversion Hstep; subst; try congruence.
  (* only [sstep_instr] survives: deterministic, matches Hacc *)
  repeat match goal with
  | H : mi_account_step ?s ?a ?b = MachineOk ?x,
    H' : mi_account_step ?s ?a ?b = MachineOk ?y |- _ =>
      rewrite H in H'; injection H'; intros; subst; clear H
  end.
  eauto 7.
Qed.

(** A finite run from inside the loop emits nothing and stays inside. *)
Lemma silent_loop_star : forall P, silent_loop P ->
  forall c tr c', star segs c tr c' -> P c -> tr = [] /\ P c'.
Proof using segs. ltac2:(PinC.pin_clear [@segs; @P; @Hloop]).
  intros P Hloop c tr c' Hstar.
  induction Hstar as [c | c evs c2 tr c3 Hstep Hstar IH]; intros HP.
  - auto.
  - destruct (silent_loop_sstep P c evs _ Hloop HP Hstep)
      as (-> & c2' & Heq & HP2).
    injection Heq as <-.
    destruct (IH HP2) as (-> & HP3). auto.
Qed.

Lemma silent_loop_star_nil : forall P c tr c',
  silent_loop P -> P c -> star segs c tr c' -> tr = [].
Proof using segs. ltac2:(PinC.pin_clear [@segs; @P; @Hloop]).
  intros P c tr c' Hloop HP Hstar.
  exact (proj1 (silent_loop_star P Hloop c tr c' Hstar HP)).
Qed.

(** No error transition is reachable from inside the loop: nothing this
    branch does can land in [bh_errors]. *)
Lemma silent_loop_no_error : forall P c,
  silent_loop P -> P c -> ~ reaches_error segs c.
Proof using segs. ltac2:(PinC.pin_clear [@segs; @P; @Hloop]).
  intros P c Hloop HP (tr & c2 & evs & Hstar & Herr).
  destruct (silent_loop_star P Hloop c tr c2 Hstar HP) as (_ & HP2).
  destruct (silent_loop_sstep P c2 evs _ Hloop HP2 Herr)
    as (_ & c' & Heq & _).
  discriminate Heq.
Qed.

(** The loop's observation set is exactly {[]}: the branch contributes
    only prefixes of whatever was emitted BEFORE it was entered. *)
Lemma silent_loop_obs_iff : forall P c,
  silent_loop P -> P c -> forall tr, obs_trace segs c tr <-> tr = [].
Proof using segs. ltac2:(PinC.pin_clear [@segs; @P; @Hloop]).
  intros P c Hloop HP tr. split.
  - intros (tr' & c2 & Hstar & Hpre).
    rewrite (silent_loop_star_nil P c tr' c2 Hloop HP Hstar) in Hpre.
    exact (is_prefix_nil_inv tr Hpre).
  - intros ->. apply obs_trace_nil.
Qed.

(** The loop is an infinite NON-erroring execution, so it refutes
    [all_traces_error]: a source binary whose refusal branch spins can
    never take [Equivalence.equiv]'s vacuity escape through that
    branch. *)
Lemma silent_loop_not_all_errors : forall P c,
  silent_loop P -> P c -> ~ all_traces_error segs c.
Proof using segs. ltac2:(PinC.pin_clear [@segs; @P; @Hloop]).
  intros P c Hloop HP Hall. revert HP.
  induction Hall as [c Hprog Hnext IH]; intros HP.
  destruct (Hloop c HP) as (Hh & Hsvc & ms' & model' & Hacc & HP').
  destruct c as [ms model]; cbn in Hh, Hsvc, Hacc.
  apply (IH [] (mkCfg ms' model')); [|exact HP'].
  apply sstep_instr; assumption.
Qed.

(* ================================================================= *)
(* to_spin: a deterministic straight line into a one-step fixpoint    *)
(* ================================================================= *)

(** "[ms] (running against [model]) silently reaches a one-step
    fixpoint": finitely many successful accounted instruction steps, no
    pending syscall anywhere, ending at a state whose accounted step is
    the identity.  The reach-style mirror of [ExitSim.to_exit], with
    the model THREADED because the accounting layer may charge lazy
    pages on the way in. *)
Inductive to_spin : machine_state -> Model -> Prop :=
| ts_spin : forall ms model,
    ms_svc_pending ms = None ->
    mi_account_step segs ms model = MachineOk (ms, model) ->
    to_spin ms model
| ts_step : forall ms model ms' model',
    ms_svc_pending ms = None ->
    mi_account_step segs ms model = MachineOk (ms', model') ->
    to_spin ms' model' ->
    to_spin ms model.

(** Smart constructors, in decreasing order of generality. *)

Lemma ts_spin_no_access : forall ms model,
  ms_svc_pending ms = None ->
  RiscvSemantics.step_accesses segs ms = MachineOk (@mkAccessReport machine_state ms []) ->
  to_spin ms model.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model Hsvc Hstep.
  apply ts_spin; [exact Hsvc | exact (mi_account_step_no_access segs ms model ms Hstep)].
Qed.

(** The raw-step spellings the sim modules produce ([PropExec.step_*] lemmas over
    [mkst] state raw
    [RiscvSemantics.step] equalities); they need the usual no-lazy
    hypothesis those modules already thread. *)

Lemma ts_spin_no_lazy : forall ms model,
  ms_svc_pending ms = None ->
  m_vm_lazy model = [] ->
  RiscvSemantics.step segs ms = MachineOk ms ->
  to_spin ms model.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model Hsvc Hlazy Hstep.
  apply ts_spin; [exact Hsvc|].
  rewrite (mi_account_step_no_lazy segs ms model Hlazy).
  rewrite Hstep. reflexivity.
Qed.

Lemma ts_step_no_lazy : forall ms model ms',
  ms_svc_pending ms = None ->
  m_vm_lazy model = [] ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  to_spin ms' model ->
  to_spin ms model.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model ms' Hsvc Hlazy Hstep Hspin.
  apply (ts_step ms model ms' model); [exact Hsvc| |exact Hspin].
  rewrite (mi_account_step_no_lazy segs ms model Hlazy).
  rewrite Hstep. reflexivity.
Qed.

(** Entering the spin on the literal self-jump instruction. *)
Lemma ts_spin_of_step_j : forall ms model w (rd : reg) (imm : bv 21) sz,
  ms_svc_pending ms = None ->
  fetch_word segs (ms_pc ms) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (Jal rd imm, sz) ->
  is_x0 rd = true ->
  bv_signed imm = 0%Z ->
  to_spin ms model.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros. eapply ts_spin_no_access; [assumption|].
  eapply self_jump_step_accesses; eassumption.
Qed.

(** The set a [to_spin] derivation stays inside. *)
Definition spinning (c : config) : Prop :=
  to_spin (cfg_ms c) (cfg_model c) /\ m_halted (cfg_model c) = None.

Lemma spinning_silent_loop : silent_loop spinning.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros [ms model] [Hspin Hh]; cbn in Hspin, Hh; cbn.
  revert Hh.
  destruct Hspin as [ms model Hsvc Hfix | ms model ms' model' Hsvc Hacc Hspin'];
    intros Hh.
  - refine (conj Hh (conj Hsvc _)).
    exists ms, model. split; [exact Hfix|].
    split; cbn; [apply ts_spin; assumption | exact Hh].
  - refine (conj Hh (conj Hsvc _)).
    exists ms', model'. split; [exact Hacc|].
    split; cbn; [exact Hspin'|].
    rewrite (mi_account_step_halted segs ms model ms' model' Hacc). exact Hh.
Qed.

(* ================================================================= *)
(* The proof-facing trio at a spin state                              *)
(* ================================================================= *)

(** In the FORWARD direction of a [*_obs_iff] proof: once the refusal
    branch's derivation stands at [mkCfg ms model] with [to_spin], its
    tail [star] collapses to []. *)
Theorem spin_star_nil : forall ms model tr c',
  to_spin ms model -> m_halted model = None ->
  star segs (mkCfg ms model) tr c' -> tr = [].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model tr c' Hspin Hh Hstar.
  exact (silent_loop_star_nil spinning (mkCfg ms model) tr c'
           spinning_silent_loop (conj Hspin Hh) Hstar).
Qed.

(** In a [*_no_error] proof: the refusal branch never errors. *)
Theorem spin_no_error_run : forall ms model,
  to_spin ms model -> m_halted model = None ->
  ~ reaches_error segs (mkCfg ms model).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model Hspin Hh.
  exact (silent_loop_no_error spinning (mkCfg ms model)
           spinning_silent_loop (conj Hspin Hh)).
Qed.

(** At the split configuration itself: no single erroring step. *)
Theorem spin_no_sstep_error : forall ms model,
  to_spin ms model -> m_halted model = None ->
  forall evs, ~ sstep segs (mkCfg ms model) evs SError.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model Hspin Hh evs Herr.
  destruct (silent_loop_sstep spinning (mkCfg ms model) evs SError
              spinning_silent_loop (conj Hspin Hh) Herr)
    as (_ & c' & Heq & _).
  discriminate Heq.
Qed.

(* ================================================================= *)
(* Shape: a run that reaches a spin with prefix P                    *)
(* contributes exactly the prefixes of P                              *)
(* ================================================================= *)

(** Prefixes of any reached derivation are observable — the generic
    containment direction (nothing spin-specific; stated here because
    the spin glue consumes it together with [spin_star_nil]). *)
Lemma obs_trace_of_star : forall c0 evs c tr,
  star segs c0 evs c -> is_prefix tr evs -> obs_trace segs c0 tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs; @c0]). intros c0 evs c tr Hstar Hpre. exists evs, c. auto. Qed.

End WithSegs.

End WithFP1.
