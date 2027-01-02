(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (rzc_node and its derived rules take the new sys_rob premise, from RomBase; shape_strong_equiv_ef_cfg is over the run's segment list `run_segments`; the step inversion covers the three new vDSO steps). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/VCommon/ShapeAlgCfg.v; 62 of its 87 lines of code are new or changed and 523 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 4 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FO/FOStep.v, SHA-256
   997ee001da2167f784c3bec6b5c8831f34108005f091e71beb12d19c3998cd66; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FO/FOStep.v, SHA-256
   02d90f3260e2c64ad7c1cf105bc3d368d01fb6f701beaa3888108d6ab5b84c05; with the module paths of this target. *)
(** * FO.FOStep — moving step-level proofs onto the filtered run at memory forced-only

    Proofs that build or invert [Run.sstep] steps move onto [Run.sstep_cfg] with three facts: an
    instruction or exit step needs nothing; a syscall step needs its outcome not to be a spurious
    refusal, which holds for every non-allocation syscall at [alloc_forced_cfg] (its family may still
    fail) and for every non-refusal answer whatever the syscall; and inversion goes through
    [Run.sstep_cfg_sub].  [sstep_cfg_syscall_ns] is the [sstep_syscall] constructor with that one
    extra premise FIRST, so applying it gives one subgoal more than applying [sstep_syscall], the
    first one. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

(** The families [alloc_forced_cfg] reads as forced-only are the allocation arms: brk, munmap, mremap, mmap, mprotect
    (214, 215, 216, 222, 226), which LPS's [Run.injected_table] lists under [FamAlloc]. *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition alloc_sysnos : list Z := [214; 215; 216; 222; 226]%Z.

Lemma alloc_forced_family_off : forall i,
  injected_family_off alloc_forced_cfg i = true -> In (bv_unsigned (in_sysno i)) alloc_sysnos.
Proof.
  intros i H. unfold injected_family_off, injected_arm in H.
  destruct (lookup_injected injected_table (bv_unsigned (in_sysno i))) as [a|] eqn:E; [|discriminate H].
  apply lookup_injected_in in E as [Hin Hno]. rewrite <- Hno.
  unfold injected_table in Hin.
  repeat (destruct Hin as [<-|Hin]; [cbn in H |- *; first [discriminate H | tauto] |]).
  destruct Hin.
Qed.

Lemma no_spurious_nonalloc : forall i m eff,
  ~ In (bv_unsigned (in_sysno i)) alloc_sysnos -> ~ spurious_refusal_cfg alloc_forced_cfg i m eff.
Proof.
  intros i m eff Hn. apply spurious_refusal_family_on.
  destruct (injected_family_off alloc_forced_cfg i) eqn:E; [|reflexivity].
  exfalso. exact (Hn (alloc_forced_family_off i E)).
Qed.

Lemma in_sysno_sys_input_fo : forall segs ms x8, in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

(** For a concrete syscall number outside the allocation arms. *)
Lemma no_spurious_sysno : forall segs ms x8 m eff,
  ~ In (bv_unsigned x8) alloc_sysnos ->
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) m eff.
Proof.
  intros segs ms x8 m eff Hn. apply no_spurious_nonalloc. rewrite in_sysno_sys_input_fo. exact Hn.
Qed.

(* The conjunct [z <> 215]: munmap is an allocation arm. *)
Lemma not_alloc_sysno : forall z,
  (z <> 214 /\ z <> 215 /\ z <> 216 /\ z <> 222 /\ z <> 226)%Z -> ~ In z alloc_sysnos.
Proof.
  intros z (H1 & H5 & H2 & H3 & H4) Hin. unfold alloc_sysnos in Hin. cbn in Hin.
  destruct Hin as [?|[?|[?|[?|[?|[]]]]]]; subst; congruence.
Qed.

Section Intro.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.

Lemma sstep_cfg_syscall_ns : forall ms model x8 eff model' model'' evs,
  ~ spurious_refusal_cfg cfg (sys_input segs ms x8) model eff ->
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  m_halted model' = None ->
  materialize_model_accesses model' (syscall_effect_accesses eff) = Some model'' ->
  sstep_cfg segs cfg (mkCfg ms model) evs (SNext (mkCfg (advance_past_svc (apply_effect ms eff)) model'')).
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]). intros. eapply sstep_cfg_syscall; eassumption. Qed.

Lemma sstep_cfg_halted_none : forall c e st,
  sstep_cfg segs cfg c e st -> m_halted (cfg_model c) = None.
Proof using segs cfg. intros c e st H; inversion H; subst; cbn; assumption. Qed.

Lemma star_cfg_one : forall c e c', sstep_cfg segs cfg c e (SNext c') -> star_cfg segs cfg c e c'.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]). intros c e c' H. rewrite <- (app_nil_r e). eapply
  star_cfg_step; [exact H| apply star_cfg_refl]. Qed.

Lemma star_cfg_halted_nil : forall c tr c',
  m_halted (cfg_model c) <> None -> star_cfg segs cfg c tr c' -> tr = [] /\ c' = c.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros c tr c' Hh Hs. inversion Hs; subst; [split; reflexivity|].
  exfalso. apply Hh. eapply sstep_cfg_halted_none; eassumption.
Qed.

Lemma obs_trace_cfg_nil : forall c, obs_trace_cfg segs cfg c [].
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]). intros c. exists [], c. split; [apply star_cfg_refl| apply
  is_prefix_nil]. Qed.

End Intro.
