(** * GzH.GzioNodesFOB — the node-level budget mark for Lib/Nodes' nodes, and its soundness (       , 2026-11-03;
      TL 19:05Z item 3, HFILE route (a): the alloc nodes' soundness twin)

    - [nrefused_fo n mo]: the node's own syscall request ([node_input n]) is one the budget refuses at [mo]
      ([Run.alloc_budget_refused_b]). Only the alloc grants can be marked: brk, mmap and mprotect among Lib/Nodes'
      nodes (munmap's sysno is not in [Run.alloc_mark_sysnos]; there is no mremap node);
    - [nodes_refused_sound]: Lib/MustExitTreeFOB's [NR] for these nodes: at a configuration the node is at, a marked
      node is [Run.budget_refused_at] there (its grant clause). The request [at_node] pins (sysno and argument
      registers) is the one [budget_refused_at] reads ([sys_input]);
    - [nstep_fo_b]: GzH/GzioNodesFO's [nstep_fo] less the marked nodes' steps (MustExitTreeFOB's [nstep_b]). This is
      the relation the model side's budget-aware twin (            's MSafeFO twin) proves its tree facts over. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Exec ITree ITreeFO Nodes MustExitTreeFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO.
Import ListNotations.
Open Scope Z_scope.

(** The node's own request is refused by the budget at [mo]. *)
Definition nrefused_fo (n : node) (mo : Model) : Prop :=
  match node_input n with Some i => alloc_budget_refused_b i mo = true | None => False end.

(** The model side's relation: [nstep_fo] less the marked nodes' steps. *)
Definition nstep_fo_b : node -> Model -> resp -> Model -> list event -> Prop := nstep_b node nstep_fo nrefused_fo.

Lemma nodes_refused_sound : forall segs n ms mo, at_node segs n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
  nrefused_fo n mo -> budget_refused_at segs (mkCfg ms mo).
Proof.
  intros segs n ms mo Hat Hh _ _ Hr.
  destruct n; cbn [nrefused_fo node_input] in Hr; try contradiction.
  - (* brk *)
    cbn [at_node] in Hat. destruct Hat as [Hsvc Ha0].
    unfold budget_refused_at. cbn [cfg_ms cfg_model]. split; [exact Hh|]. right.
    exists (Z_to_bv 64 214). split; [exact Hsvc|]. left.
    unfold alloc_budget_refused_b in *. rewrite in_sysno_si, in_a0_si, Ha0. exact Hr.
  - (* mmap *)
    cbn [at_node] in Hat. destruct Hat as (Hsvc & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5).
    unfold budget_refused_at. cbn [cfg_ms cfg_model]. split; [exact Hh|]. right.
    exists (Z_to_bv 64 222). split; [exact Hsvc|]. left.
    unfold alloc_budget_refused_b in *.
    rewrite in_sysno_si, in_a0_si, in_a1_si, in_a2_si, in_a3_si, in_a4_si, in_a5_si, Ha0, Ha1, Ha2, Ha3, Ha4, Ha5.
    exact Hr.
  - (* munmap: not an alloc grant *)
    vm_compute in Hr. discriminate Hr.
  - (* mprotect *)
    cbn [at_node] in Hat. destruct Hat as (Hsvc & Ha0 & Ha1 & Ha2).
    unfold budget_refused_at. cbn [cfg_ms cfg_model]. split; [exact Hh|]. right.
    exists (Z_to_bv 64 226). split; [exact Hsvc|]. left.
    unfold alloc_budget_refused_b in *. rewrite in_sysno_si, in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2. exact Hr.
Qed.
