(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: changed A_bytes_flat_map_split, BINV_awf, BINV_elim and 299 more; added grant_exists_na, grant_ok_na, grant_ok_na_pin_of_grant_ok_na and 9 more; removed grant_ok_na_pin_eq; taken in part from projects/jsoncons/fuzz_bigint/proofs/lib/AsanNodesMmLibK.v, 1699 lines within its lines 24-4133. *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/jsoncons/fuzz_msgpack_encoder/proofs/lib/Mh_0109.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module names changed, and from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesMmLib.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; against the first, 138 of its 195 lines of code are new or changed and 7015 lines of the source are left out; against the second, 158 of its 195 lines of code are new or changed and 3118 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 28 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 109 section lemmas; a duplicate definition deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Common/PropExec.v). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); the Require of FileSim removed, as another of its
   Requires already loads it (the Import of FileSim kept). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 36 section lemmas; the Require of FileSim removed, as another of its Requires already loads it (the Import of
   FileSim kept). *)
(* Modified by Theorem Labs, 2026-12: 8 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name that could also mean another module has more of its path in front; comments that
   gave a merged file's path give its new place; 'this file' in comments is 'this module' now; lines that got too long
   are broken; 9 comments are reworded in the modules NodesFO (3), ErrEscape (2), FileSim (1), AgentNodes (1), RefNodes
   (2); a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the
   modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/NodesFO.v,
   sha256 2e600f2d3a15d2b1298ed9a489455427fabe3258877c9a4e383d588b6f0091d4;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/ErrEscape.v,
   sha256 f808d85cbcd62039d39c37f21ebc83b7adf34860bd083e3e5ad1a15795e1d701;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/FileSim.v,
   sha256 c34d4aa3797397c22f3c2d1fa847f8a9557ca32fe72b78ee3837e882732c68b5;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/Nodes.v,
   sha256 ffeb921a61acb40a7e17d4a87a7520dfc6598075d82f5c7f572d3a7e33141cbd;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AgentNodes.v,
   sha256 4d76d41401050be4af3fecefb30dc11a38be7840157b14eb3b1de1a1e0b5cf36;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/Gap04.v,
   sha256 813a1b5c823efe74d71b587a58aa6399ffef82d745bdf13be2ebf498af41a802;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/SpecConsts.v,
   sha256 0cff462d4cf233edcee837cc409e58f249fc548c297afaffea82b776d7884a01;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/RefNodes.v,
   sha256 dd9383b5aec18ed0e40eccae1ba34ddb566136593a83e7cd9b1f5f5b283991db. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanTraceLemmasAndStartupSteps.v, SHA-256
   2b37bf4df079f1433ec66af5e96c262b64f569018fc51a16f311055819724779; the target's name and the library's path; names of
   files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanTraceLemmasAndStartupSteps.v,
   SHA-256 67c1252e7ec31e86b113e3a9346d6799b975c3c0e6eca4dc833a34562a89e6ba; with the module paths of this target. *)
(* 8 modules, each named after the file that it was; other files name them AsanTraceLemmasAndStartupSteps.<module>. What
   they hold:
   - lemmas about runs, their system calls and their traces: ErrEscape, FileSim, AgentNodes;
   - a system call as one step of a run: NodesFO, RefNodes;
   - when the kernel may not refuse an mmap or an mprotect call: Gap04;
   - no definition or lemma of their own: Nodes, SpecConsts. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality
  micromega.Zify.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence EquivalenceDefinition.OmniEquivalence
  LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.OmniRun Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem
  LinuxProcessSem.Checks.ExecutableSpecs LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSem.Sys.Mm.Mprotect
  LinuxProcessSem.Sys.Uaccess LinuxProcessSem.Checks.Placement.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes
  AsanTraceLemmasAndSymbolicSteps_CatExec HexScanFastAnd2More ShapeAlg AsanTraceLemmas_MmapAndAllocation StoreOk
  BackingAlgebraAnd2More AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame DivergeSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require FOCore FOStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO.P04 Require
  MmapAndMprotect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MmapComplete.

Module NodesFO.
(* NodesFO: one system call as a step of a run under [alloc_forced_cfg] *)
(** * NodesFO — lazy-syscall node lemmas over the filtered step at memory forced-only

    The ASan node libraries ([AS.AsanNodesLibEAnd5More.AsanNodesLibE], [AS.AsanNodesMmLib]) build each syscall node from
    a characterisation of [check_syscall]: every checked outcome is one of the node's successors and
    conversely.  Under the filtered step [Run.sstep_cfg alloc_forced_cfg] the successors are the
    checked outcomes that are not spurious refusals, so the converse only has to cover those
    ([node_chk_fo]); an exit step is never filtered, so every checked outcome must leave the process
    running.  For an allocation arm whose successors are its grants, a refusal is spurious as soon as
    one grant exists ([node_chk_fo_w]): the converse then only has to cover the non-refusal answers,
    which is how the errnos that the specification always offers drop out. *)

Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mprotect.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import FOCore FOStep.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg DivergeSim.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

(* alloc_sysnos holds 215 (munmap) too, so membership is found, not counted *)
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma in_alloc_brk : In 214%Z alloc_sysnos.
Proof. unfold alloc_sysnos. simpl. auto 10. Qed.
Lemma in_alloc_mmap : In 222%Z alloc_sysnos.
Proof. unfold alloc_sysnos. simpl. auto 10. Qed.
Lemma in_alloc_mprotect : In 226%Z alloc_sysnos.
Proof. unfold alloc_sysnos. simpl. auto 10. Qed.

(** An allocation syscall's family is off at [alloc_forced_cfg]. *)
Lemma family_off_sysno : forall segs ms x8,
  In (bv_unsigned x8) alloc_sysnos -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = true.
Proof.
  intros segs ms x8 H. unfold injected_family_off. rewrite in_sysno_sys_input_fo.
  unfold alloc_sysnos in H. simpl in H.
  destruct H as [H|[H|[H|[H|[H|[]]]]]]; rewrite <- H; reflexivity.
Qed.

(** A refusal of a family that is off is spurious as soon as the spec admits one non-refusal answer. *)
Lemma spurious_of_witness : forall i m eff eff0 m0 evs0,
  injected_family_off alloc_forced_cfg i = true ->
  refusal_b i m (eff_ret eff) = true ->
  syscall_spec i m (Ok eff0 m0 evs0) -> refusal_b i m (eff_ret eff0) = false ->
  spurious_refusal_cfg alloc_forced_cfg i m eff.
Proof.
  intros i m eff eff0 m0 evs0 Hoff Hr Hs Hn.
  split; [exact Hoff | split; [exact Hr | exists eff0, m0, evs0; split; assumption]].
Qed.

Section NodesFO.
Variable segs : list Segment.

Lemma sstep_of_check_fo : forall ms model x8 eff m' evs,
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model eff ->
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  check_syscall (sys_input segs ms x8) eff model = CheckOk m' evs ->
  m_halted m' = None ->
  syscall_effect_accesses eff = [] ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms model) evs (SNext (mkCfg (advance_past_svc (apply_effect ms eff)) m')).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 eff m' evs Hns Hh Hsvc Hc Hh' Hacc.
  apply (sstep_cfg_syscall_ns segs alloc_forced_cfg ms model x8 eff m' m' evs Hns Hh Hsvc).
  - apply check_syscall_ok_iff. exact Hc.
  - exact Hh'.
  - rewrite Hacc. apply materialize_model_accesses_nil.
Qed.

Lemma node_chk_fo : forall ms model x8 (I : Type)
    (effs : I -> SyscallEffect) (ms' : I -> Model) (evs : I -> list event),
  m_halted model = None -> ms_svc_pending ms = Some x8 ->
  (forall i, check_syscall (sys_input segs ms x8) (effs i) model = CheckOk (ms' i) (evs i)) ->
  (forall i, ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model (effs i)) ->
  (forall eff m' ev, check_syscall (sys_input segs ms x8) eff model = CheckOk m' ev ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model eff ->
     exists i, eff = effs i /\ m' = ms' i /\ ev = evs i) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff model <> CheckUnmodeled) ->
  (forall eff m' ev, check_syscall (sys_input segs ms x8) eff model = CheckOk m' ev -> m_halted m' = None) ->
  (forall i, syscall_effect_accesses (effs i) = []) ->
  ShapeAlg.node_ok segs (mkCfg ms model) I evs
    (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 I effs ms' evs Hh Hsvc Hok Hns Hinv Hnu Hhalt Hacc. split.
  - intros i. exact (sstep_of_check_fo ms model x8 (effs i) (ms' i) (evs i) (Hns i) Hh Hsvc (Hok i)
                       (Hhalt _ _ _ (Hok i)) (Hacc i)).
  - intros e st Hss.
    inversion Hss; subst; try congruence;
      match goal with H : ms_svc_pending ms = Some ?y |- _ => rewrite Hsvc in H; inversion H; subst end.
    + match goal with
      | Hs : syscall_spec _ _ (Ok ?eff ?m1 ?ev), Hn : ~ spurious_refusal_cfg _ _ _ ?eff,
        Hm : materialize_model_accesses ?m1 _ = Some _ |- _ =>
          apply check_syscall_ok_iff in Hs; destruct (Hinv _ _ _ Hs Hn) as (i & -> & -> & ->);
          rewrite (Hacc i), materialize_model_accesses_nil in Hm; injection Hm as <-;
          exists i; split; reflexivity
      end.
    + match goal with
      | Hs : syscall_spec _ _ (Ok ?eff ?m1 ?ev), Hn : ~ spurious_refusal_cfg _ _ _ ?eff,
        Hm : materialize_model_accesses ?m1 _ = None |- _ =>
          apply check_syscall_ok_iff in Hs; destruct (Hinv _ _ _ Hs Hn) as (i & -> & -> & ->);
          rewrite (Hacc i), materialize_model_accesses_nil in Hm; discriminate Hm
      end.
    + match goal with
      | Hs : syscall_spec _ _ (Ok ?eff ?m1 ?ev), Hc : m_halted ?m1 = Some _ |- _ =>
          apply check_syscall_ok_iff in Hs; rewrite (Hhalt _ _ _ Hs) in Hc; discriminate Hc
      end.
    + match goal with
      | Hs : syscall_spec _ _ (Ok ?eff ?m1 ?ev), Hk : m_killed ?m1 = Some _ |- _ =>
          apply check_syscall_ok_iff in Hs;
          rewrite (m_killed_of_m_halted_none _ (Hhalt _ _ _ Hs)) in Hk; discriminate Hk
      end.
    + exfalso. apply (Hnu (mkEffect (Z_to_bv 64 0) [] [])). apply check_syscall_err_iff. assumption.
Qed.

(** An allocation arm whose successors are its grants (non-refusals), with at least one grant. *)
Lemma node_chk_fo_w : forall ms model x8 (I : Type)
    (effs : I -> SyscallEffect) (ms' : I -> Model) (evs : I -> list event) (i0 : I),
  m_halted model = None -> ms_svc_pending ms = Some x8 ->
  injected_family_off alloc_forced_cfg (sys_input segs ms x8) = true ->
  (forall i, check_syscall (sys_input segs ms x8) (effs i) model = CheckOk (ms' i) (evs i)) ->
  (forall i, refusal_b (sys_input segs ms x8) model (eff_ret (effs i)) = false) ->
  (forall eff m' ev, check_syscall (sys_input segs ms x8) eff model = CheckOk m' ev ->
     refusal_b (sys_input segs ms x8) model (eff_ret eff) = false ->
     exists i, eff = effs i /\ m' = ms' i /\ ev = evs i) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff model <> CheckUnmodeled) ->
  (forall eff m' ev, check_syscall (sys_input segs ms x8) eff model = CheckOk m' ev -> m_halted m' = None) ->
  (forall i, syscall_effect_accesses (effs i) = []) ->
  ShapeAlg.node_ok segs (mkCfg ms model) I evs
    (fun i => mkCfg (advance_past_svc (apply_effect ms (effs i))) (ms' i)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 I effs ms' evs i0 Hh Hsvc Hoff Hok Hnr Hinv Hnu Hhalt Hacc.
  apply (node_chk_fo ms model x8 I effs ms' evs Hh Hsvc Hok).
  - intros i. apply spurious_refusal_not_refusal. exact (Hnr i).
  - intros eff m' ev Hc Hn.
    destruct (refusal_b (sys_input segs ms x8) model (eff_ret eff)) eqn:Er; [| exact (Hinv eff m' ev Hc Er)].
    exfalso. apply Hn. apply (spurious_of_witness _ _ _ (effs i0) (ms' i0) (evs i0) Hoff Er).
    + apply check_syscall_ok_iff. exact (Hok i0).
    + exact (Hnr i0).
  - exact Hnu.
  - exact Hhalt.
  - exact Hacc.
Qed.

Lemma node_det_fo : forall ms model x8 eff0 m0 evs0,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  check_syscall (sys_input segs ms x8) eff0 model = CheckOk m0 evs0 ->
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model eff0 ->
  (forall eff m' evs, check_syscall (sys_input segs ms x8) eff model = CheckOk m' evs ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model eff ->
     eff = eff0 /\ m' = m0 /\ evs = evs0) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff model <> CheckUnmodeled) ->
  (forall eff m' evs, check_syscall (sys_input segs ms x8) eff model = CheckOk m' evs -> m_halted m' = None) ->
  syscall_effect_accesses eff0 = [] ->
  ShapeAlg.node_ok segs (mkCfg ms model) unit (fun _ => evs0)
    (fun _ => mkCfg (advance_past_svc (apply_effect ms eff0)) m0).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 eff0 m0 evs0 Hh Hsvc Hok Hns Hinv Hnu Hhalt Hacc.
  apply (node_chk_fo ms model x8 unit (fun _ => eff0) (fun _ => m0) (fun _ => evs0) Hh Hsvc).
  - intros []. exact Hok.
  - intros []. exact Hns.
  - intros eff m' ev Hc Hn. destruct (Hinv eff m' ev Hc Hn) as (-> & -> & ->). exists tt. auto.
  - exact Hnu.
  - exact Hhalt.
  - intros []. exact Hacc.
Qed.

Lemma srz_det_fo : forall ms model x8 eff0 m0 T,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  check_syscall (sys_input segs ms x8) eff0 model = CheckOk m0 [] ->
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model eff0 ->
  (forall eff m' evs, check_syscall (sys_input segs ms x8) eff model = CheckOk m' evs ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model eff ->
     eff = eff0 /\ m' = m0 /\ evs = []) ->
  (forall eff, check_syscall (sys_input segs ms x8) eff model <> CheckUnmodeled) ->
  (forall eff m' evs, check_syscall (sys_input segs ms x8) eff model = CheckOk m' evs -> m_halted m' = None) ->
  syscall_effect_accesses eff0 = [] ->
  srealizes segs (mkCfg (advance_past_svc (apply_effect ms eff0)) m0) T ->
  srealizes segs (mkCfg ms model) T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 eff0 m0 T Hh Hsvc Hok Hns Hinv Hnu Hhalt Hacc Hc.
  eapply srz_silent1; [exact (node_det_fo ms model x8 eff0 m0 [] Hh Hsvc Hok Hns Hinv Hnu Hhalt Hacc) | exact Hc].
Qed.

(** The refusals of the allocation arms at a pending syscall. *)
Lemma refusal_b_mmap_fo : forall ms model x8 r,
  bv_unsigned x8 = 222%Z -> refusal_b (sys_input segs ms x8) model r = errno_ret_in mmap_errnos r.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms model x8 r Hno. unfold refusal_b. rewrite
  in_sysno_sys_input_fo, Hno. reflexivity. Qed.

Lemma refusal_b_mprotect_fo : forall ms model x8 r,
  bv_unsigned x8 = 226%Z -> refusal_b (sys_input segs ms x8) model r = errno_ret_in mprotect_errnos r.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms model x8 r Hno. unfold refusal_b. rewrite
  in_sysno_sys_input_fo, Hno. reflexivity. Qed.

Lemma refusal_b_brk_fo : forall ms model x8 r,
  bv_unsigned x8 = 214%Z -> refusal_b (sys_input segs ms x8) model r = brk_refusal_b model (ms_gpr ms 0) r.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms model x8 r Hno. unfold refusal_b. rewrite
  in_sysno_sys_input_fo, Hno. reflexivity. Qed.

Lemma family_off_fo : forall ms x8 (n : Z),
  bv_unsigned x8 = n -> In n alloc_sysnos -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = true.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms x8 n Hno Hin. apply family_off_sysno. rewrite Hno. exact
  Hin. Qed.

End NodesFO.

Lemma bv_eqb_neq_fo : forall {n} (a b : bv n), a <> b -> bv_eqb a b = false.
Proof. intros n a b H. destruct (bv_eqb a b) eqn:E; [apply bv_eqb_eq in E; contradiction | reflexivity]. Qed.

Lemma bv_eqb_refl_fo : forall {n} (a : bv n), bv_eqb a a = true.
Proof. intros n a. apply bv_eqb_eq. reflexivity. Qed.

(** brk: keeping the old break on a request to move it is a refusal; any other answer is not. *)
Lemma brk_keep_refusal_fo : forall model req,
  req <> Z_to_bv 64 0 ->
  (bv_unsigned (vm_start_brk (m_vmmaps model)) <= bv_unsigned req)%Z ->
  req <> vm_brk (m_vmmaps model) ->
  brk_refusal_b model req (vm_brk (m_vmmaps model)) = true.
Proof.
  intros model req H0 Hs Hne. unfold brk_refusal_b. cbv zeta.
  assert (Ew : w_is0 req = false) by (unfold w_is0; apply bv_eqb_neq_fo; exact H0).
  rewrite Ew, (bv_eqb_neq_fo _ _ Hne), bv_eqb_refl_fo.
  match goal with |- context [Z.ltb (bv_unsigned req) ?x] =>
    replace (Z.ltb (bv_unsigned req) x) with false by (symmetry; apply Z.ltb_ge; exact Hs) end.
  reflexivity.
Qed.

Lemma brk_ne_refusal_fo : forall model req r,
  r <> vm_brk (m_vmmaps model) -> brk_refusal_b model req r = false.
Proof.
  intros model req r Hne. unfold brk_refusal_b. cbv zeta. rewrite (bv_eqb_neq_fo _ _ Hne). apply andb_false_r.
Qed.
End NodesFO.

Module ErrEscape.
(* ErrEscape: linux-process-semantics' own theories/Common/ErrEscape.v; its Imports name this library's modules
   ExitSim and CatSim (AS/) and PropExec (Common/) *)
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

    The omni reading ([msteps_illegal_exec]) says the same in ONE judgment: every execution of the path ends by erroring
    FROM the faulting configuration. [OmniRun.exec] with that postcondition carries both what the escape needs
    ([Run.all_traces_error], via [OmniRun.all_traces_error_iff]) and what keeps the escape honest
    ([Equivalence.modeled], via [OmniRun.coexec_covered] and the fact that a [MachineFault] is not the model giving up),
    so the section below is a corollary of it, and [err_escape_omni_strong_equiv] is the packaged escape in the shape of
    [OmniEquivalence.omni_strong_equiv]. *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.EquivalenceDefinition.OmniEquivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.OmniRun.
Import AsanTraceLemmas_Writes.ExitSim.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmas_Writes.CatSim.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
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

End OmniWithSegs.

(* ================================================================= *)
(* Universal error for deterministic instruction paths               *)
(* ================================================================= *)

Section AllErrorWithSegs.
Variable segs : list Segment.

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

End WithFP1.
End ErrEscape.

Module FileSim.
(* FileSim: this library's text, with the edits that linux-process-semantics made to theories/Common/FileSim.v *)

Import Stdlib.NArith.NArith Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence
  LinuxProcessSemantics.EquivalenceDefinition.OmniEquivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.LinuxProcessSem.OmniRun.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmas_Writes.CatSim AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec
  AsanTraceLemmasAndStartupSteps.ErrEscape AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  HexScanFastAnd2More.StreamSim.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Sem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section WithFP1.
Context {fx : FPState}.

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


Lemma in_sysno_si : forall segs ms x8, in_sysno (sys_input segs ms x8) = x8.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

End WithFP1.
End FileSim.

Module Nodes.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndStartupSteps.FileSim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg.
Import FOCore FOStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
End Nodes.

Module AgentNodes.
(* AgentNodes: this library's text, with the edits that linux-process-semantics made to
   theories/Common/AgentNodes.v *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec
  AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  AsanTraceLemmas_MmapAndAllocation.MmapSim
  AsanTraceLemmas_MmapAndAllocation.AllocSim
  AsanTraceLemmasAndStartupSteps.FileSim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndStartupSteps.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.StoreOk.
Import BackingAlgebraAnd2More.AgentLib.
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition epend (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte)
    (x8 : word) : machine_state :=
  {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
     ms_svc_pending := Some x8; ms_resv := None; ms_fcsr := fp_csr;
     ms_mem := mem; ms_rom := rom |}.

Lemma ms_gpr_epend0 : forall regs pc mem rom x8, ms_gpr (epend regs pc mem rom x8) 0 = getr regs 10.
Proof. intros. unfold ms_gpr. cbn [ms_regs epend]. rewrite arg_reg_0. symmetry. apply getr_nz. reg_neq_tac. Qed.
Lemma ms_gpr_epend1 : forall regs pc mem rom x8, ms_gpr (epend regs pc mem rom x8) 1 = getr regs 11.
Proof. intros. unfold ms_gpr. cbn [ms_regs epend]. rewrite arg_reg_1. symmetry. apply getr_nz. reg_neq_tac. Qed.
Lemma ms_gpr_epend2 : forall regs pc mem rom x8, ms_gpr (epend regs pc mem rom x8) 2 = getr regs 12.
Proof. intros. unfold ms_gpr. cbn [ms_regs epend]. rewrite arg_reg_2. symmetry. apply getr_nz. reg_neq_tac. Qed.
Lemma arg_reg_3 : Z_to_bv 5 (10 + Z.of_nat 3) = (13 : reg). Proof. apply bv_eq. reflexivity. Qed.
Lemma arg_reg_4 : Z_to_bv 5 (10 + Z.of_nat 4) = (14 : reg). Proof. apply bv_eq. reflexivity. Qed.
Lemma arg_reg_5 : Z_to_bv 5 (10 + Z.of_nat 5) = (15 : reg). Proof. apply bv_eq. reflexivity. Qed.
Lemma ms_gpr_epend3 : forall regs pc mem rom x8, ms_gpr (epend regs pc mem rom x8) 3 = getr regs 13.
Proof. intros. unfold ms_gpr. cbn [ms_regs epend]. rewrite arg_reg_3. symmetry. apply getr_nz. reg_neq_tac. Qed.
Lemma ms_gpr_epend4 : forall regs pc mem rom x8, ms_gpr (epend regs pc mem rom x8) 4 = getr regs 14.
Proof. intros. unfold ms_gpr. cbn [ms_regs epend]. rewrite arg_reg_4. symmetry. apply getr_nz. reg_neq_tac. Qed.
Lemma ms_gpr_epend5 : forall regs pc mem rom x8, ms_gpr (epend regs pc mem rom x8) 5 = getr regs 15.
Proof. intros. unfold ms_gpr. cbn [ms_regs epend]. rewrite arg_reg_5. symmetry. apply getr_nz. reg_neq_tac. Qed.

Lemma adv_set_epend : forall regs pc mem rom x8 v,
  advance_past_svc (set_gpr0 (epend regs pc mem rom x8) v)
  = mkst (regupd regs 10 v) (v_addi pc 4) mem rom.
Proof. intros. unfold epend. apply adv_set. Qed.

End AgentNodes.

Module Gap04.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mprotect.
Import MmapAndMprotect.Mmap
  MmapAndMprotect.Mprotect.
Import MmapComplete.
Unset Lia Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma alloc_top_lt_2_64 : forall h, alloc_top h < 2 ^ 64.
Proof. intros h. pose proof (alloc_top_lt h). unfold two_pow_64 in *. lia. Qed.

End Gap04.

Module SpecConsts.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Uaccess.
Unset Lia Cache.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).

End SpecConsts.

Module RefNodes.
(* RefNodes: this library's text, with the edits that linux-process-semantics made to theories/Common/RefNodes.v *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.Logic.FunctionalExtensionality.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Placement
  LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mprotect.
Import Gap04.
Import BackingAlgebraAnd2More.AsanCeil.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import MmapAndMprotect.Mmap
  MmapAndMprotect.Mprotect.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec
  AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  AsanTraceLemmas_MmapAndAllocation.MmapSim
  AsanTraceLemmas_MmapAndAllocation.AllocSim
  AsanTraceLemmasAndStartupSteps.FileSim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndStartupSteps.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.StoreOk
  BackingAlgebraAnd2More.AgentLib
  AgentNodes
  SpecConsts.
Import FOCore FOStep.
Import Stdlib.micromega.Zify.
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.


Import ZArithSel.
Local Ltac Stdlib.micromega.Lia.lia ::= gdisp ltac:(first [ intros; Zify.zify_pre_hook; zify_elim_let; zify_op;
  (Zify.zify_iter_specs); Zify.zify_saturate; Zify.zify_post_hook; xlia zchecker | Zify.zify; xlia zchecker ]).

Lemma with_tid_halted : forall t m, m_halted (with_tid t m) = m_halted m.
Proof. intros t m. reflexivity. Qed.

Lemma with_vmmaps_eta : forall m,
  with_vmmaps (m_vmmaps m) m = m.
Proof. intros m. destruct m as [? [? ? ?] ? ? ? ?]; reflexivity. Qed.

Lemma vmmaps_eta : forall h,
  mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h) (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h) = h.
Proof. intros h. destruct h; reflexivity. Qed.

Lemma Z_to_bv_u_eq' : forall (a : word) (z : Z), z = bv_unsigned a -> Z_to_bv 64 z = a.
Proof. intros a z ->. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma vm_forget_range_halted : forall lo hi m,
  m_halted (vm_forget_range lo hi m) = m_halted m.
Proof. reflexivity. Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma mmap_check : forall ms x8 model eff,
  bv_unsigned x8 = 222%Z ->
  check_syscall (sys_input segs ms x8) eff model
  = check_mmap (ms_gpr ms 0) (ms_gpr ms 1) (ms_gpr ms 2) (ms_gpr ms 3) (ms_gpr ms 4) (ms_gpr ms 5) eff model.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms x8 model eff Hno. unfold check_syscall. rewrite
  in_sysno_sys_input, Hno. reflexivity. Qed.

Lemma munmap_check : forall ms x8 model eff,
  bv_unsigned x8 = 215%Z ->
  check_syscall (sys_input segs ms x8) eff model = check_munmap (ms_gpr ms 0) (ms_gpr ms 1) eff model.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms x8 model eff Hno. unfold check_syscall. rewrite
  in_sysno_sys_input, Hno. reflexivity. Qed.


Inductive three : Type := T1 | T2 | T3.


Lemma adv_ret_epend : forall regs pc mem rom x8 r,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (mkEffectU r [] [] [] [] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) mem rom.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold epend. apply adv_eff_ret. Qed.

Lemma adv_zeros1_epend : forall regs pc mem rom x8 r a n,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (mkEffectU r [] [(a, n)] [] [] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) (zfill a n mem) rom.
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold epend.
  assert (Hm : apply_zeros (apply_unmaps mem []) [(a, n)] = zfill a n mem).
  { cbn [apply_unmaps]. unfold zfill. exact (apply_zeros_one mem a n). }
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros eff_unmaps eff_copies apply_writes apply_copies].
  unfold mkst, regupd. rewrite b_npc4, Hm. reflexivity.
Qed.

Lemma adv_unmaps1_epend : forall regs pc mem rom x8 r a n,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (mkEffectU r [] [] [(a, n)] [] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) (unfill a n mem) rom.
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold epend.
  assert (Hm : apply_writes (apply_zeros (apply_unmaps mem [(a, n)]) []) [] = unfill a n mem).
  { cbn [apply_writes apply_zeros].
    apply functional_extensionality. intro x.
    unfold apply_unmaps, zeros_cover, unfill. cbn [existsb fst snd].
    rewrite orb_false_r. reflexivity. }
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros eff_unmaps eff_copies apply_copies].
  unfold mkst, regupd. rewrite b_npc4, Hm. reflexivity.
Qed.

Lemma brk_r_ok_grow_cases : forall m req r,
  let h := m_vmmaps m in
  (0 < bv_unsigned req)%Z ->
  (bv_unsigned (vm_start_brk h) <= bv_unsigned req)%Z ->
  (bv_unsigned (vm_brk h) <= bv_unsigned req)%Z ->
  brk_resolution_ok m req r <->
  (r = vm_brk h \/ (r = req /\ LinuxProcessSem.Sys.Mm.Mmap.brk_grow_ok m req req = true)).
Proof using . ltac2:(PinC.pin_clear []).
  intros m req r h Hpos Hs Hb.
  unfold brk_resolution_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_r_ok. cbv zeta. fold h.
  assert (E0 : w_is0 req = false).
  { unfold w_is0, bv_eqb. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z. apply Z.eqb_neq. lia. }
  rewrite E0. unfold min_brk.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. cbn [orb].
  rewrite (proj2 (Z.ltb_ge _ _)) by lia.
  rewrite andb_true_iff, orb_true_iff, !bv_eqb_eq. split.
  - intros [[-> | ->] Hg]; [right; auto | left; reflexivity].
  - intros [-> | [-> Hg]]; split; [right; reflexivity | | left; reflexivity | exact Hg].
    unfold LinuxProcessSem.Sys.Mm.Mmap.brk_grow_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_budget_ok. fold h. rewrite
      Z.ltb_irrefl, andb_false_r. reflexivity.
Qed.

Lemma brk_model_keep : forall m req,
  brk_model req (vm_brk (m_vmmaps m)) m = m.
Proof using . ltac2:(PinC.pin_clear []).
  intros m req. unfold brk_model, with_brk_next. cbv zeta.
  rewrite brk_unmaps_keep. cbn [forget_vm_ranges].
  unfold brk_model_next, brk_maps_next.
  rewrite Z.ltb_irrefl, andb_false_r, brk_grants_keep, brk_unmaps_keep.
  cbn [app maps_subtract_ranges fold_left]. rewrite vmmaps_eta. apply with_vmmaps_eta.
Qed.

Lemma brk_model_grow_eq : forall m (d : Z),
  let h := m_vmmaps m in
  let b := vm_brk h in
  (0 < d)%Z -> (0 < bv_unsigned b)%Z -> (bv_unsigned b + d < 2 ^ 64)%Z ->
  (bv_unsigned b mod page_size = 0)%Z -> (d mod page_size = 0)%Z ->
  brk_model (Z_to_bv 64 (bv_unsigned b + d)) (Z_to_bv 64 (bv_unsigned b + d)) m
  = with_vmmaps (mkVmMapsFull (vm_reserved h) ((b, Z_to_bv 64 d) :: vm_maps h)
                   (vm_noaccess h) (vm_start_brk h)
                   (Z_to_bv 64 (bv_unsigned b + d)) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)) m.
Proof using . ltac2:(PinC.pin_clear []).
  intros m d h b Hd Hb0 Hnw Hbal Hdal.
  pose proof (u64_range b) as Hbr.
  set (req := Z_to_bv 64 (bv_unsigned b + d)).
  assert (Hureq : bv_unsigned req = (bv_unsigned b + d)%Z) by (unfold req; apply u64_lit; lia).
  assert (Hlt : (bv_unsigned b < bv_unsigned req)%Z) by (rewrite Hureq; lia).
  assert (Hreq0 : req <> Z_to_bv 64 0).
  { intros E. apply (f_equal bv_unsigned) in E. rewrite Hureq in E.
    change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in E. lia. }
  unfold brk_model, with_brk_next. cbv zeta. fold h. fold b.
  rewrite (brk_unmaps_grow req b) by lia. cbn [forget_vm_ranges].
  unfold brk_model_next, brk_maps_next. fold b.
  rewrite (proj2 (Z.ltb_ge (bv_unsigned req) (bv_unsigned b))) by lia. rewrite andb_false_r.
  rewrite (brk_grants_grow req req b Hreq0 Hb0 Hlt), (brk_unmaps_grow req b) by lia.
  rewrite (page_round_up_Z_aligned (bv_unsigned b)) by (first [lia | exact Hbal]).
  rewrite Hureq.
  rewrite (page_round_up_Z_aligned (bv_unsigned b + d))
    by (first [lia | rewrite Zplus_mod, Hbal, Hdal; reflexivity]).
  unfold brk_page_range. rewrite (proj2 (Z.ltb_lt (bv_unsigned b) (bv_unsigned b + d))) by lia.
  cbn [app maps_subtract_ranges fold_left].
  replace (Z_to_bv 64 (bv_unsigned b)) with b
    by (apply bv_eq; rewrite u64_lit by lia; reflexivity).
  replace (bv_unsigned b + d - bv_unsigned b)%Z with d by lia.
  reflexivity.
Qed.




Definition noaccess_model (a n : word) (m : Model) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m))
                 ((a, n) :: vm_maps (m_vmmaps m))
                 ((a, n) :: vm_noaccess (m_vmmaps m))
                 (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m.

Definition grant_ok_na (hint : word) (m : Model) (a : word) (n : Z) : bool :=
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a
  && (bv_unsigned a mod page_size =? 0)%Z && (0 <? bv_unsigned a)%Z
  && (bv_unsigned a + n <=? alloc_top (m_vmmaps m))%Z
  && region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n)
  && hint_placement_ok_b hint (m_vmmaps m) (bv_unsigned a) n.

Definition grant_ok_na_pin (hint : word) (m : Model) (a : word) (n : Z) : bool :=
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a.

Lemma grant_ok_na_of_pin : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z ->
  grant_ok_na_pin hint m a n = true -> grant_ok_na hint m a n = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n Hn Hnal H.
  unfold grant_ok_na_pin in H.
  destruct (linux_place_is_admissible _ _ _ _ _ Hn Hnal H)
    as (Hal & Hpos & Htop & Hfree).
  unfold grant_ok_na. rewrite H, Hfree.
  rewrite (proj2 (Z.eqb_eq _ _) Hal), (proj2 (Z.ltb_lt _ _) Hpos),
    (proj2 (Z.leb_le _ _) Htop). cbn [andb].
  unfold hint_placement_ok_b. destruct (w_is0 hint) eqn:H0; [|reflexivity].
  unfold w_is0 in H0. apply bv_eqb_eq in H0. subst hint.
  exact (placement_policy_holds (m_vmmaps m) (kb_thp (m_kernel m)) a n Hn Hnal
           (proj1 (linux_place_is_iff _ _ _ _ _ Hn Hnal) H)).
Qed.

Lemma grant_ok_na_pin_of_gate : forall hint m a n,
  grant_ok_na hint m a n = true -> grant_ok_na_pin hint m a n = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n H. unfold grant_ok_na in H. unfold grant_ok_na_pin.
  rewrite !andb_true_iff in H. tauto.
Qed.

Lemma grant_ok_na_unpack : forall hint m a n,
  grant_ok_na hint m a n = true ->
  (bv_unsigned a mod page_size = 0)%Z /\ (0 < bv_unsigned a)%Z /\
  (bv_unsigned a + n <= alloc_top (m_vmmaps m))%Z /\
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n) = true /\ True.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n H. unfold grant_ok_na in H.
  rewrite !andb_true_iff in H. destruct H as [[[[[_ H1] H2] H3] H4] _].
  apply Z.eqb_eq in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3. repeat split; assumption.
Qed.



Definition mprotect_model (addr n : word) (m : Model) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
                 (maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                 (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m.

Lemma check_syscall_226 : forall ms x8 eff m,
  bv_unsigned x8 = 226%Z ->
  check_syscall (sys_input segs ms x8) eff m
  = check_mprotect (ms_gpr ms 0) (ms_gpr ms 1) (ms_gpr ms 2) eff m.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms x8 eff m Hno. unfold check_syscall. rewrite in_sysno_si,
  Hno. reflexivity. Qed.

Lemma mprotect_check : forall ms x8 model eff (addr : word) (len : Z),
  bv_unsigned x8 = 226%Z ->
  ms_gpr ms 0 = addr -> (bv_unsigned addr mod page_size = 0)%Z ->
  ms_gpr ms 1 = Z_to_bv 64 len -> (0 < len)%Z ->
  (bv_unsigned addr + page_round_up_Z len < two_pow_64)%Z ->
  ms_gpr ms 2 = Z_to_bv 64 3 ->
  let n := Z_to_bv 64 (page_round_up_Z len) in
  region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model))) addr n = true ->
  map_contains (vm_noaccess (m_vmmaps model)) addr n = true ->
  map_contains (vm_maps (m_vmmaps model)) addr n = true ->
  check_syscall (sys_input segs ms x8) eff model
  = match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mprotect_errnos r
        then match zs with [] => CheckOk model [] | _ => CheckReject end
        else if mprotect_budget_ok model addr n && w_is0 r && listNN_eqb zs [(addr, n)]
             then CheckOk (mprotect_model addr n model) []
             else CheckReject
    | _ => CheckReject
    end.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms x8 model eff addr len Hno H0 Hal H1 Hlen Hnw H2 n Hvd Hna Hma.
  assert (Hlen' : (len < two_pow_64)%Z).
  { pose proof (page_round_up_Z_bounds len ltac:(lia)). pose proof (u64_range addr). lia. }
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; unfold two_pow_64 in Hlen'; lia).
  rewrite (check_syscall_226 ms x8 eff model Hno). unfold check_mprotect.
  rewrite H0, H2, Hu1.
  replace (mprotect_grows_conflict_b (Z_to_bv 64 3)) with false by (vm_compute; reflexivity).
  replace (mprotect_modeled_b (Z_to_bv 64 3)) with true by (vm_compute; reflexivity).
  rewrite (proj2 (Z.eqb_eq _ _) Hal). cbn [negb].
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0, bv_eqb. rewrite Hu1. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z. apply Z.eqb_neq. lia. }
  rewrite E1. rewrite (proj2 (Z.leb_gt _ _)) by lia.
  cbv beta iota zeta. fold n. rewrite Hvd. cbn [negb]. rewrite Hna, Hma. cbn [andb].
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct us; [| destruct (errno_ret_in mprotect_errnos r); reflexivity].
  destruct cs; [| destruct (errno_ret_in mprotect_errnos r); reflexivity].
  destruct ci; [| destruct (errno_ret_in mprotect_errnos r); reflexivity].
  reflexivity.
Qed.

Lemma check_syscall_96 : forall ms x8 eff m,
  bv_unsigned x8 = 96%Z ->
  check_syscall (sys_input segs ms x8) eff m = check_set_tid_address eff m.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms x8 eff m Hno. unfold check_syscall. rewrite in_sysno_si,
  Hno. reflexivity. Qed.

Definition tid_I : Type := { t : word | (0 < bv_unsigned t < PID_MAX_ENVELOPE)%Z }.

Lemma one_tid_ok : (0 < bv_unsigned (Z_to_bv 64 1) < PID_MAX_ENVELOPE)%Z.
Proof using . ltac2:(PinC.pin_clear []). unfold PID_MAX_ENVELOPE. rewrite u64_lit by lia. lia. Qed.

End WithSegs.

Local Open Scope Z_scope.



Lemma region_free_app : forall l1 l2 (lo n : word),
  region_free (l1 ++ l2) lo n = region_free l1 lo n && region_free l2 lo n.
Proof.
  induction l1 as [|[b s] l1 IH]; intros l2 lo n; [reflexivity|].
  cbn [region_free app]. rewrite IH, andb_assoc. reflexivity.
Qed.

Lemma region_free_In : forall l (lo n b s : word),
  region_free l lo n = true -> In (b, s) l ->
  bv_unsigned lo + bv_unsigned n <= bv_unsigned b \/ bv_unsigned b + bv_unsigned s <= bv_unsigned lo.
Proof.
  induction l as [|[b' s'] l IH]; intros lo n b s Hrf Hin; [destruct Hin|].
  apply region_free_cons in Hrf as [Hd Hrf].
  destruct Hin as [E | Hin]; [injection E as -> ->; exact Hd | exact (IH _ _ _ _ Hrf Hin)].
Qed.

Lemma region_free_intro : forall l (lo n : word),
  (forall b s, In (b, s) l ->
     bv_unsigned lo + bv_unsigned n <= bv_unsigned b \/ bv_unsigned b + bv_unsigned s <= bv_unsigned lo) ->
  region_free l lo n = true.
Proof.
  induction l as [|[b s] l IH]; intros lo n H; [reflexivity|].
  cbn [region_free]. rewrite IH by (intros b' s' Hin; apply H; right; exact Hin).
  rewrite andb_true_r. apply negb_true_iff. unfold iv_overlap. apply andb_false_iff.
  destruct (H b s (or_introl eq_refl)) as [Hl | Hr]; [right | left]; apply Z.ltb_ge; lia.
Qed.

Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a n] l1 IH]; intros l2; [reflexivity|]. cbn [live_bytes app]. rewrite IH. lia. Qed.

End RefNodes.
