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
(* 8 modules, each named after the file that it was; other files name them AsanTraceLemmasAndStartupSteps.<module>.
   What they hold:
   - lemmas about runs, their system calls and their traces: ErrEscape, FileSim, AgentNodes;
   - a system call as one step of a run: Nodes, NodesFO, RefNodes;
   - when the kernel may not refuse an mmap or an mprotect call: Gap04;
   - bounds of a constant of the machine model: SpecConsts. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality
  micromega.Zify.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence EquivalenceDefinition.OmniEquivalence
  LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.OmniRun Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem
  LinuxProcessSem.Checks.ExecutableSpecs LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSem.Sys.Mm.Mprotect
  LinuxProcessSem.Sys.Uaccess LinuxProcessSem.Checks.Placement.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes
  AsanTraceLemmasAndSymbolicSteps_CatExec StreamExec StreamSim ShapeAlg AsanTraceLemmas_MmapAndAllocation StoreOk
  AgentLib AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame DivergeSim AsanCeil.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore FOStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04 Require Mmap Mprotect.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MmapComplete.

Module NodesFO.
(* NodesFO: one system call as a step of a run under [alloc_forced_cfg] *)
(** * NodesFO — lazy-syscall node lemmas over the filtered step at memory forced-only

    The ASan node libraries ([AS.AsanNodesLibE], [AS.AsanNodesMmLib]) build each syscall node from a
    characterisation of [check_syscall]: every checked outcome is one of the node's successors and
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
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg DivergeSim.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

(* alloc_sysnos holds 215 (munmap) too, so membership is found, not counted *)
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma in_alloc_brk : In 214%Z alloc_sysnos.
Proof. unfold alloc_sysnos. simpl. auto 10. Qed.
Lemma in_alloc_mremap : In 216%Z alloc_sysnos.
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
Import AsanTraceLemmas_Writes.ExitSim.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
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
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmas_Writes.CatSim AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec
  AsanTraceLemmasAndStartupSteps.ErrEscape AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StreamExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StreamSim.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Sem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section WithFP1.
Context {fx : FPState}.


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


Lemma ms_read_byte_mrb : forall segs regs pc mem,
  ms_read_byte (mkst regs pc mem (seg_rom segs)) = mrb segs mem.
Proof using fx. ltac2:(PinC.pin_clear [@fx]). reflexivity. Qed.

Lemma ms_read_byte_rec_mrb : forall segs regs fr pc sv rv fc mem,
  ms_read_byte {| ms_regs := regs; ms_fregs := fr; ms_pc_val := pc; ms_svc_pending := sv;
                  ms_resv := rv; ms_fcsr := fc; ms_mem := mem; ms_rom := seg_rom segs |}
  = mrb segs mem.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma mrb_first : forall segs mem a n b rest,
  rdn segs mem a (S n) = Some (b :: rest) -> mrb segs mem a = Some b.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs mem a n b rest H. unfold mrb. cbn [rdn] in H.
  destruct (match mem a with Some b0 => Some b0 | None => seg_rom segs a end)
    as [b1|]; [|discriminate].
  destruct (rdn segs mem (a + 1) n) as [rest1|]; [|discriminate].
  injection H; intros; subst; congruence.
Qed.

Lemma rdn_tail : forall segs mem a n b rest,
  rdn segs mem a (S n) = Some (b :: rest) -> rdn segs mem (a + 1) n = Some rest.
Proof using . ltac2:(PinC.pin_clear [@segs]).
  intros segs mem a n b rest H. cbn [rdn] in H.
  destruct (match mem a with Some b0 => Some b0 | None => seg_rom segs a end)
    as [b1|]; [|discriminate].
  destruct (rdn segs mem (a + 1) n) as [rest1|]; [|discriminate].
  injection H; intros; subst; reflexivity.
Qed.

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

Lemma tfo_msteps : forall ms ms' model U,
  msteps segs ms ms' -> to_fout ms' model U -> to_fout ms model U.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' model U H; induction H; [auto|].
  intro Ht. eapply tfo_step; eauto.
Qed.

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
  -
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
  -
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
  -
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (Hshape eff model' evs0 H3) as (_ & Hm & _);
      congruence
    end.
  -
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
  -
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
  -
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hh Hlazy) |]. intros tr o H. cbn [app]. exact H.
  -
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
  -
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
  -
    destruct (IH Hh Hlazy o Ho) as [c Hstar].
    exists c.
    replace (fout_trace o) with ([] ++ fout_trace o) by reflexivity.
    eapply star_step; [|exact Hstar].
    apply (sstep_instr segs ms model ms' model); try assumption.
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  -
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
  -
    destruct (sstep_exit_inv segs ms model x8 evs st Hh Hsvc Hx8 Hss)
      as [_ Hst]. subst st.
    do 2 eexists. split; [reflexivity|]. left. cbn. discriminate.
  -
    destruct (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss)
      as [_ Hst]. subst st.
    do 2 eexists. split; [reflexivity|]. right.
    repeat split; try assumption. exists U. exact Hto.
  -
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


Lemma fd_not_error : forall fd : word,
  (bv_unsigned fd < 2 ^ 31)%Z -> addr_is_error_b fd = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros fd H. unfold addr_is_error_b, two_pow_64. apply Z.ltb_ge. lia.
Qed.

Lemma errno_ret_recover : forall e,
  (1 <= e)%Z -> (e <= 4095)%Z ->
  (two_pow_64 - bv_unsigned (errno_ret e))%Z = e.
Proof using . ltac2:(PinC.pin_clear []).
  intros e H1 H2. rewrite (errno_ret_unsigned e H1 H2). lia.
Qed.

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
  -
    intro Hspec.
    apply (check_syscall_complete_unmodeled _ _ (mkEffect (Z_to_bv 64 0) [] []))
      in Hspec.
    rewrite Hchk in Hspec.
    exact (check_open_result_copyins_never_unmodeled _ _ _ _ Hspec).
  -
    exists (with_copyins reads (mkEffect (errno_ret ENOMEM) [] [])), model, [].
    apply check_syscall_ok_iff. rewrite Hchk.
    apply check_open_result_copyins_ok_iff. left. exists ENOMEM.
    repeat split; try reflexivity. apply ENOMEM_in_openat_errnos.
  -
    intros eff model' evs Hspec.
    apply check_syscall_ok_iff in Hspec. rewrite Hchk in Hspec.
    apply check_open_result_copyins_ok_iff in Hspec.
    destruct Hspec as [ (e & _ & -> & -> & ->)
                      | (fd & _ & _ & -> & -> & ->) ].
    + repeat split; assumption.
    + destruct (Hmk fd) as [Hhalt Hlazy']. repeat split; assumption.
  -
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
  -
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


Lemma tfo_read_file : forall ms model x8 p off data w U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 63%Z ->
  fd_lookup (m_fds model) (ms_gpr ms 0) = Some (FdFile p off) ->
  fd32 (ms_gpr ms 0) = ms_gpr ms 0 ->
  fs_lookup (m_fs model) p = Some data ->
  read_bytes_map (ms_writable_byte segs ms) (ms_gpr ms 1) (ms_gpr ms 2) = Some w ->
  (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z ->
  (0 < bv_unsigned (ms_gpr ms 2))%Z ->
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
    -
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


Lemma tfo_write_file : forall ms model x8 p off data bs U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  fd_lookup (m_fds model) (ms_gpr ms 0) = Some (FdFileW p off) ->
  fd32 (ms_gpr ms 0) = ms_gpr ms 0 ->
  read_bytes_map (ms_read_byte ms) (ms_gpr ms 1) (ms_gpr ms 2) = Some bs ->
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z ->
  fs_lookup (m_fs model) p = Some data ->
  negb (modeled_file_gap data off bs) = false ->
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

Lemma tfo_write_file_zero : forall ms model x8 p off data bs U,
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  fd_lookup (m_fds model) (ms_gpr ms 0) = Some (FdFileW p off) ->
  fd32 (ms_gpr ms 0) = ms_gpr ms 0 ->
  read_bytes_map (ms_read_byte ms) (ms_gpr ms 1) (ms_gpr ms 2) = Some bs ->
  (bv_unsigned (ms_gpr ms 2) <= rw_bytes_max)%Z ->
  fs_lookup (m_fs model) p = Some data ->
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


Lemma record_gpr : forall regs fr pc sv rv fc mem rom k,
  ms_gpr {| ms_regs := regs; ms_fregs := fr; ms_pc_val := pc; ms_svc_pending := sv;
            ms_resv := rv; ms_fcsr := fc; ms_mem := mem; ms_rom := rom |} k
  = reg_get regs (Z_to_bv 5 (10 + Z.of_nat k)).
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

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

Lemma tfo_read_rec : forall regs pc mem rom model fdv p off data buf cnt U,
  bv_unsigned (getr regs 17) = 63%Z ->
  reg_get regs 10 = fdv -> reg_get regs 11 = buf -> reg_get regs 12 = cnt ->
  fd_lookup (m_fds model) fdv = Some (FdFile p off) ->
  fd32 fdv = fdv ->
  fs_lookup (m_fs model) p = Some data ->
  wseg_ok segs buf (word_to_nat cnt) = true ->
  (bv_unsigned cnt <= rw_bytes_max)%Z ->
  (0 < bv_unsigned cnt)%Z ->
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

Lemma tfo_write_rec : forall regs pc mem model fdv p off data bs buf cnt U,
  bv_unsigned (getr regs 17) = 64%Z ->
  reg_get regs 10 = fdv -> reg_get regs 11 = buf -> reg_get regs 12 = cnt ->
  fd_lookup (m_fds model) fdv = Some (FdFileW p off) ->
  fd32 fdv = fdv ->
  rdn segs mem buf (word_to_nat cnt) = Some bs ->
  (bv_unsigned cnt <= rw_bytes_max)%Z ->
  fs_lookup (m_fs model) p = Some data ->
  negb (modeled_file_gap data off bs) = false ->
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
  -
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
  -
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg.
Import FOCore FOStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section WithSegs.
Variable segs : list Segment.

Definition halt_ev (m' : Model) (code : word) : event :=
  match m_killed m' with
  | Some sig => KillEv sig (m_fs m')
  | None => ExitEv code (m_fs m')
  end.

Lemma sstep_svc_inv : forall ms model x8 e st,
  ms_svc_pending ms = Some x8 ->
  sstep segs (mkCfg ms model) e st ->
  (exists eff model' evs,
      check_syscall (sys_input segs ms x8) eff model = CheckOk model' evs
      /\ ((exists model'', m_halted model' = None /\ e = evs
             /\ materialize_model_accesses model' (syscall_effect_accesses eff) = Some model''
             /\ st = SNext (mkCfg (advance_past_svc (apply_effect ms eff)) model''))
          \/ (m_halted model' = None /\ e = []
              /\ materialize_model_accesses model' (syscall_effect_accesses eff) = None
              /\ st = SError)
          \/ (exists code, m_halted model' = Some code
              /\ e = evs ++ [halt_ev model' code]
              /\ st = SNext (mkCfg ms model'))))
  \/ (exists eff, check_syscall (sys_input segs ms x8) eff model = CheckUnmodeled
      /\ e = [] /\ st = SError).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 e st Hsvc Hss.
  inversion Hss; subst; try congruence.
  -
    match goal with H : ms_svc_pending ms = Some ?y |- _ =>
      rewrite Hsvc in H; inversion H; subst end.
    left. eexists _, _, _. split.
    + apply check_syscall_ok_iff. eassumption.
    + left. eexists. repeat split; eauto.
  -
    match goal with H : ms_svc_pending ms = Some ?y |- _ =>
      rewrite Hsvc in H; inversion H; subst end.
    left. eexists _, _, _. split.
    + apply check_syscall_ok_iff. eassumption.
    + right. left. repeat split; auto.
  -
    match goal with H : ms_svc_pending ms = Some ?y |- _ =>
      rewrite Hsvc in H; inversion H; subst end.
    left. eexists _, _, _. split.
    + apply check_syscall_ok_iff. eassumption.
    + right. right. eexists. repeat split; eauto.
      unfold halt_ev. match goal with Hk : m_killed _ = None |- _ => rewrite Hk end. reflexivity.
  -
    match goal with H : ms_svc_pending ms = Some ?y |- _ =>
      rewrite Hsvc in H; inversion H; subst end.
    left. eexists _, _, _. split.
    + apply check_syscall_ok_iff. eassumption.
    + right. right.
      match goal with Hk : m_killed ?mm = Some _ |- _ =>
        destruct (m_halted mm) as [code|] eqn:Hhc;
          [| rewrite (m_killed_of_m_halted_none _ Hhc) in Hk; discriminate Hk];
        exists code; split; [reflexivity | split; [unfold halt_ev; rewrite Hk; reflexivity | reflexivity]]
      end.
  -
    match goal with H : ms_svc_pending ms = Some ?y |- _ =>
      rewrite Hsvc in H; inversion H; subst end.
    right. exists (mkEffect (Z_to_bv 64 0) [] []). split; [|split; reflexivity].
    apply check_syscall_err_iff. assumption.
Qed.

Lemma sstep_of_check : forall ms model x8 eff m' evs,
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model eff ->
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  check_syscall (sys_input segs ms x8) eff model = CheckOk m' evs ->
  m_halted m' = None ->
  m_vm_lazy m' = [] ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms model) evs (SNext (mkCfg (advance_past_svc (apply_effect ms eff)) m')).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 eff m' evs Hns Hh Hsvc Hc Hh' Hlazy.
  apply (sstep_cfg_syscall_ns segs alloc_forced_cfg ms model x8 eff m' m' evs Hns Hh Hsvc).
  - apply check_syscall_ok_iff. exact Hc.
  - exact Hh'.
  - apply materialize_model_accesses_no_lazy. exact Hlazy.
Qed.

Lemma rz_cases : forall c (I : Type) (nx : I -> config) (T : I -> TSet) (i0 : I),
  node_ok segs c I (fun _ => []) nx ->
  (forall i, realizes segs (nx i) (T i)) ->
  realizes segs c (t_alt T).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c I nx T i0 Hnode Hc.
  apply (rz_conseq segs c (t_alt (fun i => t_emit [] (T i)))).
  - apply (rz_node segs c I (fun _ => []) nx T i0 Hnode Hc).
  - intros tr. split.
    + intros [i Hi]. exists i.
      exact (proj1 (t_emit_nil_eq (T i) (realizes_nonempty segs _ _ (Hc i)) tr) Hi).
    + intros [i Hi]. exists i.
      exact (proj2 (t_emit_nil_eq (T i) (realizes_nonempty segs _ _ (Hc i)) tr) Hi).
Qed.

End WithSegs.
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
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec
  AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StreamExec
  AsanTraceLemmas_MmapAndAllocation.MmapSim
  AsanTraceLemmas_MmapAndAllocation.AllocSim
  AsanTraceLemmasAndStartupSteps.FileSim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndStartupSteps.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib.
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

Lemma step_ecall_epend : forall segs regs pc mem rom w,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom)
  = MachineOk (epend regs pc mem rom (getr regs 17)).
Proof. intros. unfold epend. eapply step_ecall; eassumption. Qed.

Lemma epend_svc : forall regs pc mem rom x8, ms_svc_pending (epend regs pc mem rom x8) = Some x8.
Proof. reflexivity. Qed.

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

Lemma ms_read_byte_epend : forall segs regs pc mem x8,
  ms_read_byte (epend regs pc mem (seg_rom segs) x8) = mrb segs mem.
Proof. reflexivity. Qed.

Lemma ms_writable_byte_epend : forall segs regs pc mem rom x8,
  ms_writable_byte segs (epend regs pc mem rom x8) = wview segs mem.
Proof. reflexivity. Qed.

Lemma ms_mem_epend : forall regs pc mem rom x8, ms_mem (epend regs pc mem rom x8) = mem.
Proof. reflexivity. Qed.

Lemma ms_rom_epend : forall regs pc mem rom x8, ms_rom (epend regs pc mem rom x8) = rom.
Proof. reflexivity. Qed.

Lemma adv_set_epend : forall regs pc mem rom x8 v,
  advance_past_svc (set_gpr0 (epend regs pc mem rom x8) v)
  = mkst (regupd regs 10 v) (v_addi pc 4) mem rom.
Proof. intros. unfold epend. apply adv_set. Qed.

Lemma adv_eff_ret_epend : forall regs pc mem rom x8 r,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (mkEffect r [] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) mem rom.
Proof. intros. unfold epend. apply adv_eff_ret. Qed.

Lemma adv_eff_ret_copyins_epend : forall regs pc mem rom x8 r reads,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (with_copyins reads (mkEffect r [] [])))
  = mkst (regupd regs 10 r) (v_addi pc 4) mem rom.
Proof. intros. rewrite apply_effect_copyins_no_write. apply adv_set_epend. Qed.

Lemma rz_sys : forall segs regs pc mem rom model w T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fetch_word segs pc = Some w -> is_ecall w = true ->
  realizes segs (mkCfg (epend regs pc mem rom (getr regs 17)) model) T ->
  realizes segs (mkCfg (mkst regs pc mem rom) model) T.
Proof.
  intros segs regs pc mem rom model w T Hh Hlazy HF HE Hc.
  eapply rz_step; [exact Hh | exact Hlazy | reflexivity | eapply step_ecall_epend; eassumption | exact Hc].
Qed.


Lemma rz_write_chan : forall segs regs pc mem model fd ch n bs T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  bv_unsigned (getr regs 17) = 64%Z ->
  getr regs 10 = fd -> (bv_unsigned fd < 2 ^ 32)%Z ->
  fd_lookup (m_fds model) fd = Some (FdChannel ch) -> w_is0 ch = false ->
  m_channel_reader model = true ->
  getr regs 12 = Z_to_bv 64 (Z.of_nat n) ->
  (1 <= n)%nat -> (Z.of_nat n <= rw_bytes_max)%Z -> (Z.of_nat n < 2 ^ 64)%Z ->
  rdn segs mem (getr regs 11) n = Some bs ->
  access_okb (getr regs 11) (Z.of_nat n) = true ->
  (forall k, (1 <= k)%nat -> (k <= n)%nat ->
     realizes segs (mkCfg (mkst (regupd regs 10 (Z_to_bv 64 (Z.of_nat k))) (v_addi pc 4) mem (seg_rom segs)) model) T) ->
  realizes segs (mkCfg (epend regs pc mem (seg_rom segs) (getr regs 17)) model)
           (t_write_ch ch bs T).
Proof.
  intros segs regs pc mem model fd ch n bs T Hh Hlazy Hno Hfd Hfd32 Hlk Hch Hrdr Hcnt Hn1 Hmax Hn64 Hrd Hok Hc.
  pose proof (rdn_length segs mem n (getr regs 11) bs Hrd) as Hlen.
  eapply (rz_write_ch segs _ model fd ch (getr regs 17) bs T Hh Hlazy).
  - unfold fdchan. split; [exact Hlk | split; [exact Hch | exact Hrdr]].
  - apply fd32_id. exact Hfd32.
  - reflexivity.
  - exact Hno.
  - rewrite ms_gpr_epend0. exact Hfd.
  - rewrite ms_gpr_epend1, ms_gpr_epend2, Hcnt.
    rewrite (ms_read_bytes_rdn segs) by reflexivity. cbn [ms_mem epend].
    unfold word_to_nat. rewrite u64_lit by lia. rewrite Nat2Z.id. exact Hrd.
  - rewrite ms_gpr_epend1, ms_gpr_epend2, Hcnt, u64_lit by lia. exact Hok.
  - unfold buf_modeled. rewrite Hlen. exact Hmax.
  - rewrite Hlen. exact Hn1.
  - intros k Hk1 Hk2. rewrite adv_set_epend.
    replace (len_word (firstn k bs)) with (Z_to_bv 64 (Z.of_nat k)); [apply Hc; lia|].
    unfold len_word. rewrite length_firstn, Hlen. f_equal. lia.
Qed.


Lemma bv_and_255_small : forall code, (0 <= code < 256)%Z ->
  bv_and (Z_to_bv 64 code) (Z_to_bv 64 255) = Z_to_bv 64 code.
Proof.
  intros code Hc. apply bv_eq. rewrite bv_and_unsigned, !u64_lit by lia.
  change 255%Z with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Lemma rz_exit_lit : forall segs regs pc mem rom model code,
  m_halted model = None -> is_exit_no (getr regs 17) ->
  getr regs 10 = Z_to_bv 64 code -> (0 <= code < 256)%Z ->
  realizes segs (mkCfg (epend regs pc mem rom (getr regs 17)) model)
           (t_exit (Z_to_bv 64 code) (m_fs model)).
Proof.
  intros segs regs pc mem rom model code Hh Hx8 Ha0 Hc.
  rewrite <- (bv_and_255_small code Hc), <- Ha0, <- (ms_gpr_epend0 regs pc mem rom (getr regs 17)).
  eapply rz_exit; [exact Hh | reflexivity | exact Hx8].
Qed.
End AgentNodes.

Module Gap04.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mprotect.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mmap
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mprotect.
Import MmapComplete.
Unset Lia Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition alloc_top_min : Z := 0x7fff7f800000.
Lemma alloc_top_min_eq : alloc_top_min = sp_window_lo - stack_max_size.
Proof. reflexivity. Qed.
Lemma alloc_top_ge_min : forall h, sp_window_lo <= bv_unsigned (vm_init_sp h) -> alloc_top_min <= alloc_top h.
Proof. intros h H. unfold alloc_top, alloc_top_min, stack_max_size, sp_window_lo in *. lia. Qed.
Lemma alloc_top_lt_2_64 : forall h, alloc_top h < 2 ^ 64.
Proof. intros h. pose proof (alloc_top_lt h). unfold two_pow_64 in *. lia. Qed.

Corollary mmap_reserve_not_refusable : forall m nZ (a : word),
  0 <= nZ ->
  bv_unsigned a mod page_size = 0 -> 0 < bv_unsigned a ->
  bv_unsigned a + nZ <= alloc_top (m_vmmaps m) ->
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 nZ) = true ->
  mmap_reserve_refusable m nZ = false.
Proof.
  intros m nZ a HnZ Hal Hpos Hce Hfree. unfold mmap_reserve_refusable.
  rewrite (vm_gap_available_complete (m_vmmaps m) nZ a HnZ Hal Hpos Hce Hfree). reflexivity.
Qed.

Corollary mmap_grant_not_refusable : forall flags m nZ (a : word),
  0 <= nZ ->
  bv_unsigned a mod page_size = 0 -> 0 < bv_unsigned a ->
  bv_unsigned a + nZ <= alloc_top (m_vmmaps m) ->
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 nZ) = true ->
  mmap_noreserve_backed_ok flags m nZ = true ->
  mmap_grant_refusable flags m nZ = false.
Proof.
  intros flags m nZ a HnZ Hal Hpos Hce Hfree Hbud. unfold mmap_grant_refusable.
  rewrite (vm_gap_available_complete (m_vmmaps m) nZ a HnZ Hal Hpos Hce Hfree), Hbud. reflexivity.
Qed.

Lemma mmap_fixed_fresh_not_refusable : forall flags m nZ,
  mmap_noreserve_backed_ok flags m nZ = true -> mmap_fixed_fresh_refusable flags m nZ = false.
Proof. intros flags m nZ H. unfold mmap_fixed_fresh_refusable. rewrite H. reflexivity. Qed.

Lemma mmap_fixed_commit_not_refusable : forall flags m addr n,
  mmap_fixed_rw_budget_ok flags m addr n = true -> mmap_fixed_commit_refusable flags m addr n = false.
Proof. intros flags m addr n H. unfold mmap_fixed_commit_refusable. rewrite H. reflexivity. Qed.

Lemma mprotect_not_refusable : forall m addr n,
  mprotect_budget_ok m addr n = true -> mprotect_refusable m addr n = false.
Proof. intros m addr n H. unfold mprotect_refusable. rewrite H. reflexivity. Qed.

Lemma mmap_errnos_when_false : mmap_errnos_when false = [].
Proof. reflexivity. Qed.

Lemma mprotect_errnos_when_false : mprotect_errnos_when false = [].
Proof. reflexivity. Qed.

Lemma mmap_destructive_errnos_nil : mmap_destructive_errnos = [].
Proof. reflexivity. Qed.

Lemma errno_from_nil_in : forall e, ~ In e (mmap_errnos_when false).
Proof. intros e H. exact H. Qed.

Lemma mmap_errnos_when_incl : forall b e, In e (mmap_errnos_when b) -> In e mmap_errnos.
Proof. intros [|] e H; [exact H | destruct H]. Qed.

Lemma mprotect_errnos_when_incl : forall b e, In e (mprotect_errnos_when b) -> In e mprotect_errnos.
Proof. intros [|] e H; [exact H | destruct H]. Qed.
End Gap04.

Module SpecConsts.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Uaccess.
Unset Lia Cache.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma rw_bytes_max_ge17 : (131072 <= rw_bytes_max)%Z.
Proof. unfold rw_bytes_max. lia. Qed.

Lemma rw_bytes_max_nonneg : (0 <= rw_bytes_max)%Z.
Proof. pose proof rw_bytes_max_ge17. lia. Qed.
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
Import AsanCeil.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mmap
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mprotect.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec
  AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StreamExec
  AsanTraceLemmas_MmapAndAllocation.MmapSim
  AsanTraceLemmas_MmapAndAllocation.AllocSim
  AsanTraceLemmasAndStartupSteps.FileSim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndStartupSteps.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib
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
Definition t_alt3 (A B C : TSet) : TSet := t_alt2 A (t_alt2 B C).

Lemma t_alt2_idem : forall A, t_eq (t_alt2 A A) A.
Proof. intros A tr. unfold t_alt2. tauto. Qed.

Lemma t_alt3_idem : forall A, t_eq (t_alt3 A A A) A.
Proof. intros A tr. unfold t_alt3, t_alt2. tauto. Qed.


Lemma with_fds_halted' : forall fds m, m_halted (with_fds fds m) = m_halted m.
Proof. intros fds m. reflexivity. Qed.

Lemma with_fds_lazy : forall fds m, m_vm_lazy (with_fds fds m) = m_vm_lazy m.
Proof. intros fds m. reflexivity. Qed.

Lemma with_tid_halted : forall t m, m_halted (with_tid t m) = m_halted m.
Proof. intros t m. reflexivity. Qed.

Lemma with_tid_lazy : forall t m, m_vm_lazy (with_tid t m) = m_vm_lazy m.
Proof. intros t m. reflexivity. Qed.

Lemma with_vmmaps_lazy' : forall h m, m_vm_lazy (with_vmmaps h m) = m_vm_lazy m.
Proof. intros h m. reflexivity. Qed.

Lemma with_vmmaps_eta : forall m,
  with_vmmaps (m_vmmaps m) m = m.
Proof. intros m. destruct m as [? [? ? ?] ? ? ? ?]; reflexivity. Qed.

Lemma vmmaps_eta : forall h,
  mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h) (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h) = h.
Proof. intros h. destruct h; reflexivity. Qed.

Lemma Z_to_bv_u_eq' : forall (a : word) (z : Z), z = bv_unsigned a -> Z_to_bv 64 z = a.
Proof. intros a z ->. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma vm_forget_range_id : forall lo hi m,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  vm_forget_range lo hi m = m.
Proof.
  intros lo hi m Hl Hm. unfold vm_forget_range, with_vm_backing.
  rewrite Hl, Hm. cbn [maps_subtract List.filter].
  destruct m as [? [? l mt] ? ? ? ?]. cbn in Hl, Hm. subst. reflexivity.
Qed.

Lemma vm_forget_range_lazy_nil : forall lo hi m,
  m_vm_lazy m = [] -> m_vm_lazy (vm_forget_range lo hi m) = [].
Proof.
  intros lo hi m Hl. unfold vm_forget_range, with_vm_backing. cbn [m_vm_lazy]. rewrite Hl. reflexivity.
Qed.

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

Lemma rz_alt3 : forall c (nx : three -> config) (A B C : TSet),
  node_ok segs c three (fun _ => []) nx ->
  realizes segs (nx T1) A -> realizes segs (nx T2) B -> realizes segs (nx T3) C ->
  realizes segs c (t_alt3 A B C).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c nx A B C Hnode HA HB HC.
  apply (rz_conseq segs c (t_alt (fun i => match i with T1 => A | T2 => B | T3 => C end))).
  - apply (rz_cases segs c three nx _ T1 Hnode). intros [| |]; assumption.
  - intros tr. unfold t_alt3, t_alt2, t_alt. split.
    + intros [[| |] H]; tauto.
    + intros [H | [H | H]]; [exists T1 | exists T2 | exists T3]; exact H.
Qed.

Lemma node_of_iff : forall c (I : Type) (evs : I -> list event) (nx : I -> config),
  (forall i, sstep_cfg segs alloc_forced_cfg c (evs i) (SNext (nx i))) ->
  (forall e st, sstep_cfg segs alloc_forced_cfg c e st -> exists i, e = evs i /\ st = SNext (nx i)) ->
  node_ok segs c I evs nx.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros; split; assumption. Qed.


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

Lemma adv_write1_epend : forall regs pc mem rom x8 r buf data,
  advance_past_svc (apply_effect (epend regs pc mem rom x8) (mkEffect r [(buf, data)] []))
  = mkst (regupd regs 10 r) (v_addi pc 4) (wbytes mem buf data) rom.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold epend. rewrite adv_apply_write, write_to_mem_wbytes.
  reflexivity. Qed.







Lemma munmap_model_simple : forall (a n : word) m,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  munmap_model a n m = with_vmmaps (mmap_fixed_destroyed_next (m_vmmaps m) a n) m.
Proof using . ltac2:(PinC.pin_clear []).
  intros a n m Hl Hm. unfold munmap_model, with_mmap_destroyed.
  apply vm_forget_range_id; [rewrite with_vmmaps_lazy'; exact Hl | exact Hm].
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

Lemma grant_ok_na_pin_unpack : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z ->
  grant_ok_na_pin hint m a n = true ->
  (bv_unsigned a mod page_size = 0)%Z /\ (0 < bv_unsigned a)%Z
  /\ (bv_unsigned a + n <= alloc_top (m_vmmaps m))%Z
  /\ region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n) = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n Hn Hnal H.
  exact (linux_place_is_admissible _ _ _ _ _ Hn Hnal H).
Qed.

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

Lemma grant_ok_na_pin_of_grant_ok : forall hint m a n,
  grant_ok hint m a n = true -> grant_ok_na_pin hint m a n = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n H. unfold grant_ok_na_pin.
  exact (grant_ok_place _ _ _ _ H).
Qed.

Lemma grant_ok_na_pin_of_gate : forall hint m a n,
  grant_ok_na hint m a n = true -> grant_ok_na_pin hint m a n = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n H. unfold grant_ok_na in H. unfold grant_ok_na_pin.
  rewrite !andb_true_iff in H. tauto.
Qed.

Lemma grant_ok_na_place : forall hint m a n,
  grant_ok_na hint m a n = true ->
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n H. unfold grant_ok_na in H.
  rewrite !andb_true_iff in H. tauto.
Qed.

Lemma grant_na_pin_not_errno : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z -> grant_ok_na_pin hint m a n = true ->
  errno_ret_in mmap_errnos a = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n Hn Hnal Hg.
  destruct (grant_ok_na_pin_unpack _ _ _ _ Hn Hnal Hg) as (_ & _ & Htop & _).
  apply errno_ret_in_below; [reflexivity|]. alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

(* two lemmas on grant_ok_na: it follows from grant_ok, for a positive length that is a multiple of the page size (as in
   grant_ok_na_of_pin); and its parts *)
Lemma grant_ok_grant_ok_na : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z ->
  grant_ok hint m a n = true -> grant_ok_na hint m a n = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros hint m a n Hn Hnal H.
  apply (grant_ok_na_of_pin hint m a n Hn Hnal). exact (grant_ok_na_pin_of_grant_ok _ _ _ _ H).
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

Definition mmap_noaccess_args_ok (ms : machine_state) : Prop :=
  ms_gpr ms 1 <> Z_to_bv 64 0 /\ ms_gpr ms 2 = Z_to_bv 64 0
  /\ ms_gpr ms 3 = Z_to_bv 64 34 /\ ms_gpr ms 4 = Z_to_bv 64 (-1)
  /\ ms_gpr ms 5 = Z_to_bv 64 0.

Lemma mmap_noaccess_check : forall ms x8 model eff,
  bv_unsigned x8 = 222%Z -> mmap_noaccess_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  check_syscall (sys_input segs ms x8) eff model
  = let n := page_round_up_Z (bv_unsigned (ms_gpr ms 1)) in
    match eff with
    | mkEffectU r [] [] us [] [] =>
        if errno_ret_in mmap_errnos r
        then match us with [] => CheckOk model [] | _ => CheckReject end
        else if grant_ok_na_pin (ms_gpr ms 0) model r n && listNN_eqb us [(r, Z_to_bv 64 n)]
             then CheckOk (noaccess_model r (Z_to_bv 64 n) model) []
             else CheckReject
    | _ => CheckReject
    end.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms x8 model eff Hno (H1 & H2 & H3 & H4 & H5) Hdecl.
  rewrite (mmap_check ms x8 model eff Hno). unfold check_mmap.
  assert (E1 : w_is0 (ms_gpr ms 1) = false) by (unfold w_is0; apply bv_eqb_neq; exact H1).
  rewrite E1, H2, H3, H5.
  replace (mmap_off_aligned_b (Z_to_bv 64 0)) with true by (vm_compute; reflexivity).
  replace (mmap_anon_b (Z_to_bv 64 34)) with true by (vm_compute; reflexivity).
  replace (mmap_modeled_b (Z_to_bv 64 0) (Z_to_bv 64 34) (Z_to_bv 64 0)) with false
    by (vm_compute; reflexivity).
  replace (mmap_noaccess_b (Z_to_bv 64 0) (Z_to_bv 64 34) (Z_to_bv 64 0)) with true
    by (vm_compute; reflexivity).
  cbn [negb]. cbv beta iota zeta.
  rewrite Hdecl.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity]. destruct zs; [|reflexivity].
  destruct cs; [|destruct us; reflexivity]. destruct ci; [|destruct us; reflexivity].
  destruct (errno_ret_in mmap_errnos r); [reflexivity|].
  unfold grant_ok_na, noaccess_model, with_mmap_backing.
  replace (mmap_noreserve_b (Z_to_bv 64 34)) with false by (vm_compute; reflexivity).
  reflexivity.
Qed.

Lemma grant_na_not_errno : forall b hint model a n,
  (0 <= n)%Z -> grant_ok_na hint model a n = true -> errno_ret_in (mmap_errnos_when b) a = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros b hint model a n Hn Hg. unfold grant_ok_na in Hg.
  apply andb_true_iff in Hg as [Hg _]. apply andb_true_iff in Hg as [Hg _].
  apply andb_true_iff in Hg as [Hg Htop]. apply Z.leb_le in Htop.
  apply errno_ret_in_below; [destruct b; reflexivity|]. alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.



Definition mprotect_model (addr n : word) (m : Model) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
                 (maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                 (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m.

Lemma mprotect_model_next_eq : forall m addr n, mprotect_model_next m addr n = mprotect_model addr n m.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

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

Lemma ENOMEM_in_mprotect_errnos : In ENOMEM mprotect_errnos.
Proof using . ltac2:(PinC.pin_clear []). left. reflexivity. Qed.




Definition fixed_noaccess_model (addr n : word) (m : Model) : Model :=
  vm_forget_range (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)
    (with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
                   ((addr, n) :: maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m).

Definition fixed_destroyed_model (addr n : word) (m : Model) : Model :=
  vm_forget_range (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)
    (with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m))
                   (maps_subtract (vm_maps (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m).

Lemma fixed_noaccess_model_simple : forall addr n m,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  fixed_noaccess_model addr n m
  = with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
                   ((addr, n) :: maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold fixed_noaccess_model. apply vm_forget_range_id; [rewrite
  with_vmmaps_lazy'|]; assumption. Qed.

Lemma fixed_destroyed_model_simple : forall addr n m,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  fixed_destroyed_model addr n m
  = with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m))
                   (maps_subtract (vm_maps (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m))
                 (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m))) m.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold fixed_destroyed_model. apply vm_forget_range_id; [rewrite
  with_vmmaps_lazy'|]; assumption. Qed.

Definition mmap_fixed_args_ok (ms : machine_state) : Prop :=
  ms_gpr ms 1 <> Z_to_bv 64 0 /\ ms_gpr ms 2 = Z_to_bv 64 0
  /\ ms_gpr ms 3 = Z_to_bv 64 50 /\ ms_gpr ms 4 = Z_to_bv 64 (-1)
  /\ ms_gpr ms 5 = Z_to_bv 64 0.




Lemma check_syscall_96 : forall ms x8 eff m,
  bv_unsigned x8 = 96%Z ->
  check_syscall (sys_input segs ms x8) eff m = check_set_tid_address eff m.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros ms x8 eff m Hno. unfold check_syscall. rewrite in_sysno_si,
  Hno. reflexivity. Qed.

Definition tid_I : Type := { t : word | (0 < bv_unsigned t < PID_MAX_ENVELOPE)%Z }.

Lemma one_tid_ok : (0 < bv_unsigned (Z_to_bv 64 1) < PID_MAX_ENVELOPE)%Z.
Proof using . ltac2:(PinC.pin_clear []). unfold PID_MAX_ENVELOPE. rewrite u64_lit by lia. lia. Qed.

Lemma node_set_tid : forall ms model x8,
  m_halted model = None -> m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 -> bv_unsigned x8 = 96%Z ->
  m_tid model = None ->
  node_ok segs (mkCfg ms model) tid_I (fun _ => [])
    (fun i => mkCfg (advance_past_svc (set_gpr0 ms (proj1_sig i))) (with_tid (proj1_sig i) model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 Hh Hlazy Hsvc Hno Htid.
  assert (Hchk : forall eff, check_syscall (sys_input segs ms x8) eff model =
     match eff with
     | mkEffectU ret [] [] [] [] [] =>
         if (0 <? bv_unsigned ret)%Z && (bv_unsigned ret <? PID_MAX_ENVELOPE)%Z
         then CheckOk (with_tid ret model) [] else CheckReject
     | _ => CheckReject end).
  { intros eff. rewrite (check_syscall_96 ms x8 eff model Hno). unfold check_set_tid_address. rewrite Htid. reflexivity. }
  pose (effs := fun i : tid_I => mkEffectU (proj1_sig i) [] [] [] [] []).
  assert (Enx : forall i : tid_I,
    mkCfg (advance_past_svc (set_gpr0 ms (proj1_sig i))) (with_tid (proj1_sig i) model)
    = mkCfg (advance_past_svc (apply_effect ms (effs i))) (with_tid (proj1_sig i) model)).
  { intros [t Ht]. cbn [proj1_sig effs]. rewrite <- (apply_effect_no_write ms t). reflexivity. }
  split.
  - intros i. rewrite Enx. apply (sstep_of_check segs ms model x8); [no_spurious_tac | exact Hh | exact Hsvc | | rewrite with_tid_halted; exact Hh | rewrite with_tid_lazy; exact Hlazy].
    destruct i as [t [Ht1 Ht2]]. subst effs. cbn [proj1_sig]. rewrite Hchk.
    rewrite (proj2 (Z.ltb_lt _ _) Ht1), (proj2 (Z.ltb_lt _ _) Ht2). reflexivity.
  - assert (Hinv : forall eff m' ev, check_syscall (sys_input segs ms x8) eff model = CheckOk m' ev ->
              exists i : tid_I, eff = effs i /\ m' = with_tid (proj1_sig i) model /\ ev = []).
    { intros [ret ws zs us cs ci] m' ev Hc. rewrite Hchk in Hc.
      destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate].
      destruct cs; [|discriminate]. destruct ci; [|discriminate].
      destruct ((0 <? bv_unsigned ret)%Z && (bv_unsigned ret <? PID_MAX_ENVELOPE)%Z) eqn:Eb; [|discriminate].
      apply andb_true_iff in Eb as [E1 E2]. apply Z.ltb_lt in E1. apply Z.ltb_lt in E2.
      injection Hc as <- <-. exists (exist _ ret (conj E1 E2)). repeat split; reflexivity. }
    intros e st Hss.
    destruct (sstep_svc_inv segs ms model x8 e st Hsvc (sstep_cfg_sub _ _ _ _ _ Hss))
      as [(eff & model' & ev & Hc & [(m'' & Hh2 & -> & Hmat & ->) | [(Hh2 & -> & Hmat & ->) | (code & Hh2 & -> & ->)]])
         | (eff & Hc & -> & ->)].
    + destruct (Hinv _ _ _ Hc) as (i & -> & -> & ->).
      rewrite (materialize_model_accesses_no_lazy _ _ (eq_trans (with_tid_lazy _ model) Hlazy)) in Hmat.
      injection Hmat as <-. exists i. rewrite Enx. split; reflexivity.
    + destruct (Hinv _ _ _ Hc) as (i & -> & -> & ->).
      rewrite (materialize_model_accesses_no_lazy _ _ (eq_trans (with_tid_lazy _ model) Hlazy)) in Hmat. discriminate.
    + destruct (Hinv _ _ _ Hc) as (i & -> & -> & ->). rewrite with_tid_halted in Hh2. congruence.
    + exfalso. rewrite Hchk in Hc. destruct eff as [ret ws zs us cs ci].
      destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate].
      destruct cs; [|discriminate]. destruct ci; [|discriminate].
      destruct ((0 <? bv_unsigned ret)%Z && (bv_unsigned ret <? PID_MAX_ENVELOPE)%Z); discriminate.
Qed.



Lemma rz_exit_at : forall regs (pc : word) mem rom model w code,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None -> m_vm_lazy model = [] ->
  (getr regs 17 = Z_to_bv 64 94 \/ getr regs 17 = Z_to_bv 64 93) ->
  getr regs 10 = code ->
  realizes segs (mkCfg (mkst regs pc mem rom) model)
           (t_exit (bv_and code (Z_to_bv 64 255)) (m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros regs pc mem rom model w code HF HE Hh Hlazy H17 H10.
  eapply rz_sys; [exact Hh | exact Hlazy | exact HF | exact HE |].
  rewrite <- H10, <- (ms_gpr_epend0 regs pc mem rom (getr regs 17)).
  eapply rz_exit; [exact Hh | reflexivity |].
  destruct H17 as [H|H]; [right|left]; rewrite H; reflexivity.
Qed.

Lemma rz_exit_at_lit : forall regs (pc : word) mem rom model w (code : Z),
  fetch_word segs pc = Some w -> is_ecall w = true ->
  m_halted model = None -> m_vm_lazy model = [] ->
  (getr regs 17 = Z_to_bv 64 94 \/ getr regs 17 = Z_to_bv 64 93) ->
  getr regs 10 = Z_to_bv 64 code -> (0 <= code < 256)%Z ->
  realizes segs (mkCfg (mkst regs pc mem rom) model) (t_exit (Z_to_bv 64 code) (m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros regs pc mem rom model w code HF HE Hh Hlazy H17 H10 Hc.
  rewrite <- (bv_and_255_small code Hc). eapply rz_exit_at; eassumption.
Qed.


Lemma vm_backing_used_simple : forall m,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  vm_backing_used m = vm_backed_bytes (m_vmmaps m).
Proof using . ltac2:(PinC.pin_clear []).
  intros m Hl Hm. unfold vm_backing_used. rewrite Hl, Hm. cbn [maps_subtract_all length Z.of_nat Z.mul]. unfold vm_backed_bytes. lia.
Qed.

Lemma vm_backed_bytes_no_noaccess : forall h,
  vm_noaccess h = [] -> vm_backed_bytes h = vm_live_bytes h.
Proof using . ltac2:(PinC.pin_clear []). intros h H. unfold vm_backed_bytes, vm_backed_maps. rewrite H. reflexivity.
  Qed.

Lemma brk_grow_ok_aligned_intro : forall m d,
  let h := m_vmmaps m in
  let b := vm_brk h in
  (bv_unsigned b mod page_size = 0)%Z -> (d mod page_size = 0)%Z -> (0 < d)%Z ->
  (0 < bv_unsigned b)%Z ->
  (bv_unsigned b + d <= alloc_top h)%Z ->
  region_free (vm_reserved h ++ vm_maps h) b (Z_to_bv 64 (d + page_size)) = true ->
  (vm_backing_used m + d <= vm_limit h)%Z ->
  LinuxProcessSem.Sys.Mm.Mmap.brk_grow_ok m (Z_to_bv 64 (bv_unsigned b + d)) (Z_to_bv 64 (bv_unsigned b + d)) = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros m d h b Hbal Hdal Hd Hb0 Hce Hrf Hlive.
  pose proof (u64_range b) as Hbr. pose proof (alloc_top_lt_2_64 h) as Htop.
  assert (Hureq : bv_unsigned (Z_to_bv 64 (bv_unsigned b + d)) = (bv_unsigned b + d)%Z) by (apply u64_lit; lia).
  unfold LinuxProcessSem.Sys.Mm.Mmap.brk_grow_ok, LinuxProcessSem.Sys.Mm.Mmap.brk_budget_ok,
    LinuxProcessSem.Sys.Mm.Mmap.brk_grow_bytes.
  fold h. fold b. rewrite Hureq.
  rewrite (proj2 (Z.ltb_lt 0 _) Hb0), (proj2 (Z.ltb_lt (bv_unsigned b) _)) by lia. cbn [andb].
  rewrite (page_round_up_Z_aligned (bv_unsigned b)) by (first [lia | exact Hbal]).
  rewrite (page_round_up_Z_aligned (bv_unsigned b + d))
    by (first [lia | rewrite Z.add_mod, Hbal, Hdal by (unfold page_size; lia); reflexivity]).
  rewrite (proj2 (Z.ltb_lt _ _)) by lia.
  rewrite (proj2 (Z.leb_le _ _)) by lia.
  replace (Z_to_bv 64 (bv_unsigned b)) with b by (symmetry; apply Z_to_bv_u_eq'; reflexivity).
  replace (bv_unsigned b + d + page_size - bv_unsigned b)%Z with (d + page_size)%Z by lia. rewrite Hrf.
  replace (Z.max 0 (bv_unsigned b + d - bv_unsigned b))%Z with d by lia.
  rewrite (proj2 (Z.leb_le _ _) Hlive). reflexivity.
Qed.

End WithSegs.

Local Open Scope Z_scope.



Lemma u64_roundtrip : forall (x : word), Z_to_bv 64 (bv_unsigned x) = x.
Proof. intros x. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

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

Lemma map_has_head : forall (a n : word) l, map_has ((a, n) :: l) a n = true.
Proof. intros. unfold map_has. cbn [existsb fst snd]. rewrite !bv_eqb_refl. reflexivity. Qed.

Lemma map_has_cons : forall p (a n : word) l, map_has l a n = true -> map_has (p :: l) a n = true.
Proof. intros p a n l H. unfold map_has in *. cbn [existsb]. rewrite H. apply orb_true_r. Qed.

Lemma map_contains_head : forall (a sz lo n : word) l,
  bv_unsigned a <= bv_unsigned lo ->
  bv_unsigned lo + bv_unsigned n <= bv_unsigned a + bv_unsigned sz ->
  map_contains ((a, sz) :: l) lo n = true.
Proof.
  intros a sz lo n l H1 H2. unfold map_contains. cbn [existsb fst snd].
  rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.leb_le _ _) H2). reflexivity.
Qed.

Lemma map_contains_cons : forall p (lo n : word) l,
  map_contains l lo n = true -> map_contains (p :: l) lo n = true.
Proof. intros p lo n l H. unfold map_contains in *. cbn [existsb]. rewrite H. apply orb_true_r. Qed.

Lemma map_remove_nil : forall (a : word), map_remove [] a = [].
Proof. reflexivity. Qed.

Lemma map_remove_head : forall (a n : word) l, map_remove ((a, n) :: l) a = map_remove l a.
Proof. intros. unfold map_remove. cbn [List.filter fst]. rewrite bv_eqb_refl. reflexivity. Qed.

Lemma map_remove_skip : forall (b s a : word) l,
  b <> a -> map_remove ((b, s) :: l) a = (b, s) :: map_remove l a.
Proof. intros b s a l H. unfold map_remove. cbn [List.filter fst]. rewrite (bv_eqb_neq _ _ H). reflexivity. Qed.

Lemma map_remove_notin : forall l (a : word),
  (forall b s, In (b, s) l -> b <> a) -> map_remove l a = l.
Proof.
  induction l as [|[b s] l IH]; intros a H; [reflexivity|].
  rewrite map_remove_skip by (apply (H b s); left; reflexivity).
  rewrite IH by (intros b' s' Hin; apply (H b' s'); right; exact Hin). reflexivity.
Qed.

Lemma disjoint_base_ne : forall (lo n b s : word),
  0 < bv_unsigned n -> 0 < bv_unsigned s ->
  (bv_unsigned lo + bv_unsigned n <= bv_unsigned b \/ bv_unsigned b + bv_unsigned s <= bv_unsigned lo) ->
  b <> lo.
Proof. intros lo n b s Hn Hs Hd ->. lia. Qed.

Lemma live_bytes_cons : forall (a n : word) l, live_bytes ((a, n) :: l) = bv_unsigned n + live_bytes l.
Proof. reflexivity. Qed.

Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a n] l1 IH]; intros l2; [reflexivity|]. cbn [live_bytes app]. rewrite IH. lia. Qed.

Lemma live_bytes_nonneg : forall l, 0 <= live_bytes l.
Proof. induction l as [|[a n] l IH]; [cbn; lia|]. cbn [live_bytes]. pose proof (u64_range n). lia. Qed.

Lemma live_bytes_map_remove_le : forall l (a : word), live_bytes (map_remove l a) <= live_bytes l.
Proof.
  induction l as [|[b s] l IH]; intros a; [cbn; lia|].
  unfold map_remove. cbn [List.filter fst]. destruct (negb (bv_eqb b a)); cbn [live_bytes];
    fold (map_remove l a); pose proof (IH a); pose proof (u64_range s); lia.
Qed.

Lemma maps_subtract_nil : forall (lo hi : Z), maps_subtract [] lo hi = [].
Proof. reflexivity. Qed.

Lemma maps_subtract_cons : forall (a sz : word) (lo hi : Z) l,
  maps_subtract ((a, sz) :: l) lo hi = iv_subtract a sz lo hi ++ maps_subtract l lo hi.
Proof. reflexivity. Qed.

Lemma maps_subtract_app : forall l1 l2 (lo hi : Z),
  maps_subtract (l1 ++ l2) lo hi = maps_subtract l1 lo hi ++ maps_subtract l2 lo hi.
Proof.
  induction l1 as [|[a sz] l1 IH]; intros l2 lo hi; [reflexivity|].
  cbn [maps_subtract app]. rewrite IH, app_assoc. reflexivity.
Qed.

Lemma iv_subtract_covered : forall (a sz : word) (lo hi : Z),
  lo <= bv_unsigned a -> bv_unsigned a + bv_unsigned sz <= hi ->
  iv_subtract a sz lo hi = [].
Proof.
  intros a sz lo hi H1 H2. unfold iv_subtract.
  rewrite (proj2 (Z.ltb_ge _ _) H1), (proj2 (Z.ltb_ge _ _) H2). reflexivity.
Qed.

Lemma iv_subtract_self : forall (a sz : word),
  iv_subtract a sz (bv_unsigned a) (bv_unsigned a + bv_unsigned sz) = [].
Proof. intros a sz. apply iv_subtract_covered; lia. Qed.

Lemma iv_subtract_disjoint : forall (a sz : word) (lo hi : Z),
  0 < bv_unsigned sz -> lo <= hi ->
  (hi <= bv_unsigned a \/ bv_unsigned a + bv_unsigned sz <= lo) ->
  iv_subtract a sz lo hi = [(a, sz)].
Proof.
  intros a sz lo hi Hsz Hlh Hd. unfold iv_subtract.
  destruct Hd as [Hd | Hd].
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned a) lo)) by lia.
    rewrite (proj2 (Z.ltb_lt _ _)) by lia. cbn [app].
    rewrite Z.max_l by lia. rewrite u64_roundtrip.
    replace (bv_unsigned a + bv_unsigned sz - bv_unsigned a) with (bv_unsigned sz) by lia.
    rewrite u64_roundtrip. reflexivity.
  - rewrite (proj2 (Z.ltb_lt (bv_unsigned a) lo)) by lia.
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. cbn [app].
    rewrite Z.min_l by lia. rewrite u64_roundtrip. reflexivity.
Qed.

Lemma iv_subtract_suffix : forall (a sz : word) (lo hi : Z),
  bv_unsigned a < lo -> lo <= bv_unsigned a + bv_unsigned sz ->
  bv_unsigned a + bv_unsigned sz <= hi ->
  iv_subtract a sz lo hi = [(a, Z_to_bv 64 (lo - bv_unsigned a))].
Proof.
  intros a sz lo hi H1 H2 H3. unfold iv_subtract.
  rewrite (proj2 (Z.ltb_lt _ _) H1), (proj2 (Z.ltb_ge _ _) H3). cbn [app].
  rewrite Z.min_r by lia. reflexivity.
Qed.

Lemma iv_subtract_prefix : forall (a sz : word) (lo hi : Z),
  lo <= bv_unsigned a -> bv_unsigned a <= hi ->
  hi < bv_unsigned a + bv_unsigned sz ->
  iv_subtract a sz lo hi = [(Z_to_bv 64 hi, Z_to_bv 64 (bv_unsigned a + bv_unsigned sz - hi))].
Proof.
  intros a sz lo hi H1 H2 H3. unfold iv_subtract.
  rewrite (proj2 (Z.ltb_ge _ _) H1), (proj2 (Z.ltb_lt _ _) H3). cbn [app].
  rewrite Z.max_r by lia. reflexivity.
Qed.

Lemma iv_subtract_sizes : forall (a sz : word) (lo hi : Z) N,
  0 <= lo -> hi < 2 ^ 64 ->
  bv_unsigned sz <= N ->
  Forall (fun p => bv_unsigned (snd p) <= N) (iv_subtract a sz lo hi).
Proof.
  intros a sz lo hi N Hlo Hhi Hs. pose proof (u64_range a). pose proof (u64_range sz).
  unfold iv_subtract. apply Forall_app. split.
  - destruct (bv_unsigned a <? lo) eqn:E; [|constructor].
    apply Z.ltb_lt in E. constructor; [|constructor]. cbn [snd].
    rewrite u64_lit by lia. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:E; [|constructor].
    apply Z.ltb_lt in E. constructor; [|constructor]. cbn [snd].
    rewrite u64_lit by lia. lia.
Qed.

Lemma maps_subtract_sizes : forall l (lo hi : Z) N,
  0 <= lo -> hi < 2 ^ 64 ->
  Forall (fun p => bv_unsigned (snd p) <= N) l ->
  Forall (fun p => bv_unsigned (snd p) <= N) (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi N Hlo Hhi H; [constructor|].
  inversion H as [|p l' Hp Hl]; subst. cbn [maps_subtract]. apply Forall_app. split.
  - apply iv_subtract_sizes; assumption.
  - apply IH; assumption.
Qed.

Lemma map_remove_sizes : forall l (a : word) N,
  Forall (fun p => bv_unsigned (snd p) <= N) l ->
  Forall (fun p => bv_unsigned (snd p) <= N) (map_remove l a).
Proof.
  intros l a N H. unfold map_remove. apply List.incl_Forall with (l1 := l); [|exact H].
  apply List.incl_filter.
Qed.

Lemma maps_subtract_length : forall l (lo hi : Z),
  (length (maps_subtract l lo hi) <= 2 * length l)%nat.
Proof.
  induction l as [|[a sz] l IH]; intros lo hi; [cbn; lia|].
  cbn [maps_subtract]. rewrite length_app. cbn [length].
  assert (length (iv_subtract a sz lo hi) <= 2)%nat.
  { unfold iv_subtract. rewrite length_app.
    destruct (_ <? _); destruct (_ <? _); cbn; lia. }
  specialize (IH lo hi). lia.
Qed.

Lemma map_remove_length : forall l (a : word), (length (map_remove l a) <= length l)%nat.
Proof.
  induction l as [|[b s] l IH]; intros a; [cbn; lia|].
  unfold map_remove. cbn [List.filter fst]. destruct (negb (bv_eqb b a)); cbn [length];
    fold (map_remove l a); specialize (IH a); lia.
Qed.

Lemma live_bytes_iv_subtract_le : forall (a sz : word) (lo hi : Z),
  lo <= hi ->
  live_bytes (iv_subtract a sz lo hi) <= bv_unsigned sz.
Proof.
  intros a sz lo hi Hlh. pose proof (u64_range a). pose proof (u64_range sz).
  unfold iv_subtract.
  destruct (bv_unsigned a <? lo) eqn:E1; destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:E2;
    cbn [app live_bytes];
    first [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1]; first [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2];
    rewrite ?u64_lit by lia; lia.
Qed.

Lemma live_bytes_maps_subtract_le : forall l (lo hi : Z),
  lo <= hi -> live_bytes (maps_subtract l lo hi) <= live_bytes l.
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hlh; [cbn; lia|].
  cbn [maps_subtract live_bytes]. rewrite live_bytes_app.
  pose proof (live_bytes_iv_subtract_le a sz lo hi Hlh). specialize (IH lo hi Hlh). lia.
Qed.

Lemma maps_subtract_all_nil : forall maps, maps_subtract_all maps [] = maps.
Proof. reflexivity. Qed.

Lemma maps_subtract_all_cons : forall maps (a n : word) cuts,
  maps_subtract_all maps ((a, n) :: cuts)
  = maps_subtract_all (maps_subtract maps (bv_unsigned a) (bv_unsigned a + bv_unsigned n)) cuts.
Proof. reflexivity. Qed.

Lemma live_bytes_maps_subtract_all_le : forall cuts maps,
  live_bytes (maps_subtract_all maps cuts) <= live_bytes maps.
Proof.
  induction cuts as [|[a n] cuts IH]; intros maps; [cbn; lia|].
  rewrite maps_subtract_all_cons. etransitivity; [apply IH|].
  apply live_bytes_maps_subtract_le. pose proof (u64_range n). lia.
Qed.

Lemma vm_backed_bytes_le_live : forall h, vm_backed_bytes h <= vm_live_bytes h.
Proof. intros h. unfold vm_backed_bytes, vm_backed_maps, vm_live_bytes. apply live_bytes_maps_subtract_all_le. Qed.

Lemma vm_backing_used_le_live : forall m,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  vm_backing_used m <= vm_live_bytes (m_vmmaps m).
Proof.
  intros m Hl Hm. rewrite (vm_backing_used_simple m Hl Hm). apply vm_backed_bytes_le_live.
Qed.

Lemma grant_budget_intro : forall m n,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  vm_live_bytes (m_vmmaps m) + n <= vm_limit (m_vmmaps m) ->
  vm_backing_used m + n <= vm_limit (m_vmmaps m).
Proof. intros m n Hl Hm H. pose proof (vm_backing_used_le_live m Hl Hm). lia. Qed.

Lemma mprotect_budget_ok_intro : forall m addr n,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  vm_live_bytes (m_vmmaps m) <= vm_limit (m_vmmaps m) ->
  mprotect_budget_ok m addr n = true.
Proof.
  intros m addr n Hl Hm Hlive. unfold mprotect_budget_ok, vm_backing_within_limit.
  rewrite mprotect_model_next_eq. apply Z.leb_le.
  etransitivity; [apply vm_backing_used_le_live; [unfold mprotect_model; rewrite with_vmmaps_lazy'; exact Hl | exact Hm]|].
  unfold mprotect_model. rewrite with_vmmaps_vm. cbn [vm_live_bytes vm_maps vm_limit]. exact Hlive.
Qed.

Lemma file_read_length_eq : forall data (off count : word),
  length (file_read data off count) = Nat.min (word_to_nat count) (length data - word_to_nat off).
Proof. intros. rewrite length_file_read. reflexivity. Qed.

Lemma file_read_length_le : forall data (off count : word),
  (length (file_read data off count) <= word_to_nat count)%nat
  /\ (length (file_read data off count) <= length data - word_to_nat off)%nat.
Proof. intros data off count. rewrite file_read_length_eq. split; lia. Qed.
End RefNodes.
