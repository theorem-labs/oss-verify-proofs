(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Nodes.v (lines 958-964, 993-1030,
   1036-1050, 2040-2099, 2103-2159, 2183-2205, 2306-2389) and
   projects/zlib/checksum_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Nodes.v (lines 587-598), both at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: the node relation with its memory arms unfiltered, its memory facts, and
   the node kit at the may-fail setting, with the proofs changed to match; the other lemmas are new; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear
   unused section variables on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Decode.v (lines 545-562, 575-632, 682-744,
   746-804, 875-972, 974-1025) at theorem-labs/oss-verify-proofs@07c9dc0b0c67: the decoding of the four memory nodes'
   answers over the may-fail node relation, each name with the suffix _mf; nstep_dec_munmap_mf also admits munmap's
   injected ENOMEM, with its proof changed to match; its comments reworded; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MSafe.v (lines 13-89, 93-208, 211) at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: the program logic over the may-fail node relation, each name with the
   suffix _mf; twf_mf_twf, mspec_mf_mspec, tpath_mf_of_tpath, leaves_mf_leaves and tsafe_mf_tsafe are new; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that
   clear unused section variables on 22 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 9
   comments are reworded in the modules MFNodes (1), MFDecode (8); a new comment says what the modules hold; the proofs
   are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/MFNodes.v,
   sha256 3c42dc2df446cccebb93fe8ced73d3d4b5e76e8894f7dd93848c04b7800d638c;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/MFDecode.v,
   sha256 69ef076276887931425a652ba690b8b4435532a21c00525e8dfde6d1f5868f2f;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/MFSafe.v,
   sha256 6c84c357572aac1793733c375c9668c49d7a6ecd0c9e4c4608f754c84c15bf0e. *)
(* 3 modules, each named after the file that it was; other files name them MayFailSetting.<module>. What they hold:
   - one step of the program model when memory calls may fail, what each answer of a memory call means there, and the
     program logic over these steps: MFNodes, MFDecode, MFSafe. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.Checks.ExecutableSpecs LinuxProcessSem.Checks.Progress LinuxProcessSem.Checks.Sys.DispatchCompute
  LinuxProcessSem.Checks.Placement.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Exec ITree ITreeFO Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Monad MSafe.

Module MFNodes.
(** * MFNodes: the node relation at the may-fail setting

    [nstep_mf] is [Lib/Nodes.nstep] with the four memory arms (brk, mmap,
    munmap, mprotect) unfiltered: every outcome the syscall spec admits. The
    other arms are [nstep]'s, by definition.

    - [nstep_mf_of_nstep]: [nstep] is a sub-relation, so every fact over
      [nstep_mf]'s answers holds over [nstep]'s.
    - [nstep_brk_iff_mf] .. [nstep_mprotect_iff_mf]: the memory arms read
      through their checkers, with no filter.
    - [nstep_mm_vm_only_mf], [minv_preserved_mf]: what a step changes.
    - [nodes_sound_mf]: the node relation is sound and complete for the
      step relation at [may_fail_cfg], where no refusal is spurious.

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs
  LinuxProcessSemantics.LinuxProcessSem.Checks.Progress.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Exec ITree ITreeFO
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import FOCore.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

(** ** The relation *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition nstep_mf (n : node) (mo : Model) (eff : resp) (mo' : Model) (evs : list event) : Prop :=
  match n with
  | NMmap _ _ _ flags =>
      evs = [] /\ mmap_noreserve_b (Z_to_bv 64 flags) = false /\
      match node_input n with
      | Some i => syscall_spec i mo (Ok eff mo' evs)
      | None => False
      end
  | NBrk _ | NMunmap _ _ | NMprotect _ _ _ =>
      evs = [] /\
      match node_input n with
      | Some i => syscall_spec i mo (Ok eff mo' evs)
      | None => False
      end
  | _ => nstep n mo eff mo' evs
  end.

Lemma nstep_mf_of_nstep : forall n mo eff mo' evs, nstep n mo eff mo' evs -> nstep_mf n mo eff mo' evs.
Proof.
  intros n mo eff mo' evs H. destruct n; try exact H; cbn [nstep nstep_mf node_input] in H |- *; tauto.
Qed.

(** ** The memory arms through their checkers *)

Lemma nstep_brk_iff_mf : forall req mo eff mo' evs,
  nstep_mf (NBrk req) mo eff mo' evs <-> check_brk (Z_to_bv 64 req) eff mo = CheckOk mo' evs.
Proof.
  intros. cbn [nstep_mf node_input]. rewrite <- check_syscall_ok_iff.
  dispatch_pure_fo 214.
  split; [tauto|]. intros H. split; [exact (proj2 (proj2 (check_brk_shape _ _ _ _ _ H)))| exact H].
Qed.

Lemma nstep_mmap_iff_mf : forall addr len prot flags mo eff mo' evs,
  nstep_mf (NMmap addr len prot flags) mo eff mo' evs <->
  (mmap_noreserve_b (Z_to_bv 64 flags) = false /\
   check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
             (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo = CheckOk mo' evs).
Proof.
  intros. cbn [nstep_mf node_input]. rewrite <- check_syscall_ok_iff.
  dispatch_pure_fo 222.
  split; [tauto|]. intros [Hnr H].
  split; [exact (proj2 (proj2 (check_mmap_shape _ _ _ _ _ _ _ _ _ _ Hnr H)))| auto].
Qed.

Lemma nstep_munmap_iff_mf : forall addr len mo eff mo' evs,
  nstep_mf (NMunmap addr len) mo eff mo' evs <->
  check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo = CheckOk mo' evs.
Proof.
  intros. cbn [nstep_mf node_input]. rewrite <- check_syscall_ok_iff.
  dispatch_pure_fo 215.
  split; [tauto|]. intros H. split; [exact (proj2 (proj2 (check_munmap_shape _ _ _ _ _ _ H)))| exact H].
Qed.

Lemma nstep_mprotect_iff_mf : forall addr len prot mo eff mo' evs,
  nstep_mf (NMprotect addr len prot) mo eff mo' evs <->
  check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo = CheckOk mo' evs.
Proof.
  intros. cbn [nstep_mf node_input]. rewrite <- check_syscall_ok_iff.
  dispatch_pure_fo 226.
  split; [tauto|]. intros H. split; [exact (proj2 (proj2 (check_mprotect_shape _ _ _ _ _ _ _ H)))| exact H].
Qed.

Lemma nstep_mm_vm_only_mf : forall n mo eff mo' evs,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ => True | _ => False end ->
  nstep_mf n mo eff mo' evs -> vm_only mo mo' /\ evs = [].
Proof.
  intros n mo eff mo' evs Hn H. destruct n; try contradiction.
  - apply -> nstep_brk_iff_mf in H. pose proof (check_brk_shape _ _ _ _ _ H); tauto.
  - apply -> nstep_mmap_iff_mf in H. destruct H as [Hnr H].
    pose proof (check_mmap_shape _ _ _ _ _ _ _ _ _ _ Hnr H); tauto.
  - apply -> nstep_munmap_iff_mf in H. pose proof (check_munmap_shape _ _ _ _ _ _ H); tauto.
  - apply -> nstep_mprotect_iff_mf in H. pose proof (check_mprotect_shape _ _ _ _ _ _ _ H); tauto.
Qed.

Lemma minv_preserved_mf : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> nstep_mf n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh H.
  assert (Hmm : match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ => True | _ => False end ->
                m_halted mo' = None /\ minv mo').
  { intros Hn. destruct (nstep_mm_vm_only_mf n mo eff mo' evs Hn H) as [Hv _].
    split; [rewrite (halted_vm_only _ _ Hv); exact Hh | eapply minv_vm_only; eassumption]. }
  destruct n; first [ exact (Hmm I) | exact (minv_preserved _ mo eff mo' evs Hminv Hh H) ].
Qed.

(** ** The node kit at [may_fail_cfg] *)

Section PerNode.
Variable segs : list Segment.

(** [Lib/Nodes.node_facts] over [nstep_mf]. *)
Definition node_facts_mf (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, check_syscall (sys_input segs ms x8) eff mo = CheckOk mo' evs -> nstep_mf n mo (rstrip eff) mo' evs) /\
  (forall eff mo' evs, nstep_mf n mo eff mo' evs ->
     exists effk, check_syscall (sys_input segs ms x8) effk mo = CheckOk mo' evs /\ rstrip effk = eff) /\
  (forall eff, check_syscall (sys_input segs ms x8) eff mo <> CheckUnmodeled) /\
  (forall eff mo' evs, nstep_mf n mo eff mo' evs -> m_halted mo' = None /\ minv mo').

Lemma mm_facts_mf : forall ms mo n i x8 (chk : resp -> check_result) (G : Prop),
  node_input n = Some i ->
  (forall eff mo' evs, nstep_mf n mo eff mo' evs <-> (evs = [] /\ G /\ syscall_spec i mo (Ok eff mo' evs))) ->
  G ->
  ms_svc_pending ms = Some x8 -> minv mo -> m_halted mo = None ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo = chk eff) ->
  (forall eff, check_syscall i eff mo = chk eff) ->
  (forall eff, chk eff <> CheckUnmodeled) ->
  (forall eff mo' evs, chk eff = CheckOk mo' evs -> vm_only mo mo' /\ rstrip eff = eff /\ evs = []) ->
  node_facts_mf ms mo n.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms mo n i x8 chk G Hi Hn HG Hsvc Hminv Hh Hc1 Hc2 Hnu Hshape.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs Hc. rewrite Hc1 in Hc. destruct (Hshape _ _ _ Hc) as (_ & Hst & ->).
    apply Hn. split; [reflexivity|]. split; [exact HG|]. rewrite Hst.
    apply check_syscall_ok_iff. rewrite Hc2. exact Hc.
  - intros eff mo' evs HP. apply Hn in HP as (Hevs & _ & HP).
    apply check_syscall_ok_iff in HP. rewrite Hc2 in HP. destruct (Hshape _ _ _ HP) as (_ & Hst & _).
    exists eff. split; [rewrite Hc1; exact HP| exact Hst].
  - intros eff. rewrite Hc1. apply Hnu.
  - intros eff mo' evs HP. apply Hn in HP as (_ & _ & HP). apply check_syscall_ok_iff in HP. rewrite Hc2 in HP.
    apply Hshape in HP as (Hv & _ & _). split.
    + rewrite (halted_vm_only _ _ Hv). exact Hh.
    + eapply minv_vm_only; eassumption.
Qed.

Local Ltac dispatch K :=
  lazymatch K with
  | 214 => rewrite check_syscall_brk by (apply sysno_lit; lia)
  | 222 => rewrite check_syscall_mmap by (apply sysno_lit; lia)
  | 215 => rewrite check_syscall_munmap by (apply sysno_lit; lia)
  | 226 => rewrite check_syscall_mprotect by (apply sysno_lit; lia)
  end;
  rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si, ?in_a3_si, ?in_a4_si, ?in_a5_si.

Lemma brk_facts_mf : forall ms mo req,
  at_node segs (NBrk req) ms -> minv mo -> m_halted mo = None -> nsafe (NBrk req) mo -> node_facts_mf ms mo (NBrk req).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms mo req (Hsvc & Ha0) Hminv Hh _.
  eapply (mm_facts_mf ms mo (NBrk req) _ _ (fun eff => check_brk (Z_to_bv 64 req) eff mo) True);
    [reflexivity | intros; cbn [nstep_mf node_input]; tauto | exact I | exact Hsvc | exact Hminv | exact Hh | | | |].
  - intros eff. dispatch 214. rewrite Ha0. reflexivity.
  - intros eff. dispatch_pure_fo 214. reflexivity.
  - intros [r ws zs us cs ci]. unfold check_brk. destruct ws; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate]. destruct (_ && _); discriminate.
  - intros eff mo' evs. apply check_brk_shape.
Qed.

Lemma mmap_facts_mf : forall ms mo addr len prot flags,
  at_node segs (NMmap addr len prot flags) ms -> minv mo -> m_halted mo = None -> nsafe (NMmap addr len prot flags) mo ->
  node_facts_mf ms mo (NMmap addr len prot flags).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms mo addr len prot flags (Hsvc & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5 & Hnr) Hminv Hh Hsafe.
  eapply (mm_facts_mf ms mo (NMmap addr len prot flags) _ _
            (fun eff => check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                                   (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo) (mmap_noreserve_b (Z_to_bv 64 flags) = false));
    [reflexivity | intros; cbn [nstep_mf node_input]; tauto | exact Hnr | exact Hsvc | exact Hminv | exact Hh | | | |].
  - intros eff. dispatch 222. rewrite Ha0, Ha1, Ha2, Ha3, Ha4, Ha5. reflexivity.
  - intros eff. dispatch_pure_fo 222. reflexivity.
  - intros eff. cbn [nsafe] in Hsafe.
    exact (mmap_safe_no_unmodeled _ _ _ _ _ _ eff mo (proj2 Hsafe) (proj1 Hsafe)).
  - intros eff mo' evs. apply check_mmap_shape. exact Hnr.
Qed.

Lemma munmap_facts_mf : forall ms mo addr len,
  at_node segs (NMunmap addr len) ms -> minv mo -> m_halted mo = None -> nsafe (NMunmap addr len) mo ->
  node_facts_mf ms mo (NMunmap addr len).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms mo addr len (Hsvc & Ha0 & Ha1) Hminv Hh Hsafe.
  eapply (mm_facts_mf ms mo (NMunmap addr len) _ _
            (fun eff => check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo) True);
    [reflexivity | intros; cbn [nstep_mf node_input]; tauto | exact I | exact Hsvc | exact Hminv | exact Hh | | | |].
  - intros eff. dispatch 215. rewrite Ha0, Ha1. reflexivity.
  - intros eff. dispatch_pure_fo 215. reflexivity.
  - intros eff. apply munmap_safe_no_unmodeled. exact Hsafe.
  - intros eff mo' evs. apply check_munmap_shape.
Qed.

Lemma mprotect_facts_mf : forall ms mo addr len prot,
  at_node segs (NMprotect addr len prot) ms -> minv mo -> m_halted mo = None -> nsafe (NMprotect addr len prot) mo ->
  node_facts_mf ms mo (NMprotect addr len prot).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms mo addr len prot (Hsvc & Ha0 & Ha1 & Ha2) Hminv Hh Hsafe.
  eapply (mm_facts_mf ms mo (NMprotect addr len prot) _ _
            (fun eff => check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo) True);
    [reflexivity | intros; cbn [nstep_mf node_input]; tauto | exact I | exact Hsvc | exact Hminv | exact Hh | | | |].
  - intros eff. dispatch 226. rewrite Ha0, Ha1, Ha2. reflexivity.
  - intros eff. dispatch_pure_fo 226. reflexivity.
  - intros eff. apply mprotect_safe_no_unmodeled; [exact (proj1 Hsafe) | exact (proj2 Hsafe)].
  - intros eff mo' evs. apply check_mprotect_shape.
Qed.

(** The other nodes: [nstep_mf] is [nstep] there, and [Lib/Nodes]' facts are the same facts. *)
Lemma all_facts_mf : forall n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo -> node_facts_mf ms mo n.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros n ms mo Hne Hat Hminv Hh Hsafe. destruct n; try contradiction.
  - exact (write_facts segs ms mo _ _ Hat Hminv Hh).
  - exact (writev_facts segs ms mo _ _ Hat Hminv Hh).
  - exact (open_facts segs ms mo _ Hat Hminv Hh).
  - exact (read_facts segs ms mo _ _ _ Hat Hminv Hh).
  - exact (close_facts segs ms mo _ Hat Hminv Hh).
  - exact (ioctl_facts segs ms mo _ _ Hat Hminv Hh).
  - exact (set_tid_facts segs ms mo Hat Hminv Hh).
  - apply brk_facts_mf; assumption.
  - apply mmap_facts_mf; assumption.
  - apply munmap_facts_mf; assumption.
  - apply mprotect_facts_mf; assumption.
Qed.

End PerNode.

Lemma exit_node_facts_mf : forall segs ms mo c,
  at_node segs (NExit c) ms -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs may_fail_cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (m_fs mo)])
  /\ sstep_cfg segs may_fail_cfg (mkCfg ms mo) [ExitEv (exit_code c) (m_fs mo)]
       (SNext (mkCfg ms (with_halted (exit_code c) mo))).
Proof.
  intros segs ms mo c Hat Hh.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct (proj1 Hat) as [H|H]; eexists; exact H. }
  destruct Hx as [x8 Hsvc].
  apply (exit_kit_cfg segs may_fail_cfg ms mo x8 (exit_code c) Hsvc Hh).
  - intros eff mo' evs. rewrite (exit_check segs ms mo c x8 eff Hat Hsvc). rewrite check_ret_only_ok_iff. unfold eff0, exit_code. tauto.
  - intros eff. rewrite (exit_check segs ms mo c x8 eff Hat Hsvc). apply check_ret_only_no_unmodeled.
Qed.

Lemma nonexit_node_facts_mf : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (forall evs X, sstep_cfg segs may_fail_cfg (mkCfg ms mo) evs X ->
     exists eff mo', X = SNext (mkCfg (nret ms eff) mo') /\ nstep_mf n mo eff mo' evs)
  /\ (forall eff mo' evs, nstep_mf n mo eff mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs may_fail_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms eff) mo')))
  /\ (exists eff mo' evs, nstep_mf n mo eff mo' evs).
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe.
  destruct (all_facts_mf segs n ms mo Hne Hat Hminv Hh Hsafe) as (x8 & Hsvc & Hsnd & Hcpl & Hnu & Hpres).
  destruct (node_kit_cfg segs may_fail_cfg ms mo x8 (nstep_mf n mo) Hsvc Hh) as (Hc & Hs & Hp).
  { intros eff mo' evs Hck _. exact (Hsnd _ _ _ Hck). }
  { intros eff mo' evs HP. destruct (Hcpl _ _ _ HP) as (effk & Hck & Hr).
    exists effk. split; [exact Hck|]. split; [exact Hr| apply spurious_refusal_may_fail]. }
  { exact Hnu. }
  { intros eff mo' evs Hck. exact (proj1 (Hpres _ _ _ (Hsnd _ _ _ Hck))). }
  { intros eff mo' evs HP. destruct (Hpres _ _ _ HP) as [H1 H2]. split; [exact H1| exact (minv_nolazy _ H2)]. }
  split; [exact Hc|]. split; [|exact Hp].
  intros eff mo' evs HP. destruct (Hpres _ _ _ HP) as [H1 H2]. auto.
Qed.

(** The node relation is sound and complete for the step relation at [may_fail_cfg]. *)
Theorem nodes_sound_mf : forall segs,
  node_sound_cfg may_fail_cfg node segs (at_node segs) nstep_mf nexit minv nsafe.
Proof.
  intros segs. constructor.
  - exact minv_nolazy.
  - intros n ms Hat.
    assert (Hx : exists x8, ms_svc_pending ms = Some x8).
    { destruct n as [| | | | | | |c| | | |]; cbn [at_node] in Hat;
        first [ destruct Hat as [[H|H] _]; eexists; exact H
              | destruct Hat as [H _]; eexists; exact H
              | eexists; exact Hat ]. }
    destruct Hx as [x8 ->]. discriminate.
  - intros n ms mo evs X Hat Hh Hminv Hsafe Hst.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts_mf segs ms mo c Hat Hh) as [Hc _]. destruct (Hc _ _ Hst) as [-> ->].
      right. eexists _, _. split; [reflexivity|]. split; [split; reflexivity| reflexivity].
    + destruct (nonexit_node_facts_mf segs n ms mo Hne Hat Hminv Hh Hsafe) as (Hc & _ & _). left. exact (Hc _ _ Hst).
  - intros n ms mo rsp mo' evs Hat Hh Hminv Hsafe HP.
    assert (Hne : match n with NExit _ => False | _ => True end) by (destruct n; first [exact I | destruct HP]).
    destruct (nonexit_node_facts_mf segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & Hs & _). exact (Hs _ _ _ HP).
  - intros n ms mo code mo' Hat Hh Hminv Hsafe HX.
    destruct n as [| | | | | | |c| | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exact (proj2 (exit_node_facts_mf segs ms mo c Hat Hh)).
  - intros n ms mo Hat Hh Hminv Hsafe.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (nonexit_node_facts_mf segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & _ & Hp). left. exact Hp.
Qed.
End MFNodes.

Module MFDecode.
(** * MFDecode: [Lib/Decode]'s memory decode lemmas over [MFNodes.nstep_mf]

    Each lemma is [Lib/Decode]'s, with [nstep_mf] for [nstep]: the proofs read
    the checker only, so they do not need the forced filter.  One statement is
    wider: at the may-fail setting munmap of a live mapping may answer the
    injected ENOMEM, with the model unchanged ([nstep_dec_munmap_mf], [RgErr]).

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import MFNodes.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma nstep_dec_brk0_mf : forall mo rsp mo' evs,
  nstep_mf (NBrk 0) mo rsp mo' evs ->
  evs = [] /\ dec_brk0 rsp = Some (bv_unsigned (vm_brk (m_vmmaps mo))) /\ vm_only mo mo'
  /\ vm_brk (m_vmmaps mo') = vm_brk (m_vmmaps mo).
Proof.
  intros mo rsp mo' evs H.
  pose proof (nstep_mm_vm_only_mf (NBrk 0) mo rsp mo' evs I H) as [Hv ->]. split; [reflexivity|].
  apply -> nstep_brk_iff_mf in H. destruct rsp as [r ws zs us cs ci]. unfold check_brk in H.
  destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (brk_r_ok mo (Z_to_bv 64 0) r && listNN_eqb zs _ && listNN_eqb us _) eqn:E; [|discriminate].
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  unfold brk_r_ok in E1. change (w_is0 (Z_to_bv 64 0)) with true in E1. cbn [orb] in E1. apply bv_eqb_eq in E1. subst r.
  apply listNN_eqb_eq in E2. apply listNN_eqb_eq in E3.
  unfold brk_zeros, brk_is_grow in E2. change (w_is0 (Z_to_bv 64 0)) with true in E2. cbn [negb andb] in E2. subst zs.
  unfold brk_unmaps, brk_page_range in E3. rewrite Z.ltb_irrefl in E3. destruct (0 <? _)%Z; subst us.
  all: inversion H; subst; split; [reflexivity|]; split; [exact Hv|].
  all: unfold with_brk_next, m_vmmaps; cbn; unfold brk_unmaps, brk_page_range; rewrite Z.ltb_irrefl; destruct (0 <? _)%Z; reflexivity.
Qed.

Lemma nstep_dec_brk_mf : forall req mo rsp mo' evs,
  let h := m_vmmaps mo in
  (0 < bv_unsigned (vm_brk h))%Z ->
  (bv_unsigned (vm_start_brk h) <= bv_unsigned (vm_brk h))%Z ->
  (bv_unsigned (vm_brk h) <= req < 2^64)%Z ->
  nstep_mf (NBrk req) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists a, dec_brk (bv_unsigned (vm_brk h)) req rsp = Some a /\
  match a with
  | BrkSame => vm_brk (m_vmmaps mo') = vm_brk h
  | BrkGrown => vm_brk (m_vmmaps mo') = Z_to_bv 64 req
  end.
Proof.
  intros req mo rsp mo' evs h Hb Hsb Hreq H.
  pose proof (nstep_mm_vm_only_mf (NBrk req) mo rsp mo' evs I H) as [Hv ->]. split; [reflexivity|]. split; [exact Hv|].
  apply -> nstep_brk_iff_mf in H. destruct rsp as [r ws zs us cs ci]. unfold check_brk in H.
  destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (brk_r_ok mo (Z_to_bv 64 req) r && listNN_eqb zs _ && listNN_eqb us _) eqn:E; [|discriminate].
  assert (Hmo' : mo' = with_brk_next mo (Z_to_bv 64 req) r) by (inversion H; reflexivity).
  clear H. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply listNN_eqb_eq in E2. apply listNN_eqb_eq in E3. subst zs us.
  fold h in E1 |- *.
  unfold brk_r_ok in E1. rewrite w_is0_lit in E1 by lia.
  replace (req =? 0)%Z with false in E1 by (symmetry; apply Z.eqb_neq; lia).
  unfold min_brk in E1. fold h in E1. rewrite unsigned_lit in E1 by lia.
  replace (req <? bv_unsigned (vm_start_brk h))%Z with false in E1 by (symmetry; apply Z.ltb_ge; lia).
  replace (req <? bv_unsigned (vm_brk h))%Z with false in E1 by (symmetry; apply Z.ltb_ge; lia).
  cbn [orb] in E1. apply andb_prop in E1 as [E1 _].
  assert (Hr : r = Z_to_bv 64 req \/ r = vm_brk h).
  { apply orb_prop in E1 as [E1|E1]; apply bv_eqb_eq in E1; auto. }
  assert (Hus : brk_unmaps r (vm_brk h) = []).
  { unfold brk_unmaps, brk_page_range.
    assert (Hle : (page_round_up_Z (bv_unsigned (vm_brk h)) <= page_round_up_Z (bv_unsigned r))%Z).
    { apply page_round_up_Z_mono. destruct Hr as [-> | ->]; [rewrite unsigned_lit by lia|]; lia. }
    replace (page_round_up_Z (bv_unsigned r) <? page_round_up_Z (bv_unsigned (vm_brk h)))%Z with false
      by (symmetry; apply Z.ltb_ge; lia).
    destruct (0 <? _)%Z; reflexivity. }
  rewrite Hus.
  destruct (Z.eq_dec req (bv_unsigned (vm_brk h))) as [Ereq | Hne].
  -
    assert (Hr' : r = vm_brk h). { destruct Hr as [-> | ->]; [subst req; apply Z_to_bv_bv_unsigned| reflexivity]. }
    subst r. exists BrkSame. split; [|rewrite Hmo'; apply vm_brk_with_brk_next].
    unfold dec_brk. rewrite Z.eqb_refl. unfold brk_zeros, brk_is_grow. rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
  - destruct Hr as [-> | ->].
    + exists BrkGrown. split; [|rewrite Hmo'; apply vm_brk_with_brk_next].
      unfold dec_brk. rewrite unsigned_lit by lia.
      replace (req =? bv_unsigned (vm_brk h))%Z with false by (symmetry; apply Z.eqb_neq; lia).
      cbn [andb]. rewrite Z.eqb_refl.
      unfold brk_zeros, brk_is_grow. rewrite w_is0_lit by lia.
      replace (req =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia).
      replace (0 <? bv_unsigned (vm_brk h))%Z with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite unsigned_lit by lia.
      replace (bv_unsigned (vm_brk h) <? req)%Z with true by (symmetry; apply Z.ltb_lt; lia).
      cbn [negb andb]. unfold brk_page_range, brk_new_pages, zeros_of, wa.
      destruct (_ <? _)%Z; rewrite (proj2 (listNN_eqb_eq _ _) eq_refl); reflexivity.
    + exists BrkSame. split; [|rewrite Hmo'; apply vm_brk_with_brk_next].
      unfold dec_brk. rewrite Z.eqb_refl. unfold brk_zeros, brk_is_grow. rewrite Z.ltb_irrefl, !andb_false_r. reflexivity.
Qed.

Lemma nstep_dec_mmap_mf : forall atop len avoid mo rsp mo' evs,
  let h := m_vmmaps mo in
  (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  Forall (covered (vm_reserved h ++ vm_maps h)) avoid ->
  (alloc_top h <= atop)%Z ->
  nstep_mf (NMmap 0 len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_mmap atop len avoid rsp = Some x /\
  match x with
  | MmErr e => e = ENOMEM /\ mo' = mo
  | MmOk a => mmap_addr_ok atop len avoid a = true
      /\ region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true
      /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h) ((Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) :: vm_maps h)
                                    (vm_noaccess h) (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros atop len avoid mo rsp mo' evs h Hlen Hlen2 Hcov Htop H.
  pose proof (mmap_len_bound len Hlen) as Hb.
  pose proof (nstep_mm_vm_only_mf (NMmap 0 len _ _) mo rsp mo' evs I H) as [Hv ->]. split; [reflexivity|]. split; [exact Hv|].
  apply -> nstep_mmap_iff_mf in H. destruct H as [_ H]. destruct rsp as [r ws zs us cs ci]. unfold check_mmap, check_mmap_fixed_overflow in H.
  change (mmap_off_aligned_b (Z_to_bv 64 0)) with true in H.
  change (mmap_anon_b (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS))) with true in H. cbn [negb] in H.
  rewrite w_is0_lit in H by lia. replace (len =? 0)%Z with false in H by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 (PROT_READ + PROT_WRITE)) (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS)) (Z_to_bv 64 0)) with true in H.
  rewrite place_declined_b_null in H.  (* a NULL hint is never declined *)
  cbv iota beta in H. destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
  destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
  fold h in H. rewrite unsigned_lit in H by lia. fold (mmap_len len) in H.
  case_errno_in_eqn H Herr.
  - destruct zs; [|discriminate]. inversion H; subst.
    errno_enomem Herr.
    exists (MmErr ENOMEM). split; [|auto]. unfold dec_mmap. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
  - cbv zeta in H.
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    unfold with_mmap_backing in H. rewrite mmap_flags_plain in H.
    inversion H; subst; clear H.
    (* In linux-process-semantics, [check_mmap]'s modeled arm (model
       Checks/Sys/Mm/Mmap.v) gates on the single predicate [linux_place_is (m_vmmaps
       m) (kb_thp (m_kernel m)) addr nZ r], so this conjunction is THREE conjuncts
       (placement gate, [mmap_noreserve_backed_ok], effect shape).  Alignment,
       positivity, the top bound and [region_free] are what
       [Placement.linux_place_is_admissible] gives at Linux's own address, so they are
       taken from there.  [Htop : alloc_top h <= atop] is used in the [Z.leb_le] step
       below. *)
    apply andb_prop in E as [E E6]. apply andb_prop in E as [Epl E5].
    apply listNN_eqb_eq in E6. subst zs.
    assert (HnZpos : (0 < mmap_len len)%Z) by lia.
    assert (HnZal : (mmap_len len mod page_size = 0)%Z)
      by (unfold mmap_len; apply Placement.page_round_up_Z_aligned).
    destruct (Placement.linux_place_is_admissible _ _ _ _ _ HnZpos HnZal Epl)
      as (Eal & Epos & Etop & E4).
    assert (Hok : mmap_addr_ok atop len avoid (bv_unsigned r) = true).
    { unfold mmap_addr_ok.
      rewrite (proj2 (Z.eqb_eq _ _) Eal), (proj2 (Z.ltb_lt _ _) Epos).
      rewrite (proj2 (Z.leb_le _ atop)) by lia. cbn [andb].
      rewrite <- (unsigned_lit (mmap_len len)) by lia. apply (avoids_of_region_free (vm_reserved h ++ vm_maps h)); [exact E4| exact Hcov]. }
    exists (MmOk (bv_unsigned r)). split.
    + unfold dec_mmap. rewrite !bv_eqb_refl, Hok. reflexivity.
    + rewrite Z_to_bv_bv_unsigned. split; [exact Hok|]. split; [exact E4|]. reflexivity.
Qed.

Lemma nstep_dec_mmap_none_mf : forall atop len avoid mo rsp mo' evs,
  let h := m_vmmaps mo in
  (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  Forall (covered (vm_reserved h ++ vm_maps h)) avoid ->
  (alloc_top h <= atop)%Z ->
  nstep_mf (NMmap 0 len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_mmap_none atop len avoid rsp = Some x /\
  match x with
  | MmErr e => e = ENOMEM /\ mo' = mo
  | MmOk a => mmap_addr_ok atop len avoid a = true
      /\ region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true
      /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h) ((Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) :: vm_maps h)
                                    ((Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) :: vm_noaccess h)
                                    (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros atop len avoid mo rsp mo' evs h Hlen Hlen2 Hcov Htop H.
  pose proof (mmap_len_bound len Hlen) as Hb.
  pose proof (nstep_mm_vm_only_mf (NMmap 0 len _ _) mo rsp mo' evs I H) as [Hv ->]. split; [reflexivity|]. split; [exact Hv|].
  apply -> nstep_mmap_iff_mf in H. destruct H as [_ H]. destruct rsp as [r ws zs us cs ci]. unfold check_mmap, check_mmap_fixed_overflow in H.
  change (mmap_off_aligned_b (Z_to_bv 64 0)) with true in H.
  change (mmap_anon_b (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS))) with true in H. cbn [negb] in H.
  rewrite w_is0_lit in H by lia. replace (len =? 0)%Z with false in H by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS)) (Z_to_bv 64 0)) with false in H.
  change (mmap_noaccess_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 (MAP_PRIVATE + MAP_ANONYMOUS)) (Z_to_bv 64 0)) with true in H.
  rewrite place_declined_b_null in H.  (* a NULL hint is never declined *)
  cbv iota beta in H. destruct ws; [|discriminate]. destruct zs; [|destruct us; discriminate].
  destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
  fold h in H. rewrite unsigned_lit in H by lia. fold (mmap_len len) in H.
  case_errno_in_eqn H Herr.
  - destruct us; [|discriminate]. inversion H; subst.
    errno_enomem Herr.
    exists (MmErr ENOMEM). split; [|auto]. unfold dec_mmap_none. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
  - cbv zeta in H.
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
    unfold with_mmap_backing in H. rewrite mmap_flags_plain in H.
    inversion H; subst; clear H.
    (* as in [nstep_dec_mmap_mf]: the noaccess arm gates on [linux_place_is] too (model
       Checks/Sys/Mm/Mmap.v), so this arm is TWO conjuncts - the placement gate and
       the effect shape.  [Htop] is used below. *)
    apply andb_prop in E as [Epl E5].
    apply listNN_eqb_eq in E5. subst us.
    assert (HnZpos : (0 < mmap_len len)%Z) by lia.
    assert (HnZal : (mmap_len len mod page_size = 0)%Z)
      by (unfold mmap_len; apply Placement.page_round_up_Z_aligned).
    destruct (Placement.linux_place_is_admissible _ _ _ _ _ HnZpos HnZal Epl)
      as (Eal & Epos & Etop & E4).
    assert (Hok : mmap_addr_ok atop len avoid (bv_unsigned r) = true).
    { unfold mmap_addr_ok.
      rewrite (proj2 (Z.eqb_eq _ _) Eal), (proj2 (Z.ltb_lt _ _) Epos).
      rewrite (proj2 (Z.leb_le _ atop)) by lia. cbn [andb].
      rewrite <- (unsigned_lit (mmap_len len)) by lia. apply (avoids_of_region_free (vm_reserved h ++ vm_maps h)); [exact E4| exact Hcov]. }
    exists (MmOk (bv_unsigned r)). split.
    + unfold dec_mmap_none. rewrite !bv_eqb_refl, Hok. reflexivity.
    + rewrite Z_to_bv_bv_unsigned. split; [exact Hok|]. split; [exact E4|]. reflexivity.
Qed.

Lemma nstep_dec_munmap_mf : forall addr len mo rsp mo' evs,
  let h := m_vmmaps mo in
  let a := Z_to_bv 64 addr in let n := Z_to_bv 64 (mmap_len len) in
  (0 <= addr < 2^64)%Z -> (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  (forall e, In e (vm_maps h) -> e <> (a, n) ->
     (bv_unsigned (fst e) + bv_unsigned (snd e) <= bv_unsigned a
      \/ bv_unsigned a + bv_unsigned n <= bv_unsigned (fst e))%Z
     /\ (0 < bv_unsigned (snd e))%Z) ->
  nstep_mf (NMunmap addr len) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_munmap addr len rsp = Some x /\
  match x with
  | RgErr e => (e = EINVAL \/ e = ENOMEM) /\ mo' = mo
  | RgDone false => mo' = mo /\ munmap_free_ok h a (mmap_len len) = true
  | RgDone true => map_has (vm_maps h) a n = true
      /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h) (map_remove (vm_maps h) a)
                                    (maps_subtract (vm_noaccess h) (bv_unsigned a) (bv_unsigned a + bv_unsigned n))
                                    (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros addr len mo rsp mo' evs h a n Ha Hlen Hlen2 Hap H.
  pose proof (mmap_len_bound len Hlen) as Hb.
  assert (Hn0 : (0 < bv_unsigned n)%Z)
    by (change n with (Z_to_bv 64 (mmap_len len)); rewrite (unsigned_lit (mmap_len len)) by lia; lia).
  pose proof (nstep_mm_vm_only_mf (NMunmap addr len) mo rsp mo' evs I H) as [Hv ->]. split; [reflexivity|]. split; [exact Hv|].
  apply -> nstep_munmap_iff_mf in H. destruct rsp as [r ws zs us cs ci]. unfold check_munmap in H.
  fold a h in H. rewrite (unsigned_lit len) in H by lia. fold (mmap_len len) in H. fold n in H.
  destruct (negb (bv_unsigned a mod page_size =? 0)%Z || w_is0 (Z_to_bv 64 len)) eqn:Eg1.
  { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgErr EINVAL). split; [|auto].
    unfold dec_munmap. rewrite errno_of_errno_ret by (unfold EINVAL; lia). reflexivity. }
  cbv zeta in H. destruct (TASK_SIZE <? _)%Z eqn:Eg2.
  { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgErr EINVAL). split; [|auto].
    unfold dec_munmap. rewrite errno_of_errno_ret by (unfold EINVAL; lia). reflexivity. }
  destruct (map_has (vm_maps h) a n) eqn:Hhas.
  - (* At the may-fail setting the injected errno arm, which answers before the kept arm, is an
       outcome: the model does not change. *)
    destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
    destruct (errno_ret_in munmap_errnos r) eqn:Herr.
    { destruct us; [|discriminate]. inversion H; subst; clear H.
      errno_enomem Herr.
      exists (RgErr ENOMEM). split; [|auto].
      unfold dec_munmap. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity. }
    cbv iota beta in H.
    destruct (w_is0 r && listNN_eqb us [(a, n)]) eqn:E; [|discriminate]. inversion H; subst; clear H.
    apply andb_prop in E as [E1 E2]. apply listNN_eqb_eq in E2. subst us. unfold w_is0 in E1. apply bv_eqb_eq in E1. subst r.
    exists (RgDone true). split; [|split; [reflexivity|
      rewrite m_vmmaps_with_mmap_destroyed; unfold mmap_fixed_destroyed_next;
      rewrite (dec_maps_subtract_remove (vm_maps h) a n Hn0 Hap); reflexivity]].
    unfold dec_munmap. subst a n. rewrite !bv_eqb_refl. reflexivity.
  - destruct (munmap_free_ok h a (mmap_len len)) eqn:Hrf.
    { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgDone false). split; [reflexivity| auto]. }
    (* linux-process-semantics' Checks/Sys/Mm/Mmap.v has a PARTIAL-unmap arm under
       [munmap_cut_ok], with the same errno-first dispatch as the [map_has] arm above,
       so a bare [discriminate] does not reach the end.

       The arm is vacuous HERE.  [munmap_cut_ok h a nZ] (Sys/Mm/Mmap.v) asks only
       that the range miss [vm_reserved] and sit below the stack band; it says nothing
       about [vm_maps].  But [Hap] makes every [vm_maps] entry other than [(a, n)]
       disjoint from [a, a+n), and [Hhas] says [(a, n)] is not an entry at all
       ([map_has] is exact membership, State.v).  So the range is free of [vm_maps]
       as well, and with cut_ok's reserved half that is precisely [munmap_free_ok]
       (Sys/Mm/Mmap.v) -- which [Hrf] denies. *)
    exfalso.
    destruct (munmap_cut_ok h a (mmap_len len)) eqn:Hcut; [|discriminate].
    unfold munmap_cut_ok in Hcut. apply andb_prop in Hcut as [Hres Htop]. fold n in Hres.
    destruct (region_free (vm_reserved h ++ vm_maps h) a n) eqn:Hfree.
    { unfold munmap_free_ok in Hrf. fold n in Hrf. rewrite Hfree, Htop in Hrf. cbn in Hrf. discriminate. }
    apply region_free_false in Hfree as (b & sz & Hin & Hov).
    apply in_app_or in Hin as [Hin|Hin].
    + (* the model's [State.region_free_In] (iv_overlap form); module Decode's [region_free_In] is the disjunction *)
      rewrite (State.region_free_In _ _ _ _ _ Hres Hin) in Hov. discriminate.
    + destruct (bv_eqb b a && bv_eqb sz n) eqn:Eb.
      * apply andb_prop in Eb as [Eb1 Eb2]. apply bv_eqb_eq in Eb1. apply bv_eqb_eq in Eb2. subst b sz.
        assert (Hmh : map_has (vm_maps h) a n = true).
        { unfold map_has. apply (proj2 (existsb_exists _ _)). exists (a, n).
          split; [exact Hin|]. cbn [fst snd]. rewrite !bv_eqb_refl. reflexivity. }
        rewrite Hhas in Hmh. discriminate.
      * assert (Hne : (b, sz) <> (a, n)).
        { intros Hc. injection Hc as Hb1 Hb2. subst b sz. rewrite !bv_eqb_refl in Eb. discriminate. }
        destruct (Hap (b, sz) Hin Hne) as [Hdisj _]. cbn [fst snd] in Hdisj.
        unfold iv_overlap in Hov. apply andb_prop in Hov as [Ho1 Ho2].
        apply Z.ltb_lt in Ho1. apply Z.ltb_lt in Ho2. cbn [fst snd] in Ho1, Ho2. lia.
Qed.

Lemma nstep_dec_mprotect_mf : forall addr len mo rsp mo' evs,
  let h := m_vmmaps mo in
  let a := Z_to_bv 64 addr in let n := Z_to_bv 64 (mmap_len len) in
  (0 <= addr < 2^64)%Z -> (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  nstep_mf (NMprotect addr len (PROT_READ + PROT_WRITE)) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_mprotect addr len rsp = Some x /\
  match x with
  | RgErr e => (e = EINVAL \/ e = ENOMEM) /\ mo' = mo
  | RgDone false => mo' = mo
  | RgDone true => map_contains (vm_noaccess h) a n = true /\ map_contains (vm_maps h) a n = true
      /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h) (vm_maps h)
                                    (maps_subtract (vm_noaccess h) (bv_unsigned a) (bv_unsigned a + bv_unsigned n))
                                    (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros addr len mo rsp mo' evs h a n Ha Hlen Hlen2 H.
  pose proof (mmap_len_bound len Hlen) as Hb.
  pose proof (nstep_mm_vm_only_mf (NMprotect addr len _) mo rsp mo' evs I H) as [Hv ->]. split; [reflexivity|]. split; [exact Hv|].
  apply -> nstep_mprotect_iff_mf in H. destruct rsp as [r ws zs us cs ci]. unfold check_mprotect in H.
  fold a h in H. rewrite (unsigned_lit len) in H by lia. fold (mmap_len len) in H. fold n in H.
  change (mprotect_grows_conflict_b (Z_to_bv 64 (PROT_READ + PROT_WRITE))) with false in H.
  change (mprotect_modeled_b (Z_to_bv 64 (PROT_READ + PROT_WRITE))) with true in H. cbn [negb] in H. cbv iota in H.
  destruct (negb (bv_unsigned a mod page_size =? 0)%Z).
  { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgErr EINVAL). split; [|auto].
    unfold dec_mprotect. rewrite errno_of_errno_ret by (unfold EINVAL; lia). reflexivity. }
  rewrite w_is0_lit in H by lia. replace (len =? 0)%Z with false in H by (symmetry; apply Z.eqb_neq; lia).
  destruct (two_pow_64 <=? _)%Z.
  { apply check_ret_only_ok_iff in H as (-> & -> & _). exists (RgErr ENOMEM). split; [|auto].
    unfold dec_mprotect. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity. }
  cbv zeta in H.
  (* check_mprotect declines (unmodeled) a range meeting the vDSO pair first (Checks/Sys/Mm/Mprotect.v); an Ok
     answer is past that test. *)
  match type of H with (if negb ?c then CheckUnmodeled else _) = _ => destruct c; cbn [negb] in H; [|discriminate] end.
  destruct (map_contains (vm_noaccess h) a n && map_contains (vm_maps h) a n) eqn:Hc.
  - destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
    destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
    case_errno_in_eqn H Herr.
    + destruct zs; [|discriminate]. inversion H; subst.
      errno_enomem Herr.
      exists (RgErr ENOMEM). split; [|auto]. unfold dec_mprotect. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
    + destruct (mprotect_budget_ok mo a n && w_is0 r && listNN_eqb zs [(a, n)]) eqn:E; [|discriminate]. inversion H; subst; clear H.
      apply andb_prop in E as [E E2]. apply andb_prop in E as [_ E1]. apply listNN_eqb_eq in E2. subst zs.
      unfold w_is0 in E1. apply bv_eqb_eq in E1. subst r.
      apply andb_prop in Hc as [Hc1 Hc2].
      exists (RgDone true). split; [| auto].
      unfold dec_mprotect. subst a n. rewrite !bv_eqb_refl. reflexivity.
  - destruct (map_contains (vm_maps h) a n && region_free (vm_noaccess h) a n); [|discriminate].
    destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (w_is0 r) eqn:E; [|discriminate]. inversion H; subst. unfold w_is0 in E. apply bv_eqb_eq in E. subst r.
    exists (RgDone false). split; [reflexivity| reflexivity].
Qed.
End MFDecode.

Module MFSafe.
(** * MFSafe: [Spec/MSafe]'s program logic over [MFNodes.nstep_mf]

    [twf_mf], [etwf_mf] and [mspec_mf] are [Spec/MSafe]'s [twf], [etwf] and
    [mspec] with [nstep_mf] for [nstep], so a node's every answer at the
    may-fail setting is covered.  The rules are [Spec/MSafe]'s, with the
    same proofs.

    - [mspec_program_mf]: a program whose specification ends in [False]
      has no reachable leaf and only safe nodes, over [nstep_mf].
    - [twf_mf_twf], [leaves_mf_leaves], [tsafe_mf_tsafe]: [nstep] is a
      sub-relation of [nstep_mf], so [twf_mf] gives [Spec/MSafe.twf], and
      unreachable leaves and safety over [nstep_mf] hold over [nstep].

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe.
Import MFNodes.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Fixpoint twf_mf {R} (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => nsafe n mo /\ forall rsp mo' evs, nstep_mf n mo rsp mo' evs -> twf_mf (k rsp) mo' P
  end.

Lemma twf_mono_mf : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twf_mf t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twf_mf t mo P'.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo P P' H HP; cbn in *.
  - apply HP. exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH; eauto.
Qed.

Lemma twf_bind_mf : forall {A B} (t : itree node A) (f : A -> itree node B) mo (P : B -> Model -> Prop),
  twf_mf t mo (fun a mo1 => twf_mf (f a) mo1 P) -> twf_mf (ITree.bind node t f) mo P.
Proof.
  intros A B t. induction t as [r|n k IH]; intros f mo P H; cbn in *.
  - exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. eapply Hk; eauto.
Qed.

Lemma twf_tsafe_mf : forall {R} (t : itree node R) mo P, twf_mf t mo P -> tsafe nstep_mf nsafe t mo.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo P H; cbn in *; [exact I|].
  destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH. eapply Hk; eauto.
Qed.

Lemma twf_tpath_mf : forall {R} (t : itree node R) mo P tr r mo',
  twf_mf t mo P -> tpath nstep_mf t mo tr r mo' -> P r mo'.
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo P tr r mo' H Hp; cbn in *.
  - destruct Hp as (<- & -> & ->). exact H.
  - destruct H as [_ Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & _).
    eapply IH; [eapply Hk; exact Hst| exact Hp].
Qed.

Definition etwf_mf {A} (t : itree node (exc A)) (mo : Model) (Q : A -> Model -> Prop) : Prop :=
  twf_mf t mo (fun r mo1 => match r with Unr => False | Ok a => Q a mo1 end).

Lemma etwf_mono_mf : forall {A} (t : itree node (exc A)) mo (Q Q' : A -> Model -> Prop),
  etwf_mf t mo Q -> (forall a mo1, Q a mo1 -> Q' a mo1) -> etwf_mf t mo Q'.
Proof.
  intros A t mo Q Q' H HQ. unfold etwf_mf in *. eapply twf_mono_mf; [exact H|].
  intros [|a] mo1; cbn; auto.
Qed.

Lemma etwf_ebind_mf : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo Q,
  etwf_mf t mo (fun a mo1 => etwf_mf (f a) mo1 Q) -> etwf_mf (ebind t f) mo Q.
Proof.
  intros A B t f mo Q H. unfold etwf_mf, ebind in *. apply twf_bind_mf.
  eapply twf_mono_mf; [exact H|]. intros [|a] mo1 Ha; cbn; [destruct Ha| exact Ha].
Qed.

Lemma etwf_ret_mf : forall {A} (a : A) mo (Q : A -> Model -> Prop), Q a mo -> etwf_mf (Ret (Ok a)) mo Q.
Proof. intros A a mo Q H. exact H. Qed.

Lemma etwf_enode_mf : forall {A} n (pl : resp -> option A) mo (Q : A -> Model -> Prop),
  nsafe n mo ->
  (forall rsp mo' evs, nstep_mf n mo rsp mo' evs -> exists a, pl rsp = Some a /\ Q a mo') ->
  etwf_mf (enode n pl) mo Q.
Proof.
  intros A n pl mo Q Hs Hk. unfold etwf_mf, enode. cbn. split; [exact Hs|].
  intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (a & -> & HQ). exact HQ.
Qed.

Lemma etwf_leaves_mf : forall {A} (t : itree node (exc A)) mo,
  etwf_mf t mo (fun _ _ => False) -> leaves_unreachable_m nstep_mf t mo /\ tsafe nstep_mf nsafe t mo.
Proof.
  intros A t mo H. split.
  - intros tr r mo' Hp. pose proof (twf_tpath_mf t mo _ tr r mo' H Hp) as HP. destruct r; exact HP.
  - eapply twf_tsafe_mf. exact H.
Qed.


Section MSpec.
Context {St : Type}.

Local Notation assn := (MSafe.assn St).

Definition mspec_mf {A} (P : assn) (m : M St A) (Q : A -> assn) : Prop :=
  forall s mo, P s mo -> etwf_mf (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

Lemma mspec_ret_mf {A} (a : A) (P : assn) (Q : A -> assn) :
  (forall s mo, P s mo -> Q a s mo) -> mspec_mf P (mret a) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspec_bind_mf {A B} (m : M St A) (f : A -> M St B) (P : assn) (Q1 : A -> assn) (Q : B -> assn) :
  mspec_mf P m Q1 -> (forall a, mspec_mf (Q1 a) (f a) Q) -> mspec_mf P (mbind m f) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]).
  intros Hm Hf s mo HP. unfold mbind. apply etwf_ebind_mf.
  eapply etwf_mono_mf; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn in *. exact (Hf a s1 mo1 H1).
Qed.

Lemma mspec_conseq_mf {A} (m : M St A) (P P' : assn) (Q Q' : A -> assn) :
  mspec_mf P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspec_mf P' m Q'.
Proof using St. ltac2:(PinC.pin_clear [@St]).
  intros Hm HP HQ s mo HP'. eapply etwf_mono_mf; [exact (Hm s mo (HP _ _ HP'))|].
  intros [a s1] mo1; cbn; auto.
Qed.

Lemma mspec_pre_mf {A} (m : M St A) (P P' : assn) (Q : A -> assn) :
  mspec_mf P m Q -> (forall s mo, P' s mo -> P s mo) -> mspec_mf P' m Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros Hm HP. eapply mspec_conseq_mf; eauto. Qed.

Lemma mspec_post_mf {A} (m : M St A) (P : assn) (Q Q' : A -> assn) :
  mspec_mf P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspec_mf P m Q'.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros Hm HQ. eapply mspec_conseq_mf; eauto. Qed.

Lemma mspec_munr_mf {A} (Q : A -> assn) : mspec_mf (fun _ _ => False) munr Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros s mo []. Qed.

Lemma mspec_false_mf {A} (m : M St A) (Q : A -> assn) : mspec_mf (fun _ _ => False) m Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros s mo []. Qed.

Lemma mspec_get_mf (P : assn) : mspec_mf P mget (fun s' s mo => s' = s /\ P s mo).
Proof using St. ltac2:(PinC.pin_clear [@St]). intros s mo HP. cbn. auto. Qed.

Lemma mspec_put_mf (P : assn) (s1 : St) : mspec_mf P (mput s1) (fun _ s mo => s = s1 /\ exists s0, P s0 mo).
Proof using St. ltac2:(PinC.pin_clear [@St]). intros s mo HP. cbn. eauto. Qed.

Lemma mspec_upd_mf (P : assn) (f : St -> St) : mspec_mf P (mupd f) (fun _ s mo => exists s0, s = f s0 /\ P s0 mo).
Proof using St. ltac2:(PinC.pin_clear [@St]). intros s mo HP. cbn. eauto. Qed.

Lemma mspec_upd_mf' (P : assn) (Q : unit -> assn) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mspec_mf P (mupd f) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspec_sys_mf {A} (n : node) (dec : resp -> option A) (P : assn) (Q : A -> assn) :
  (forall s mo, P s mo ->
     nsafe n mo /\
     forall rsp mo' evs, nstep_mf n mo rsp mo' evs -> exists a, dec rsp = Some a /\ Q a s mo') ->
  mspec_mf P (msys n dec) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]).
  intros H s mo HP. destruct (H s mo HP) as [Hs Hk]. unfold msys. cbn. split; [exact Hs|].
  intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (a & -> & HQ). exact HQ.
Qed.

Lemma mspec_if_mf {A} (b : bool) (m1 m2 : M St A) (P : assn) Q :
  (b = true -> mspec_mf P m1 Q) -> (b = false -> mspec_mf P m2 Q) -> mspec_mf P (if b then m1 else m2) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H1 H2. destruct b; auto. Qed.

Lemma mspec_if_pre_mf {A} (b : bool) (m1 m2 : M St A) (P : assn) Q :
  mspec_mf (fun s mo => P s mo /\ b = true) m1 Q -> mspec_mf (fun s mo => P s mo /\ b = false) m2 Q ->
  mspec_mf P (if b then m1 else m2) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H1 H2 s mo HP. destruct b; [apply H1|apply H2]; auto. Qed.

Lemma mspec_exI_mf {A X} (P : X -> assn) (m : M St A) (Q : A -> assn) :
  (forall x, mspec_mf (P x) m Q) -> mspec_mf (fun s mo => exists x, P x s mo) m Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H s mo [x HP]. exact (H x s mo HP). Qed.

Lemma mspec_pure_mf {A} (P : assn) (phi : Prop) (m : M St A) (Q : A -> assn) :
  (phi -> mspec_mf P m Q) -> mspec_mf (fun s mo => P s mo /\ phi) m Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H s mo [HP Hphi]. exact (H Hphi s mo HP). Qed.

Lemma mspec_pure_l_mf {A} (P : assn) (phi : Prop) (m : M St A) (Q : A -> assn) :
  (phi -> mspec_mf P m Q) -> mspec_mf (fun s mo => phi /\ P s mo) m Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H s mo [Hphi HP]. exact (H Hphi s mo HP). Qed.

Lemma mspec_pointwise_mf {A} (P : assn) (m : M St A) (Q : A -> assn) :
  (forall s mo, P s mo -> mspec_mf (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mspec_mf P m Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H s mo HP. apply (H s mo HP). auto. Qed.

Lemma mspec_when_mf (b : bool) (m : M St unit) (P : assn) (Q : unit -> assn) :
  (b = true -> mspec_mf P m Q) -> (b = false -> forall s mo, P s mo -> Q tt s mo) -> mspec_mf P (mwhen b m) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros H1 H2. unfold mwhen. destruct b; [apply H1; reflexivity|]. apply
  mspec_ret_mf. apply H2. reflexivity. Qed.

Lemma mspec_loop_mf {X R} (body : X -> M St (X + R)) (I : X -> assn) (Q : R -> assn) (meas : X -> nat) :
  (forall x, mspec_mf (I x) (body x)
     (fun r s mo => match r with
                    | inl x' => I x' s mo /\ (meas x' < meas x)%nat
                    | inr v => Q v s mo
                    end)) ->
  forall fuel x, (meas x < fuel)%nat -> mspec_mf (I x) (mloop fuel body x) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]).
  intros Hb fuel. induction fuel as [|fuel IH]; intros x Hf; [lia|].
  cbn [mloop]. eapply mspec_bind_mf; [apply Hb|].
  intros [x'|v]; cbn.
  - intros s mo [HI Hm]. apply (IH x'); [lia| exact HI].
  - apply mspec_ret_mf. auto.
Qed.

Lemma mspec_seq_mf {A B} (m : M St A) (f : A -> M St B) (P R : assn) (Q : B -> assn) :
  mspec_mf P m (fun _ => R) -> (forall a, mspec_mf R (f a) Q) -> mspec_mf P (mbind m f) Q.
Proof using St. ltac2:(PinC.pin_clear [@St]). intros Hm Hf. eapply mspec_bind_mf; [exact Hm|]. intros a. apply Hf. Qed.

Lemma mspec_program_mf {A} (P : assn) (m : M St A) s mo :
  mspec_mf P m (fun _ _ _ => False) -> P s mo ->
  forall {B} (f : A * St -> itree node (exc B)),
  leaves_unreachable_m nstep_mf (ebind (m s) f) mo /\ tsafe nstep_mf nsafe (ebind (m s) f) mo.
Proof using St. ltac2:(PinC.pin_clear [@St]).
  intros Hm HP B f. apply etwf_leaves_mf. apply etwf_ebind_mf.
  eapply etwf_mono_mf; [exact (Hm s mo HP)|]. intros [a s'] mo' [].
Qed.

End MSpec.

Arguments mspec_mf {St A} P m Q.

(** [nstep] is a sub-relation of [nstep_mf]: a tree well-formed over every may-fail answer is
    well-formed over the forced answers. *)
Lemma twf_mf_twf : forall {R} (t : itree node R) mo P, twf_mf t mo P -> twf t mo P.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo P H; cbn in *; [exact H|].
  destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. apply Hk with (evs := evs).
  apply nstep_mf_of_nstep. exact Hst.
Qed.

Lemma mspec_mf_mspec : forall {St A} (P : MSafe.assn St) (m : M St A) Q, mspec_mf P m Q -> mspec P m Q.
Proof. intros St A P m Q H s mo HP. apply twf_mf_twf. exact (H s mo HP). Qed.

(** Every path over the forced answers is a path over the may-fail answers; so a tree whose leaves no
    may-fail path reaches, and that is safe over every may-fail answer, is so over the forced answers. *)
Lemma tpath_mf_of_tpath : forall {R} (t : itree node R) mo tr r mo',
  tpath nstep t mo tr r mo' -> tpath nstep_mf t mo tr r mo'.
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo tr r mo' H; cbn in *; [exact H|].
  destruct H as (rsp & mo1 & evs & tr' & Hst & Hp & ->).
  exists rsp, mo1, evs, tr'. split; [apply nstep_mf_of_nstep; exact Hst|].
  split; [apply IH; exact Hp| reflexivity].
Qed.

Lemma leaves_mf_leaves : forall {R} (t : itree node R) mo,
  leaves_unreachable_m nstep_mf t mo -> leaves_unreachable_m nstep t mo.
Proof. intros R t mo H tr r mo' Hp. exact (H tr r mo' (tpath_mf_of_tpath t mo tr r mo' Hp)). Qed.

Lemma tsafe_mf_tsafe : forall {R} (t : itree node R) mo, tsafe nstep_mf nsafe t mo -> tsafe nstep nsafe t mo.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo H; cbn in *; [exact I|].
  destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. apply Hk with (evs := evs).
  apply nstep_mf_of_nstep. exact Hst.
Qed.
End MFSafe.
