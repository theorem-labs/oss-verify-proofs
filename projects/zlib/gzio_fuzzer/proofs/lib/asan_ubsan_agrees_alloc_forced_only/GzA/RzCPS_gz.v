(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the node lemmas take the RomBase.sys_rob premise, proved for the close, ioctl, write and openat nodes; open_at now requires the path to end below TASK_SIZE, which read_cstr enforces; imports RomBase and RomWrite). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/Lib/NodesA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 289 of its 509 lines of code are new or changed and 219 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/Lib/NodesA.v of this fuzz target, with its module paths changed; 16 of its 76 lines of code are new or changed and 449 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import CatSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Decode.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Open.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Export RzCPS.

Import ListNotations.

Set Printing Width 160.

(** EA's Lib/NodesA, as it was. *)
Lemma open_ret_not_errno : forall fds, ret_in_errnos openat_errnos (alloc_fd fds) = false.
Proof.
  intros fds. pose proof (Open.alloc_fd_le fds) as Hle. unfold ret_in_errnos.
  apply Bool.not_true_iff_false. intros Hx. apply existsb_exists in Hx as (e & Hin & Heq).
  pose proof (Decode.openat_errnos_range e Hin) as He. apply bv_eqb_eq in Heq.
  assert (Hu : bv_unsigned (alloc_fd fds) = bv_unsigned (errno_ret e)) by (rewrite Heq; reflexivity).
  unfold errno_ret in Hu. rewrite Z_to_bv_unsigned in Hu. unfold bv_wrap, bv_modulus in Hu.
  change (Z.of_N 64) with 64%Z in Hu.
  replace ((- e) mod 2 ^ 64)%Z with (2 ^ 64 - e)%Z in Hu by (apply Z.mod_unique with (-1)%Z; lia).
  lia.
Qed.

(** openat's refusal test at an abstract input and answer (EA's Lib/NodesA, as it was). *)
Lemma refusal_b_openat : forall i m r, in_sysno i = Z_to_bv 64 56 -> refusal_b i m r = ret_in_errnos openat_errnos r.
Proof. intros i m r H. unfold refusal_b. rewrite H. reflexivity. Qed.

Section IONodeFO.
Variable segs : list Segment.
Variable segtop : Z.

Theorem ast_node_core_fo : forall A Pm PM (I : Type) (evs : I -> list event)
    (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop) ms mo x8
    (eff : I -> SyscallEffect) (mdl : I -> Model),
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall i, syscall_spec (sys_input segs ms x8) mo (Ok (eff i) (mdl i) (evs i))) ->
  (forall e m' ev, syscall_spec (sys_input segs ms x8) mo (Ok e m' ev) ->
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e -> exists i, e = eff i /\ m' = mdl i /\ ev = evs i) ->
  (forall e m' ev, syscall_spec (sys_input segs ms x8) mo (Ok e m' ev) -> m_halted m' = None) ->
  ~ syscall_spec (sys_input segs ms x8) mo Unmodeled ->
  (forall i, vm_same mo (mdl i)) ->
  (forall i, io_eff (eff i)) ->
  (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i))) ->
  (forall i, K i (nretA (restrict (HID A mo) ms) (eff i))) ->
  (forall i, KM i (mdl i)) ->
  (forall i, mat_stable (KM i)) ->
  (forall i, ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo (eff i)) ->
  exists nx : I -> config, node_ok segs (mkCfg ms mo) I evs nx /\ (forall i, AST segtop A (K i) (KM i) (nx i)).
Proof.
  intros A Pm PM I evs K KM ms mo x8 eff mdl Hc Hsvc Hsound Hcompl Hnoh Hnoun Hvm Hio Hav HK HKM Hms Hns.
  destruct Hc as (Hmc & HPm & HPMmo & HZ0). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (HAwf & HMInv & Hh & Hr & Ht).
  set (H := HID A mo) in *.
  assert (Hcov : forall i, lazy_cover H (m_vm_lazy (mdl i)) A).
  { intros i. destruct (Hvm i) as (_ & Hlz & _). rewrite Hlz. apply HID_cover. }
  assert (Hinv : forall i, MInv A (mdl i)) by (intros i; exact (proj1 (proj2 (macct_vm_same segtop A mo (mdl i) (Hvm i) Hmc)))).
  assert (Hnh : forall i, m_halted (mdl i) = None) by (intros i; destruct (Hvm i) as (_ & _ & _ & -> & _); exact Hh).
  destruct (node_syscall_restricted_fo segs H A ms mo x8 I eff mdl evs HAwf Hh Hsvc Hsound Hcompl Hnoh Hnoun Hnh Hcov Hinv Hav Hns)
    as [Hpost Hnode].
  eexists. split; [exact Hnode|].
  intros i. destruct (Hpost i) as [HMInv' Hsame].
  set (mo' := materialized_succ (mdl i) (syscall_effect_accesses (eff i))) in *.
  assert (Hmc' : macct segtop A mo') by (apply (macct_same segtop A (mdl i) mo' Hsame HMInv'); apply (macct_vm_same segtop A mo); [exact (Hvm i)| exact Hmc]).
  assert (HH' : HID A mo' = H).
  { rewrite (HID_same A (mdl i) mo' Hsame). unfold HID, H. destruct (Hvm i) as (_ & -> & _). reflexivity. }
  split; [exact Hmc'|]. cbn [cfg_ms cfg_model]. rewrite HH'.
  change (advance_past_svc (apply_effect ms (eff i))) with (nretA ms (eff i)).
  rewrite (restrict_nretA_io H ms (eff i) (Hio i) (Hav i)).
  split; [exact (HK i)|]. split; [exact (Hms i _ _ Hsame (HKM i))|].
  intros a Ha Hna. cbn [cfg_ms cfg_model] in *.
  pose proof (same_but_materialized_frame (mdl i) mo' Hsame) as Fr. destruct Fr as (_ & Hvm' & Hlz' & _).
  rewrite Hvm' in Hna. destruct (Hvm i) as (Hvmi & Hlzi & _). rewrite Hvmi in Hna. rewrite Hlz', Hlzi in Ha.
  rewrite nretA_mem_io by exact (Hio i).
  rewrite (apply_writes_hidden H _ _ a (ranges_avoid_writes H _ (Hav i)) (HID_of_mkH A mo a Ha)).
  exact (HZ0 a Ha Hna).
Qed.

End IONodeFO.
