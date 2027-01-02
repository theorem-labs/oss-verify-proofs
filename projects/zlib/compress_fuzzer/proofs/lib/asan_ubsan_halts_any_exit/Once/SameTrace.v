(* SPDX-License-Identifier: MIT *)
(** * Once.SameTrace: the trace set [Spec.Canon.canonT] of this folder's models is [Once.Trace.run_T] *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApiC ZHarnessC ZInstC Canon Prog TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Once.Trace.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** The harness's failed-check exit is never taken: NoCkFail says so of the model that [harness_exit] reads. *)
Lemma exit_never : NoCkFail -> forall payload msg, harness_exit payload = Some msg -> False.
Proof.
  intros NC payload msg H. unfold harness_exit, harness_exitC in H.
  destruct (harness_outC the_zapiC payload) eqn:E; try discriminate H. exact (NC payload _ E).
Qed.

Lemma file_ev_eq : NoCkFail -> forall fs data, ct_events fs (file_trace data) = Trace.file_ev fs data.
Proof.
  intros NC fs data. unfold file_trace, Trace.file_ev. cbv zeta.
  change (Trace.zlen data) with (zlength data). change (Trace.cfg_len data) with (cfg_len data).
  destruct (67108864 <=? zlength data); [reflexivity|]. destruct (zlength data <? 6); [reflexivity|].
  destruct (zlength data <? 6 + cfg_len data); [reflexivity|].
  destruct (harness_exit (payload_of data)) as [msg|] eqn:E; [exfalso; exact (exit_never NC _ _ E)|]. reflexivity.
Qed.

Lemma run_ev_eq : NoCkFail -> forall argv fs ok, ct_events fs (ctrace_of (argv_Z argv) fs ok) = Trace.run_ev argv fs ok.
Proof.
  intros NC argv fs ok. unfold ctrace_of, Trace.run_ev. change (Trace.args_Z argv) with (argv_Z argv). cbv zeta.
  destruct (negb (Z.of_nat (length (argv_Z argv)) =? 2)); [reflexivity|]. destruct ok; [|reflexivity].
  generalize (nth 1 (argv_Z argv) []). intros path. unfold open_class, Trace.path_ev. cbv zeta.
  destruct (path_max <=? length (map (Z_to_bv 8) path))%nat; [reflexivity|].
  destruct (map (Z_to_bv 8) path) as [|b p]; [reflexivity|]. destruct (path_eqb (b :: p) dot_path); [reflexivity|].
  destruct (fs_lookup fs (b :: p)) as [data|]; [exact (file_ev_eq NC fs (map bv_unsigned data))|reflexivity].
Qed.

Theorem canonT_same : NoCkFail -> forall argv fs tr, canonT (argv_Z argv) fs tr <-> Trace.run_T argv fs tr.
Proof.
  intros NC argv fs tr. rewrite canonT_iff. unfold Trace.run_T.
  split; intros (ok & H); exists ok; [rewrite <- (run_ev_eq NC)|rewrite (run_ev_eq NC)]; exact H.
Qed.
