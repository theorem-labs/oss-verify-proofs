(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtEnvLawsJ2 — RtEnvLawsJ's eight J companions with the harness-frame shadow law at the FAKE SLOT only
      (g-residue,           ;            A1 and B1 adopted on FSFRESH, the harness frame always a fake-stack frame).
      NEW.  STATEMENTS ONLY, plus the one-way bridge from the old bundle.
    [lawJ_sha_own_ff] is RtEnvLawsJ's lawJ_sha_own without its stack case (lo <= A /\ A + n <= sp): a shadow write of
    a REAL stack frame lowers the runtime's stack ceiling, so a link that keeps the ceiling at USTACK_TOP
    (RtEnvAXLawsJK2.glk2) cannot keep it there; the fake slot's shadow write keeps the ceiling.  [env_lawsJ2] is
    env_lawsJ with that one component swapped, in the same position, so the walks' destructuring patterns are
    unchanged.  [env_lawsJ2_of]: every old bundle gives the new one. *)

From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.GzCallJ AsanOnly.ZL2W.RtEnvLawsJ.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section LawsJ2.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
Variable gl : RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Local Notation envG := (GzCallJ.envGJ RT gl).

(** LA6 at the fake slot only *)
Definition lawJ_sha_own_ff : Prop :=
  forall Σg c s m m' O sp tp lo A n W,
  envG Σg c s m O sp tp lo -> 0 < n ->
  (ffr c s A /\ n = rta_ff_size) ->
  munch W m m' -> sub_fp W [sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  envG Σg c s m' O sp tp lo.

Definition env_lawsJ2 : Prop :=
  RtEnvLawsJ.lawJ_gl_env RT env gl /\ RtEnvLawsJ.lawJ_perm RT gl /\ RtEnvLawsJ.lawJ_own_write RT addr gl
  /\ RtEnvLawsJ.lawJ_push RT addr gl /\ RtEnvLawsJ.lawJ_pop RT env gl /\ RtEnvLawsJ.lawJ_client_write RT client gl
  /\ lawJ_sha_own_ff /\ RtEnvLawsJ.lawJ_cwl RT addr client gl.

Lemma sha_own_ff_of : RtEnvLawsJ.lawJ_sha_own RT ffr gl -> lawJ_sha_own_ff.
Proof.
  intros H Σg c s m m' O sp tp lo A n W HE N0 HA MU SUB WM MI.
  exact (H Σg c s m m' O sp tp lo A n W HE N0 (or_intror HA) MU SUB WM MI).
Qed.

Lemma env_lawsJ2_of : RtEnvLawsJ.env_lawsJ RT addr env client ffr gl -> env_lawsJ2.
Proof.
  intros (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8).
  exact (conj L1 (conj L2 (conj L3 (conj L4 (conj L5 (conj L6 (conj (sha_own_ff_of L7) L8))))))).
Qed.

End LawsJ2.
