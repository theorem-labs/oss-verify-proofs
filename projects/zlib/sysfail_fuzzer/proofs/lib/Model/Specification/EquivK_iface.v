(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate EquivK_iface to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/EquivK_iface.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Sim STree Malloc Stdio PState Prog StepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition LBND : Z := 2^31 - 2^26.    
Definition stepB := nstepB LBND.


 
Definition debt0 (s : PState) : list event := [].

 
Definition fr_frame (FR : PState -> PState -> Prop) : Prop :=
  forall sG sC sG' sC', FR sG sC ->
    ps_fa sG' = ps_fa sG -> ps_so sG' = ps_so sG -> ps_fa sC' = ps_fa sC -> ps_so sC' = ps_so sC -> FR sG' sC'.

 
Definition pin (R : rel PState PState) (sG0 sC0 : PState) : rel PState PState :=
  fun sG moG sC moC => sG = sG0 /\ sC = sC0 /\ R sG moG sC moC.
