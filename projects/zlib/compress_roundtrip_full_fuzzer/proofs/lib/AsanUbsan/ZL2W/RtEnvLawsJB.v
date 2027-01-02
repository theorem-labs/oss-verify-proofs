(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtEnvLawsJB.v from ZL2W/RtEnvLawsJ.v, stage md5                                  *)
(** * ZL2W.RtEnvLawsJB — the J companions of the env laws my walks apply between calls (g-residue,           ;
            's ghost-equivalence route).  NEW.  STATEMENTS ONLY (RtEnvAXLawsJ proves them at RtEnvBX).
    My M2 / M3 walks are generic in env, so each env-producing law step needs its twin on the ghost invariant
    [envGJ Σg ..] (GzCallJB r2): the six env-producing laws (GzEnvLaws' law_perm / law_own_write / law_push / law_pop /
    law_client_write, RtM2FsB's law_sha_own (LA6)), each with the same premises, the env premise and conclusion read
    at the ghost.  The laws' frame halves stay with the laws themselves.  [lawJ_gl_env]: the link gives env.
    [lawJ_cwl] (                     ): the harness walks' combined write L_cwl (the stack, the owned blocks and a
    list of client blocks), the seventh. *)

From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section LawsJ.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
Variable gl : RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Local Notation envG := (GzCallJB.envGJ RT gl).

Definition lawJ_gl_env : Prop :=
  forall Σ c s m O sp tp lo, gl Σ c s m O sp tp lo -> env c s m O sp tp lo.

Definition lawJ_perm : Prop :=
  forall Σg c s m O O' sp tp lo, Permutation O O' -> envG Σg c s m O sp tp lo -> envG Σg c s m O' sp tp lo.

Definition lawJ_own_write : Prop :=
  forall Σg c s m m' O sp tp lo,
  envG Σg c s m O sp tp lo -> munch ((lo, bv_unsigned sp) :: fp_of addr O) m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> envG Σg c s m' O sp tp lo.

Definition lawJ_push : Prop :=
  forall Σg c s m m' O sp sp' tp lo,
  envG Σg c s m O sp tp lo -> lo <= bv_unsigned sp' <= bv_unsigned sp ->
  munch ((lo, bv_unsigned sp) :: fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  envG Σg c s m' O sp' tp lo.

Definition lawJ_pop : Prop :=
  forall Σg c s m O sp sp' tp lo s0 m0 O0,
  envG Σg c s m O sp' tp lo -> env c s0 m0 O0 sp tp lo ->
  bv_unsigned sp' <= bv_unsigned sp -> stk psegs m (bv_unsigned sp') (bv_unsigned sp) ->
  envG Σg c s m O sp tp lo.

Definition lawJ_client_write : Prop :=
  forall Σg c s m m' O sp tp lo E n,
  envG Σg c s m O sp tp lo -> client c s sp E n -> munch [(E, E + n)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> envG Σg c s m' O sp tp lo.

Definition lawJ_sha_own : Prop :=
  forall Σg c s m m' O sp tp lo A n W,
  envG Σg c s m O sp tp lo -> 0 < n ->
  ((lo <= A /\ A + n <= bv_unsigned sp) \/ (ffr c s A /\ n = rta_ff_size)) ->
  munch W m m' -> sub_fp W [sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  envG Σg c s m' O sp tp lo.

Definition lawJ_cwl : Prop :=
  forall Σg c s m m' O sp tp lo (Xc : list (Z * Z)),
  envG Σg c s m O sp tp lo -> Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) Xc ->
  munch ((lo, bv_unsigned sp) :: Xc ++ fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  envG Σg c s m' O sp tp lo.

Definition env_lawsJ : Prop :=
  lawJ_gl_env /\ lawJ_perm /\ lawJ_own_write /\ lawJ_push /\ lawJ_pop /\ lawJ_client_write /\ lawJ_sha_own
  /\ lawJ_cwl.

End LawsJ.
