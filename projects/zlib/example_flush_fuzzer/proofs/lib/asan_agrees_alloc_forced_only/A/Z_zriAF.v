(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI ZSyncRel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface D_kit Zlib_iface ZG_dview ZG_drep ZG_irep Z_dimgA Z_iimgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition IRELF (s_a : inflate_state) (x : istream) : Prop := ICALLF s_a (iz_s x).

Definition zr_iAF (m : mem) (S : Z) (ch : list (Z * Z)) (x : istream) : Prop :=
  exists (L : ilay) (sa : inflate_state),
    ch = ichunks L sa /\ il_S L = S /\ IREPq haII asegs m L sa (iz_z x) /\ IRELF sa x /\ ATY sa /\ PATIqF sa.
