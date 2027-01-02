(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/BOBB/Z_bkit2.v from live:BOBB/Z_bkit2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac gdecide_true :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    try guard_al c; try guard_notb c; try (rewrite xor_guard by lia); try (rewrite xor_guard1 by lia); try (rewrite xor_guard_sub by lia);
    try (rewrite xor_guard_idx by lia); try (rewrite slti0_false by lia); try (rewrite !slt_lxor by lia); try guard_b2z;
    lazymatch goal with |- evt _ _ (MS _ _ (if ?c' then _ else _) _ _ _ _) =>
      first [ br_true
            | replace c' with true; [cbv iota| symmetry; apply (proj2 (Bool.negb_true_iff _)); apply ltu_neg_false; lia]
            | replace c' with true; [cbv iota| symmetry; apply (proj2 (Bool.negb_true_iff _)); apply eqb_neg_false; lia]
            | replace c' with true; [cbv iota| symmetry; apply (proj2 (Bool.negb_true_iff _)); apply eqb_neg_false'; lia] ] end
  end.

Ltac gTi := zs2; gdecide_true.

Ltac bstepi T :=
  ustep T;
  try (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | gdecide_true ] end).
Ltac bwalki X T := let x := eval cbv in X in
  repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 x) _ _ _ _) => fail | _ => bstepi T end).
