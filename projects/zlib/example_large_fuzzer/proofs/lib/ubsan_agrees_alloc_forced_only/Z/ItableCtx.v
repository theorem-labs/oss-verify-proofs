(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: the licence lines above are added from the deleted file
   projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Z/ItableCtx.v,
   SHA-256 cd1834a23ea0f13bda6fd587b171e269a7b81f08da69bbd8ed390fb0e32617ba, with the same code but for folder names. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition ty_code (t : codetype) : Z := match t with CODES => 0 | LENS => 1 | DISTS => 2 end.

Set Implicit Arguments.
Unset Implicit Arguments.

(* [comment removed for export] *)
Definition LFall (sp FR WP WN TB TN TP BP : Z) : franges := [(sp, FR); (WP, 2 * WN); (TB, 4 * TN); (TP, 8); (BP, 4)].
Definition LF0 (sp FR : Z) : franges := [(sp, FR)].
Definition LF1 (sp FR WP WN : Z) : franges := [(sp, FR); (WP, 2 * WN)].

(* [comment removed for export] *)
Definition slots_ok (sp : Z) (l : list (Z * nat * Z)) : Prop :=
  forall e, In e l -> let '(o, w, _) := e in 0 <= o /\ sp + o + Z.of_nat w <= 2 ^ 64.
Definition SVok (sp ARlo ARhi : Z) (SV : list (Z * nat * Z)) : Prop :=
  fslots_miss SV ARlo (ARhi - ARlo) = true /\ slots_ok sp SV.

Section Facts.

End Facts.
