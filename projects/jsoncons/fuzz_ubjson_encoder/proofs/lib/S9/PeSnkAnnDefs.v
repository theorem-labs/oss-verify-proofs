(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From stdpp.bitvector Require Import definitions.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.StoreOk S8.AsanAcct S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx S8.L5Defs S8.L5Core S8.L5DefsA S9.asan.L5CoreAS9.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PmLayout PmLayoutA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PmModel S8.PmSpecs S9.PmSpecsA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module PESKAND.
Section Specs.
Variable segs : list Segment.

Definition bhdr (M : word -> option byte) (v b n c : Z) : Prop :=
  L5.defined M v 24 /\ L5.u64_at segs M v b /\ L5.u64_at segs M (v + 8) (b + n) /\ L5.u64_at segs M (v + 16) (b + c)
  /\ 0 <= n <= c /\ 1 <= c /\ 4096 <= b /\ b mod 16 = 0 /\ L5.defined M b c.

Definition bat (M : word -> option byte) (v b n c : Z) : Prop :=
  L5.defined M v 24 /\ PMSPA.accA M v 24 /\ L5.u64_at segs M v b /\ L5.u64_at segs M (v + 8) (b + n) /\ L5.u64_at segs M (v + 16) (b + c)
  /\ 0 <= n <= c /\ 1 <= c /\ 4096 <= b /\ b mod 16 = 0 /\ L5.defined M b c /\ PMSPA.accA M b n /\ PMSPA.annA M b n c.
End Specs.
End PESKAND.
