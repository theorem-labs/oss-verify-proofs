(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: flia, slia and zt_ins from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/ZBridge.v line 82, projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Step.v line 150 and projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Tac.v lines 810-818 at theorem-labs/oss-verify-proofs@07c9dc0b0c67, copied as flia_sk, slia_sk and zt_ins_sk for GzU/UGzSeek.v: each lia call follows sk_prune (written here), flia's last alternative (lia over the whole context) is dropped, and zt_ins's inside-test alternatives are reordered. *)
(** * GzU.UTacSk — the pruned arithmetic of gzseek's walk (GzU.UGzSeek)

    The range side goals of the walk ([0 <= e < 2 ^ 64] for a register value), the stores' interval checks and
    the trap branches are linear facts about the handle's fields, the frame and the offset; they need none of the
    hypotheses that make the arithmetic case-split (implications, disjunctions, negations, boolean connectives,
    [Z.max], [Z.min]).  [sk_prune] drops them.  [flia_sk] and [slia_sk] call [lia] only after [sk_prune] and have
    no fallback: a goal that needs a dropped hypothesis fails.  [zt_ins_sk]'s inside test uses only the pruned
    calls; when they fail it takes its not-inside branch. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
Import ListNotations.
Open Scope Z_scope.

Ltac sk_prune :=
  repeat match goal with
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => clear H end end
  | H : _ \/ _ |- _ => clear H
  | H : ~ _ |- _ => clear H
  | H : @eq bool ?l _ |- _ =>
      lazymatch l with context [andb _ _] => clear H | context [orb _ _] => clear H | context [negb _] => clear H end
  | H : ?T |- _ => lazymatch T with context [Z.max _ _] => clear H | context [Z.min _ _] => clear H end
  end.
Ltac flia_sk := first [ assumption | sk_prune; slim; lia ].
Ltac slia_sk := first [ exact I | sk_prune; lia | split; [ sk_prune; lia | exact I ] ].
Ltac zt_ins_sk Wq A sT k kfail :=
  lazymatch goal with
  | I : zins Wq A sT |- _ => k I
  | _ : znot (zins Wq A sT) |- _ => kfail
  | _ => let I := fresh "zhI" in
         tryif assert (I : zins Wq A sT) by (unfold zins; first [ cbn [inside]; simpl_sizes; slia | sk_prune; lia | simpl_sizes; slia ])
         then (zh_settle I; k I)
         else (let N := fresh "zhN" in assert (N : znot (zins Wq A sT)) by exact I; zh_settle N; kfail)
  end.
