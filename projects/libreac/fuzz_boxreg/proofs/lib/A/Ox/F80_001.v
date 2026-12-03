(* Modified by Theorem Labs, 2026-10: copied from plugin-hostd/fuzz_reply (theorem-labs/oss-verify-proofs@6d15d8457aee) to libreac/fuzz_boxreg: module paths changed, no other change. *)
(* Ported from: theorem-labs/oss-verify-proofs@6d15d8457aee proofs/omx-clap-core/fuzz_state/lib/A/Ox/F80_001.v.
   Changes (a Theorem Labs lane, 2026-10-29): module path fuzz_state -> fuzz_reply; no address numerals. *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* [comment removed for export] *)
From Stdlib Require Import PArray Uint63.
Fixpoint flush_loop (n : nat) (acc : int) : int :=
  match n with
  | O => acc
  | S k => flush_loop k (PArray.length (PArray.make 4194303 acc))
  end.
Lemma gc_flush : flush_loop 80 0 = 4194303%uint63.
Proof. vm_cast_no_check (@eq_refl int 4194303%uint63). Qed.
