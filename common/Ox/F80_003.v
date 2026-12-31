(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: made from projects/varnish/esi_parse_fuzzer/proofs/lib/Ox/F80_003.v at
   a8cc535bbc1c7a8e3dd54171328c87334bfc5f9a, SHA-256 307e575d372ce6b0e9e3bfd391e79f38922e6e244594f3b37d658b043b1af392;
   its module paths are those of the shared proof library. *)
(* [comment removed for export] *)
Require OSSVerify.Common.Ox.F80_002.
From Stdlib Require Import PArray Uint63.
Fixpoint flush_loop (n : nat) (acc : int) : int :=
  match n with
  | O => acc
  | S k => flush_loop k (PArray.length (PArray.make 4194303 acc))
  end.
Lemma gc_flush : flush_loop 80 0 = 4194303%uint63.
Proof. vm_cast_no_check (@eq_refl int 4194303%uint63). Qed.
