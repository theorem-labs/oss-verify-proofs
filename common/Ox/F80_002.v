(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: made from projects/varnish/esi_parse_fuzzer/proofs/lib/Ox/F80_002.v at
   a8cc535bbc1c7a8e3dd54171328c87334bfc5f9a, SHA-256 1bd63164edaddeb475dd8991439e961d4e7ca0de81271ebd8670413dba3d8569;
   its module paths are those of the shared proof library. *)
(* [comment removed for export] *)
Require OSSVerify.Common.Ox.F80_001.
From Stdlib Require Import PArray Uint63.
Fixpoint flush_loop (n : nat) (acc : int) : int :=
  match n with
  | O => acc
  | S k => flush_loop k (PArray.length (PArray.make 4194303 acc))
  end.
Lemma gc_flush : flush_loop 80 0 = 4194303%uint63.
Proof. vm_cast_no_check (@eq_refl int 4194303%uint63). Qed.
