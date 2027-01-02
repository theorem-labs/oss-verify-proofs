(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Ltac2 Require Import Ltac2 Constr.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay KRzUD.

Ltac2 expand (p : constr * constr) : (constr * constr) list :=
  let (a, b) := p in
  lazy_match! a with
  | Z.pos ?pa =>
      lazy_match! b with
      | Z.pos ?pb => [(a, b); (pa, pb); (constr:(N.pos $pa), constr:(N.pos $pb))]
      | _ => [(a, b)]
      end
  | _ => [(a, b)]
  end.

Ltac2 kr_run_zp (ps : (constr * constr) list) (tab : string) (secs : string list) (s : string) : unit :=
  KRzUD.run_rw (List.flat_map expand ps) tab secs s.
