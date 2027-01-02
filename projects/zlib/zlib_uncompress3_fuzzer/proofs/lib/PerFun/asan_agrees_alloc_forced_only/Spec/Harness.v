(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Harness.v, SHA-256
   6cb390d2af23be705658780b6fcce90ea2ba2da5eb61f9b0f606338fe9099a62; only the library's path; names of files that are
   joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Harness.v, SHA-256
   acaf8f47f23c86979ddfc7d2ef191316eec21f2f52d525461f2a244600331c66; with the module paths of this target. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Section Harness.
Context {St ptr : Type}.
Variable malloc : Z -> M St (option ptr).
Variable free : ptr -> M St unit.
Variable script : list Z -> list Z.

Fixpoint alloc_all (ns : list Z) (acc : list ptr) : M St (list ptr) :=
  match ns with
  | [] => mret acc
  | n :: ns' => r <- malloc n ;; match r with Some p => alloc_all ns' (p :: acc) | None => mret acc end
  end.

Fixpoint free_all (ps : list ptr) : M St unit :=
  match ps with
  | [] => mret tt
  | p :: ps' => free p ;;; free_all ps'
  end.

Definition fuzz_one (data : list Z) : M St Z :=
  ps <- alloc_all (script data) [] ;; free_all ps ;;; mret 0.

End Harness.
