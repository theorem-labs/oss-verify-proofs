(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/Prog.v, SHA-256
   e0d180475ee0e21c0d9482e0af427c3a4a469f8924b76fa37de1b8f69d3a4f7c; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.


Inductive M (A : Type) : Type :=
| MRet (a : A)
| MOut (bs : list byte) (k : M A)
| MExit (code : Z)
| MTry (k : bool -> M A).

Arguments MRet {A} a.
Arguments MOut {A} bs k.
Arguments MExit {A} code.
Arguments MTry {A} k.

Fixpoint mbind {A B : Type} (m : M A) (f : A -> M B) : M B :=
  match m with
  | MRet a => f a
  | MOut bs k => MOut bs (mbind k f)
  | MExit c => MExit c
  | MTry k => MTry (fun b => mbind (k b) f)
  end.

Declare Scope mprog_scope.
Notation "'do' x <- m ; k" := (mbind m (fun x => k))
  (at level 200, x name, m at level 100, k at level 200, only parsing) : mprog_scope.
Notation "m ;;; k" := (mbind m (fun _ => k))
  (at level 100, right associativity, only parsing) : mprog_scope.
Local Open Scope mprog_scope.

Definition out (bs : list byte) : M unit := MOut bs (MRet tt).


Definition blk := N.


