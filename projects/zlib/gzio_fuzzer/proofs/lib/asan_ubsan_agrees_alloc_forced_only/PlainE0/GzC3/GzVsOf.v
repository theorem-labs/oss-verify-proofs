(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Spec/Malloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 8 of its 12 lines of code are new or changed and 940 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/plain_halts_any_exit/GzC3/GzVsOf.v of this fuzz target, with its module paths changed; 2 of its 13 lines of code are new or changed and 1 line of the source is left out. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** The instance's [gvsnprintf]: the text of printf's pieces, for the format without its NUL. *)
Definition gvs_of (FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z)) (fmt : list Z) (args : list gz_arg)
    : option (list Z) :=
  match PrintfModel.printf_pieces_f FPP (fmt ++ [0]) (map gz_parg args) with
  | Some (ps, _) => Some (concat ps)
  | None => None
  end.
