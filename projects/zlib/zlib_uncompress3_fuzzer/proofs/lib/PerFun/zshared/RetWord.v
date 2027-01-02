(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. No Anthropic licence header is applied to this file. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/RetWord.v,
   SHA-256 e5b493c511f67450dc1b9267de9e86d51fd337aa35599746e2bb27f50e1075a7; with the module paths of this target. *)
(* The code of a function that only returns: the one instruction word of `ret`. *)
From Stdlib Require Import ZArith.ZArith Lists.List.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More.
Import Stdlib.Lists.List.ListNotations.

Notation ret_code := [OffsetPairAnd3More.CodeAt.IW 0x00008067%Z] (only parsing).
