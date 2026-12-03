(* SPDX-License-Identifier: MIT *)
(** * Gz.GzClose — the reference model of zlib's gzclose.c

    gzclose(file): [gzclose_r] for a read file, [gzclose_w] otherwise (zlib is built with compression,
    so NO_GZCOMPRESS is unset). *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRead.
Local Open Scope Z_scope.

Section Close.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable gfuel : nat.

Definition gzclose (f : option (gzst ptr DS IS)) : M (option (gzst ptr DS IS) * Z)%type :=
  match f with
  | None => gret ops (None, Z_STREAM_ERROR)
  | Some g => if g_mode g =? GZ_READ then gzclose_r ops f else gzclose_w ops gfuel f
  end.

End Close.
