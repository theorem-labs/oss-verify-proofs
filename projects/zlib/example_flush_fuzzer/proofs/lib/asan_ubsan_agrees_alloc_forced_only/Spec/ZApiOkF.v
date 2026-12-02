(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZApiC ZApiF ZInstF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZApiOkF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZBF_MAX : Z := 2 * ZF_MAX.

Record zapiF_ok (za : zapiF) : Prop := mkZapiFOk {
  zfo_sizes : Forall (fun n => 0 < n <= 65536)
                     [zf_dstate za; zf_dwin za; zf_dprev za; zf_dhead za; zf_dpend za; zf_isize za; zf_wsize za];
  zfo_bound : forall n, 1 <= n <= ZF_MAX -> n < zf_bound za n <= ZBF_MAX
}.

Definition the_zapiF_ok : zapiF_ok the_zapiF :=
  mkZapiFOk the_zapiF ZApiOkF.zinstF_sizes ZApiOkF.zinstF_bound.
