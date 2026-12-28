(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: made from projects/varnish/esi_parse_fuzzer/proofs/lib/Lib/Dieta54.v at
   a8cc535bbc1c7a8e3dd54171328c87334bfc5f9a, SHA-256 8368dca37cbedd871fcd04b39608ef7a89c8a20111197f5de05224dad2e05b01;
   its module paths are those of the shared proof library. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith Lia.
From Stdlib Require Import Zify PreOmega.
From OSSVerify.Common.Lib Require Import LiaTwx2 DietDL3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac dl_first := DietDL3.dl_solve.
Ltac dlia :=
  first [ dl_first
        | zify_prune; zify_noeuclid; Z.euclidean_division_equations_cleanup; xlia zchecker
        | zify_prune; Zify.zify; xlia zchecker
        | Zify.zify; xlia zchecker ].

Local Open Scope Z_scope.
Goal forall a b c : Z, a + 8 <= b -> b <= c -> a + 4 <= c /\ a <= a + 4.
Proof. intros. dlia. Qed.
Goal forall a b : Z, a * b = b * a.
Proof. intros. Fail dl_first. dlia. Qed.
