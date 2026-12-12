(* [comment removed for export] *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.ZApi asan_agrees.Spec.ZHarness asan_agrees.Spec.ZApiL asan_agrees.Spec.ZHarnessL asan_agrees.Spec.ZApiC asan_agrees.Spec.ZHarnessC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.Z.ZApiInstC plain_halts.Z.ZApiOkC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Import ListNotations.
Open Scope Z_scope.

Definition the_zapiC : zapiC := ZApiInstC.zinstC.
Definition the_zapiC_ok : zapiC_ok the_zapiC := ZApiOkC.zinstC_ok.

Global Opaque the_zapiC.
