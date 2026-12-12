(* [comment removed for export] *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.ZApi asan_agrees.Spec.ZHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.Z.ZApiInst plain_halts.Z.ZApiOk.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition the_zapi : zapi := ZApiInst.zinst.
Definition the_zapi_ok : zapi_ok the_zapi := ZApiOk.zinst_ok.

Global Opaque the_zapi.
