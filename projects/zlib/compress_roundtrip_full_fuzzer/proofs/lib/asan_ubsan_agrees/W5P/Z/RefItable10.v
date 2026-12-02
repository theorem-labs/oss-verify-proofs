(* w5-carry r2 (unit-d): Z/RefItable10.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableModel3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableRod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefItable1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefItable4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefItable5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefItable6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefItable7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefItable8.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefItable9.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma shl32c_shr31 : forall d c k, c = k * 4294967296 -> (d * 2 ^ 32 + c) / 2 ^ 31 = 2 * (d + k).
Proof.
  intros d c k ->. replace (d * 2 ^ 32 + k * 4294967296) with ((2 * (d + k)) * 2 ^ 31) by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.
Lemma shl32c_shr31' : forall d c k, c = k * 4294967296 -> 0 <= d + k < 2 ^ 31 ->
  (d * 2 ^ 32 + c) mod 2 ^ 64 / 2 ^ 31 = 2 * (d + k).
Proof.
  intros d c k Hc Hb. rewrite Z.mod_small by (subst c; split; [nia|]; change (2 ^ 64) with (2 ^ 31 * 2 ^ 33); nia).
  apply shl32c_shr31. exact Hc.
Qed.

Ltac norm_shl32 :=
  repeat match goal with
  | |- context [(?d * 2 ^ 32 + ?c) mod 2 ^ 64 / 2 ^ 31] =>
      let k := eval vm_compute in (c / 4294967296) in
      rewrite (shl32c_shr31' d c k eq_refl) by lia
  | |- context [(?d * 2 ^ 32 + ?c) / 2 ^ 31] =>
      let k := eval vm_compute in (c / 4294967296) in
      rewrite (shl32c_shr31 d c k eq_refl)
  end.

Section Walk.

Local Ltac lia2 := rewrite ?Z.pow_1_r in *; lia.

End Walk.
