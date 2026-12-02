(* unit-d            (M0 inflate bridge): the rt_inflate arm with its model facts discharged. NEW file. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrRT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrRT2
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrFacts.
Open Scope Z_scope.

Section C.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem rt_inflate_closed : forall (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool) (istk : Z),
  istk = Z_INFLATE_STACK -> rt_inflate_specU cu u2win istk.
Proof. intros cu u2win istk H. exact (rt_inflate_br cu u2win istk H zfacts_proof). Qed.
End C.
