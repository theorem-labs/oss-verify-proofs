(** * ZL2.RtMSpecAPair — road (A) A1,          's        asks (a) and (c): the ASan allocator as A4's [rt_alloc]
      record, and the ASan program as A4's generic program at it, by conversion (              ,           ).
    - [alA]: RtPairA.mkAlloc raw_mallocA raw_freeA g_malloc_sA g_free_sA (the driver's pair and the harness's pair);
    - [rzc_g_A], [rt_prog_g_A], [rt_main_g_A]: RtPairA's generic texts at [alA] ARE RtMSpecA's rzc_specA / rt_prog_sA
      and Driver_ifaceA's rmain_stmtA model term (eq_refl), as RtPairA's three Examples are at alP. A5 needs no
      conversion lemma.
    NEW. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtMSpec RtMSpecA RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_ifaceA.
Import ListNotations.

Section PairAA.
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : AsanRes}.

(** the ASan allocator pair as A4's record *)
Definition alA : rt_alloc := mkAlloc raw_mallocA raw_freeA g_malloc_sA g_free_sA.

Example rzc_g_A : forall cu u2win, rzc_g alA cu u2win = rzc_specA cu u2win.
Proof. intros. exact eq_refl. Qed.

Example rt_prog_g_A : forall cu u2win fuel d, rt_prog_g alA cu u2win fuel d = rt_prog_sA cu u2win fuel d.
Proof. intros. exact eq_refl. Qed.

(** r2 (             ): at the ASan image's read stage [pstageA], as rmain_stmtA r2 reads *)
Example rt_main_g_A : forall cu u2win fuel argv,
  rt_main_g alA cu u2win pstageA fuel argv
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io
      raw_mallocA raw_freeA pstageA Prog.alloc_init
      (run_gA (rt_prog_sA cu u2win fuel)) Prog.alloc_count argv.
Proof. intros. exact eq_refl. Qed.

End PairAA.
