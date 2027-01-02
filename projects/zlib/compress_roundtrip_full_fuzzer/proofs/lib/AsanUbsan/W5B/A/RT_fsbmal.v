(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_fsbmal.v, from W5A md5                                  *)
(*             ,                   (the RTB malloc lift: malloc's footprint sets miss the fake-stack grant).  NEW.
   The primary allocation core's footprint W_mal (RT_malart: the class's per-thread cache word, the thread's cache
   counters, the static allocator state, the depot's node block and stack store, the chunk and its shadow, the stack
   below the caller) misses the FSB grant and its shadow. Kept apart from RT_fsbgeo, which the refill reads, because
   RT_malart sits above the refill. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malart.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
Import ListNotations.
Open Scope Z_scope.

Lemma fsb_W_mal : forall L, layout_ok L -> forall c AB S usp, 1 <= c <= 31 ->
  l_PRB L <= AB -> AB + S <= l_PRB L + 0x2000011000 ->
  fsb_miss_pair L (W_mal (l_T L) c (l_DNB L) (l_SSB L) AB S (l_ACEIL L) usp).
Proof.
  intros L LO c AB S usp Hc H1 H2. pose proof (fg_dnb_ssb L LO) as (GD & AD & GS & AS).
  unfold W_mal.
  apply (fsb_T L LO); [unfold pc_addr; lia| unfold pc_addr; lia|].
  apply (fsb_T L LO); [lia| lia|].
  apply (fsb_static L LO); [unfold SEGTOP_A; lia| right; lia|].
  apply (fsb_grant_k L LO _ _ _ _ _ GD AD); [lia| lia|].
  apply (fsb_grant_k L LO _ _ _ _ _ GS AS); [lia| change (2 ^ 23) with 0x800000; lia|].
  apply (fsb_prb L LO); [lia| lia|].
  apply (fsb_prb_shad L LO); [lia| lia|].
  apply (fsb_stack L LO); [lia|].
  apply fsb_miss_pair_nil.
Qed.
