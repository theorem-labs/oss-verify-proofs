(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_fsbsec.v, from W5A md5                                  *)
(*             ,                   (the RTB malloc lift, the secondary path).  NEW.
   The secondary allocator's footprint sets miss the FSB grant and its shadow: W_1s (the grant, its shadow, the thread's
   two secondary words, the secondary statics, the chunk-table head, the stack) and W_T / W_S (RT_malsec_T: the chunk or
   the user part and their shadows, the cache counters, the static allocator state, the depot, the chunk table, the
   stack). The fresh grant P is apart from the FSB grant by rv_grant_apart (sgrant_ok against the startup grants). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malsec_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malsec_T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malsec_rev.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbfp.
Import ListNotations.
Open Scope Z_scope.

Section Sec.
Variables (Σ : rtsA) (B n P : Z).
Hypothesis LO : layout_ok (lay Σ).
Hypothesis GP : grant_ok (lay Σ) P (smsz n).
Hypothesis AP : apart P (smsz n) (l_FSB (lay Σ)) kFakeStackSize.
#[local] Notation L := (lay Σ).

Lemma fsb_W_S : fsb_miss_pair L (W_S Σ B n P).
Proof using LO GP AP.
  pose proof (fg_dnb_ssb L LO) as (GD & AD & GS & AS). pose proof GP as (G0 & _ & G2 & _).
  unfold W_S.
  apply (fsb_grant_k' L LO _ _ _ _ _ GP AP); [lia| lia|].
  apply (fsb_grant_shad L LO _ _ _ _ _ GP AP); [lia| lia|].
  apply (fsb_T L LO); [lia| lia|].
  apply (fsb_static L LO); [unfold INST, g_instance, SEGTOP_A; lia| right; unfold INST, g_instance; lia|].
  apply (fsb_static L LO); [unfold SEGTOP_A; lia| right; lia|].
  apply (fsb_grant_k L LO _ _ _ _ _ GD AD); [lia| lia|].
  apply (fsb_grant_k L LO _ _ _ _ _ GS AS); [lia| change (2 ^ 23) with 0x800000; lia|].
  apply (fsb_PAB L LO); [lia| lia|].
  apply (fsb_stack L LO); [lia|].
  apply fsb_miss_pair_nil.
Qed.

Lemma fsb_W_T : fsb_miss_pair L (W_T Σ B n P).
Proof using LO GP AP.
  pose proof (fg_dnb_ssb L LO) as (GD & AD & GS & AS). pose proof GP as (G0 & _ & G2 & _).
  unfold W_T.
  apply (fsb_grant_k' L LO _ _ _ _ _ GP AP); [lia| lia|].
  apply (fsb_grant_shad L LO _ _ _ _ _ GP AP); [lia| lia|].
  apply (fsb_T L LO); [lia| lia|].
  apply (fsb_static L LO); [unfold SEGTOP_A; lia| right; lia|].
  apply (fsb_grant_k L LO _ _ _ _ _ GD AD); [lia| lia|].
  apply (fsb_grant_k L LO _ _ _ _ _ GS AS); [lia| change (2 ^ 23) with 0x800000; lia|].
  apply (fsb_stack L LO); [lia|].
  apply fsb_miss_pair_nil.
Qed.

Lemma fsb_W_1s : forall usp, fsb_miss_pair L (W_1s Σ n P usp).
Proof using LO GP AP.
  intros usp. pose proof GP as (G0 & _ & G2 & _).
  unfold W_1s.
  apply (fsb_grant_k' L LO _ _ _ _ _ GP AP); [lia| lia|].
  apply (fsb_grant_shad L LO _ _ _ _ _ GP AP); [lia| lia|].
  apply (fsb_T L LO); [lia| lia|].
  apply (fsb_static L LO); [unfold INST, g_instance, SEGTOP_A; lia| right; unfold INST, g_instance; lia|].
  apply (fsb_PAB L LO); [lia| lia|].
  apply (fsb_stack L LO); [lia|].
  apply fsb_miss_pair_nil.
Qed.

End Sec.
