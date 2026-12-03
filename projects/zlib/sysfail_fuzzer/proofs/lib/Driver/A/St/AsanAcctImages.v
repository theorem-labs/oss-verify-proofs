(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AsanAcctImages to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AS/AsanAcctImages.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State.


Require Import OSSVerify.zlib.sysfail_fuzzer.images.Plain.
Require Import OSSVerify.zlib.sysfail_fuzzer.images.Asan.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AsanAcct.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

 
Notation Src_0_loaded_segments := Plain_loaded_segments.
Definition Src_0_top : Z := (ltac:(let v := eval vm_compute in (Z.of_N (seg_base Plain_segment_003 + seg_size Plain_segment_003)) in exact v))%Z.
Lemma Src_0_wx_nowrap : wx_segs_nowrap Src_0_loaded_segments.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.
Lemma Src_0_segs_below : segs_below_b Src_0_loaded_segments Src_0_top = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Src_0_H_off_above : forall H : word -> bool,
  (forall a, H a = true -> (Src_0_top <= bv_unsigned a)%Z) ->
  H_off_segments Src_0_loaded_segments H.
Proof. intros H Ha. exact (H_off_segments_above _ H _ Src_0_segs_below Ha). Qed.
Lemma Src_0_H_off_mkH : forall L A,
  ranges_from_b L Src_0_top = true -> H_off_segments Src_0_loaded_segments (mkH L A).
Proof. intros L A HL. exact (H_off_segments_mkH _ L A _ Src_0_segs_below HL). Qed.

 
Definition Asan_top : Z := (addr! (AddrAS.img_hi))%Z.
Lemma Asan_wx_nowrap : wx_segs_nowrap Asan_loaded_segments.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.
Lemma Asan_segs_below : segs_below_b Asan_loaded_segments Asan_top = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Asan_H_off_above : forall H : word -> bool,
  (forall a, H a = true -> (Asan_top <= bv_unsigned a)%Z) ->
  H_off_segments Asan_loaded_segments H.
Proof. intros H Ha. exact (H_off_segments_above _ H _ Asan_segs_below Ha). Qed.
Lemma Asan_H_off_mkH : forall L A,
  ranges_from_b L Asan_top = true ->
  H_off_segments Asan_loaded_segments (mkH L A).
Proof. intros L A HL. exact (H_off_segments_mkH _ L A _ Asan_segs_below HL). Qed.
