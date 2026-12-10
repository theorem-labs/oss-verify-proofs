(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YM0b.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YM0b.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YM0b.v for ffmpeg_AV_CODEC_ID_ANULL_DEC_fuzzer, with its module paths changed. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
Open Scope Z_scope.
Definition SRC_LIM_MIN : Z := 2 ^ 34.
Lemma SRC_LIM_MIN_le_source : SRC_LIM_MIN <= source_alloc_limit.
Proof. unfold SRC_LIM_MIN, source_alloc_limit. cbn. lia. Qed.
Lemma SRC_LIM_MIN_le_target : SRC_LIM_MIN <= target_alloc_limit.
Proof. unfold SRC_LIM_MIN, target_alloc_limit. cbn. lia. Qed.
Lemma SRC_LIM_MIN_le_shipped : SRC_LIM_MIN <= ShippedBudgets.lim_source.
Proof. exact SRC_LIM_MIN_le_source. Qed.
