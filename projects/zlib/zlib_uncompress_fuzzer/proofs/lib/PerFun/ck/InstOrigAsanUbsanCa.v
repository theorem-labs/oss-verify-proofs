(* SPDX-License-Identifier: MIT *)
(** * ck/InstOrigAsanUbsanCa: the soundness of classifier A of the ASan+UBSan build, proved

    As [ck/InstOrigAsanCa], for the ASan+UBSan build: [UnpW.BaseBothU1.base_both_plain_u1] of the older library beside
    this one says that the plain and the ASan+UBSan program without the zlib patch have the same traces and reach no
    error, and the classifier program accepts every input ([ClsTops.cls_walk]).

    This file declares no axiom and no parameter, and no proof is left open. *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Core Require Import Shapes ClassifierShapes.
From OSSVerify.zlib.zlib_uncompress_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require OGen ClsTops.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW Require BaseBothU1.

(** The older fact, about the repository's images. *)
Lemma base_orig_asan_ubsan :
  strong_universal_error_free_T_scfg alloc_forced_cfg Images.plain_original Images.asan_ubsan_original.
Proof. exact asan_ubsan_agrees_alloc_forced_only.UnpW.BaseBothU1.base_both_plain_u1. Qed.

Theorem asan_ubsan_ca_sound_holds : Statements.asan_ubsan_ca_sound.
Proof.
  unfold Statements.asan_ubsan_ca_sound. rewrite ClsTops.cls_a_asan_ubsan_is.
  apply classifies_good_inputs_sound_of_classifies. rewrite classifies_is_lps.
  apply (OGen.decides_of_accepts_all _ _ ClsTops.cls_walk). intros f Hf en1 en2 H1 H2.
  exact (base_orig_asan_ubsan en1 en2 _ H1 H2 Hf).
Qed.
