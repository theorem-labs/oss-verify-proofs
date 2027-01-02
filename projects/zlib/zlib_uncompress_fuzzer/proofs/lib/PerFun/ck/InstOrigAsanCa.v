(* SPDX-License-Identifier: MIT *)
(** * ck/InstOrigAsanCa: the soundness of classifier A of the ASan build, proved

    Classifier A is about the programs without the zlib patch.  One fact about them comes from the older library
    beside this one: [UnpW.BaseAsanU1.base_asan_plain_u1] says that the plain and the ASan program without the patch
    have the same traces and reach no error.  The statement follows, because the classifier program accepts every
    input ([ClsTops.cls_walk]).  No other walk is needed, so this file loads none.

    [ck/InstOrigAsanUbsanCa] is the same for the ASan+UBSan build.  It is a file of its own, because each of the two
    facts loads about 1,300 files of the older library, and hardly any of them are the same.

    This file declares no axiom and no parameter, and no proof is left open. *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Core Require Import Shapes ClassifierShapes.
From OSSVerify.zlib.zlib_uncompress_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require OGen ClsTops.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW Require BaseAsanU1.

(** The older fact, about the repository's images. *)
Lemma base_orig_asan :
  strong_universal_error_free_T_scfg alloc_forced_cfg Images.plain_original Images.asan_original.
Proof. exact asan_agrees_alloc_forced_only.UnpW.BaseAsanU1.base_asan_plain_u1. Qed.

Theorem asan_ca_sound_holds : Statements.asan_ca_sound.
Proof.
  apply classifies_good_inputs_sound_of_classifies. rewrite classifies_is_lps.
  apply (OGen.decides_of_accepts_all _ _ ClsTops.cls_walk). intros f Hf en1 en2 H1 H2.
  exact (base_orig_asan en1 en2 _ H1 H2 Hf).
Qed.
