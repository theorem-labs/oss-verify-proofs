(* SPDX-License-Identifier: MIT *)
(** The theorems of [Statements] about this AddressSanitizer build, each from the theorem of this library
    that states it over the library's own names for the memory images. The files of the World folder make each
    of these names the repository's image of the same build, which the lemmas [plain_image] and [asan_ubsan_image]
    check by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require
  Src_zlib_zlib_uncompress3_fuzzer_repro Tgt_zlib_uncompress3_fuzzer_both.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only Require BaseBothU2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_halts Require BothHaltsOkrCore.

Lemma plain_image :
  mkImage Src_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments Src_zlib_zlib_uncompress3_fuzzer_repro.M.init_pc
    Src_zlib_zlib_uncompress3_fuzzer_repro.M.phdrs = Images.plain.
Proof. reflexivity. Qed.

Lemma asan_ubsan_image :
  mkImage Tgt_zlib_uncompress3_fuzzer_both.M.loaded_segments Tgt_zlib_uncompress3_fuzzer_both.M.init_pc
    Tgt_zlib_uncompress3_fuzzer_both.M.phdrs
  = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_agrees_alloc_forced_only_holds : Statements.asan_ubsan_agrees_alloc_forced_only.
Proof.
  unfold Statements.asan_ubsan_agrees_alloc_forced_only. rewrite <- plain_image, <- asan_ubsan_image. exact
    BaseBothU2.base_both_u3.
Qed.

Theorem asan_ubsan_halts_any_exit_holds : Statements.asan_ubsan_halts_any_exit.
Proof. unfold Statements.asan_ubsan_halts_any_exit. rewrite <- asan_ubsan_image. exact BaseBothU2.halts_both_u3. Qed.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof. unfold Statements.asan_ubsan_halts. rewrite <- asan_ubsan_image. exact BothHaltsOkrCore.halts_both_okr. Qed.
