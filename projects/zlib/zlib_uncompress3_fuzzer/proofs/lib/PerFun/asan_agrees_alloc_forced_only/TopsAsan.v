(* SPDX-License-Identifier: MIT *)
(** The theorems of [Statements] about this AddressSanitizer build, each from the theorem of this library
    that states it over the library's own names for the memory images. The files of the World folder make each
    of these names the repository's image of the same build, which the lemmas [plain_image] and [asan_image]
    check by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require
  Src_zlib_zlib_uncompress3_fuzzer_repro Tgt_zlib_uncompress3_fuzzer_asan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require BaseAsanU2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_halts Require AsanHaltsOkrCore.

Lemma plain_image :
  mkImage Src_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments Src_zlib_zlib_uncompress3_fuzzer_repro.M.init_pc
    Src_zlib_zlib_uncompress3_fuzzer_repro.M.phdrs = Images.plain.
Proof. reflexivity. Qed.

Lemma asan_image :
  mkImage Tgt_zlib_uncompress3_fuzzer_asan.M.loaded_segments Tgt_zlib_uncompress3_fuzzer_asan.M.init_pc
    Tgt_zlib_uncompress3_fuzzer_asan.M.phdrs
  = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_agrees_alloc_forced_only_holds : Statements.asan_agrees_alloc_forced_only.
Proof.
  unfold Statements.asan_agrees_alloc_forced_only. rewrite <- plain_image, <- asan_image. exact BaseAsanU2.base_asan_u3.
Qed.

Theorem asan_halts_any_exit_holds : Statements.asan_halts_any_exit.
Proof. unfold Statements.asan_halts_any_exit. rewrite <- asan_image. exact BaseAsanU2.halts_asan_u3. Qed.

Theorem asan_halts_holds : Statements.asan_halts.
Proof. unfold Statements.asan_halts. rewrite <- asan_image. exact AsanHaltsOkrCore.halts_asan_okr. Qed.
