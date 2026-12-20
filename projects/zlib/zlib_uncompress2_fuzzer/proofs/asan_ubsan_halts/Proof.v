(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from a theorem of this proof library: the halting walk of [asan_ubsan_halts_any_exit] (the ASan+UBSan
    build) with its exit set narrowed to [Exits.ok_or_refused] (lib/asan_ubsan_halts/BothHaltsOkr.v and BothHaltsOkrCore.v: every exit of the trace family
    that walk realizes is an exit of the plain build's run, and those exit with status 0 or 2).  The library states
    that theorem over its own names for the memory images; the alias texts in its World folder make each of them
    the repository's image of the same build, which [world_asan_ubsan_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_zlib_uncompress2_fuzzer_both.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_halts.BothHaltsOkrCore.

Lemma world_asan_ubsan_is_images :
  mkImage Tgt_zlib_uncompress2_fuzzer_both.M.loaded_segments Tgt_zlib_uncompress2_fuzzer_both.M.init_pc Tgt_zlib_uncompress2_fuzzer_both.M.phdrs = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof.
  unfold Statements.asan_ubsan_halts. rewrite <- world_asan_ubsan_is_images.
  exact ((OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_ubsan_halts.BothHaltsOkrCore.halts_both_okr)).
Qed.
