(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from [halts_both_okr] of lib/asan_ubsan_halts/Thm_both_okr.v: the halting proof
    of [asan_ubsan_halts_any_exit] with the exit set [Exits.ok_or_refused].  The library states it over its own name
    for the image; [world_asan_ubsan_is_images] checks by computation that the alias text is the repository's image
    of the ASan+UBSan build. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.zlib_uncompress3_fuzzer_asan_ubsan.World Require Tgt_zlib_uncompress3_fuzzer_both.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_ubsan_halts.Thm_both_okr.

Lemma world_asan_ubsan_is_images :
  mkImage Tgt_zlib_uncompress3_fuzzer_both.M.loaded_segments Tgt_zlib_uncompress3_fuzzer_both.M.init_pc Tgt_zlib_uncompress3_fuzzer_both.M.phdrs = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof.
  unfold Statements.asan_ubsan_halts. rewrite <- world_asan_ubsan_is_images.
  exact ((OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_ubsan_halts.Thm_both_okr.halts_both_okr)).
Qed.
