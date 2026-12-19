(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from [halts_asan_okr] of lib/asan_halts/Thm_asan_okr.v: the halting proof of
    [asan_halts_any_exit] with the exit set [Exits.ok_or_refused].  The library states it over its own name for
    the image; [world_asan_is_images] checks by computation that the alias text is the repository's image of the
    ASan build. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_zlib_uncompress3_fuzzer_asan.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_halts.Thm_asan_okr.

Lemma world_asan_is_images :
  mkImage Tgt_zlib_uncompress3_fuzzer_asan.M.loaded_segments Tgt_zlib_uncompress3_fuzzer_asan.M.init_pc Tgt_zlib_uncompress3_fuzzer_asan.M.phdrs = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  unfold Statements.asan_halts. rewrite <- world_asan_is_images.
  exact ((OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_halts.Thm_asan_okr.halts_asan_okr)).
Qed.
