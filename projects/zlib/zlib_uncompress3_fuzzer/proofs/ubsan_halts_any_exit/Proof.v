(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts_any_exit], from a theorem of this proof library (lib/ubsan_halts_any_exit/Thm_halts_ubsan_fo.v: the UBSan
    walk of lib/ubsan_agrees_alloc_forced_only at the single-binary budget, read off at the forced-only
    configuration).  The library states that theorem over its own name for the memory image; the alias text in its
    World folder makes it the repository's image of the UBSan build, which [world_ubsan_is_images] below checks by
    computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Tgt_zlib_uncompress3_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_halts_any_exit.Thm_halts_ubsan_fo.

Lemma world_ubsan_is_images :
  mkImage Tgt_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments Tgt_zlib_uncompress3_fuzzer_ubsan.M.init_pc Tgt_zlib_uncompress3_fuzzer_ubsan.M.phdrs = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_halts_any_exit_holds : Statements.ubsan_halts_any_exit.
Proof.
  unfold Statements.ubsan_halts_any_exit. rewrite <- world_ubsan_is_images.
  exact ((OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_halts_any_exit.Thm_halts_ubsan_fo.halts_ubsan_forced_only)).
Qed.
