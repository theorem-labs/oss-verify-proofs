(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts], from a theorem of this proof library: the halting walk of [ubsan_halts_any_exit]
    with its exit set narrowed to [Exits.ok_or_refused] (every end of the specification that walk realizes exits
    with status 0 or 2).  The library states that theorem over its own names for the memory images; the alias
    texts in its World folder make each of them the repository's image of the same build, which
    [world_ubsan_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_zlib_uncompress2_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ubsan_halts.Thm_halts_ubsan_fo_okr.

Lemma world_ubsan_is_images :
  mkImage Tgt_zlib_uncompress2_fuzzer_ubsan.M.loaded_segments Tgt_zlib_uncompress2_fuzzer_ubsan.M.init_pc Tgt_zlib_uncompress2_fuzzer_ubsan.M.phdrs = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof.
  unfold Statements.ubsan_halts. rewrite <- world_ubsan_is_images.
  exact ((OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ubsan_halts.Thm_halts_ubsan_fo_okr.halts_ubsan_okr_forced_only)).
Qed.
