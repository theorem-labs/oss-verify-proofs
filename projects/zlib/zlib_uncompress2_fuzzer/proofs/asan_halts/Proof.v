(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from a theorem of this proof library: the halting walk of [asan_halts_any_exit] (the ASan
    build) with its exit set narrowed to [Exits.ok_or_refused] (lib/asan_halts/AsanHaltsOkr.v and AsanHaltsOkrCore.v: every exit of the trace family
    that walk realizes is an exit of the plain build's run, and those exit with status 0 or 2).  The library states
    that theorem over its own names for the memory images; the alias texts in its World folder make each of them
    the repository's image of the same build, which [world_asan_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_zlib_uncompress2_fuzzer_asan.
Require OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_halts.AsanHaltsOkrCore.

Lemma world_asan_is_images :
  mkImage Tgt_zlib_uncompress2_fuzzer_asan.M.loaded_segments Tgt_zlib_uncompress2_fuzzer_asan.M.init_pc Tgt_zlib_uncompress2_fuzzer_asan.M.phdrs = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  unfold Statements.asan_halts. rewrite <- world_asan_is_images.
  exact ((OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_halts.AsanHaltsOkrCore.halts_asan_okr)).
Qed.
