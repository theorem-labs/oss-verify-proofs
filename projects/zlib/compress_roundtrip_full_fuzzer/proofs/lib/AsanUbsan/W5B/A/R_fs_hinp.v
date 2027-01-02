(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/R_fs_hinp.v, from W5A md5                                  *)
(* w5a-carry (       ,             's tool): A/R_fs_hinp.v, source md5                                  *)
(** * A.R_fs_hinp — F1 (              ,           ): the hint cell PINNED, under a name of the same length and in a
    module whose name has the same length as R_fs_defs, so that RT_init_mem's replay table (which addresses its names by
    character offset) can point its one fs_hint entry here: the startup proof [rim_fs_v] was built with the pinned cell,
    which R_fs_defs.fs_hint no longer is under F1 (it is now an existential over the cell's value). *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.R_fs_defs.

Definition fs_hint (FSB c : Z) (m : word -> option byte) (h : Z) : Prop := R_fs_defs.fs_hintv FSB c m h.
