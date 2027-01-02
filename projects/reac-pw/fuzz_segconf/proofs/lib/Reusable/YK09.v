(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK09.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the auxv layout over the CONFIG_RSEQ flag). *)
(* Modified by Theorem Labs, 2026-12: entails looks for each fact of the second list from the place where it found the one before, and in the whole first list only when it is not there (kn_incl), with the same verdict; the code for it is taken from the start-up checker of another proof of this repository. *)
(* Modified by Theorem Labs, 2026-12: this file only loads common/Reusable/YK09.v now, whose entails searches the whole
   list for each fact, without kn_incl. *)
From OSSVerify.Common.Reusable Require Export YK09.
