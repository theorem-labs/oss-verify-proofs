(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YP0n.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: ported from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/Reusable/YP0n.v for libdiginet/fuzz_transport; no image value changed; module path OSSVerify.Proofs.libdiginet.fuzz_transport.lib. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run_segments lift (RomStableK, sys_rob in node_ok); the TIOCGWINSZ arm closed explicitly; the hint-taking mmap refusability and linux_place_is placement; check_mmap_fixed_overflow unfolded beside check_mmap; the check_mprotect vDSO gate; the place_declined_b premise of the mmap decline threaded to its callers); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.Reusable Require Export YP0n.
