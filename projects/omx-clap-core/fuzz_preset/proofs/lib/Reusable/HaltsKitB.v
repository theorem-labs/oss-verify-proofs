(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/HaltsKitB.v, with its module paths changed; the walk lemma and the halting corollary take srealizes (YK18.v) where cgif's take realizes, because fuzz_grant's realizes (YK15.v) has a cut at a budget refusal. *)
(* Modified by Theorem Labs, 2026-10: copied for omx-clap-core/fuzz_preset from proofs/libreac/fuzz_grant/lib/Reusable/HaltsKitB.v, with its module paths changed; fuzz_preset's lib/Reusable/YK15.v equals fuzz_grant's but for module paths, so fuzz_grant's adaptation applies unchanged. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3. *)
From OSSVerify.Common.Reusable Require Export HaltsKitB.
