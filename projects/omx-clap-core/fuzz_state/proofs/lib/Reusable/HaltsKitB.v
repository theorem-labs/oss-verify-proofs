(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/HaltsKitB.v, with its module paths changed; the walk lemma and the halting corollary take srealizes (YK18.v) where cgif's take realizes, because this library's realizes (YK15.v) has a cut at a budget refusal. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the vDSO pair and its reserved region; the node obligation sys_rob and the new system calls); with libreac/fuzz_boxreg's repair of its copy of this file (its proofs/lib/Reusable/HaltsKitB.v). *)
From OSSVerify.Common.Reusable Require Export HaltsKitB.
