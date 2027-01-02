(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/cgif/cgif_file_fuzzer/lib/YN03.v, with its module paths and module names changed; 426 of its 462 lines of code are new or changed and 500 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/libreac/fuzz_boxreg/lib/AllocCut.v; 94 of its 156 lines of code are new or changed and 400 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/libreac/fuzz_boxreg/lib/AllocPackCf.v, with its module paths and module names changed; 148 of its 172 lines of code are new or changed and 132 lines of the source are left out. *)
(* Why this file stays, though its code is one sentence: AgBridge.v beside it names this path in a [Modified by] line,
   which must not change, and the rule provenance-path of [oft lint] asks that each file such a line names
   exists. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Prog.CF Require Export ContractCF.
