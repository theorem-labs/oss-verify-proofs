(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/boost-beast/http_request/lib/Lib/PropExec.v, with its module paths changed; 1 of its 2228 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-10: proofs/libreac/fuzz_disco/lib/A/Bz/Common/PropExec.v relocated to reac-pw/fuzz_rate's ASan image A: module paths changed; numerals by port_core 1e42da8952ec (ledger provenance/reloc/A-Snp.tsv). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the auxiliary vector sized by the run's CONFIG_RSEQ flag; the launch's ProcInput, mmap base and entry draw; brk's growth charged over page-rounded breaks; the launch's string area with the exec file name); launch_auxv / vdso_text_base at the entry's stack pointer (LPS b84e73ef); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.A.Bz.Common Require Export PropExec.
