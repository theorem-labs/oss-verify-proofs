(* SPDX-License-Identifier: MIT *)
(** * GzB.PGzgetsOk2B — gzgets' contract on gzio's both image: the theorem's name (zlib 1.4)

    The whole proof is in GzB/PGzgetsOkB.v.  This file keeps the name [PGzgetsOk2B.gzgets_okA] for the texts that
    require it: a direct re-export, the same statement ([GzReadContractsB.gzgets_stmtA]).

    INTERFACE: the theorem's premises are PGzgetsOkB's section hypotheses: [Hpc] / [Hpcf] (gzgets' and gz_fetch's
    entries), [Hstk] (a 144-byte frame; gz_fetch's and gz_skip's stacks), [Hres] (gz_fetch's and gz_skip's credits
    and live chunks), [FETCHAE] ([PGzfetchB.gz_fetch_stmtAE]), [SKIPB] ([BSkipStmtB.gz_skip_stmtB] at 0x8c2bc, with
    [skip_stack] / [skip_fk] / [skip_cr] / [skip_lv]), [MEMCHRA] / [MEMCPYA]; no gz_error (the A text's [ERRA] and
    [Hiblen] are gone: on this image gz_error is called inside gz_skip). *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require PGzgetsOkB.

Definition gzgets_okA := @PGzgetsOkB.gzgets_okA.
