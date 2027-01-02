(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.UR.StageU — cli.c's read_stage buffer in the UBSan round-trip image (v6, the #1390 build), written as its
    symbol: [RtSymsU.s_read_stage] + 0 (ZL2W/RtSymsU, generated from the v6 UBSan ELF by        's gen_syms_r1).
    The relocated driver walks (W5U/UR) read it in place of plain's W5P/P/Driver_rt.pstage; it equals
    W5U/UR/Drv_main_defs.RSTAGE and ZL2W/RtTopUStmt.PSTAGE_U.                      the earlier literal was another
    link's value (it named no v6 symbol), so the UR main walk's read could not meet the statement. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtSymsU.
Definition pstageU : Z := Eval vm_compute in
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtSymsU.s_read_stage + 0)%Z.
