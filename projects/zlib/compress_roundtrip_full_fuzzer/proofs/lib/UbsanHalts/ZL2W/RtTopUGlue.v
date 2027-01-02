(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtTopUGlue — the UBSan internal top at the instance's stacks (       ,           ).  NEW.

    [rmain_u_of_top]: RtTopUStmt.main_rtu_top_stmt (the internal top, to be proved by the UBSan driver chain) and m3
    at the instance's stacks (RtM3UInstStkM.m3u_inst_stmt_stkM's form) give rmain_stmtU at every fuel; with
    cu := RtCuSpec.cu_spec, u2win := RtCuSpec.u2win_spec this is RtWireU's premise ZTOPU.  The stack fits are
    RtStkInstU's lemmas. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanHalts.ZL2W.RtTopUStmt
  UbsanHalts.ZL2W.RtStkInstU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
Open Scope Z_scope.

Section Glue.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Theorem rmain_u_of_top :
  RtTopUStmt.main_rtu_top_stmt cu u2win ->
  RtTopUStmt.m3u_inst_stmt cu u2win RtStkInstU.cstk_instU RtStkInstU.hstk_instU RtStkInstU.fcstk_instU ->
  forall fuel : nat,
    RtTopUStmt.rmain_stmtU
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_g
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.rt_prog_s cu u2win fuel)).
Proof.
  intros TOP M3 fuel. apply (TOP fuel RtStkInstU.cstk_instU RtStkInstU.hstk_instU RtStkInstU.fcstk_instU M3).
  - exact RtStkInstU.cstk_instU_fit.
  - exact RtStkInstU.hstk_instU_fit.
  - exact RtStkInstU.fcstk_instU_fit.
Qed.

End Glue.
