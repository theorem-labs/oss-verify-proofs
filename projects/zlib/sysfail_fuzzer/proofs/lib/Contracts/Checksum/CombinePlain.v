(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import CombineABI CombineDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require WidePlain Null.

Definition pc op := match op with
  | Adler => waddr! AddrPS.f_adler32_combine
  | Crc => waddr! AddrPS.f_crc32_combine
  | Generate => waddr! AddrPS.f_crc32_combine_gen
  | ApplyOp => waddr! AddrPS.f_crc32_combine_op
  end.

Section Link.
Context {fx : FPState} (CK : CkStmtDP.ck_libDP).
Theorem verified op : contract op (image (WidePlain.layout_of Null.Crc32) pc op).
Proof.
  destruct op.
  - connect (CkStmtDP.ck_adler32_combine CK).
  - connect (CkStmtDP.ck_crc32_combine CK).
  - connect (CkStmtDP.ck_crc32_combine_gen CK).
  - connect (CkStmtDP.ck_crc32_combine_op CK).
Qed.

Theorem adler32_combine : CkStmtDP.DP_adler32_combine_stmt.
Proof. unpack (verified Adler). Qed.

Theorem crc32_combine : CkStmtDP.DP_crc32_combine_stmt.
Proof. unpack (verified Crc). Qed.

Theorem crc32_combine_gen : CkStmtDP.DP_crc32_combine_gen_stmt.
Proof. unpack (verified Generate). Qed.

Theorem crc32_combine_op : CkStmtDP.DP_crc32_combine_op_stmt.
Proof. unpack (verified ApplyOp). Qed.
End Link.
