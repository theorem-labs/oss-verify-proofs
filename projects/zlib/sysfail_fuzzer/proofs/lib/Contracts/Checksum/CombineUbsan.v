(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import CombineABI CombineDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require WideUbsan Null.

Definition pc op := match op with
  | Adler => waddr! AddrUS.f_adler32_combine
  | Crc => waddr! AddrUS.f_crc32_combine
  | Generate => waddr! AddrUS.f_crc32_combine_gen
  | ApplyOp => waddr! AddrUS.f_crc32_combine_op
  end.

Section Link.
Context {fx : FPState} (CK : CkStmtDU.ck_libDU).
Theorem verified op : contract op (image (WideUbsan.layout_of Null.Crc32) pc op).
Proof.
  destruct op.
  - connect (CkStmtDU.ck_adler32_combine CK).
  - connect (CkStmtDU.ck_crc32_combine CK).
  - connect (CkStmtDU.ck_crc32_combine_gen CK).
  - connect (CkStmtDU.ck_crc32_combine_op CK).
Qed.

Theorem adler32_combine : CkStmtDU.DU_adler32_combine_stmt.
Proof. unpack (verified Adler). Qed.

Theorem crc32_combine : CkStmtDU.DU_crc32_combine_stmt.
Proof. unpack (verified Crc). Qed.

Theorem crc32_combine_gen : CkStmtDU.DU_crc32_combine_gen_stmt.
Proof. unpack (verified Generate). Qed.

Theorem crc32_combine_op : CkStmtDU.DU_crc32_combine_op_stmt.
Proof. unpack (verified ApplyOp). Qed.
End Link.
