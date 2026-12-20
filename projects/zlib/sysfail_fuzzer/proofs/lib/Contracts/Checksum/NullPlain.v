(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP CkLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Null NullDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Adler Require Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Crc Require Plain.

Definition layout_of a w :=
  match a, w with
  | Adler32, Narrow => Adler.Plain.image
  | Crc32, Narrow => Crc.Plain.image
  | Adler32, Wide => at_pc Adler.Plain.image (waddr! AddrPS.f_adler32_z)
  | Crc32, Wide => at_pc Crc.Plain.image (waddr! AddrPS.f_crc32_z)
  end.

Section Link.
Context {fx : FPState}.
Section Library.
Variable CK : CkStmtDP.ck_libDP.
Theorem verified a w : contract a (image (layout_of a w) a).
Proof.
  destruct a, w.
  - connect (CkStmtDP.ck_adler32_null CK).
  - connect (CkStmtDP.ck_adler32_z_null CK).
  - connect (CkStmtDP.ck_crc32_null CK).
  - connect (CkStmtDP.ck_crc32_z_null CK).
Qed.

Theorem adler32_null_from : CkStmtDP.DP_adler32_null_stmt.
Proof. unpack (verified Adler32 Narrow). Qed.

Theorem adler32_z_null_from : CkStmtDP.DP_adler32_z_null_stmt.
Proof. unpack (verified Adler32 Wide). Qed.

Theorem crc32_null_from : CkStmtDP.DP_crc32_null_stmt.
Proof. unpack (verified Crc32 Narrow). Qed.

Theorem crc32_z_null_from : CkStmtDP.DP_crc32_z_null_stmt.
Proof. unpack (verified Crc32 Wide). Qed.
End Library.

Theorem crc32_null : CkStmtDP.DP_crc32_null_stmt.
Proof. exact (crc32_null_from CkLibP.ck_libP). Qed.
End Link.
