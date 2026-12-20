(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS U6AdlerIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkStmtDU CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Null NullDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Adler Require Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Crc Require Ubsan.

Definition layout_of a w :=
  match a, w with
  | Adler32, Narrow => Adler.Ubsan.image
  | Crc32, Narrow => Crc.Ubsan.image
  | Adler32, Wide => at_pc Adler.Ubsan.image (waddr! AddrUS.f_adler32_z)
  | Crc32, Wide => at_pc Crc.Ubsan.image (waddr! AddrUS.f_crc32_z)
  end.

Section Link.
Context {fx : FPState}.
Section Library.
Variable CK : CkStmtDU.ck_libDU.
Theorem verified a w : contract a (image (layout_of a w) a).
Proof.
  destruct a, w.
  - connect (CkStmtDU.ck_adler32_null CK).
  - connect (CkStmtDU.ck_adler32_z_null CK).
  - connect (CkStmtDU.ck_crc32_null CK).
  - connect (CkStmtDU.ck_crc32_z_null CK).
Qed.

Theorem adler32_null_from : CkStmtDU.DU_adler32_null_stmt.
Proof. unpack (verified Adler32 Narrow). Qed.

Theorem adler32_z_null_from : CkStmtDU.DU_adler32_z_null_stmt.
Proof. unpack (verified Adler32 Wide). Qed.

Theorem crc32_null_from : CkStmtDU.DU_crc32_null_stmt.
Proof. unpack (verified Crc32 Narrow). Qed.

Theorem crc32_z_null_from : CkStmtDU.DU_crc32_z_null_stmt.
Proof. unpack (verified Crc32 Wide). Qed.
End Library.

Theorem adler32_null : U6AdlerIface.U6_adler32_null_stmt.
Proof. exact (adler32_null_from CkLibDU.ck_libDU_proof). Qed.

Theorem crc32_null : CkStmtDU.DU_crc32_null_stmt.
Proof. exact (crc32_null_from CkLibDU.ck_libDU_proof). Qed.
End Link.
