(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP CkLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Null WideDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require NullPlain.

Definition layout a w := with_constants (NullPlain.layout_of a w) CkStmtDP.img_okDP.
Definition layout_of a := layout a Wide.

Section Link.
Context {fx : FPState}.
Section Library.
Variable CK : CkStmtDP.ck_libDP.

Theorem verified a w : implements (image layout a w) (digest a).
Proof.
  destruct a, w.
  - apply Direct.lift_for; [vm_compute; discriminate | exact (CkStmtDP.ck_adler32 CK)].
  - connect (CkStmtDP.ck_adler32_z CK).
  - apply Direct.lift_for; [vm_compute; discriminate | exact (CkStmtDP.ck_crc32 CK)].
  - connect (CkStmtDP.ck_crc32_z CK).
Qed.

Theorem adler32_from : CkStmtDP.DP_adler32_stmt.
Proof. unpack_narrow (verified Adler32 Narrow). Qed.

Theorem adler32_z_from : CkStmtDP.DP_adler32_z_stmt.
Proof. unpack (verified Adler32 Wide). Qed.

Theorem crc32_from : CkStmtDP.DP_crc32_stmt.
Proof. unpack_narrow (verified Crc32 Narrow). Qed.

Theorem crc32_z_from : CkStmtDP.DP_crc32_z_stmt.
Proof. unpack (verified Crc32 Wide). Qed.
End Library.

Theorem crc32_z : CkStmtDP.DP_crc32_z_stmt.
Proof. exact (crc32_z_from CkLibP.ck_libP). Qed.
End Link.
