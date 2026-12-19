(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Crc Require Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP CkWIface CkW_crc CkW_adler CkW_adlc CkW_comb CkW_gen CkW_cop.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

  

  Lemma crc32_z_null_P : CkStmtDP.DP_crc32_z_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 _ _.
    destruct (CkW_crc.s0_crc32_z_null regs m rom retw R1 R2 R11) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod_refl].
  Qed.

  Lemma crc32_null_P : CkStmtDP.DP_crc32_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 _ _.
    destruct (CkW_crc.s0_crc32_null regs m rom retw R1 R2 R11) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod_refl].
  Qed.

  Lemma adler32_z_null_P : CkStmtDP.DP_adler32_z_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 R12 _ _.
    destruct (CkW_adler.s0_adler32_z_null regs m rom retw R1 R2 R11 R12) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod_refl].
  Qed.

  Lemma adler32_null_P : CkStmtDP.DP_adler32_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 R12 _ _.
    destruct (CkW_adler.s0_adler32_null regs m rom retw R1 R2 R11 R12) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod_refl].
  Qed.

  Theorem ck_libP : @CkStmtDP.ck_libDP fx.
  Proof.
    constructor.
    - exact CkW_crc.s0_crc32_z.
    - exact crc32_z_null_P.
    - exact Contracts.Crc.Plain.call.
    - exact crc32_null_P.
    - exact CkW_adler.s0_adler32_z.
    - exact adler32_z_null_P.
    - exact CkW_adler.s0_adler32.
    - exact adler32_null_P.
    - exact CkW_comb.s0_crc32_combine.
    - exact CkW_gen.s0_crc32_combine_gen.
    - exact CkW_cop.s0_crc32_combine_op.
    - exact CkW_adlc.s0_adler32_combine.
  Qed.
End FXG.
