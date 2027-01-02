(*         2026-11-02 (HNE-2 plain P2): mmap-port's CK_P plain checksum contracts (DP/Ck/CkLibP), crc32 only, on gzio's
   plain image: CkStmtDP's ck_libDP keeps its four crc32 fields (gzio links no combine function, and inflate takes
   adler32 from P6Adler). Made with                          ; the proofs are mmap-port's, unchanged. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Ck Require CkStmtDP CkWIface CkW_crc.

Section FXG. Context {fx : PropExec.FPState}.

  (** the null paths: on plain they return before any frame, so memory is unchanged; CkStmtDP (the UBSan text's twin)
      allows a frame, and m' := m meets it *)
  Lemma crc32_z_null_P : CkStmtDP.DP_crc32_z_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 _ _.
    destruct (CkW_crc.s0_crc32_z_null regs m rom retw R1 R2 R11) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply Frame.frame_mod_refl].
  Qed.

  Lemma crc32_null_P : CkStmtDP.DP_crc32_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 _ _.
    destruct (CkW_crc.s0_crc32_null regs m rom retw R1 R2 R11) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply Frame.frame_mod_refl].
  Qed.

  Theorem ck_libP : @CkStmtDP.ck_libDP fx.
  Proof.
    constructor.
    - exact CkW_crc.s0_crc32_z.
    - exact crc32_z_null_P.
    - exact CkW_crc.s0_crc32.
    - exact crc32_null_P.
  Qed.
End FXG.
