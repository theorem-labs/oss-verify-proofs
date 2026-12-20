(* reloc14 1ecb1be12430e05ad1e8429eeb54811b *)
(* mmap-port            (the team     's        staffing note): CK_P, the plain checksum contracts. The twelve walks are the
   checksum_fuzzer campaign's S0Fuzz proofs, moved to the dsl's plain image by                   as DP/Ck/CkW* (the two
   links' checksum code is byte-equal but for 15 table-address words). Each CkWIface statement is CkStmtDP's word for
   word: the same image, the entry pcs by value (AddrP's), and the same read-only window [       ,        ). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require CombinedP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP CkWIface CkW_crc CkW_adler CkW_adlc CkW_comb CkW_gen CkW_cop.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

  (** the null paths: on plain they return before any frame, so memory is unchanged; CkStmtDP (the UBSan text's twin)
      allows a frame, and m' := m meets it *)
  Lemma crc32_z_null_P : CkStmtDP.DP_crc32_z_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 _ _.
    destruct (CkW_crc.s0_crc32_z_null regs m rom retw R1 R2 R11) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod_refl].
  Qed.

  Lemma crc32_null_P : CkStmtDP.DP_crc32_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 _ _.
    destruct (CkW_crc.s0_crc32_null regs m rom retw R1 R2 R11) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod_refl].
  Qed.

  Lemma adler32_z_null_P : CkStmtDP.DP_adler32_z_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 R12 _ _.
    destruct (CkW_adler.s0_adler32_z_null regs m rom retw R1 R2 R11 R12) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod_refl].
  Qed.

  Lemma adler32_null_P : CkStmtDP.DP_adler32_null_stmt.
  Proof.
    intros regs m rom retw usp R1 R2 _ R11 R12 _ _.
    destruct (CkW_adler.s0_adler32_null regs m rom retw R1 R2 R11 R12) as (r & MS & R10 & KC).
    exists r, m. split; [exact MS|]. split; [exact R10|]. split; [exact KC| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod_refl].
  Qed.

  Theorem ck_libP : @CkStmtDP.ck_libDP fx.
  Proof.
    constructor.
    - exact Contracts.Crc.CombinedP.call_z.
    - exact crc32_z_null_P.
    - exact Contracts.Crc.CombinedP.call.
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
