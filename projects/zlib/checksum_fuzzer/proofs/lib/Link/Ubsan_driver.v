(* Machine-generated data computed from the task's compiled program image. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Ubsan, with
   offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(** Link, UBSan image, for the UBSan walk statement W1u (ck/Walks.v): the driver statement [stdio_exit_spec_stmt]
    (Prog/driver_c.v) at the UBSan image ([PlainU0.UImg.usegs]) and the UBSan build's symbol record
    ([Link/Rec_Ubsan.rec]), with k5 = 0x51000 and k6 = 0x50858 as ck/DrvCompose.v states it, proved from the walk
    at the UBSan image's addresses (asan_agrees_alloc_forced_only/PlainUT/F_stdio_exit.v). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require PState.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require UImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require F_stdio_exit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Import LinkLib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Ubsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require driver_c.

(* [lits64_in] for a hypothesis: rewrite H's 64-bit literals whose value is in l to [Z_to_bv 64 z] *)
Ltac lits64_hyp l H :=
  repeat match type of H with context [@BV 64 ?z ?w] =>
    let b := eval vm_compute in (existsb (Z.eqb z) l) in
    lazymatch b with true => rewrite (bv64_lit z w) in H end
  end.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Module L_stdio_exit_spec_stmt.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
  Lemma stdio_exit_spec_stmt_ubsan :
    @OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog.driver_c.driver.stdio_exit_spec_stmt
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.UImg.usegs
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link.Rec_Ubsan.rec Symbols.Ubsan.Seg.top Symbols.Ubsan.Sec.e_bss
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.PState.PState
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.PState.ps_so
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.PState.set_so_ps.
  Proof.
    pose proof OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_stdio_exit.stdio_exit_proof_ps
      as H.
    unfold OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.StdioFiles.stdio_exit_spec_stmt,
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.StdioFiles.stdio_exit_post,
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.StdioFiles.GLOBALS_TOP,
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_syscalls.ssp_guard,
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.F_syscalls.got_ssp,
      OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT.StdioFiles.file_cells in H.
    lits64_hyp [Symbols.Ubsan.s___stdio_exit; Symbols.Ubsan.s___stdio_close; Symbols.Ubsan.s___stdio_write;
      Symbols.Ubsan.s___stdio_seek; Symbols.Ubsan.s___stdout_write; 0x1ea08%Z; Symbols.Ubsan.Sec.s_data_p28;
      Symbols.Ubsan.s___stderr_used; Symbols.Ubsan.s___stdout_FILE;
                Symbols.Ubsan.s___stdout_used; 0x2fd80%Z; Symbols.Ubsan.s___stack_chk_guard; Symbols.Ubsan.s___libc;
                  Symbols.Ubsan.s___stdin_used; Symbols.Ubsan.Sec.s_bss_p30810; Symbols.Ubsan.Sec.s_bss_p30820;
                  Symbols.Ubsan.Sec.s_bss_p30828; Symbols.Ubsan.Sec.e_bss;
                Symbols.Ubsan.Seg.top] H.
    exact H.
  Qed.
End L_stdio_exit_spec_stmt.
