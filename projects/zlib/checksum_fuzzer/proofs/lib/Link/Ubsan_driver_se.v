(* Machine-generated data computed from the task's compiled program image. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Ubsan, with
   offsets. Three numbers deleted from the lits64_in list of a proof; no proof needs them. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* For the UBSan walk statement W1u (ck/Walks.v): the start-up and exit driver statements of Prog/driver_c.v at the
   UBSan image (PlainU0/UImg.usegs) and Link/Rec_Ubsan.rec, as ck/DrvCompose.ubsan_walk_of_drv takes them (premises
   1 and 4), from PlainUT/Startup.v and PlainUT/Exit.v.  The same steps as the plain build's links (the definitions
   unfolded, the literals rewritten), with the UBSan build's literals. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require PState Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require PImg UImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require F_atexit Startup Exit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Import LinkLib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Ubsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require driver_c.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Module L_ubsan_se.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
  Lemma stdio_exit_today_u : forall {St : Type} (get_so : St -> Spec.Stdio.stdout_st)
      (set_so : Spec.Stdio.stdout_st -> St -> St),
    driver_c.driver.stdio_exit_spec_stmt PlainU0.UImg.usegs Rec_Ubsan.rec Symbols.Ubsan.Seg.top Symbols.Ubsan.Sec.e_bss
      get_so set_so ->
    PlainUT.StdioFiles.stdio_exit_spec_stmt get_so set_so.
  Proof.
    intros St get_so set_so W.
    unfold PlainUT.StdioFiles.stdio_exit_spec_stmt.
    unfold PlainUT.StdioFiles.stdio_exit_post, PlainUT.StdioFiles.GLOBALS_TOP, PlainUT.F_syscalls.ssp_guard,
      PlainUT.F_syscalls.got_ssp, PlainUT.StdioFiles.file_cells.
    lits64_in [Symbols.Ubsan.s___stdio_exit; Symbols.Ubsan.s___stdio_close; Symbols.Ubsan.s___stdio_write;
      Symbols.Ubsan.s___stdio_seek; Symbols.Ubsan.s___stdout_write; 0x1ea08; Symbols.Ubsan.Sec.s_data_p28;
      Symbols.Ubsan.s___stderr_used; Symbols.Ubsan.s___stdout_FILE; Symbols.Ubsan.s___stdout_used; 0x2fd80;
               Symbols.Ubsan.s___stack_chk_guard; Symbols.Ubsan.s___libc; Symbols.Ubsan.s___stdin_used;
                 Symbols.Ubsan.Sec.s_bss_p30810; Symbols.Ubsan.Sec.s_bss_p30820; Symbols.Ubsan.Sec.s_bss_p30828;
                 Symbols.Ubsan.Sec.e_bss; Symbols.Ubsan.Seg.top].
    exact W.
  Qed.

  Lemma exit_spec_stmt_ubsan :
    driver_c.driver.exit_spec_stmt PlainU0.UImg.usegs Rec_Ubsan.rec Symbols.Ubsan.Seg.top Symbols.Ubsan.Sec.e_bss
      Spec.PState.ps_so Spec.PState.set_so_ps.
  Proof.
    intro SE.
    pose proof (PlainUT.Exit.exit_spec Spec.PState.ps_so Spec.PState.set_so_ps
                  (stdio_exit_today_u Spec.PState.ps_so Spec.PState.set_so_ps SE)) as T. revert T.
    unfold PlainUT.F_atexit.PAEF_INCB, PlainUT.F_atexit.PAEF_GUARD, PlainUT.F_atexit.PATX_CALL, PlainUT.F_atexit.PATX,
      PlainUT.StdioFiles.stdio_exit_spec_stmt, PlainUT.StdioFiles.stdio_exit_post, PlainUT.StdioFiles.GLOBALS_TOP,
      PlainUT.F_syscalls.ssp_guard, PlainUT.F_syscalls.got_ssp, PlainUT.StdioFiles.file_cells.
    lits64_in [Symbols.Ubsan.s___do_fini; Symbols.Ubsan.s_oft_exit_guard; Symbols.Ubsan.s___cxa_finalize;
      Symbols.Ubsan.s_call; Symbols.Ubsan.s_exit; Symbols.Ubsan.s___stdio_exit; Symbols.Ubsan.s___stdio_close;
      Symbols.Ubsan.s___stdio_write; Symbols.Ubsan.s___stdio_seek; Symbols.Ubsan.s___stdout_write;
      Symbols.Ubsan.s___fini;
               Symbols.Ubsan.s_stderr; 0x1e9b8; 0x1ea08; 0x1ea10; Symbols.Ubsan.s___dso_handle;
                 Symbols.Ubsan.Sec.s_data_p28; Symbols.Ubsan.s___stderr_used; Symbols.Ubsan.s___stdout_FILE;
                 Symbols.Ubsan.s___stdout_used; Symbols.Ubsan.s___do_fini___finalized; Symbols.Ubsan.s_oft_in_callback;
               0x2fcb8; 0x2fd80; Symbols.Ubsan.s_finished_atexit; Symbols.Ubsan.s_exit_exit_lock;
                 Symbols.Ubsan.s___stack_chk_guard; Symbols.Ubsan.s___libc; Symbols.Ubsan.s___stdin_used;
                 Symbols.Ubsan.Sec.s_bss_p30810; Symbols.Ubsan.Sec.s_bss_p30820; Symbols.Ubsan.Sec.s_bss_p30828;
                 Symbols.Ubsan.Sec.e_bss;
               Symbols.Ubsan.Seg.top; 0x400000].
    exact (fun T => T).
  Qed.

  Lemma pstartup_spec_stmt_ubsan : forall sp0 brk0 mbase inp draw,
    driver_c.driver.pstartup_spec_stmt PlainU0.UImg.usegs Rec_Ubsan.rec 0x1e000 Symbols.Ubsan.Seg.top 6144513
      PlainU0.UImg.u_init_pc PlainU0.UImg.u_phdrs sp0 brk0 mbase inp draw.
  Proof.
    intros sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK.
    pose proof (PlainUT.Startup.pstartup_spec sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK) as T. revert T.
    unfold PlainUT.Startup.pat_main, PlainUT.Startup.pcrt_written, PlainUT.StdioFiles.file_cells.
    lits64_in [Symbols.Ubsan.s_crc_table_p2ac; Symbols.Ubsan.s___do_init; Symbols.Ubsan.s___do_fini;
      Symbols.Ubsan.s_main; Symbols.Ubsan.s__init; Symbols.Ubsan.s_libc_start_main_stage2_p44;
      Symbols.Ubsan.s___cxa_finalize; Symbols.Ubsan.s__fini; Symbols.Ubsan.s___stdio_close;
      Symbols.Ubsan.s___stdio_write; Symbols.Ubsan.s___stdio_seek;
               Symbols.Ubsan.s___stdout_write; 0x1e000; Symbols.Ubsan.s___init; Symbols.Ubsan.s___fini;
                 Symbols.Ubsan.s_stderr; 0x1e990; 0x1e998; 0x1e9b8; 0x1e9c8; 0x1e9e0; 0x1e9f8;
               0x1ea08; 0x1ea10; Symbols.Ubsan.Sec.s_data_p28; Symbols.Ubsan.s___stderr_used;
                 Symbols.Ubsan.s___stdout_FILE; Symbols.Ubsan.s___stdout_used; Symbols.Ubsan.Sec.s_data_p208;
                 Symbols.Ubsan.s___do_init___initialized; Symbols.Ubsan.Sec.s_bss_p1;
                 Symbols.Ubsan.s___do_fini___finalized;
               Symbols.Ubsan.s____environ; 0x2fcb8; 0x2fcdc; 0x2fce0; 0x2fd30; 0x2fd80; 0x2fd90;
                 Symbols.Ubsan.s___abort_lock; Symbols.Ubsan.s_exit_exit_lock;
               Symbols.Ubsan.s___stack_chk_guard; Symbols.Ubsan.s___sysinfo; Symbols.Ubsan.s___progname;
                 Symbols.Ubsan.s___progname_full; Symbols.Ubsan.s___libc; Symbols.Ubsan.s___libc_p8;
                 Symbols.Ubsan.s___libc_p38; Symbols.Ubsan.s___hwcap; Symbols.Ubsan.s___malloc_lock;
                 Symbols.Ubsan.s___stdin_used; Symbols.Ubsan.Sec.s_bss_p30810;
               Symbols.Ubsan.Sec.s_bss_p30820; Symbols.Ubsan.Sec.s_bss_p30828; Symbols.Ubsan.Seg.top; 0x400000;
                 0x5dc201].
    exact (fun T => T).
  Qed.
End L_ubsan_se.
