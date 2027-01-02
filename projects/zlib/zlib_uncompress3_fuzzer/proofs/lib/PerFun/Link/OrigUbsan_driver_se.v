(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Ubsan, with
   offsets. Three numbers deleted from the lits64_in list of a proof; no proof needs them. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/Ubsan_driver_se.v, SHA-256
   fc116ef6e117125233808053252aef56d3ae99e51f079faf9680cc87ba50341a; Link/Ubsan_driver_se.v for the UBSan program
   without the zlib patch: its image, the names and addresses of its functions and data; names of files that are joined
   now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/OrigUbsan_driver_se.v, SHA-256
   882212aba876feea0af4ead61f423756f70b5629b006f1d5958ac7a38d99320c; with the module paths of this target. *)
(* The text of Link/Ubsan_driver_se.v
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
(* For the UBSan walk (ck/OrigUbsanWalk.v): the start-up and exit driver statements of Prog/driver_c.v at the UBSan
   image (OrigUbsan/UImg.usegs) and Link/Rec_OrigUbsan.rec, as ck/DrvCompose.drv_tree_walk takes them (premises 1 and
   4), from OrigUbsan/StartupAndRF_mm_syscalls.v (module Startup) and OrigUbsan/ExitAnd2More.v (module Exit). The same
   steps as the plain build's links (the definitions unfolded, the literals rewritten), with the UBSan build's literals.
   *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require KStepAnd2More
  StdioAnd5More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require PImg UImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require
  F_syscallsAndStdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require F_atexit
  StartupAndRF_mm_syscalls ExitAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Import LinkLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_OrigUbsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require driver_c.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Module L_ubsan_se.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
  Lemma stdio_exit_today_u : forall {St : Type} (get_so : St -> StdioAnd5More.Stdio.stdout_st)
      (set_so : StdioAnd5More.Stdio.stdout_st -> St -> St),
    driver_c.driver.stdio_exit_spec_stmt OrigUbsan.UImg.usegs Rec_OrigUbsan.rec Symbols.OrigUbsan.Seg.top
      Symbols.OrigUbsan.Sec.e_bss
      get_so set_so ->
    F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt get_so set_so.
  Proof.
    intros St get_so set_so W.
    unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt.
    unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post, F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
      F_syscallsAndStdioFiles.F_syscalls.ssp_guard,
      F_syscallsAndStdioFiles.F_syscalls.got_ssp, F_syscallsAndStdioFiles.StdioFiles.file_cells.
    lits64_in [Symbols.OrigUbsan.s___stdio_exit; Symbols.OrigUbsan.s___stdio_close; Symbols.OrigUbsan.s___stdio_write;
      Symbols.OrigUbsan.s___stdio_seek; Symbols.OrigUbsan.s___stdout_write; (Symbols.OrigUbsan.Sec.s_got + 128);
        Symbols.OrigUbsan.Sec.s_data_p28;
      Symbols.OrigUbsan.s___stderr_used; Symbols.OrigUbsan.s___stdout_FILE; Symbols.OrigUbsan.s___stdout_used;
        (Symbols.OrigUbsan.s____environ + 208);
               Symbols.OrigUbsan.s___stack_chk_guard; Symbols.OrigUbsan.s___libc; Symbols.OrigUbsan.s___stdin_used;
                 Symbols.OrigUbsan.s_ofl_head; Symbols.OrigUbsan.Sec.s_bss_p70818;
                   Symbols.OrigUbsan.Sec.s_bss_p70820;
                 Symbols.OrigUbsan.Sec.e_bss; Symbols.OrigUbsan.Seg.top].
    exact W.
  Qed.

  Lemma exit_spec_stmt_ubsan :
    driver_c.driver.exit_spec_stmt OrigUbsan.UImg.usegs Rec_OrigUbsan.rec Symbols.OrigUbsan.Seg.top
      Symbols.OrigUbsan.Sec.e_bss
      KStepAnd2More.PState.ps_so KStepAnd2More.PState.set_so_ps.
  Proof.
    intro SE.
    pose proof (ExitAnd2More.Exit.exit_spec KStepAnd2More.PState.ps_so KStepAnd2More.PState.set_so_ps
                  (stdio_exit_today_u KStepAnd2More.PState.ps_so KStepAnd2More.PState.set_so_ps SE)) as T. revert T.
    unfold OrigUbsan.F_atexit.PAEF_INCB, OrigUbsan.F_atexit.PAEF_GUARD, OrigUbsan.F_atexit.PATX_CALL,
      OrigUbsan.F_atexit.PATX,
      F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt, F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post,
        F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
      F_syscallsAndStdioFiles.F_syscalls.ssp_guard, F_syscallsAndStdioFiles.F_syscalls.got_ssp,
        F_syscallsAndStdioFiles.StdioFiles.file_cells.
    lits64_in [Symbols.OrigUbsan.s___do_fini; Symbols.OrigUbsan.s_oft_exit_guard; Symbols.OrigUbsan.s___cxa_finalize;
      Symbols.OrigUbsan.s_call; Symbols.OrigUbsan.s_exit; Symbols.OrigUbsan.s___stdio_exit;
        Symbols.OrigUbsan.s___stdio_close;
      Symbols.OrigUbsan.s___stdio_write; Symbols.OrigUbsan.s___stdio_seek; Symbols.OrigUbsan.s___stdout_write;
      Symbols.OrigUbsan.s___fini;
               Symbols.OrigUbsan.s_stderr; (Symbols.OrigUbsan.Sec.s_got + 48); (Symbols.OrigUbsan.Sec.s_got + 128);
                 (Symbols.OrigUbsan.Sec.s_got + 136); Symbols.OrigUbsan.s___dso_handle;
                 Symbols.OrigUbsan.Sec.s_data_p28; Symbols.OrigUbsan.s___stderr_used; Symbols.OrigUbsan.s___stdout_FILE;
                 Symbols.OrigUbsan.s___stdout_used; Symbols.OrigUbsan.s___do_fini___finalized;
                   Symbols.OrigUbsan.s_oft_in_callback;
               (Symbols.OrigUbsan.s____environ + 8); (Symbols.OrigUbsan.s____environ + 208);
                 Symbols.OrigUbsan.s_finished_atexit; Symbols.OrigUbsan.s_exit_exit_lock;
                 Symbols.OrigUbsan.s___stack_chk_guard; Symbols.OrigUbsan.s___libc; Symbols.OrigUbsan.s___stdin_used;
                 Symbols.OrigUbsan.s_ofl_head; Symbols.OrigUbsan.Sec.s_bss_p70818;
                   Symbols.OrigUbsan.Sec.s_bss_p70820;
                 Symbols.OrigUbsan.Sec.e_bss;
               Symbols.OrigUbsan.Seg.top; 0x400000].
    exact (fun T => T).
  Qed.

  Lemma pstartup_spec_stmt_ubsan : forall sp0 brk0 mbase inp draw,
    driver_c.driver.pstartup_spec_stmt OrigUbsan.UImg.usegs Rec_OrigUbsan.rec Symbols.OrigUbsan.Seg.rw
      Symbols.OrigUbsan.Seg.top 6144513
      OrigUbsan.UImg.u_init_pc OrigUbsan.UImg.u_phdrs sp0 brk0 mbase inp draw.
  Proof.
    intros sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK.
    pose proof (StartupAndRF_mm_syscalls.Startup.pstartup_spec sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK) as T.
      revert T.
    unfold StartupAndRF_mm_syscalls.Startup.pat_main, StartupAndRF_mm_syscalls.Startup.pcrt_written,
      F_syscallsAndStdioFiles.StdioFiles.file_cells.
    lits64_in [Symbols.OrigUbsan.s_gp; Symbols.OrigUbsan.s___do_init; Symbols.OrigUbsan.s___do_fini;
      Symbols.OrigUbsan.s_main; Symbols.OrigUbsan.s__init; Symbols.OrigUbsan.s_libc_start_main_stage2_p44;
      Symbols.OrigUbsan.s___cxa_finalize; Symbols.OrigUbsan.s__fini; Symbols.OrigUbsan.s___stdio_close;
      Symbols.OrigUbsan.s___stdio_write; Symbols.OrigUbsan.s___stdio_seek;
               Symbols.OrigUbsan.s___stdout_write; Symbols.OrigUbsan.Seg.rw; Symbols.OrigUbsan.s___init;
                 Symbols.OrigUbsan.s___fini;
                 Symbols.OrigUbsan.s_stderr; (Symbols.OrigUbsan.Sec.s_got + 8); (Symbols.OrigUbsan.Sec.s_got + 16);
                   (Symbols.OrigUbsan.Sec.s_got + 48); (Symbols.OrigUbsan.Sec.s_got + 64); (Symbols.OrigUbsan.Sec.s_got
                   + 88); (Symbols.OrigUbsan.Sec.s_got + 112);
               (Symbols.OrigUbsan.Sec.s_got + 128); (Symbols.OrigUbsan.Sec.s_got + 136);
                 Symbols.OrigUbsan.Sec.s_data_p28; Symbols.OrigUbsan.s___stderr_used;
                 Symbols.OrigUbsan.s___stdout_FILE; Symbols.OrigUbsan.s___stdout_used;
                   Symbols.OrigUbsan.Sec.s_data_p208;
                 Symbols.OrigUbsan.s___do_init___initialized; Symbols.OrigUbsan.Sec.s_bss_p1;
                 Symbols.OrigUbsan.s___do_fini___finalized;
               Symbols.OrigUbsan.s____environ; (Symbols.OrigUbsan.s____environ + 8); (Symbols.OrigUbsan.s____environ +
                 44); (Symbols.OrigUbsan.s____environ + 48); (Symbols.OrigUbsan.s____environ + 128);
                 (Symbols.OrigUbsan.s____environ + 208); (Symbols.OrigUbsan.s____environ + 224);
                 Symbols.OrigUbsan.s_finished_atexit; Symbols.OrigUbsan.s_exit_exit_lock;
               Symbols.OrigUbsan.s___stack_chk_guard; Symbols.OrigUbsan.s___sysinfo; Symbols.OrigUbsan.s___progname;
                 Symbols.OrigUbsan.s___progname_full; Symbols.OrigUbsan.s___libc; Symbols.OrigUbsan.s___libc_p8;
                 Symbols.OrigUbsan.s___libc_p38; Symbols.OrigUbsan.s___hwcap; Symbols.OrigUbsan.s___malloc_lock;
                 Symbols.OrigUbsan.s___stdin_used; Symbols.OrigUbsan.s_ofl_head;
               Symbols.OrigUbsan.Sec.s_bss_p70818; Symbols.OrigUbsan.Sec.s_bss_p70820; Symbols.OrigUbsan.Seg.top;
                 0x400000;
                 0x5dc201].
    exact (fun T => T).
  Qed.
End L_ubsan_se.
