(* SPDX-License-Identifier: MIT *)
(* The text of ck/PlainWalkToday.v
   for the plain program without the zlib patch: that program's image, names and addresses. *)
(** * ck/OrigPlainWalk: the walk of the plain program without the zlib patch

    [orig_plain_walk]: the program implements the model's choice tree ([PlainModel.tree_walk_stmt]), from
    [DrvCompose.drv_tree_walk] and the four driver statements of [Prog/driver_c.v] at this program's image and
    record, as in ck/PlainWalkToday.v for the patched program.
    Its inflate contract is UnpW/I7SW/S_TopI.zlib_contract_S7.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require KStepAnd2More.
Import KStepAnd2More.PState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain Require PImg
  F_syscallsAndStdioFiles F_atexit Startup ExitAnd2More RDriver_iface F_stdio_exitAndPlainMain_asm Fuzz_bridge
  PlainAllocSlotAndMeta.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7SW Require S_TopI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require driver_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Import LinkLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_OrigPlain W_OrigPlain_1a.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require PlainModel DrvCompose.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaFast.lia_fast).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Lemma stdio_exit_drv :
  driver_c.driver.stdio_exit_spec_stmt OrigPlain.PImg.psegs Rec_OrigPlain.rec Symbols.OrigPlain.Seg.top
    Symbols.OrigPlain.Sec.e_bss
    ps_so set_so_ps.
Proof.
  pose proof F_stdio_exitAndPlainMain_asm.F_stdio_exit.stdio_exit_proof_ps as T. revert T.
  unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt.
  unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post, F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
    F_syscallsAndStdioFiles.F_syscalls.ssp_guard,
    F_syscallsAndStdioFiles.F_syscalls.got_ssp, F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.OrigPlain.s___stdio_exit; Symbols.OrigPlain.s___stdio_close; Symbols.OrigPlain.s___stdio_write;
    Symbols.OrigPlain.s___stdio_seek; Symbols.OrigPlain.s___stdout_write; (Symbols.OrigPlain.Sec.s_got + 128);
      (Symbols.OrigPlain.Sec.s_data + 40); Symbols.OrigPlain.s___stderr_used;
    Symbols.OrigPlain.s___stdout_FILE; Symbols.OrigPlain.s___stdout_used; Symbols.OrigPlain.s_builtin_tls_pc8;
             Symbols.OrigPlain.s___stack_chk_guard; Symbols.OrigPlain.s___libc; Symbols.OrigPlain.s___stdin_used;
               Symbols.OrigPlain.s_ofl_head; Symbols.OrigPlain.Sec.s_bss_p70818;
                 Symbols.OrigPlain.Sec.s_bss_p70820;
               Symbols.OrigPlain.Sec.e_bss; Symbols.OrigPlain.Seg.top].
  exact (fun T => T).
Qed.

(** The __stdio_exit statement of [StdioFiles] from the driver's: [stdio_exit_drv]'s steps, the other way round. *)
Lemma stdio_exit_today : forall {St : Type} (get_so : St -> StdioAnd5More.Stdio.stdout_st) (set_so :
  StdioAnd5More.Stdio.stdout_st -> St -> St),
  driver_c.driver.stdio_exit_spec_stmt OrigPlain.PImg.psegs Rec_OrigPlain.rec Symbols.OrigPlain.Seg.top
    Symbols.OrigPlain.Sec.e_bss
    get_so set_so ->
  F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt get_so set_so.
Proof.
  intros St get_so set_so W.
  unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt.
  unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post, F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
    F_syscallsAndStdioFiles.F_syscalls.ssp_guard,
    F_syscallsAndStdioFiles.F_syscalls.got_ssp, F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.OrigPlain.s___stdio_exit; Symbols.OrigPlain.s___stdio_close; Symbols.OrigPlain.s___stdio_write;
    Symbols.OrigPlain.s___stdio_seek; Symbols.OrigPlain.s___stdout_write; (Symbols.OrigPlain.Sec.s_got + 128);
      (Symbols.OrigPlain.Sec.s_data + 40); Symbols.OrigPlain.s___stderr_used;
    Symbols.OrigPlain.s___stdout_FILE; Symbols.OrigPlain.s___stdout_used; Symbols.OrigPlain.s_builtin_tls_pc8;
             Symbols.OrigPlain.s___stack_chk_guard; Symbols.OrigPlain.s___libc; Symbols.OrigPlain.s___stdin_used;
               Symbols.OrigPlain.s_ofl_head; Symbols.OrigPlain.Sec.s_bss_p70818;
                 Symbols.OrigPlain.Sec.s_bss_p70820;
               Symbols.OrigPlain.Sec.e_bss; Symbols.OrigPlain.Seg.top].
  exact W.
Qed.

Lemma exit_drv :
  driver_c.driver.exit_spec_stmt OrigPlain.PImg.psegs Rec_OrigPlain.rec Symbols.OrigPlain.Seg.top
    Symbols.OrigPlain.Sec.e_bss ps_so
    set_so_ps.
Proof.
  intro SE.
  pose proof (ExitAnd2More.Exit.exit_spec ps_so set_so_ps (stdio_exit_today ps_so set_so_ps SE)) as T. revert T.
  unfold OrigPlain.F_atexit.PAEF_INCB, OrigPlain.F_atexit.PAEF_GUARD, OrigPlain.F_atexit.PATX_CALL,
    OrigPlain.F_atexit.PATX,
    F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt, F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post,
      F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
    F_syscallsAndStdioFiles.F_syscalls.ssp_guard, F_syscallsAndStdioFiles.F_syscalls.got_ssp,
      F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.OrigPlain.s___do_fini; Symbols.OrigPlain.s_oft_exit_guard; Symbols.OrigPlain.s___cxa_finalize;
    Symbols.OrigPlain.s_call; Symbols.OrigPlain.s_exit; Symbols.OrigPlain.s___stdio_exit;
      Symbols.OrigPlain.s___stdio_close;
    Symbols.OrigPlain.s___stdio_write; Symbols.OrigPlain.s___stdio_seek; Symbols.OrigPlain.s___stdout_write;
      Symbols.OrigPlain.s___fini;
             Symbols.OrigPlain.s_stderr; (Symbols.OrigPlain.Sec.s_got + 48); (Symbols.OrigPlain.Sec.s_got + 128);
               (Symbols.OrigPlain.Sec.s_got + 136); Symbols.OrigPlain.s___dso_handle; (Symbols.OrigPlain.Sec.s_data +
               40);
               Symbols.OrigPlain.s___stderr_used; Symbols.OrigPlain.s___stdout_FILE; Symbols.OrigPlain.s___stdout_used;
               Symbols.OrigPlain.s___do_fini___finalized; Symbols.OrigPlain.s_oft_in_callback;
             Symbols.OrigPlain.s_builtin_tls; Symbols.OrigPlain.s_builtin_tls_pc8;
               Symbols.OrigPlain.s_finished_atexit;
               Symbols.OrigPlain.s_exit_exit_lock; Symbols.OrigPlain.s___stack_chk_guard; Symbols.OrigPlain.s___libc;
               Symbols.OrigPlain.s___stdin_used; Symbols.OrigPlain.s_ofl_head; Symbols.OrigPlain.Sec.s_bss_p70818;
               Symbols.OrigPlain.Sec.s_bss_p70820; Symbols.OrigPlain.Sec.e_bss;
             Symbols.OrigPlain.Seg.top; 0x400000].
  exact (fun T => T).
Qed.

Lemma pstartup_drv : forall (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw),
  driver_c.driver.pstartup_spec_stmt OrigPlain.PImg.psegs Rec_OrigPlain.rec Symbols.OrigPlain.Seg.rw
    Symbols.OrigPlain.Seg.top 6144513
    OrigPlain.PImg.p_init_pc OrigPlain.PImg.p_phdrs sp0 brk0 mbase inp draw.
Proof.
  intros sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK.
  pose proof (OrigPlain.Startup.pstartup_spec sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK) as T. revert T.
  unfold OrigPlain.Startup.pat_main, OrigPlain.Startup.pcrt_written, F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.OrigPlain.s_gp; Symbols.OrigPlain.s___do_init; Symbols.OrigPlain.s___do_fini;
    Symbols.OrigPlain.s_main;
    Symbols.OrigPlain.s__init; Symbols.OrigPlain.s_libc_start_main_stage2_p44; Symbols.OrigPlain.s___cxa_finalize;
    Symbols.OrigPlain.s__fini; Symbols.OrigPlain.s___stdio_close; Symbols.OrigPlain.s___stdio_write;
      Symbols.OrigPlain.s___stdio_seek;
             Symbols.OrigPlain.s___stdout_write; Symbols.OrigPlain.Seg.rw; Symbols.OrigPlain.s___init;
               Symbols.OrigPlain.s___fini;
               Symbols.OrigPlain.s_stderr; (Symbols.OrigPlain.Sec.s_got + 8); (Symbols.OrigPlain.Sec.s_got + 16);
                 (Symbols.OrigPlain.Sec.s_got + 48); (Symbols.OrigPlain.Sec.s_got + 64); (Symbols.OrigPlain.Sec.s_got +
                 88); (Symbols.OrigPlain.Sec.s_got + 112);
             (Symbols.OrigPlain.Sec.s_got + 128); (Symbols.OrigPlain.Sec.s_got + 136); (Symbols.OrigPlain.Sec.s_data +
               40); Symbols.OrigPlain.s___stderr_used; Symbols.OrigPlain.s___stdout_FILE;
               Symbols.OrigPlain.s___stdout_used; (Symbols.OrigPlain.s___stdout_used + 8);
                 Symbols.OrigPlain.s___do_init___initialized; (Symbols.OrigPlain.s___stdout_used + 25);
               Symbols.OrigPlain.s___do_fini___finalized;
             Symbols.OrigPlain.s____environ; Symbols.OrigPlain.s_builtin_tls; Symbols.OrigPlain.s_builtin_tls_p24;
               Symbols.OrigPlain.s_builtin_tls_p28; Symbols.OrigPlain.s_builtin_tls_p78;
                 Symbols.OrigPlain.s_builtin_tls_pc8;
               Symbols.OrigPlain.s_builtin_tls_pd8; Symbols.OrigPlain.s___thread_list_lock;
                 Symbols.OrigPlain.s_main_tls;
               Symbols.OrigPlain.s_finished_atexit; Symbols.OrigPlain.s_exit_exit_lock;
             Symbols.OrigPlain.s___stack_chk_guard; Symbols.OrigPlain.s___sysinfo; Symbols.OrigPlain.s___progname;
               Symbols.OrigPlain.s___progname_full; Symbols.OrigPlain.s___libc; Symbols.OrigPlain.s___libc_p8;
               Symbols.OrigPlain.s___hwcap; Symbols.OrigPlain.s___malloc_lock; Symbols.OrigPlain.s___stdin_used;
               Symbols.OrigPlain.s_ofl_head;
             Symbols.OrigPlain.Sec.s_bss_p70818; Symbols.OrigPlain.Sec.s_bss_p70820; Symbols.OrigPlain.Seg.top;
               0x400000; 0x5dc201].
  exact (fun T => T).
Qed.

Lemma pmain_drv : forall (rc : runConstT) (rl : runLaunchT),
  @driver_c.driver.pmain_stmt OrigPlain.PImg.psegs Rec_OrigPlain.rec Symbols.OrigPlain.Seg.rw Symbols.OrigPlain.Seg.top
    6144513
    OrigPlain.PImg.p_init_pc OrigPlain.PImg.p_phdrs rc rl.
Proof.
  intros rc rl.
  pose proof (@F_stdio_exitAndPlainMain_asm.PlainMain_asm.plain_main_closed rc rl
    (@OrigPlain.Fuzz_bridge.fuzz_one_bridge rc
                (fun fx => @I7SW.S_TopI.zlib_contract_S7 fx)
                  (@OrigPlain.PlainAllocSlotAndMeta.RF_malloc_spec.rmalloc_spec rc)
                (@W_OrigPlain_1a.RF_free_spec.rfree_spec_proof rc))) as T. revert T.
  unfold OrigPlain.RDriver_iface.pmain_stmt.
  unfold OrigPlain.PImg.PREAD_STAGE, OrigPlain.RDriver_iface.pat_exit, OrigPlain.RDriver_iface.PEXIT,
    OrigPlain.Startup.pat_main,
    OrigPlain.Startup.pcrt_written, OrigPlain.F_atexit.PAEF_INCB, OrigPlain.F_atexit.PAEF_GUARD,
      OrigPlain.F_atexit.PATX_CALL,
    OrigPlain.F_atexit.PATX, F_syscallsAndStdioFiles.F_syscalls.ssp_guard, F_syscallsAndStdioFiles.F_syscalls.got_ssp,
      F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.OrigPlain.s_gp; Symbols.OrigPlain.s___do_init; Symbols.OrigPlain.s___do_fini;
    Symbols.OrigPlain.s_main;
    Symbols.OrigPlain.s_oft_exit_guard; Symbols.OrigPlain.s__init; Symbols.OrigPlain.s_libc_start_main_stage2_p44;
    Symbols.OrigPlain.s___cxa_finalize; Symbols.OrigPlain.s_call; Symbols.OrigPlain.s__fini; Symbols.OrigPlain.s_exit;
             Symbols.OrigPlain.s___stdio_close; Symbols.OrigPlain.s___stdio_write; Symbols.OrigPlain.s___stdio_seek;
               Symbols.OrigPlain.s___stdout_write; Symbols.OrigPlain.Seg.rw; Symbols.OrigPlain.s___init;
                 Symbols.OrigPlain.s___fini;
               Symbols.OrigPlain.s_stderr; (Symbols.OrigPlain.Sec.s_got + 8); (Symbols.OrigPlain.Sec.s_got + 16);
                 (Symbols.OrigPlain.Sec.s_got + 48);
             (Symbols.OrigPlain.Sec.s_got + 64); (Symbols.OrigPlain.Sec.s_got + 88); (Symbols.OrigPlain.Sec.s_got +
               112); (Symbols.OrigPlain.Sec.s_got + 128); (Symbols.OrigPlain.Sec.s_got + 136);
               Symbols.OrigPlain.s___dso_handle; (Symbols.OrigPlain.Sec.s_data + 40);
               Symbols.OrigPlain.s___stderr_used; Symbols.OrigPlain.s___stdout_FILE; Symbols.OrigPlain.s___stdout_used;
                 (Symbols.OrigPlain.s___stdout_used + 8);
             Symbols.OrigPlain.s___do_init___initialized; (Symbols.OrigPlain.s___stdout_used + 25);
               Symbols.OrigPlain.s___do_fini___finalized;
               Symbols.OrigPlain.s_read_stage; Symbols.OrigPlain.s_oft_in_callback; Symbols.OrigPlain.s____environ;
               Symbols.OrigPlain.s_builtin_tls; Symbols.OrigPlain.s_builtin_tls_p24;
                 Symbols.OrigPlain.s_builtin_tls_p28;
               Symbols.OrigPlain.s_builtin_tls_p78;
             Symbols.OrigPlain.s_builtin_tls_pc8; Symbols.OrigPlain.s_builtin_tls_pd8;
               Symbols.OrigPlain.s___thread_list_lock;
               Symbols.OrigPlain.s_main_tls; Symbols.OrigPlain.s_finished_atexit;
                 Symbols.OrigPlain.s_finished_atexit;
               Symbols.OrigPlain.s_exit_exit_lock; Symbols.OrigPlain.s___stack_chk_guard; Symbols.OrigPlain.s___sysinfo;
               Symbols.OrigPlain.s___progname; Symbols.OrigPlain.s___progname_full;
             Symbols.OrigPlain.s___libc; Symbols.OrigPlain.s___libc_p8; Symbols.OrigPlain.s___hwcap;
               Symbols.OrigPlain.s___malloc_lock;
               Symbols.OrigPlain.s___stdin_used; Symbols.OrigPlain.s_ofl_head; Symbols.OrigPlain.Sec.s_bss_p70818;
               Symbols.OrigPlain.Sec.s_bss_p70820; Symbols.OrigPlain.Seg.top; 0x400000;
             0x5dc201].
  exact (fun T => T).
Qed.

Theorem orig_plain_walk : PlainModel.tree_walk_stmt OrigPlain.PImg.psegs OrigPlain.PImg.p_init_pc OrigPlain.PImg.p_phdrs
  OrigPlain.PImg.PREAD_STAGE.
Proof.
  exact (DrvCompose.drv_tree_walk OrigPlain.PImg.psegs Rec_OrigPlain.rec
           Symbols.OrigPlain.Seg.rw Symbols.OrigPlain.Seg.top Symbols.OrigPlain.Sec.e_bss _
           OrigPlain.PImg.p_init_pc OrigPlain.PImg.p_phdrs
           pstartup_drv pmain_drv stdio_exit_drv exit_drv).
Qed.
