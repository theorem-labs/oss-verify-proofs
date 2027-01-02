(* SPDX-License-Identifier: MIT *)
(** * The plain walk from the proofs of [asan_agrees_alloc_forced_only/Plain/], through [ck/DrvCompose]

    [plain_walk_today]: [PlainModel.plain_walk_stmt], from [DrvCompose.plain_walk_of_drv] and the lemmas of
    [asan_agrees_alloc_forced_only/Plain/]: the start-up ([Startup.pstartup_spec]), main
    ([PlainMain_asm.plain_main_closed] with [Fuzz_bridge.fuzz_one_bridge] and the inflate contract
    [I7S/S_TopI.zlib_contract_S7]), __stdio_exit ([F_stdio_exit.stdio_exit_proof_ps]) and exit ([Exit.exit_spec]). Each
    [*_drv] lemma below gives the driver statement of [Prog/driver_c.v] at the plain image and [Link/Rec_Plain.rec] from
    the statement of [asan_agrees_alloc_forced_only/Plain/] (its definitions unfolded, its literals rewritten). *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require KStepAnd2More.
Import KStepAnd2More.PState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require PImg
  F_syscallsAndStdioFiles F_atexit Startup ExitAnd2More RDriver_iface F_stdio_exitAndPlainMain_asm Fuzz_bridge
  PlainAllocSlotAndMeta.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.I7S Require S_TopI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require driver_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Import LinkLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_Plain W_Plain_1a.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require PlainModel DrvCompose.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaFast.lia_fast).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Lemma stdio_exit_drv :
  driver_c.driver.stdio_exit_spec_stmt Plain.PImg.psegs Rec_Plain.rec Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss
    ps_so set_so_ps.
Proof.
  pose proof F_stdio_exitAndPlainMain_asm.F_stdio_exit.stdio_exit_proof_ps as T. revert T.
  unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt.
  unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post, F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
    F_syscallsAndStdioFiles.F_syscalls.ssp_guard,
    F_syscallsAndStdioFiles.F_syscalls.got_ssp, F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s___stdio_exit; Symbols.Plain.s___stdio_close; Symbols.Plain.s___stdio_write;
    Symbols.Plain.s___stdio_seek; Symbols.Plain.s___stdout_write; (Symbols.Plain.Sec.s_got + 128);
      (Symbols.Plain.Sec.s_data + 40); Symbols.Plain.s___stderr_used;
    Symbols.Plain.s___stdout_FILE; Symbols.Plain.s___stdout_used; Symbols.Plain.s_builtin_tls_pc8;
             Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___libc; Symbols.Plain.s___stdin_used;
               Symbols.Plain.s_ofl_head; Symbols.Plain.Sec.s_bss_p70818; Symbols.Plain.Sec.s_bss_p70820;
               Symbols.Plain.Sec.e_bss; Symbols.Plain.Seg.top].
  exact (fun T => T).
Qed.

(** The __stdio_exit statement of [StdioFiles] from the driver's: [stdio_exit_drv]'s steps, the other way round. *)
Lemma stdio_exit_today : forall {St : Type} (get_so : St -> StdioAnd5More.Stdio.stdout_st) (set_so :
  StdioAnd5More.Stdio.stdout_st -> St -> St),
  driver_c.driver.stdio_exit_spec_stmt Plain.PImg.psegs Rec_Plain.rec Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss
    get_so set_so ->
  F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt get_so set_so.
Proof.
  intros St get_so set_so W.
  unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt.
  unfold F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post, F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
    F_syscallsAndStdioFiles.F_syscalls.ssp_guard,
    F_syscallsAndStdioFiles.F_syscalls.got_ssp, F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s___stdio_exit; Symbols.Plain.s___stdio_close; Symbols.Plain.s___stdio_write;
    Symbols.Plain.s___stdio_seek; Symbols.Plain.s___stdout_write; (Symbols.Plain.Sec.s_got + 128);
      (Symbols.Plain.Sec.s_data + 40); Symbols.Plain.s___stderr_used;
    Symbols.Plain.s___stdout_FILE; Symbols.Plain.s___stdout_used; Symbols.Plain.s_builtin_tls_pc8;
             Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___libc; Symbols.Plain.s___stdin_used;
               Symbols.Plain.s_ofl_head; Symbols.Plain.Sec.s_bss_p70818; Symbols.Plain.Sec.s_bss_p70820;
               Symbols.Plain.Sec.e_bss; Symbols.Plain.Seg.top].
  exact W.
Qed.

Lemma exit_drv :
  driver_c.driver.exit_spec_stmt Plain.PImg.psegs Rec_Plain.rec Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss ps_so
    set_so_ps.
Proof.
  intro SE.
  pose proof (ExitAnd2More.Exit.exit_spec ps_so set_so_ps (stdio_exit_today ps_so set_so_ps SE)) as T. revert T.
  unfold Plain.F_atexit.PAEF_INCB, Plain.F_atexit.PAEF_GUARD, Plain.F_atexit.PATX_CALL, Plain.F_atexit.PATX,
    F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt, F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post,
      F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
    F_syscallsAndStdioFiles.F_syscalls.ssp_guard, F_syscallsAndStdioFiles.F_syscalls.got_ssp,
      F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s___do_fini; Symbols.Plain.s_oft_exit_guard; Symbols.Plain.s___cxa_finalize;
    Symbols.Plain.s_call; Symbols.Plain.s_exit; Symbols.Plain.s___stdio_exit; Symbols.Plain.s___stdio_close;
    Symbols.Plain.s___stdio_write; Symbols.Plain.s___stdio_seek; Symbols.Plain.s___stdout_write; Symbols.Plain.s___fini;
             Symbols.Plain.s_stderr; (Symbols.Plain.Sec.s_got + 48); (Symbols.Plain.Sec.s_got + 128);
               (Symbols.Plain.Sec.s_got + 136); Symbols.Plain.s___dso_handle; (Symbols.Plain.Sec.s_data + 40);
               Symbols.Plain.s___stderr_used; Symbols.Plain.s___stdout_FILE; Symbols.Plain.s___stdout_used;
               Symbols.Plain.s___do_fini___finalized; Symbols.Plain.s_oft_in_callback;
             Symbols.Plain.s_builtin_tls; Symbols.Plain.s_builtin_tls_pc8; Symbols.Plain.s_finished_atexit;
               Symbols.Plain.s_exit_exit_lock; Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___libc;
               Symbols.Plain.s___stdin_used; Symbols.Plain.s_ofl_head; Symbols.Plain.Sec.s_bss_p70818;
               Symbols.Plain.Sec.s_bss_p70820; Symbols.Plain.Sec.e_bss;
             Symbols.Plain.Seg.top; 0x400000].
  exact (fun T => T).
Qed.

Lemma pstartup_drv : forall (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw),
  driver_c.driver.pstartup_spec_stmt Plain.PImg.psegs Rec_Plain.rec Symbols.Plain.Seg.rw Symbols.Plain.Seg.top 6144513
    Plain.PImg.p_init_pc Plain.PImg.p_phdrs sp0 brk0 mbase inp draw.
Proof.
  intros sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK.
  pose proof (Plain.Startup.pstartup_spec sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK) as T. revert T.
  unfold Plain.Startup.pat_main, Plain.Startup.pcrt_written, F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s_gp; Symbols.Plain.s___do_init; Symbols.Plain.s___do_fini; Symbols.Plain.s_main;
    Symbols.Plain.s__init; Symbols.Plain.s_libc_start_main_stage2_p44; Symbols.Plain.s___cxa_finalize;
    Symbols.Plain.s__fini; Symbols.Plain.s___stdio_close; Symbols.Plain.s___stdio_write; Symbols.Plain.s___stdio_seek;
             Symbols.Plain.s___stdout_write; Symbols.Plain.Seg.rw; Symbols.Plain.s___init; Symbols.Plain.s___fini;
               Symbols.Plain.s_stderr; (Symbols.Plain.Sec.s_got + 8); (Symbols.Plain.Sec.s_got + 16);
                 (Symbols.Plain.Sec.s_got + 48); (Symbols.Plain.Sec.s_got + 64); (Symbols.Plain.Sec.s_got + 88);
                 (Symbols.Plain.Sec.s_got + 112);
             (Symbols.Plain.Sec.s_got + 128); (Symbols.Plain.Sec.s_got + 136); (Symbols.Plain.Sec.s_data + 40);
               Symbols.Plain.s___stderr_used; Symbols.Plain.s___stdout_FILE;
               Symbols.Plain.s___stdout_used; (Symbols.Plain.s___stdout_used + 8);
                 Symbols.Plain.s___do_init___initialized; (Symbols.Plain.s___stdout_used + 17);
               Symbols.Plain.s___do_fini___finalized;
             Symbols.Plain.s____environ; Symbols.Plain.s_builtin_tls; Symbols.Plain.s_builtin_tls_p24;
               Symbols.Plain.s_builtin_tls_p28; Symbols.Plain.s_builtin_tls_p78; Symbols.Plain.s_builtin_tls_pc8;
               Symbols.Plain.s_builtin_tls_pd8; Symbols.Plain.s___thread_list_lock; Symbols.Plain.s_main_tls;
               Symbols.Plain.s_finished_atexit; Symbols.Plain.s_exit_exit_lock;
             Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___sysinfo; Symbols.Plain.s___progname;
               Symbols.Plain.s___progname_full; Symbols.Plain.s___libc; Symbols.Plain.s___libc_p8;
               Symbols.Plain.s___hwcap; Symbols.Plain.s___malloc_lock; Symbols.Plain.s___stdin_used;
               Symbols.Plain.s_ofl_head;
             Symbols.Plain.Sec.s_bss_p70818; Symbols.Plain.Sec.s_bss_p70820; Symbols.Plain.Seg.top; 0x400000; 0x5dc201].
  exact (fun T => T).
Qed.

Lemma pmain_drv : forall (rc : runConstT) (rl : runLaunchT),
  @driver_c.driver.pmain_stmt Plain.PImg.psegs Rec_Plain.rec Symbols.Plain.Seg.rw Symbols.Plain.Seg.top 6144513
    Plain.PImg.p_init_pc Plain.PImg.p_phdrs rc rl.
Proof.
  intros rc rl.
  pose proof (@F_stdio_exitAndPlainMain_asm.PlainMain_asm.plain_main_closed rc rl (@Plain.Fuzz_bridge.fuzz_one_bridge rc
                (fun fx => @I7S.S_TopI.zlib_contract_S7 fx) (@Plain.PlainAllocSlotAndMeta.RF_malloc_spec.rmalloc_spec
                  rc)
                (@W_Plain_1a.RF_free_spec.rfree_spec_proof rc))) as T. revert T.
  unfold Plain.RDriver_iface.pmain_stmt.
  unfold Plain.PImg.PREAD_STAGE, Plain.RDriver_iface.pat_exit, Plain.RDriver_iface.PEXIT, Plain.Startup.pat_main,
    Plain.Startup.pcrt_written, Plain.F_atexit.PAEF_INCB, Plain.F_atexit.PAEF_GUARD, Plain.F_atexit.PATX_CALL,
    Plain.F_atexit.PATX, F_syscallsAndStdioFiles.F_syscalls.ssp_guard, F_syscallsAndStdioFiles.F_syscalls.got_ssp,
      F_syscallsAndStdioFiles.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s_gp; Symbols.Plain.s___do_init; Symbols.Plain.s___do_fini; Symbols.Plain.s_main;
    Symbols.Plain.s_oft_exit_guard; Symbols.Plain.s__init; Symbols.Plain.s_libc_start_main_stage2_p44;
    Symbols.Plain.s___cxa_finalize; Symbols.Plain.s_call; Symbols.Plain.s__fini; Symbols.Plain.s_exit;
             Symbols.Plain.s___stdio_close; Symbols.Plain.s___stdio_write; Symbols.Plain.s___stdio_seek;
               Symbols.Plain.s___stdout_write; Symbols.Plain.Seg.rw; Symbols.Plain.s___init; Symbols.Plain.s___fini;
               Symbols.Plain.s_stderr; (Symbols.Plain.Sec.s_got + 8); (Symbols.Plain.Sec.s_got + 16);
                 (Symbols.Plain.Sec.s_got + 48);
             (Symbols.Plain.Sec.s_got + 64); (Symbols.Plain.Sec.s_got + 88); (Symbols.Plain.Sec.s_got + 112);
               (Symbols.Plain.Sec.s_got + 128); (Symbols.Plain.Sec.s_got + 136); Symbols.Plain.s___dso_handle;
               (Symbols.Plain.Sec.s_data + 40);
               Symbols.Plain.s___stderr_used; Symbols.Plain.s___stdout_FILE; Symbols.Plain.s___stdout_used;
                 (Symbols.Plain.s___stdout_used + 8);
             Symbols.Plain.s___do_init___initialized; (Symbols.Plain.s___stdout_used + 17);
               Symbols.Plain.s___do_fini___finalized;
               Symbols.Plain.s_read_stage; Symbols.Plain.s_oft_in_callback; Symbols.Plain.s____environ;
               Symbols.Plain.s_builtin_tls; Symbols.Plain.s_builtin_tls_p24; Symbols.Plain.s_builtin_tls_p28;
               Symbols.Plain.s_builtin_tls_p78;
             Symbols.Plain.s_builtin_tls_pc8; Symbols.Plain.s_builtin_tls_pd8; Symbols.Plain.s___thread_list_lock;
               Symbols.Plain.s_main_tls; Symbols.Plain.s_finished_atexit; Symbols.Plain.s_finished_atexit;
               Symbols.Plain.s_exit_exit_lock; Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___sysinfo;
               Symbols.Plain.s___progname; Symbols.Plain.s___progname_full;
             Symbols.Plain.s___libc; Symbols.Plain.s___libc_p8; Symbols.Plain.s___hwcap; Symbols.Plain.s___malloc_lock;
               Symbols.Plain.s___stdin_used; Symbols.Plain.s_ofl_head; Symbols.Plain.Sec.s_bss_p70818;
               Symbols.Plain.Sec.s_bss_p70820; Symbols.Plain.Seg.top; 0x400000;
             0x5dc201].
  exact (fun T => T).
Qed.

Theorem plain_walk_today : PlainModel.plain_walk_stmt.
Proof. exact (DrvCompose.plain_walk_of_drv pstartup_drv pmain_drv stdio_exit_drv exit_drv). Qed.
