(* SPDX-License-Identifier: MIT *)
(** * The plain walk from the existing plain proofs, through [ck/DrvCompose]

    [plain_walk_today]: [PlainModel.plain_walk_stmt], from [DrvCompose.plain_walk_of_drv] and the existing
    lemmas of [asan_agrees_alloc_forced_only/Plain/]: the start-up ([Startup.pstartup_spec]), main
    ([PlainMain_asm.plain_main_closed] with [Fuzz_bridge.fuzz_one_bridge]), __stdio_exit
    ([F_stdio_exit.stdio_exit_proof_ps]) and exit ([Exit.exit_spec]).  Each [*_drv] lemma below gives
    the driver statement of [Prog/driver_c.v] at the plain image and [Link/Rec_Plain.rec] from
    the existing statement (the same definitions unfolded, the same literals rewritten). *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import PState.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require
  PImg StdioFiles F_syscalls F_atexit Startup Exit RDriver_iface F_stdio_exit PlainMain_asm Fuzz_bridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require driver_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Import LinkLib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Plain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PlainModel DrvCompose.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaFast.lia_fast).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Lemma stdio_exit_drv :
  driver_c.driver.stdio_exit_spec_stmt Plain.PImg.psegs Rec_Plain.rec Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss
    ps_so set_so_ps.
Proof.
  pose proof Plain.F_stdio_exit.stdio_exit_proof_ps as T. revert T.
  unfold Plain.StdioFiles.stdio_exit_spec_stmt.
  unfold Plain.StdioFiles.stdio_exit_post, Plain.StdioFiles.GLOBALS_TOP, Plain.F_syscalls.ssp_guard,
    Plain.F_syscalls.got_ssp, Plain.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s___stdio_exit; Symbols.Plain.s___stdio_close; Symbols.Plain.s___stdio_write;
    Symbols.Plain.s___stdio_seek; Symbols.Plain.s___stdout_write; 0x1e780; 0x1f7c0; Symbols.Plain.s___stderr_used;
    Symbols.Plain.s___stdout_FILE; Symbols.Plain.s___stdout_used; Symbols.Plain.Sec.s_bss_p10150;
             Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___libc; Symbols.Plain.s___stdin_used;
               Symbols.Plain.Sec.s_bss_p30810; Symbols.Plain.Sec.s_bss_p30820; Symbols.Plain.Sec.s_bss_p30828;
               Symbols.Plain.Sec.e_bss; Symbols.Plain.Seg.top].
  exact (fun T => T).
Qed.

(** The existing __stdio_exit statement from the driver's (the link of Link/Plain_driver.v, as it is). *)
Lemma stdio_exit_today : forall {St : Type} (get_so : St -> Stdio.stdout_st) (set_so : Stdio.stdout_st -> St -> St),
  driver_c.driver.stdio_exit_spec_stmt Plain.PImg.psegs Rec_Plain.rec Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss
    get_so set_so ->
  Plain.StdioFiles.stdio_exit_spec_stmt get_so set_so.
Proof.
  intros St get_so set_so W.
  unfold Plain.StdioFiles.stdio_exit_spec_stmt.
  unfold Plain.StdioFiles.stdio_exit_post, Plain.StdioFiles.GLOBALS_TOP, Plain.F_syscalls.ssp_guard,
    Plain.F_syscalls.got_ssp, Plain.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s___stdio_exit; Symbols.Plain.s___stdio_close; Symbols.Plain.s___stdio_write;
    Symbols.Plain.s___stdio_seek; Symbols.Plain.s___stdout_write; 0x1e780; 0x1f7c0; Symbols.Plain.s___stderr_used;
    Symbols.Plain.s___stdout_FILE; Symbols.Plain.s___stdout_used; Symbols.Plain.Sec.s_bss_p10150;
             Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___libc; Symbols.Plain.s___stdin_used;
               Symbols.Plain.Sec.s_bss_p30810; Symbols.Plain.Sec.s_bss_p30820; Symbols.Plain.Sec.s_bss_p30828;
               Symbols.Plain.Sec.e_bss; Symbols.Plain.Seg.top].
  exact W.
Qed.

Lemma exit_drv :
  driver_c.driver.exit_spec_stmt Plain.PImg.psegs Rec_Plain.rec Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss ps_so
    set_so_ps.
Proof.
  intro SE.
  pose proof (Plain.Exit.exit_spec ps_so set_so_ps (stdio_exit_today ps_so set_so_ps SE)) as T. revert T.
  unfold Plain.F_atexit.PAEF_INCB, Plain.F_atexit.PAEF_GUARD, Plain.F_atexit.PATX_CALL, Plain.F_atexit.PATX,
    Plain.StdioFiles.stdio_exit_spec_stmt, Plain.StdioFiles.stdio_exit_post, Plain.StdioFiles.GLOBALS_TOP,
    Plain.F_syscalls.ssp_guard, Plain.F_syscalls.got_ssp, Plain.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s___do_fini; Symbols.Plain.s_oft_exit_guard; Symbols.Plain.s___cxa_finalize;
    Symbols.Plain.s_call; Symbols.Plain.s_exit; Symbols.Plain.s___stdio_exit; Symbols.Plain.s___stdio_close;
    Symbols.Plain.s___stdio_write; Symbols.Plain.s___stdio_seek; Symbols.Plain.s___stdout_write; Symbols.Plain.s___fini;
             Symbols.Plain.s_stderr; 0x1e730; 0x1e780; 0x1e788; Symbols.Plain.s___dso_handle; 0x1f7c0;
               Symbols.Plain.s___stderr_used; Symbols.Plain.s___stdout_FILE; Symbols.Plain.s___stdout_used;
               Symbols.Plain.s___do_fini___finalized; Symbols.Plain.s_oft_in_callback;
             Symbols.Plain.Sec.s_bss_p10088; Symbols.Plain.Sec.s_bss_p10150; Symbols.Plain.s_finished_atexit;
               Symbols.Plain.s_exit_exit_lock; Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___libc;
               Symbols.Plain.s___stdin_used; Symbols.Plain.Sec.s_bss_p30810; Symbols.Plain.Sec.s_bss_p30820;
               Symbols.Plain.Sec.s_bss_p30828; Symbols.Plain.Sec.e_bss;
             Symbols.Plain.Seg.top; 0x400000].
  exact (fun T => T).
Qed.

Lemma pstartup_drv : forall (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw),
  driver_c.driver.pstartup_spec_stmt Plain.PImg.psegs Rec_Plain.rec 0x1e000 Symbols.Plain.Seg.top 6144513
    Plain.PImg.p_init_pc Plain.PImg.p_phdrs sp0 brk0 mbase inp draw.
Proof.
  intros sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK.
  pose proof (Plain.Startup.pstartup_spec sp0 brk0 mbase inp draw VSP VARGV VLAUNCH LOK) as T. revert T.
  unfold Plain.Startup.pat_main, Plain.Startup.pcrt_written, Plain.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s_crc_table_p2ac; Symbols.Plain.s___do_init; Symbols.Plain.s___do_fini; Symbols.Plain.s_main;
    Symbols.Plain.s__init; Symbols.Plain.s_libc_start_main_stage2_p44; Symbols.Plain.s___cxa_finalize;
    Symbols.Plain.s__fini; Symbols.Plain.s___stdio_close; Symbols.Plain.s___stdio_write; Symbols.Plain.s___stdio_seek;
             Symbols.Plain.s___stdout_write; 0x1e000; Symbols.Plain.s___init; Symbols.Plain.s___fini;
               Symbols.Plain.s_stderr; 0x1e708; 0x1e710; 0x1e730; 0x1e740; 0x1e758; 0x1e770;
             0x1e780; 0x1e788; 0x1f7c0; Symbols.Plain.s___stderr_used; Symbols.Plain.s___stdout_FILE;
               Symbols.Plain.s___stdout_used; 0x1f9a0; Symbols.Plain.s___do_init___initialized; 0x1f9b1;
               Symbols.Plain.s___do_fini___finalized;
             Symbols.Plain.s____environ; Symbols.Plain.Sec.s_bss_p10088; Symbols.Plain.Sec.s_bss_p100ac;
               Symbols.Plain.Sec.s_bss_p100b0; Symbols.Plain.Sec.s_bss_p10100; Symbols.Plain.Sec.s_bss_p10150;
               Symbols.Plain.Sec.s_bss_p10160; Symbols.Plain.Sec.s_bss_p30158; Symbols.Plain.Sec.s_bss_p30160;
               Symbols.Plain.s___abort_lock; Symbols.Plain.s_exit_exit_lock;
             Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___sysinfo; Symbols.Plain.s___progname;
               Symbols.Plain.s___progname_full; Symbols.Plain.s___libc; Symbols.Plain.s___libc_p8;
               Symbols.Plain.s___hwcap; Symbols.Plain.s___malloc_lock; Symbols.Plain.s___stdin_used;
               Symbols.Plain.Sec.s_bss_p30810;
             Symbols.Plain.Sec.s_bss_p30820; Symbols.Plain.Sec.s_bss_p30828; Symbols.Plain.Seg.top; 0x400000; 0x5dc201].
  exact (fun T => T).
Qed.

Lemma pmain_drv : forall (rc : runConstT) (rl : runLaunchT),
  @driver_c.driver.pmain_stmt Plain.PImg.psegs Rec_Plain.rec 0x1e000 Symbols.Plain.Seg.top 6144513
    Plain.PImg.p_init_pc Plain.PImg.p_phdrs rc rl.
Proof.
  intros rc rl.
  pose proof (@Plain.PlainMain_asm.plain_main_closed rc rl (@Plain.Fuzz_bridge.fuzz_one_bridge rc)) as T. revert T.
  unfold Plain.RDriver_iface.pmain_stmt.
  unfold Plain.PImg.PREAD_STAGE, Plain.RDriver_iface.pat_exit, Plain.RDriver_iface.PEXIT, Plain.Startup.pat_main,
    Plain.Startup.pcrt_written, Plain.F_atexit.PAEF_INCB, Plain.F_atexit.PAEF_GUARD, Plain.F_atexit.PATX_CALL,
    Plain.F_atexit.PATX, Plain.F_syscalls.ssp_guard, Plain.F_syscalls.got_ssp, Plain.StdioFiles.file_cells.
  lits64_in [Symbols.Plain.s_crc_table_p2ac; Symbols.Plain.s___do_init; Symbols.Plain.s___do_fini; Symbols.Plain.s_main;
    Symbols.Plain.s_oft_exit_guard; Symbols.Plain.s__init; Symbols.Plain.s_libc_start_main_stage2_p44;
    Symbols.Plain.s___cxa_finalize; Symbols.Plain.s_call; Symbols.Plain.s__fini; Symbols.Plain.s_exit;
             Symbols.Plain.s___stdio_close; Symbols.Plain.s___stdio_write; Symbols.Plain.s___stdio_seek;
               Symbols.Plain.s___stdout_write; 0x1e000; Symbols.Plain.s___init; Symbols.Plain.s___fini;
               Symbols.Plain.s_stderr; 0x1e708; 0x1e710; 0x1e730;
             0x1e740; 0x1e758; 0x1e770; 0x1e780; 0x1e788; Symbols.Plain.s___dso_handle; 0x1f7c0;
               Symbols.Plain.s___stderr_used; Symbols.Plain.s___stdout_FILE; Symbols.Plain.s___stdout_used; 0x1f9a0;
             Symbols.Plain.s___do_init___initialized; 0x1f9b1; Symbols.Plain.s___do_fini___finalized;
               Symbols.Plain.s_read_stage; Symbols.Plain.s_oft_in_callback; Symbols.Plain.s____environ;
               Symbols.Plain.Sec.s_bss_p10088; Symbols.Plain.Sec.s_bss_p100ac; Symbols.Plain.Sec.s_bss_p100b0;
               Symbols.Plain.Sec.s_bss_p10100;
             Symbols.Plain.Sec.s_bss_p10150; Symbols.Plain.Sec.s_bss_p10160; Symbols.Plain.Sec.s_bss_p30158;
               Symbols.Plain.Sec.s_bss_p30160; Symbols.Plain.s___abort_lock; Symbols.Plain.s_finished_atexit;
               Symbols.Plain.s_exit_exit_lock; Symbols.Plain.s___stack_chk_guard; Symbols.Plain.s___sysinfo;
               Symbols.Plain.s___progname; Symbols.Plain.s___progname_full;
             Symbols.Plain.s___libc; Symbols.Plain.s___libc_p8; Symbols.Plain.s___hwcap; Symbols.Plain.s___malloc_lock;
               Symbols.Plain.s___stdin_used; Symbols.Plain.Sec.s_bss_p30810; Symbols.Plain.Sec.s_bss_p30820;
               Symbols.Plain.Sec.s_bss_p30828; Symbols.Plain.Seg.top; 0x400000;
             0x5dc201].
  exact (fun T => T).
Qed.

Theorem plain_walk_today : PlainModel.plain_walk_stmt.
Proof. exact (DrvCompose.plain_walk_of_drv pstartup_drv pmain_drv stdio_exit_drv exit_drv). Qed.
