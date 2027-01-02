(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Ubsan, with
   offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Ubsan, with
   offsets. Three numbers deleted from the lits64_in list of a proof; no proof needs them. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/Ubsan_driver.v, SHA-256
   ca8b5ecd587aaf22b0e205967390c8521b0aa21dda021debee3ecf6e2ade1892 and
   projects/zlib/checksum_fuzzer/proofs/lib/Link/Ubsan_driver_mh.v, SHA-256
   e4fabd8471d9d1a53d36facc8e32e78e6a3bc7ece0a38cc1755d3a24f8fc1e22; 2 files joined in one, each a module with its old
   name; Link/Ubsan_driver.v for the UBSan program without the zlib patch: its image, the names and addresses of its
   functions and data; Link/Ubsan_driver_mh.v for the UBSan program without the zlib patch: its image, the names and
   addresses of its functions and data; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/OrigUbsan_driver_mhAndOrigUbsan_driver.v, SHA-256
   c76ff27a68bac4ca26faf0fe803b9d7f027bc137434e4be00243bbe865853545; with the module paths and addresses of this target.
   *)
(* 2 modules, each named after the file that it was; other files name them
   OrigUbsan_driver_mhAndOrigUbsan_driver.<module>: OrigUbsan_driver, OrigUbsan_driver_mh. *)
From Stdlib Require ZArith.ZArith Lists.List.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require KStepAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require UImg
  F_syscallsAndStdioFiles F_stdio_exitAndPlainMain_asm PImg F_atexit StartupAndRF_mm_syscalls Harness_iface
  RDriver_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require LinkLib Rec_OrigUbsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require driver_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require RunConst.

Module OrigUbsan_driver.
(* The text of Link/Ubsan_driver_mhAndUbsan_driver.v (module Ubsan_driver)
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
(** Link, UBSan image, for the UBSan walk (ck/OrigUbsanWalk.v): the driver statement [stdio_exit_spec_stmt]
   (Prog/driver_c.v) at the UBSan image ([OrigUbsan.UImg.usegs]) and the UBSan build's symbol record
   ([Link/Rec_OrigUbsan.rec]), with k5 and k6 as in ck/DrvCompose.v, proved from the walk at the UBSan image's addresses
   (module F_stdio_exit of asan_agrees_alloc_forced_only/OrigUbsan/F_stdio_exitAndPlainMain_asm.v). *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import LinkLib.

(* [lits64_in] for a hypothesis: rewrite H's 64-bit literals whose value is in l to [Z_to_bv 64 z] *)
Ltac lits64_hyp l H :=
  repeat match type of H with context [@BV 64 ?z ?w] =>
    let b := eval vm_compute in (existsb (Z.eqb z) l) in
    lazymatch b with true => rewrite (bv64_lit z w) in H end
  end.

Import ZArithSel.
Module L_stdio_exit_spec_stmt.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
  Lemma stdio_exit_spec_stmt_ubsan :
    @OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog.driver_c.driver.stdio_exit_spec_stmt
      OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.UImg.usegs
      OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link.Rec_OrigUbsan.rec Symbols.OrigUbsan.Seg.top
        Symbols.OrigUbsan.Sec.e_bss
      KStepAnd2More.PState.PState
      KStepAnd2More.PState.ps_so
      KStepAnd2More.PState.set_so_ps.
  Proof.
    pose proof
      F_stdio_exitAndPlainMain_asm.F_stdio_exit.stdio_exit_proof_ps
      as H.
    unfold
      F_syscallsAndStdioFiles.StdioFiles.stdio_exit_spec_stmt,
  F_syscallsAndStdioFiles.StdioFiles.stdio_exit_post,
      F_syscallsAndStdioFiles.StdioFiles.GLOBALS_TOP,
      F_syscallsAndStdioFiles.F_syscalls.ssp_guard,
      F_syscallsAndStdioFiles.F_syscalls.got_ssp,
      F_syscallsAndStdioFiles.StdioFiles.file_cells in
        H.
    lits64_hyp [Symbols.OrigUbsan.s___stdio_exit; Symbols.OrigUbsan.s___stdio_close; Symbols.OrigUbsan.s___stdio_write;
      Symbols.OrigUbsan.s___stdio_seek; Symbols.OrigUbsan.s___stdout_write; 0x22f88%Z; Symbols.OrigUbsan.Sec.s_data_p28;
      Symbols.OrigUbsan.s___stderr_used; Symbols.OrigUbsan.s___stdout_FILE;
                Symbols.OrigUbsan.s___stdout_used; 0x74300%Z; Symbols.OrigUbsan.s___stack_chk_guard;
                  Symbols.OrigUbsan.s___libc;
                  Symbols.OrigUbsan.s___stdin_used; Symbols.OrigUbsan.s_ofl_head;
                    Symbols.OrigUbsan.Sec.s_bss_p70818;
                  Symbols.OrigUbsan.Sec.s_bss_p70820; Symbols.OrigUbsan.Sec.e_bss;
                Symbols.OrigUbsan.Seg.top] H.
    exact H.
  Qed.
End L_stdio_exit_spec_stmt.
End OrigUbsan_driver.

Module OrigUbsan_driver_mh.
(* The text of Link/Ubsan_driver_mhAndUbsan_driver.v (module Ubsan_driver_mh)
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
(* For the UBSan walk (ck/OrigUbsanWalk.v): the main driver statement of Prog/driver_c.v at the UBSan image
   (OrigUbsan/UImg.usegs) and Link/Rec_OrigUbsan.rec (premise 2 of ck/DrvCompose.drv_tree_walk), from
   OrigUbsan/F_stdio_exitAndPlainMain_asm.v (module PlainMain_asm), under the harness statement
   OrigUbsan/Harness_iface.fuzz_one_stmt (LLVMFuzzerTestOneInput has other code in the UBSan build, so its walk is not
   the plain build's). The plain build's link steps, with the UBSan literals. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import LinkLib.
Open Scope Z_scope.

Import ZArithSel.
Module L_ubsan_mh.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
  Lemma pmain_stmt_ubsan_of_harness : forall (rc : RunConst.runConstT) (rl : RunConst.runLaunchT),
    @OrigUbsan.Harness_iface.fuzz_one_stmt rc ->
    @driver_c.driver.pmain_stmt OrigUbsan.UImg.usegs Rec_OrigUbsan.rec Symbols.OrigUbsan.Seg.rw
      Symbols.OrigUbsan.Seg.top 6144513
      OrigUbsan.UImg.u_init_pc OrigUbsan.UImg.u_phdrs rc rl.
  Proof.
    intros rc rl FZ.
    pose proof (@F_stdio_exitAndPlainMain_asm.PlainMain_asm.plain_main_closed rc rl FZ) as T. revert T.
    unfold OrigUbsan.RDriver_iface.pmain_stmt.
    unfold OrigUbsan.PImg.PREAD_STAGE, OrigUbsan.RDriver_iface.pat_exit, OrigUbsan.RDriver_iface.PEXIT,
      StartupAndRF_mm_syscalls.Startup.pat_main, StartupAndRF_mm_syscalls.Startup.pcrt_written,
        OrigUbsan.F_atexit.PAEF_INCB,
        OrigUbsan.F_atexit.PAEF_GUARD,
      OrigUbsan.F_atexit.PATX_CALL, OrigUbsan.F_atexit.PATX, F_syscallsAndStdioFiles.F_syscalls.ssp_guard,
        F_syscallsAndStdioFiles.F_syscalls.got_ssp,
      F_syscallsAndStdioFiles.StdioFiles.file_cells.
    lits64_in [Symbols.OrigUbsan.s_gp; Symbols.OrigUbsan.s___do_init; Symbols.OrigUbsan.s___do_fini;
      Symbols.OrigUbsan.s_main; Symbols.OrigUbsan.s_oft_exit_guard; Symbols.OrigUbsan.s__init;
      Symbols.OrigUbsan.s_libc_start_main_stage2_p44; Symbols.OrigUbsan.s___cxa_finalize; Symbols.OrigUbsan.s_call;
      Symbols.OrigUbsan.s__fini; Symbols.OrigUbsan.s_exit;
               Symbols.OrigUbsan.s___stdio_close; Symbols.OrigUbsan.s___stdio_write; Symbols.OrigUbsan.s___stdio_seek;
                 Symbols.OrigUbsan.s___stdout_write; Symbols.OrigUbsan.Seg.rw; Symbols.OrigUbsan.s___init;
                   Symbols.OrigUbsan.s___fini;
                 Symbols.OrigUbsan.s_stderr; (Symbols.OrigUbsan.Sec.s_got + 8); (Symbols.OrigUbsan.Sec.s_got + 16);
                   (Symbols.OrigUbsan.Sec.s_got + 48);
               (Symbols.OrigUbsan.Sec.s_got + 64); (Symbols.OrigUbsan.Sec.s_got + 88); (Symbols.OrigUbsan.Sec.s_got +
                 112); (Symbols.OrigUbsan.Sec.s_got + 128); (Symbols.OrigUbsan.Sec.s_got + 136);
                 Symbols.OrigUbsan.s___dso_handle; Symbols.OrigUbsan.Sec.s_data_p28;
                 Symbols.OrigUbsan.s___stderr_used; Symbols.OrigUbsan.s___stdout_FILE;
                   Symbols.OrigUbsan.s___stdout_used;
                 Symbols.OrigUbsan.Sec.s_data_p208;
               Symbols.OrigUbsan.s___do_init___initialized; Symbols.OrigUbsan.Sec.s_bss_p1;
                 Symbols.OrigUbsan.s___do_fini___finalized; Symbols.OrigUbsan.s_read_stage;
                   Symbols.OrigUbsan.s_oft_in_callback;
                 Symbols.OrigUbsan.s____environ; (Symbols.OrigUbsan.s____environ + 8); (Symbols.OrigUbsan.s____environ +
                   44); (Symbols.OrigUbsan.s____environ + 48); (Symbols.OrigUbsan.s____environ + 128);
               (Symbols.OrigUbsan.s____environ + 208); (Symbols.OrigUbsan.s____environ + 224);
                 Symbols.OrigUbsan.s_finished_atexit; Symbols.OrigUbsan.s_finished_atexit;
                 Symbols.OrigUbsan.s_exit_exit_lock; Symbols.OrigUbsan.s___stack_chk_guard;
                   Symbols.OrigUbsan.s___sysinfo;
                 Symbols.OrigUbsan.s___progname; Symbols.OrigUbsan.s___progname_full;
               Symbols.OrigUbsan.s___libc; Symbols.OrigUbsan.s___libc_p8; Symbols.OrigUbsan.s___libc_p38;
                 Symbols.OrigUbsan.s___hwcap;
                 Symbols.OrigUbsan.s___malloc_lock; Symbols.OrigUbsan.s___stdin_used;
                   Symbols.OrigUbsan.s_ofl_head;
                 Symbols.OrigUbsan.Sec.s_bss_p70818; Symbols.OrigUbsan.Sec.s_bss_p70820; Symbols.OrigUbsan.Seg.top;
                   0x400000;
               0x5dc201].
    exact (fun T => T).
  Qed.
End L_ubsan_mh.
End OrigUbsan_driver_mh.
