(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: t now holds each number and each fact as a field: the 154 definitions that read a
   number from raw and the 155 lemmas that gave a fact for any S : t are removed, each now a field of t with the same
   name and type; the records raw and facts, the definition rng and the lemma rng_ok are removed; rng and rng_ok now
   abbreviate those of Link/RecRng.v; the new Local Notation in_img x means 0x10000 <= x /\ x + 0x1000 <= 0x5f7000. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Prog/HeapS.v, SHA-256
   336b0be588c8109cc5e759e29f379882e985cafc58c7aa2905dd0f185736fd8d; the end of the image is a variable or a field, not
   a number; offsets and lengths of one binary became fields of the record, or went to the build's own file; a field for
   the harness's static buffer; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Prog/HeapS.v, SHA-256
   9fa8b8e3cc79fb56bed265d37495e0b2de963b88b3cd097b77b45d970bc79fc8; with the module paths of this target. *)
(** * The symbol record of the heap family (generated)

    The fields for symbols (not every symbol of the programs has one, and not every field is read in this library):
    [s_<name>] a function's or object's address, [g_<name>] the GOT slot that holds <name>'s address, [x_<section>] a
    section's base ([x_gp] the global pointer, [x_seg1_len] and [x_seg2_len] the lengths of the first two segments),
    [h_<name>] an object of the harness ([h_buf]: its static buffer, into which zlib writes the uncompressed bytes).
    Then one field per fact: [<name>_rng] (the address and the 0x1000 bytes after it lie in 0x10000 .. img_top) and
    [<x>_eq_<y>] (an equation: x + c = y in every build). No program with this record has the symbol __abort_lock:
    [s___abort_lock] is the address of finished_atexit. A build's record (Link/Rec_<Build>.v) fills each number from
    that build's module of Symbols.v (a symbol's address, a section's base, or a section's base plus an offset), but for
    [x_gp], [x_seg1_len] and [x_seg2_len], which it writes as numbers, and each fact by a computation on the numbers. A
    contract or a walk reads a field as [HeapS.<field> SY]. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require RecRng.
Import ListNotations.
Open Scope Z_scope.

Module HeapS.
  Local Notation in_img T x := (0x10000 <= x /\ x + 0x1000 <= @img_top T) (only parsing).
  Abbreviation rng := (RecRng.rng 0x1000) (only parsing).
  Abbreviation rng_ok := RecRng.rng_ok (only parsing).
  Record t := mk {
    top : imgTopT;
    g____environ : Z;
    g___cxa_finalize : Z;
    g___fini : Z;
    g___init : Z;
    g___stack_chk_guard : Z;
    g__fini : Z;
    g__init : Z;
    g_main : Z;
    g_program_invocation_name : Z;
    g_program_invocation_short_name : Z;
    g_stderr : Z;
    g_stdout : Z;
    s_LLVMFuzzerTestOneInput : Z;
    s__Exit : Z;
    s___EH_FRAME_LIST_END__ : Z;
    s____environ : Z;
    s____errno_location : Z;
    s___abort_lock : Z;
    s___addtf3 : Z;
    s___aio_close : Z;
    s___cmptf2 : Z;
    s___cxa_finalize : Z;
    s___divtf3 : Z;
    s___do_fini : Z;
    s___do_fini___finalized : Z;
    s___do_init : Z;
    s___do_init___initialized : Z;
    s___dso_handle : Z;
    s___extenddftf2 : Z;
    s___fini : Z;
    s___fixtfsi : Z;
    s___fixunstfsi : Z;
    s___floatsitf : Z;
    s___floatunsitf : Z;
    s___fpclassifyl : Z;
    s___funcs_on_exit : Z;
    s___fwritex : Z;
    s___hwcap : Z;
    s___init : Z;
    s___init_libc : Z;
    s___init_ssp : Z;
    s___libc : Z;
    s___libc_calloc : Z;
    s___libc_exit_fini : Z;
    s___libc_free : Z;
    s___libc_malloc : Z;
    s___libc_malloc_impl : Z;
    s___libc_start_init : Z;
    s___libc_start_main : Z;
    s___lock : Z;
    s___lockfile : Z;
    s___lseek : Z;
    s___malloc_alloc_meta : Z;
    s___malloc_allzerop : Z;
    s___malloc_context : Z;
    s___malloc_lock : Z;
    s___malloc_replaced : Z;
    s___malloc_size_classes : Z;
    s___mmap : Z;
    s___mprotect : Z;
    s___multf3 : Z;
    s___munmap : Z;
    s___ofl_lock : Z;
    s___progname : Z;
    s___progname_full : Z;
    s___signbitl : Z;
    s___stack_chk_fail_local : Z;
    s___stack_chk_guard : Z;
    s___stderr_used : Z;
    s___stdin_used : Z;
    s___stdio_close : Z;
    s___stdio_exit : Z;
    s___stdio_seek : Z;
    s___stdio_write : Z;
    s___stdout_FILE : Z;
    s___stdout_used : Z;
    s___stdout_write : Z;
    s___subtf3 : Z;
    s___syscall_cp : Z;
    s___syscall_cp_c : Z;
    s___syscall_ret : Z;
    s___sysinfo : Z;
    s___towrite : Z;
    s___unlock : Z;
    s___unlockfile : Z;
    s___vm_wait : Z;
    s__exit : Z;
    s__fini : Z;
    s__init : Z;
    s__start_c : Z;
    s_adler32 : Z;
    s_adler32_z : Z;
    s_alloc_slot : Z;
    s_atexit : Z;
    s_call : Z;
    s_close : Z;
    s_crc32 : Z;
    s_crc32_z : Z;
    s_crc_braid_table : Z;
    s_crc_table : Z;
    s_emit_printf : Z;
    s_enframe : Z;
    s_exit : Z;
    s_exit_exit_lock : Z;
    s_fflush_unlocked : Z;
    s_finished_atexit : Z;
    s_fmt_fp : Z;
    s_fprintf : Z;
    s_free : Z;
    s_frexpl : Z;
    s_fwrite_unlocked : Z;
    s_get_meta : Z;
    s_libc_start_main_stage2 : Z;
    s_main : Z;
    s_malloc : Z;
    s_med_cnt_tab : Z;
    s_memchr : Z;
    s_memcpy : Z;
    s_memset : Z;
    s_nontrivial_free : Z;
    s_ofl_lock : Z;
    s_oft_argc : Z;
    s_oft_exit_guard : Z;
    s_oft_in_callback : Z;
    s_open : Z;
    s_pad : Z;
    s_pop_arg : Z;
    s_printf_core : Z;
    s_read : Z;
    s_read_stage : Z;
    s_scalbn : Z;
    s_small_cnt_tab : Z;
    s_states : Z;
    s_static_init_tls : Z;
    s_stderr : Z;
    s_strerror : Z;
    s_strnlen : Z;
    s_target_alloc_count : Z;
    s_target_alloc_init : Z;
    s_target_run : Z;
    s_target_run_initialized : Z;
    s_vfprintf : Z;
    s_vprintf : Z;
    s_wctomb : Z;
    s_xdigits : Z;
    x_bss : Z;
    x_data : Z;
    x_got : Z;
    x_rodata : Z;
    x_gp : Z;
    x_seg1_len : Z;
    x_seg2_len : Z;
    x_text : Z;
    h_buf : Z;
    g____environ_rng : in_img top g____environ;
    g___cxa_finalize_rng : in_img top g___cxa_finalize;
    g___fini_rng : in_img top g___fini;
    g___init_rng : in_img top g___init;
    g___stack_chk_guard_rng : in_img top g___stack_chk_guard;
    g__fini_rng : in_img top g__fini;
    g__init_rng : in_img top g__init;
    g_main_rng : in_img top g_main;
    g_program_invocation_name_rng : in_img top g_program_invocation_name;
    g_program_invocation_short_name_rng : in_img top g_program_invocation_short_name;
    g_stderr_rng : in_img top g_stderr;
    g_stdout_rng : in_img top g_stdout;
    s_LLVMFuzzerTestOneInput_rng : in_img top s_LLVMFuzzerTestOneInput;
    s__Exit_rng : in_img top s__Exit;
    s___EH_FRAME_LIST_END___rng : in_img top s___EH_FRAME_LIST_END__;
    s____environ_rng : in_img top s____environ;
    s____errno_location_rng : in_img top s____errno_location;
    s___abort_lock_rng : in_img top s___abort_lock;
    s___addtf3_rng : in_img top s___addtf3;
    s___aio_close_rng : in_img top s___aio_close;
    s___cmptf2_rng : in_img top s___cmptf2;
    s___cxa_finalize_rng : in_img top s___cxa_finalize;
    s___divtf3_rng : in_img top s___divtf3;
    s___do_fini_rng : in_img top s___do_fini;
    s___do_fini___finalized_rng : in_img top s___do_fini___finalized;
    s___do_init_rng : in_img top s___do_init;
    s___do_init___initialized_rng : in_img top s___do_init___initialized;
    s___dso_handle_rng : in_img top s___dso_handle;
    s___extenddftf2_rng : in_img top s___extenddftf2;
    s___fini_rng : in_img top s___fini;
    s___fixtfsi_rng : in_img top s___fixtfsi;
    s___fixunstfsi_rng : in_img top s___fixunstfsi;
    s___floatsitf_rng : in_img top s___floatsitf;
    s___floatunsitf_rng : in_img top s___floatunsitf;
    s___fpclassifyl_rng : in_img top s___fpclassifyl;
    s___funcs_on_exit_rng : in_img top s___funcs_on_exit;
    s___fwritex_rng : in_img top s___fwritex;
    s___hwcap_rng : in_img top s___hwcap;
    s___init_rng : in_img top s___init;
    s___init_libc_rng : in_img top s___init_libc;
    s___init_ssp_rng : in_img top s___init_ssp;
    s___libc_rng : in_img top s___libc;
    s___libc_calloc_rng : in_img top s___libc_calloc;
    s___libc_exit_fini_rng : in_img top s___libc_exit_fini;
    s___libc_free_rng : in_img top s___libc_free;
    s___libc_malloc_rng : in_img top s___libc_malloc;
    s___libc_malloc_impl_rng : in_img top s___libc_malloc_impl;
    s___libc_start_init_rng : in_img top s___libc_start_init;
    s___libc_start_main_rng : in_img top s___libc_start_main;
    s___lock_rng : in_img top s___lock;
    s___lockfile_rng : in_img top s___lockfile;
    s___lseek_rng : in_img top s___lseek;
    s___malloc_alloc_meta_rng : in_img top s___malloc_alloc_meta;
    s___malloc_allzerop_rng : in_img top s___malloc_allzerop;
    s___malloc_context_rng : in_img top s___malloc_context;
    s___malloc_lock_rng : in_img top s___malloc_lock;
    s___malloc_replaced_rng : in_img top s___malloc_replaced;
    s___malloc_size_classes_rng : in_img top s___malloc_size_classes;
    s___mmap_rng : in_img top s___mmap;
    s___mprotect_rng : in_img top s___mprotect;
    s___multf3_rng : in_img top s___multf3;
    s___munmap_rng : in_img top s___munmap;
    s___ofl_lock_rng : in_img top s___ofl_lock;
    s___progname_rng : in_img top s___progname;
    s___progname_full_rng : in_img top s___progname_full;
    s___signbitl_rng : in_img top s___signbitl;
    s___stack_chk_fail_local_rng : in_img top s___stack_chk_fail_local;
    s___stack_chk_guard_rng : in_img top s___stack_chk_guard;
    s___stderr_used_rng : in_img top s___stderr_used;
    s___stdin_used_rng : in_img top s___stdin_used;
    s___stdio_close_rng : in_img top s___stdio_close;
    s___stdio_exit_rng : in_img top s___stdio_exit;
    s___stdio_seek_rng : in_img top s___stdio_seek;
    s___stdio_write_rng : in_img top s___stdio_write;
    s___stdout_FILE_rng : in_img top s___stdout_FILE;
    s___stdout_used_rng : in_img top s___stdout_used;
    s___stdout_write_rng : in_img top s___stdout_write;
    s___subtf3_rng : in_img top s___subtf3;
    s___syscall_cp_rng : in_img top s___syscall_cp;
    s___syscall_cp_c_rng : in_img top s___syscall_cp_c;
    s___syscall_ret_rng : in_img top s___syscall_ret;
    s___sysinfo_rng : in_img top s___sysinfo;
    s___towrite_rng : in_img top s___towrite;
    s___unlock_rng : in_img top s___unlock;
    s___unlockfile_rng : in_img top s___unlockfile;
    s___vm_wait_rng : in_img top s___vm_wait;
    s__exit_rng : in_img top s__exit;
    s__fini_rng : in_img top s__fini;
    s__init_rng : in_img top s__init;
    s__start_c_rng : in_img top s__start_c;
    s_adler32_rng : in_img top s_adler32;
    s_adler32_z_rng : in_img top s_adler32_z;
    s_alloc_slot_rng : in_img top s_alloc_slot;
    s_atexit_rng : in_img top s_atexit;
    s_call_rng : in_img top s_call;
    s_close_rng : in_img top s_close;
    s_crc32_rng : in_img top s_crc32;
    s_crc32_z_rng : in_img top s_crc32_z;
    s_crc_braid_table_rng : in_img top s_crc_braid_table;
    s_crc_table_rng : in_img top s_crc_table;
    s_emit_printf_rng : in_img top s_emit_printf;
    s_enframe_rng : in_img top s_enframe;
    s_exit_rng : in_img top s_exit;
    s_exit_exit_lock_rng : in_img top s_exit_exit_lock;
    s_fflush_unlocked_rng : in_img top s_fflush_unlocked;
    s_finished_atexit_rng : in_img top s_finished_atexit;
    s_fmt_fp_rng : in_img top s_fmt_fp;
    s_fprintf_rng : in_img top s_fprintf;
    s_free_rng : in_img top s_free;
    s_frexpl_rng : in_img top s_frexpl;
    s_fwrite_unlocked_rng : in_img top s_fwrite_unlocked;
    s_get_meta_rng : in_img top s_get_meta;
    s_libc_start_main_stage2_rng : in_img top s_libc_start_main_stage2;
    s_main_rng : in_img top s_main;
    s_malloc_rng : in_img top s_malloc;
    s_med_cnt_tab_rng : in_img top s_med_cnt_tab;
    s_memchr_rng : in_img top s_memchr;
    s_memcpy_rng : in_img top s_memcpy;
    s_memset_rng : in_img top s_memset;
    s_nontrivial_free_rng : in_img top s_nontrivial_free;
    s_ofl_lock_rng : in_img top s_ofl_lock;
    s_oft_argc_rng : in_img top s_oft_argc;
    s_oft_exit_guard_rng : in_img top s_oft_exit_guard;
    s_oft_in_callback_rng : in_img top s_oft_in_callback;
    s_open_rng : in_img top s_open;
    s_pad_rng : in_img top s_pad;
    s_pop_arg_rng : in_img top s_pop_arg;
    s_printf_core_rng : in_img top s_printf_core;
    s_read_rng : in_img top s_read;
    s_read_stage_rng : in_img top s_read_stage;
    s_scalbn_rng : in_img top s_scalbn;
    s_small_cnt_tab_rng : in_img top s_small_cnt_tab;
    s_states_rng : in_img top s_states;
    s_static_init_tls_rng : in_img top s_static_init_tls;
    s_stderr_rng : in_img top s_stderr;
    s_strerror_rng : in_img top s_strerror;
    s_strnlen_rng : in_img top s_strnlen;
    s_target_alloc_count_rng : in_img top s_target_alloc_count;
    s_target_alloc_init_rng : in_img top s_target_alloc_init;
    s_target_run_rng : in_img top s_target_run;
    s_target_run_initialized_rng : in_img top s_target_run_initialized;
    s_vfprintf_rng : in_img top s_vfprintf;
    s_vprintf_rng : in_img top s_vprintf;
    s_wctomb_rng : in_img top s_wctomb;
    s_xdigits_rng : in_img top s_xdigits;
    x_bss_rng : in_img top x_bss;
    x_data_rng : in_img top x_data;
    x_got_rng : in_img top x_got;
    x_rodata_rng : in_img top x_rodata;
    x_text_rng : in_img top x_text;
    s___fini_eq_s_stderr : s___fini + 8 = s_stderr
  } as S.
  (** The record's image end is found where a record is at hand. *)
  Existing Class t.
  #[global] Existing Instance top.

End HeapS.
