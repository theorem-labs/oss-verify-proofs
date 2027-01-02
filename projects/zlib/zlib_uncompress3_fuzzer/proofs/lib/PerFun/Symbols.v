(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: the 926 Definitions made parse-only abbreviations, values unchanged; 2,744 names
   added: 479 function and object symbols, 11 sections, 4 section ends, 4 load-segment bounds and 2,246 symbol plus
   offset names; the header comment rewritten to match. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Symbols.v, SHA-256
   9075b31700aba6c87901955828d1b7ccceb3b7d05266f45141c75b199e512bb6; header comment; names for the unpatched programs;
   this target's addresses; names that it needs beside the first target's; no name for a function that it does not have;
   the sentence on the names has no target's name; a name that holds an address says this target's symbol and offset; no
   name that no file uses. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Symbols.v, SHA-256
   eed262defc836d6b65bcaaf56ca1d7b251235902f7b031f47d520ba1377d4cb4; with the module paths and addresses of this target;
   four more names for places in this target's harness. *)
(** * zlib / zlib_uncompress3_fuzzer: the symbols the contracts' records use

    The symbols the family records name (Link/Rec_<Build>.v), cut from the builds' full symbol tables. The addresses
    come from the builds' symbol tables; f_<hex> is a function that no table names. It also holds names for the other
    proofs, from the same tables and the builds' load segments: more symbols and sections, section ends, load-segment
    bounds and symbols plus offsets. Each name is used in these proofs. Each program image has a module of its own
    (Plain, Ubsan, Asan, AsanUbsan, Classifier), and so have the unpatched plain and UBSan programs (OrigPlain,
    OrigUbsan; their names are found by comparing the code with that of the patched programs). [s_<name>] is the address
    of the function or object <name>, each character of <name> other than a letter, a digit or [_] written [_]; the
    module [Sec] names the allocated sections the same way, less the leading [.]. [Sec.e_<section>] is the end of a
    section: its start plus its size. The module [Seg] names load-segment bounds, rounded out to 4 KiB pages: [Seg.top]
    is the end of the last load segment and [Seg.lo_<n>] the start of load segment <n> (from 0, in program-header
    order); [Seg.text], [Seg.rw] and [Seg.data] are the first pages of the program's code, of the memory that it writes,
    and of what stays writable after the start-up. [s_<name>_p<hex>] (in [Sec] too) is [s_<name>] + 0x<hex>. [s_gp] is
    the program's global pointer. Each name is an abbreviation, only for parsing, so a term written with it is the same
    term as one written with its numeral. *)
From Stdlib Require Import ZArith.

Module Plain.
(* The harness's buffer, zlib's allocation functions, and points inside the harness and zlib's functions. *)
Abbreviation s__ZL6buffer := 0x32f10%Z (only parsing).
Abbreviation s_zcalloc := 0x17280%Z (only parsing).
Abbreviation s_zcfree := 0x17290%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p58 := 0x14dcc%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p7c := 0x14df0%Z (only parsing).
Abbreviation s_uncompress2_p34 := 0x14fcc%Z (only parsing).
Abbreviation s_inflateInit__p60 := 0x151d4%Z (only parsing).
Abbreviation s_updatewindow_p4c := 0x170d4%Z (only parsing).
Abbreviation s_updatewindow_p50 := 0x170d8%Z (only parsing).
Abbreviation s_inflateEnd_p68 := 0x1724c%Z (only parsing).
Abbreviation s_inflateEnd_p6c := 0x17250%Z (only parsing).
Abbreviation s_inflateEnd_p80 := 0x17264%Z (only parsing).
Abbreviation s_inflateEnd_p84 := 0x17268%Z (only parsing).
Abbreviation s_crc_table := 0x10fe0%Z (only parsing).
Abbreviation s_gp := 0x10800%Z (only parsing).
Abbreviation s_crc_braid_table := 0x113e0%Z (only parsing).
Abbreviation s___malloc_size_classes := 0x1245c%Z (only parsing).
Abbreviation s_small_cnt_tab := 0x124bc%Z (only parsing).
Abbreviation s_med_cnt_tab := 0x124d7%Z (only parsing).
Abbreviation s_states := 0x12624%Z (only parsing).
Abbreviation s_xdigits := 0x127f4%Z (only parsing).
Abbreviation s___EH_FRAME_LIST_END__ := 0x131f8%Z (only parsing).
Abbreviation s__start_c := 0x147a4%Z (only parsing).
Abbreviation s___do_init := 0x147d0%Z (only parsing).
Abbreviation s___do_fini := 0x14844%Z (only parsing).
Abbreviation s_main := 0x148d4%Z (only parsing).
Abbreviation s_target_alloc_init := 0x14b98%Z (only parsing).
Abbreviation s_target_alloc_count := 0x14b9c%Z (only parsing).
Abbreviation s_target_run := 0x14ba4%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x14cfc%Z (only parsing).
Abbreviation s_emit_printf := 0x14d2c%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x14d74%Z (only parsing).
Abbreviation s_crc32_z := 0x17da0%Z (only parsing).
Abbreviation s_crc32 := 0x18404%Z (only parsing).
Abbreviation s_adler32_z := 0x17298%Z (only parsing).
Abbreviation s_adler32 := 0x1765c%Z (only parsing).
Abbreviation s__init := 0x1896c%Z (only parsing).
Abbreviation s___init_libc := 0x18970%Z (only parsing).
Abbreviation s___libc_start_init := 0x18b9c%Z (only parsing).
Abbreviation s___libc_start_main := 0x18be8%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0x18c48%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0x18c8c%Z (only parsing).
Abbreviation s_static_init_tls := 0x18c90%Z (only parsing).
Abbreviation s__Exit := 0x19198%Z (only parsing).
Abbreviation s___funcs_on_exit := 0x18f40%Z (only parsing).
Abbreviation s___cxa_finalize := 0x19008%Z (only parsing).
Abbreviation s_atexit := 0x1900c%Z (only parsing).
Abbreviation s_call := 0x190d0%Z (only parsing).
Abbreviation s__fini := 0x190d4%Z (only parsing).
Abbreviation s___libc_exit_fini := 0x190d8%Z (only parsing).
Abbreviation s_exit := 0x19124%Z (only parsing).
Abbreviation s_open := 0x191b4%Z (only parsing).
Abbreviation s___init_ssp := 0x19298%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0x192f8%Z (only parsing).
Abbreviation s___syscall_ret := 0x19300%Z (only parsing).
Abbreviation s____errno_location := 0x19338%Z (only parsing).
Abbreviation s_free := 0x19344%Z (only parsing).
Abbreviation s___libc_calloc := 0x19348%Z (only parsing).
Abbreviation s___libc_malloc := 0x19480%Z (only parsing).
Abbreviation s_malloc := 0x19484%Z (only parsing).
Abbreviation s___libc_free := 0x19488%Z (only parsing).
Abbreviation s_get_meta := 0x19654%Z (only parsing).
Abbreviation s_nontrivial_free := 0x19764%Z (only parsing).
Abbreviation s___malloc_alloc_meta := 0x19b3c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_pb4 := 0x19bf0%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p108 := 0x19c44%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p12c := 0x19c68%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p168 := 0x19ca4%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p18c := 0x19cc8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1b8 := 0x19cf4%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1e4 := 0x19d20%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p218 := 0x19d54%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2a8 := 0x19de4%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2b8 := 0x19df4%Z (only parsing).
Abbreviation s___libc_malloc_impl := 0x19e14%Z (only parsing).
Abbreviation s_alloc_slot := 0x1a184%Z (only parsing).
Abbreviation s_alloc_slot_pc8 := 0x1a24c%Z (only parsing).
Abbreviation s_alloc_slot_pf4 := 0x1a278%Z (only parsing).
Abbreviation s_alloc_slot_p11c := 0x1a2a0%Z (only parsing).
Abbreviation s_alloc_slot_p128 := 0x1a2ac%Z (only parsing).
Abbreviation s_alloc_slot_p1a0 := 0x1a324%Z (only parsing).
Abbreviation s_alloc_slot_p1e0 := 0x1a364%Z (only parsing).
Abbreviation s_alloc_slot_p1f8 := 0x1a37c%Z (only parsing).
Abbreviation s_alloc_slot_p204 := 0x1a388%Z (only parsing).
Abbreviation s_alloc_slot_p2cc := 0x1a450%Z (only parsing).
Abbreviation s_alloc_slot_p310 := 0x1a494%Z (only parsing).
Abbreviation s_alloc_slot_p3e0 := 0x1a564%Z (only parsing).
Abbreviation s_alloc_slot_p3e4 := 0x1a568%Z (only parsing).
Abbreviation s_alloc_slot_p458 := 0x1a5dc%Z (only parsing).
Abbreviation s_alloc_slot_p6b0 := 0x1a834%Z (only parsing).
Abbreviation s_enframe := 0x1aa28%Z (only parsing).
Abbreviation s___malloc_allzerop := 0x1ab78%Z (only parsing).
Abbreviation s___vm_wait := 0x1acf0%Z (only parsing).
Abbreviation s___mmap := 0x1acf4%Z (only parsing).
Abbreviation s___mprotect := 0x1ade0%Z (only parsing).
Abbreviation s___munmap := 0x1ae28%Z (only parsing).
Abbreviation s_fflush_unlocked := 0x1ae70%Z (only parsing).
Abbreviation s___lockfile := 0x1afe0%Z (only parsing).
Abbreviation s___unlockfile := 0x1b0dc%Z (only parsing).
Abbreviation s_fprintf := 0x1b13c%Z (only parsing).
Abbreviation s___fwritex := 0x1b1a0%Z (only parsing).
Abbreviation s_fwrite_unlocked := 0x1b2d8%Z (only parsing).
Abbreviation s___towrite := 0x1b390%Z (only parsing).
Abbreviation s___stdio_exit := 0x1b3e4%Z (only parsing).
Abbreviation s___ofl_lock := 0x1b588%Z (only parsing).
Abbreviation s___aio_close := 0x1b5c4%Z (only parsing).
Abbreviation s___stdio_close := 0x1b5c8%Z (only parsing).
Abbreviation s___stdio_write := 0x1b5f4%Z (only parsing).
Abbreviation s___stdio_seek := 0x1b784%Z (only parsing).
Abbreviation s___stdout_write := 0x1b78c%Z (only parsing).
Abbreviation s_vfprintf := 0x1b82c%Z (only parsing).
Abbreviation s_printf_core := 0x1b9dc%Z (only parsing).
Abbreviation s_pop_arg := 0x1c80c%Z (only parsing).
Abbreviation s_pad := 0x1c940%Z (only parsing).
Abbreviation s_fmt_fp := 0x1ca14%Z (only parsing).
Abbreviation s_strerror := 0x1e0dc%Z (only parsing).
Abbreviation s_wctomb := 0x1e120%Z (only parsing).
Abbreviation s___extenddftf2 := 0x1e270%Z (only parsing).
Abbreviation s___signbitl := 0x1e400%Z (only parsing).
Abbreviation s___fpclassifyl := 0x1e408%Z (only parsing).
Abbreviation s_frexpl := 0x1e44c%Z (only parsing).
Abbreviation s___cmptf2 := 0x1e524%Z (only parsing).
Abbreviation s___multf3 := 0x1e5ec%Z (only parsing).
Abbreviation s___floatsitf := 0x1ecec%Z (only parsing).
Abbreviation s_scalbn := 0x1edf4%Z (only parsing).
Abbreviation s___subtf3 := 0x1ee8c%Z (only parsing).
Abbreviation s___addtf3 := 0x1ee9c%Z (only parsing).
Abbreviation s___fixunstfsi := 0x1f6a4%Z (only parsing).
Abbreviation s___floatunsitf := 0x1f738%Z (only parsing).
Abbreviation s___fixtfsi := 0x1f824%Z (only parsing).
Abbreviation s___divtf3 := 0x1f8cc%Z (only parsing).
Abbreviation s_vprintf := 0x201d0%Z (only parsing).
Abbreviation s_memcpy := 0x201ec%Z (only parsing).
Abbreviation s_memset := 0x205f0%Z (only parsing).
Abbreviation s_strnlen := 0x206e8%Z (only parsing).
Abbreviation s_memchr := 0x2072c%Z (only parsing).
Abbreviation s___lock := 0x207f8%Z (only parsing).
Abbreviation s___unlock := 0x20a80%Z (only parsing).
Abbreviation s___syscall_cp_c := 0x20af4%Z (only parsing).
Abbreviation s___syscall_cp := 0x20b18%Z (only parsing).
Abbreviation s__exit := 0x20b28%Z (only parsing).
Abbreviation s_close := 0x20b34%Z (only parsing).
Abbreviation s___lseek := 0x20b88%Z (only parsing).
Abbreviation s_read := 0x20b94%Z (only parsing).
Abbreviation s___init := 0x21bc8%Z (only parsing).
Abbreviation s___fini := 0x21bd0%Z (only parsing).
Abbreviation s_stderr := 0x21bd8%Z (only parsing).
Abbreviation s___dso_handle := 0x22c80%Z (only parsing).
Abbreviation s_oft_argc := 0x22c90%Z (only parsing).
Abbreviation s___stderr_used := 0x22d90%Z (only parsing).
Abbreviation s___stdout_FILE := 0x22d98%Z (only parsing).
Abbreviation s___stdout_used := 0x22e80%Z (only parsing).
Abbreviation s___do_init___initialized := 0x22e90%Z (only parsing).
Abbreviation s___do_fini___finalized := 0x22ed8%Z (only parsing).
Abbreviation s_read_stage := 0x22ed9%Z (only parsing).
Abbreviation s_target_run_initialized := 0x32ee0%Z (only parsing).
Abbreviation s_oft_in_callback := 0x32ee4%Z (only parsing).
Abbreviation s____environ := 0x72f10%Z (only parsing).
Abbreviation s_finished_atexit := 0x93020%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x93240%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x93248%Z (only parsing).
Abbreviation s___sysinfo := 0x93250%Z (only parsing).
Abbreviation s___progname := 0x93258%Z (only parsing).
Abbreviation s___progname_full := 0x93260%Z (only parsing).
Abbreviation s___libc := 0x93268%Z (only parsing).
Abbreviation s___libc_p1 := 0x93269%Z (only parsing).
Abbreviation s___libc_p2 := 0x9326a%Z (only parsing).
Abbreviation s___libc_p3 := 0x9326b%Z (only parsing).
Abbreviation s___libc_p4 := 0x9326c%Z (only parsing).
Abbreviation s___libc_p5 := 0x9326d%Z (only parsing).
Abbreviation s___libc_p6 := 0x9326e%Z (only parsing).
Abbreviation s___libc_p7 := 0x9326f%Z (only parsing).
Abbreviation s___libc_p8 := 0x93270%Z (only parsing).
Abbreviation s___libc_p30 := 0x93298%Z (only parsing).
Abbreviation s___hwcap := 0x932d0%Z (only parsing).
Abbreviation s___malloc_lock := 0x932d8%Z (only parsing).
Abbreviation s___malloc_context := 0x932e0%Z (only parsing).
Abbreviation s___malloc_replaced := 0x93680%Z (only parsing).
Abbreviation s___stdin_used := 0x93688%Z (only parsing).
Abbreviation s_ofl_lock := 0x93690%Z (only parsing).
Abbreviation s_builtin_tls := 0x72f18%Z (only parsing).
Abbreviation s_builtin_tls_p24 := 0x72f3c%Z (only parsing).
Abbreviation s_builtin_tls_p28 := 0x72f40%Z (only parsing).
Abbreviation s_builtin_tls_p78 := 0x72f90%Z (only parsing).
Abbreviation s_builtin_tls_pc8 := 0x72fe0%Z (only parsing).
Abbreviation s_builtin_tls_pd8 := 0x72ff0%Z (only parsing).
Abbreviation s___thread_list_lock := 0x92fe8%Z (only parsing).
Abbreviation s_main_tls := 0x92ff0%Z (only parsing).
Abbreviation s_ofl_head := 0x93698%Z (only parsing).
Module Sec.
Abbreviation s_rodata := 0x10298%Z (only parsing).
Abbreviation s_rodata_p21a4 := 0x1243c%Z (only parsing).
Abbreviation s_text := 0x14788%Z (only parsing).
Abbreviation s_got := 0x21be8%Z (only parsing).
Abbreviation s_data := 0x22c80%Z (only parsing).
Abbreviation s_bss := 0x22e90%Z (only parsing).
Abbreviation s_bss_p10060 := 0x32ef0%Z (only parsing).
Abbreviation s_bss_p70818 := 0x936a8%Z (only parsing).
Abbreviation s_bss_p70820 := 0x936b0%Z (only parsing).
Abbreviation e_bss := 0x93ab0%Z (only parsing).
End Sec.
Module Seg.
Abbreviation text := 0x14000%Z (only parsing).
Abbreviation rw := 0x21000%Z (only parsing).
Abbreviation data := 0x22000%Z (only parsing).
Abbreviation top := 0x94000%Z (only parsing).
End Seg.
End Plain.

Module Ubsan.
(* The harness's buffer, zlib's allocation functions, and points inside the harness and zlib's functions. *)
Abbreviation s__ZL6buffer := 0x34230%Z (only parsing).
Abbreviation s_zcalloc := 0x17e18%Z (only parsing).
Abbreviation s_zcfree := 0x17e28%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p48 := 0x14dec%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p6c := 0x14e10%Z (only parsing).
Abbreviation s_uncompress2_p4c := 0x15050%Z (only parsing).
Abbreviation s_inflateInit__p6c := 0x1526c%Z (only parsing).
Abbreviation s_updatewindow_p6c := 0x17c14%Z (only parsing).
Abbreviation s_updatewindow_p70 := 0x17c18%Z (only parsing).
Abbreviation s_inflateEnd_p74 := 0x17de0%Z (only parsing).
Abbreviation s_inflateEnd_p78 := 0x17de4%Z (only parsing).
Abbreviation s_inflateEnd_p8c := 0x17df8%Z (only parsing).
Abbreviation s_inflateEnd_p90 := 0x17dfc%Z (only parsing).
Abbreviation s_crc_table := 0x10fe0%Z (only parsing).
Abbreviation s_gp := 0x10800%Z (only parsing).
Abbreviation s_crc_braid_table := 0x113e0%Z (only parsing).
Abbreviation s___malloc_size_classes := 0x1245c%Z (only parsing).
Abbreviation s_small_cnt_tab := 0x124bc%Z (only parsing).
Abbreviation s_med_cnt_tab := 0x124d7%Z (only parsing).
Abbreviation s_states := 0x12624%Z (only parsing).
Abbreviation s_xdigits := 0x127f4%Z (only parsing).
Abbreviation s___EH_FRAME_LIST_END__ := 0x131f8%Z (only parsing).
Abbreviation s__start_c := 0x147d4%Z (only parsing).
Abbreviation s___do_init := 0x14800%Z (only parsing).
Abbreviation s___do_fini := 0x14874%Z (only parsing).
Abbreviation s_main := 0x14904%Z (only parsing).
Abbreviation s_target_alloc_init := 0x14bc8%Z (only parsing).
Abbreviation s_target_alloc_count := 0x14bcc%Z (only parsing).
Abbreviation s_target_run := 0x14bd4%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x14d2c%Z (only parsing).
Abbreviation s_emit_printf := 0x14d5c%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x14da4%Z (only parsing).
Abbreviation s_crc32_z := 0x18ca4%Z (only parsing).
Abbreviation s_crc32 := 0x19420%Z (only parsing).
Abbreviation s_adler32_z := 0x17e30%Z (only parsing).
Abbreviation s_adler32 := 0x18360%Z (only parsing).
Abbreviation s__init := 0x19c80%Z (only parsing).
Abbreviation s___init_libc := 0x19c84%Z (only parsing).
Abbreviation s___libc_start_init := 0x19eb0%Z (only parsing).
Abbreviation s___libc_start_main := 0x19efc%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0x19f5c%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0x19fa0%Z (only parsing).
Abbreviation s_static_init_tls := 0x19fa4%Z (only parsing).
Abbreviation s__Exit := 0x1a4ac%Z (only parsing).
Abbreviation s___funcs_on_exit := 0x1a254%Z (only parsing).
Abbreviation s___cxa_finalize := 0x1a31c%Z (only parsing).
Abbreviation s_atexit := 0x1a320%Z (only parsing).
Abbreviation s_call := 0x1a3e4%Z (only parsing).
Abbreviation s__fini := 0x1a3e8%Z (only parsing).
Abbreviation s___libc_exit_fini := 0x1a3ec%Z (only parsing).
Abbreviation s_exit := 0x1a438%Z (only parsing).
Abbreviation s_open := 0x1a4c8%Z (only parsing).
Abbreviation s___init_ssp := 0x1a5ac%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0x1a60c%Z (only parsing).
Abbreviation s___syscall_ret := 0x1a614%Z (only parsing).
Abbreviation s____errno_location := 0x1a64c%Z (only parsing).
Abbreviation s_free := 0x1a658%Z (only parsing).
Abbreviation s___libc_calloc := 0x1a65c%Z (only parsing).
Abbreviation s___libc_malloc := 0x1a794%Z (only parsing).
Abbreviation s_malloc := 0x1a798%Z (only parsing).
Abbreviation s___libc_free := 0x1a79c%Z (only parsing).
Abbreviation s_get_meta := 0x1a968%Z (only parsing).
Abbreviation s_nontrivial_free := 0x1aa78%Z (only parsing).
Abbreviation s___malloc_alloc_meta := 0x1ae50%Z (only parsing).
Abbreviation s___malloc_alloc_meta_pb4 := 0x1af04%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p108 := 0x1af58%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p12c := 0x1af7c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p168 := 0x1afb8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p18c := 0x1afdc%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1b8 := 0x1b008%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1e4 := 0x1b034%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p218 := 0x1b068%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2a8 := 0x1b0f8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2b8 := 0x1b108%Z (only parsing).
Abbreviation s___libc_malloc_impl := 0x1b128%Z (only parsing).
Abbreviation s_alloc_slot := 0x1b498%Z (only parsing).
Abbreviation s_alloc_slot_pc8 := 0x1b560%Z (only parsing).
Abbreviation s_alloc_slot_pf4 := 0x1b58c%Z (only parsing).
Abbreviation s_alloc_slot_p11c := 0x1b5b4%Z (only parsing).
Abbreviation s_alloc_slot_p128 := 0x1b5c0%Z (only parsing).
Abbreviation s_alloc_slot_p1a0 := 0x1b638%Z (only parsing).
Abbreviation s_alloc_slot_p1e0 := 0x1b678%Z (only parsing).
Abbreviation s_alloc_slot_p1f8 := 0x1b690%Z (only parsing).
Abbreviation s_alloc_slot_p204 := 0x1b69c%Z (only parsing).
Abbreviation s_alloc_slot_p2cc := 0x1b764%Z (only parsing).
Abbreviation s_alloc_slot_p310 := 0x1b7a8%Z (only parsing).
Abbreviation s_alloc_slot_p3e0 := 0x1b878%Z (only parsing).
Abbreviation s_alloc_slot_p3e4 := 0x1b87c%Z (only parsing).
Abbreviation s_alloc_slot_p458 := 0x1b8f0%Z (only parsing).
Abbreviation s_alloc_slot_p6b0 := 0x1bb48%Z (only parsing).
Abbreviation s_enframe := 0x1bd3c%Z (only parsing).
Abbreviation s___malloc_allzerop := 0x1be8c%Z (only parsing).
Abbreviation s___vm_wait := 0x1c004%Z (only parsing).
Abbreviation s___mmap := 0x1c008%Z (only parsing).
Abbreviation s___mprotect := 0x1c0f4%Z (only parsing).
Abbreviation s___munmap := 0x1c13c%Z (only parsing).
Abbreviation s_fflush_unlocked := 0x1c184%Z (only parsing).
Abbreviation s___lockfile := 0x1c2f4%Z (only parsing).
Abbreviation s___unlockfile := 0x1c3f0%Z (only parsing).
Abbreviation s_fprintf := 0x1c450%Z (only parsing).
Abbreviation s___fwritex := 0x1c4b4%Z (only parsing).
Abbreviation s_fwrite_unlocked := 0x1c5ec%Z (only parsing).
Abbreviation s___towrite := 0x1c6a4%Z (only parsing).
Abbreviation s___stdio_exit := 0x1c6f8%Z (only parsing).
Abbreviation s___ofl_lock := 0x1c89c%Z (only parsing).
Abbreviation s___aio_close := 0x1c8d8%Z (only parsing).
Abbreviation s___stdio_close := 0x1c8dc%Z (only parsing).
Abbreviation s___stdio_write := 0x1c908%Z (only parsing).
Abbreviation s___stdio_seek := 0x1ca98%Z (only parsing).
Abbreviation s___stdout_write := 0x1caa0%Z (only parsing).
Abbreviation s_vfprintf := 0x1cb40%Z (only parsing).
Abbreviation s_printf_core := 0x1ccf0%Z (only parsing).
Abbreviation s_pop_arg := 0x1db20%Z (only parsing).
Abbreviation s_pad := 0x1dc54%Z (only parsing).
Abbreviation s_fmt_fp := 0x1dd28%Z (only parsing).
Abbreviation s_strerror := 0x1f3f0%Z (only parsing).
Abbreviation s_wctomb := 0x1f434%Z (only parsing).
Abbreviation s___extenddftf2 := 0x1f584%Z (only parsing).
Abbreviation s___signbitl := 0x1f714%Z (only parsing).
Abbreviation s___fpclassifyl := 0x1f71c%Z (only parsing).
Abbreviation s_frexpl := 0x1f760%Z (only parsing).
Abbreviation s___cmptf2 := 0x1f838%Z (only parsing).
Abbreviation s___multf3 := 0x1f900%Z (only parsing).
Abbreviation s___floatsitf := 0x20000%Z (only parsing).
Abbreviation s_scalbn := 0x20108%Z (only parsing).
Abbreviation s___subtf3 := 0x201a0%Z (only parsing).
Abbreviation s___addtf3 := 0x201b0%Z (only parsing).
Abbreviation s___fixunstfsi := 0x209b8%Z (only parsing).
Abbreviation s___floatunsitf := 0x20a4c%Z (only parsing).
Abbreviation s___fixtfsi := 0x20b38%Z (only parsing).
Abbreviation s___divtf3 := 0x20be0%Z (only parsing).
Abbreviation s_vprintf := 0x214e4%Z (only parsing).
Abbreviation s_memcpy := 0x21500%Z (only parsing).
Abbreviation s_memset := 0x21904%Z (only parsing).
Abbreviation s_strnlen := 0x219fc%Z (only parsing).
Abbreviation s_memchr := 0x21a40%Z (only parsing).
Abbreviation s___lock := 0x21b0c%Z (only parsing).
Abbreviation s___unlock := 0x21d94%Z (only parsing).
Abbreviation s___syscall_cp_c := 0x21e08%Z (only parsing).
Abbreviation s___syscall_cp := 0x21e2c%Z (only parsing).
Abbreviation s__exit := 0x21e3c%Z (only parsing).
Abbreviation s_close := 0x21e48%Z (only parsing).
Abbreviation s___lseek := 0x21e9c%Z (only parsing).
Abbreviation s_read := 0x21ea8%Z (only parsing).
Abbreviation s___init := 0x22ee0%Z (only parsing).
Abbreviation s___fini := 0x22ee8%Z (only parsing).
Abbreviation s_stderr := 0x22ef0%Z (only parsing).
Abbreviation s___dso_handle := 0x23f98%Z (only parsing).
Abbreviation s_oft_argc := 0x23fa8%Z (only parsing).
Abbreviation s___stderr_used := 0x240a8%Z (only parsing).
Abbreviation s___stdout_FILE := 0x240b0%Z (only parsing).
Abbreviation s___stdout_used := 0x24198%Z (only parsing).
Abbreviation s___do_init___initialized := 0x241b0%Z (only parsing).
Abbreviation s___do_fini___finalized := 0x241f8%Z (only parsing).
Abbreviation s_read_stage := 0x241f9%Z (only parsing).
Abbreviation s_target_run_initialized := 0x34200%Z (only parsing).
Abbreviation s_oft_in_callback := 0x34204%Z (only parsing).
Abbreviation s____environ := 0x74230%Z (only parsing).
Abbreviation s_finished_atexit := 0x94340%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x94560%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x94568%Z (only parsing).
Abbreviation s___sysinfo := 0x94570%Z (only parsing).
Abbreviation s___progname := 0x94578%Z (only parsing).
Abbreviation s___progname_full := 0x94580%Z (only parsing).
Abbreviation s___libc := 0x94588%Z (only parsing).
Abbreviation s___libc_p1 := 0x94589%Z (only parsing).
Abbreviation s___libc_p2 := 0x9458a%Z (only parsing).
Abbreviation s___libc_p3 := 0x9458b%Z (only parsing).
Abbreviation s___libc_p4 := 0x9458c%Z (only parsing).
Abbreviation s___libc_p5 := 0x9458d%Z (only parsing).
Abbreviation s___libc_p6 := 0x9458e%Z (only parsing).
Abbreviation s___libc_p7 := 0x9458f%Z (only parsing).
Abbreviation s___libc_p8 := 0x94590%Z (only parsing).
Abbreviation s___libc_p30 := 0x945b8%Z (only parsing).
Abbreviation s___libc_p38 := 0x945c0%Z (only parsing).
Abbreviation s___hwcap := 0x945f0%Z (only parsing).
Abbreviation s___malloc_lock := 0x945f8%Z (only parsing).
Abbreviation s___malloc_context := 0x94600%Z (only parsing).
Abbreviation s___malloc_replaced := 0x949a0%Z (only parsing).
Abbreviation s___stdin_used := 0x949a8%Z (only parsing).
Abbreviation s_ofl_lock := 0x949b0%Z (only parsing).
Abbreviation s_ofl_head := 0x949b8%Z (only parsing).
Module Sec.
Abbreviation s_bss_p10060 := 0x34210%Z (only parsing).
Abbreviation s_rodata := 0x10298%Z (only parsing).
Abbreviation s_rodata_p21a4 := 0x1243c%Z (only parsing).
Abbreviation s_text := 0x147b8%Z (only parsing).
Abbreviation s_got := 0x22f00%Z (only parsing).
Abbreviation s_data := 0x23f98%Z (only parsing).
Abbreviation s_data_p28 := 0x23fc0%Z (only parsing).
Abbreviation s_data_p208 := 0x241a0%Z (only parsing).
Abbreviation s_bss := 0x241b0%Z (only parsing).
Abbreviation s_bss_p1 := 0x241b1%Z (only parsing).
Abbreviation s_bss_p70818 := 0x949c8%Z (only parsing).
Abbreviation s_bss_p70820 := 0x949d0%Z (only parsing).
Abbreviation e_bss := 0x94dd0%Z (only parsing).
End Sec.
Module Seg.
Abbreviation text := 0x14000%Z (only parsing).
Abbreviation rw := 0x22000%Z (only parsing).
Abbreviation data := 0x23000%Z (only parsing).
Abbreviation top := 0x95000%Z (only parsing).
End Seg.
End Ubsan.

Module Asan.
(* The harness's static buffer. *)
Abbreviation s__ZL6buffer := 0x60b000%Z (only parsing).
Abbreviation s_crc_table := 0x22da0%Z (only parsing).
Abbreviation s_crc_braid_table := 0x232a0%Z (only parsing).
Abbreviation s_states := 0x28228%Z (only parsing).
Abbreviation s_xdigits := 0x283f8%Z (only parsing).
Abbreviation s___do_fini := 0x3c00c%Z (only parsing).
Abbreviation s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE := 0x3ce58%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE :=
  0x3ce80%Z (only parsing).
Abbreviation s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE := 0x3d138%Z (only parsing).
Abbreviation s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_p2c := 0x3d164%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb :=
  0x3d194%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_p2a0 :=
  0x3d434%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_ :=
  0x3ee60%Z (only parsing).
Abbreviation s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ :=
  0x3f004%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ :=
  0x3f1e8%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_
  := 0x3f36c%Z (only parsing).
Abbreviation s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE := 0x3f4a4%Z (only parsing).
Abbreviation
  s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv
  := 0x3f728%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv
  := 0x3f8a8%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv
  := 0x3fa70%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  := 0x40108%Z (only parsing).
Abbreviation s__ZN11__sanitizer29SealedHangOnAllocationFailureEv_p24 := 0x40274%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE :=
  0x413e0%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  := 0x41558%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_p1a4
  := 0x416fc%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm :=
  0x41708%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p154 :=
  0x4185c%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p190 :=
  0x41898%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
  := 0x418ec%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_p2b0
  := 0x41b9c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  := 0x41bc4%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  := 0x4203c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  := 0x4213c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  := 0x42444%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_p1bc
  := 0x42600%Z (only parsing).
Abbreviation s__ZN6__asanL10RZSize2LogEj := 0x427b4%Z (only parsing).
Abbreviation s__ZN6__asan18AddressDescriptionC1Emmb := 0x44b4c%Z (only parsing).
Abbreviation s__ZN6__asan12ErrorGenericC1Ejmmmmbm := 0x46c18%Z (only parsing).
Abbreviation s__ZN6__asan9FakeStack14HandleNoReturnEv := 0x48678%Z (only parsing).
Abbreviation s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc := 0x4a1bc%Z (only parsing).
Abbreviation s___asan_register_globals := 0x4a4f0%Z (only parsing).
Abbreviation s___asan_register_globals_pd0 := 0x4a5c0%Z (only parsing).
Abbreviation s___asan_unregister_globals := 0x4b30c%Z (only parsing).
Abbreviation s___asan_register_elf_globals_p38 := 0x4b910%Z (only parsing).
Abbreviation s___asan_unregister_elf_globals := 0x4b944%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm
  := 0x4c5a4%Z (only parsing).
Abbreviation s__ZN11__sanitizer19RoundUpToPowerOfTwoEm := 0x4cd18%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3_
  := 0x4cfb4%Z (only parsing).
Abbreviation s___interceptor_trampoline_strnlen := 0x4d9a0%Z (only parsing).
Abbreviation s___interceptor_trampoline_memchr := 0x4d9b4%Z (only parsing).
Abbreviation s___interceptor_trampoline_frexpl := 0x4d9b8%Z (only parsing).
Abbreviation s___interceptor_trampoline_read := 0x4d9bc%Z (only parsing).
Abbreviation s___interceptor_trampoline_fwrite := 0x4d9c0%Z (only parsing).
Abbreviation s___interceptor_trampoline_vprintf := 0x4d9cc%Z (only parsing).
Abbreviation s___interceptor_trampoline_vfprintf := 0x4d9d0%Z (only parsing).
Abbreviation s___interceptor_trampoline_fprintf := 0x4d9d8%Z (only parsing).
Abbreviation s___interceptor_trampoline_wctomb := 0x4d9e8%Z (only parsing).
Abbreviation s___interceptor_trampoline_strerror := 0x4d9ec%Z (only parsing).
Abbreviation s___interceptor_trampoline__exit := 0x4d9f0%Z (only parsing).
Abbreviation s___interceptor_trampoline_fflush := 0x4d9fc%Z (only parsing).
Abbreviation s____interceptor_strnlen := 0x4dcc4%Z (only parsing).
Abbreviation s____interceptor_memchr := 0x4f17c%Z (only parsing).
Abbreviation s____interceptor_read := 0x4f6c4%Z (only parsing).
Abbreviation s____interceptor_fwrite := 0x4f934%Z (only parsing).
Abbreviation s____interceptor_vprintf := 0x5028c%Z (only parsing).
Abbreviation s__ZL13printf_commonPvPKcS_ := 0x50328%Z (only parsing).
Abbreviation s____interceptor_vfprintf := 0x50df0%Z (only parsing).
Abbreviation s____interceptor_fprintf := 0x511bc%Z (only parsing).
Abbreviation s__ZL21format_get_value_sizecPKcb := 0x5354c%Z (only parsing).
Abbreviation s___interceptor_trampoline_memset := 0x5d0c4%Z (only parsing).
Abbreviation s___interceptor_trampoline_memcpy := 0x5d0cc%Z (only parsing).
Abbreviation s____interceptor_memset := 0x5d7ac%Z (only parsing).
Abbreviation s____interceptor_memcpy := 0x5df5c%Z (only parsing).
Abbreviation s___interceptor_trampoline_free := 0x5e8e0%Z (only parsing).
Abbreviation s___interceptor_trampoline_malloc := 0x5e8e4%Z (only parsing).
Abbreviation s____interceptor_free := 0x5e8f0%Z (only parsing).
Abbreviation s____interceptor_free_p138 := 0x5ea28%Z (only parsing).
Abbreviation s____interceptor_free_p1a8 := 0x5ea98%Z (only parsing).
Abbreviation s____interceptor_malloc := 0x5eac0%Z (only parsing).
Abbreviation s____interceptor_malloc_pc8 := 0x5eb88%Z (only parsing).
Abbreviation s____interceptor_malloc_p134 := 0x5ebf4%Z (only parsing).
Abbreviation s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm := 0x5ec1c%Z (only parsing).
Abbreviation s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm :=
  0x5f164%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv
  := 0x5f264%Z (only parsing).
Abbreviation s__ZN6__asan15CanPoisonMemoryEv := 0x5fbf0%Z (only parsing).
Abbreviation s__ZN6__asan12PoisonShadowEmmh := 0x5fc04%Z (only parsing).
Abbreviation s___asan_region_is_poisoned := 0x6058c%Z (only parsing).
Abbreviation s__ZN6__asan22PlatformUnpoisonStacksEv := 0x60c00%Z (only parsing).
Abbreviation s__ZN6__asan10AsanTSDGetEv := 0x60d6c%Z (only parsing).
Abbreviation s__ZN6__asan19ScopedInErrorReportD2Ev := 0x61a08%Z (only parsing).
Abbreviation s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE := 0x61f5c%Z (only parsing).
Abbreviation s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE :=
  0x621ec%Z (only parsing).
Abbreviation s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE := 0x62468%Z (only parsing).
Abbreviation s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_ :=
  0x626d4%Z (only parsing).
Abbreviation s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE :=
  0x62e10%Z (only parsing).
Abbreviation s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE := 0x6306c%Z (only parsing).
Abbreviation s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE := 0x632a4%Z (only parsing).
Abbreviation s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE :=
  0x634ec%Z (only parsing).
Abbreviation s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE :=
  0x637c0%Z (only parsing).
Abbreviation s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j := 0x63a34%Z (only parsing).
Abbreviation s__ZN6__asan18ReportGenericErrorEmmmmbmjb := 0x63d18%Z (only parsing).
Abbreviation s__ZN6__asan10AsanInitedEv := 0x64d60%Z (only parsing).
Abbreviation s___asan_report_load1 := 0x64d78%Z (only parsing).
Abbreviation s___asan_report_load4 := 0x64eb8%Z (only parsing).
Abbreviation s__ZN6__asan15AsanInitFromRtlEv := 0x6592c%Z (only parsing).
Abbreviation s__ZN6__asanL16AsanInitInternalEv := 0x659bc%Z (only parsing).
Abbreviation s__ZN6__asan18TryAsanInitFromRtlEv := 0x65c70%Z (only parsing).
Abbreviation s___asan_handle_no_return := 0x65d74%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1b0 := 0x666b0%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1c4 := 0x666c4%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1d8 := 0x666d8%Z (only parsing).
Abbreviation s__ZN6__asan20GetMallocContextSizeEv := 0x669f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj := 0x66a08%Z (only parsing).
Abbreviation s__ZN6__asan21GetCurrentThreadStatsEv := 0x6763c%Z (only parsing).
Abbreviation s__ZN6__asan23IsInterceptorSuppressedEPKc := 0x679b4%Z (only parsing).
Abbreviation s__ZN6__asan31HaveStackTraceBasedSuppressionsEv := 0x67a1c%Z (only parsing).
Abbreviation s__ZN6__asan24IsODRViolationSuppressedEPKc := 0x67a94%Z (only parsing).
Abbreviation s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE := 0x67c48%Z (only parsing).
Abbreviation s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE := 0x67d24%Z (only parsing).
Abbreviation s__ZN6__asan18asanThreadRegistryEv := 0x67ee8%Z (only parsing).
Abbreviation s__ZN6__asan16GetCurrentThreadEv := 0x68470%Z (only parsing).
Abbreviation s__ZN6__asan10AsanThread9stack_topEv := 0x68634%Z (only parsing).
Abbreviation s__ZN6__asan10AsanThread12stack_bottomEv := 0x6868c%Z (only parsing).
Abbreviation s__ZN6__asan22GetCurrentTidOrInvalidEv := 0x68e14%Z (only parsing).
Abbreviation s__ZN11__sanitizer18internal_allocatorEv := 0x6a4ec%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm :=
  0x6a644%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE :=
  0x6a768%Z (only parsing).
Abbreviation s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv := 0x6a830%Z (only parsing).
Abbreviation s__ZN11__sanitizer17LowLevelAllocator8AllocateEm := 0x6a83c%Z (only parsing).
Abbreviation s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv := 0x6a9f0%Z (only parsing).
Abbreviation s__ZN11__sanitizer22AllocatorMayReturnNullEv := 0x6aa00%Z (only parsing).
Abbreviation s__ZN11__sanitizer18IsRssLimitExceededEv := 0x6aa28%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv
  := 0x6bd0c%Z (only parsing).
Abbreviation s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib := 0x6c038%Z (only parsing).
Abbreviation s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib_p30 := 0x6c068%Z (only parsing).
Abbreviation s__ZN11__sanitizer17IncreaseTotalMmapEm := 0x6c6d0%Z (only parsing).
Abbreviation s__ZN11__sanitizer14RunMallocHooksEPvm := 0x6cc44%Z (only parsing).
Abbreviation s___sanitizer_malloc_hook := 0x6ccfc%Z (only parsing).
Abbreviation s__ZN11__sanitizer12RunFreeHooksEPv := 0x6cd00%Z (only parsing).
Abbreviation s___sanitizer_ignore_free_hook := 0x6cdac%Z (only parsing).
Abbreviation s___sanitizer_free_hook := 0x6cdb4%Z (only parsing).
Abbreviation s__ZN11__sanitizer8RawWriteEPKc := 0x6cea0%Z (only parsing).
Abbreviation s__ZN11__sanitizer14internal_atollEPKc := 0x6fcd0%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_memchrEPKvim := 0x6ff18%Z (only parsing).
Abbreviation s___sanitizer_internal_memcpy := 0x6ff70%Z (only parsing).
Abbreviation s___sanitizer_internal_memset := 0x6ffec%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_strchrEPKci := 0x700a0%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_strlenEPKc := 0x70140%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strlcatEPcPKcm := 0x70274%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strnlenEPKcm := 0x703a4%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strncpyEPcPKcm := 0x70418%Z (only parsing).
Abbreviation s__ZN11__sanitizer11mem_is_zeroEPKcm := 0x7051c%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_iserrorEmPi := 0x707cc%Z (only parsing).
Abbreviation s__ZN11__sanitizer13internal_mmapEPvmiiiy := 0x707ec%Z (only parsing).
Abbreviation s__ZN11__sanitizer20internal_sched_yieldEv := 0x7094c%Z (only parsing).
Abbreviation s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34 := 0x71634%Z (only parsing).
Abbreviation s__ZN11__sanitizer11GetPageSizeEv := 0x71718%Z (only parsing).
Abbreviation s__ZN11__sanitizer19GetHandleSignalModeEi := 0x71a34%Z (only parsing).
Abbreviation s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv := 0x71d68%Z (only parsing).
Abbreviation s__ZN11__sanitizer9Semaphore4WaitEv := 0x71e28%Z (only parsing).
Abbreviation s__ZN11__sanitizer9Semaphore4PostEj := 0x71e78%Z (only parsing).
Abbreviation s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc := 0x720b8%Z (only parsing).
Abbreviation s__ZN11__sanitizerL13MmapFixedImplEmmbPKc := 0x72504%Z (only parsing).
Abbreviation s__ZN11__sanitizer10ReportFile5WriteEPKcm := 0x72a70%Z (only parsing).
Abbreviation s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi := 0x72b98%Z (only parsing).
Abbreviation s__ZN11__sanitizer6PrintfEPKcz := 0x7336c%Z (only parsing).
Abbreviation s__ZN11__sanitizer6ReportEPKcz := 0x73414%Z (only parsing).
Abbreviation s__ZN11__sanitizer17internal_snprintfEPcmPKcz := 0x73460%Z (only parsing).
Abbreviation s__ZN11__sanitizer3DieEv := 0x77c28%Z (only parsing).
Abbreviation s__ZN11__sanitizer11CheckFailedEPKciS1_yy := 0x77cf4%Z (only parsing).
Abbreviation s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb := 0x784fc%Z (only parsing).
Abbreviation s__ZN11__sanitizer16SetErrnoToENOMEMEv := 0x788cc%Z (only parsing).
Abbreviation s__ZN11__sanitizer18internal_sigactionEiPKvPv := 0x788ec%Z (only parsing).
Abbreviation s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_ := 0x78fdc%Z (only parsing).
Abbreviation s__ZN11__sanitizer17MonotonicNanoTimeEv := 0x794c4%Z (only parsing).
Abbreviation s__ZN11__sanitizer5AbortEv := 0x79d50%Z (only parsing).
Abbreviation s__ZN11__sanitizer18MmapFixedNoReserveEmmPKc_pc4 := 0x7a570%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_pc4 := 0x7a700%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc := 0x7a73c%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc := 0x7a888%Z (only parsing).
Abbreviation s___sanitizer_cov_dump := 0x7c0d4%Z (only parsing).
Abbreviation s___sanitizer_dump_coverage := 0x7c104%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm := 0x7c538%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackStore5AllocEmPmS1_ := 0x7c65c%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy := 0x7e84c%Z (only parsing).
Abbreviation s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv := 0x7e8a8%Z (only parsing).
Abbreviation s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE := 0x7eb34%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb :=
  0x7eb54%Z (only parsing).
Abbreviation s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy :=
  0x7f214%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE :=
  0x7f2c8%Z (only parsing).
Abbreviation s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm
  := 0x7f358%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackTrace12GetCurrentPcEv := 0x7f4b8%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj := 0x7f4c0%Z (only parsing).
Abbreviation s__ZNK11__sanitizer10StackTrace5PrintEv := 0x7fa60%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb := 0x7fb1c%Z (only parsing).
Abbreviation s__ZN11__sanitizer21ScopedErrorReportLock4LockEv := 0x8555c%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj := 0x85e84%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj := 0x86018%Z (only parsing).
Abbreviation s___lsan_register_root_region := 0x88cb8%Z (only parsing).
Abbreviation s___lsan_unregister_root_region := 0x88fe8%Z (only parsing).
Abbreviation s__ZN6__lsan20DisabledInThisThreadEv := 0x8c034%Z (only parsing).
Abbreviation s_main := 0x8c674%Z (only parsing).
Abbreviation s_target_alloc_init := 0x8c938%Z (only parsing).
Abbreviation s_target_alloc_count := 0x8c93c%Z (only parsing).
Abbreviation s_target_run := 0x8c944%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x8ca9c%Z (only parsing).
Abbreviation s_emit_printf := 0x8cacc%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x8cb14%Z (only parsing).
Abbreviation s_asan_module_dtor := 0x8ce10%Z (only parsing).
Abbreviation s_crc32_z := 0x9409c%Z (only parsing).
Abbreviation s_crc32 := 0x9521c%Z (only parsing).
Abbreviation s_adler32_z := 0x95228%Z (only parsing).
Abbreviation s_adler32 := 0x95bf0%Z (only parsing).
Abbreviation s___extenddftf2 := 0xbbcb8%Z (only parsing).
Abbreviation s___init_libc_p38 := 0xbc0ac%Z (only parsing).
Abbreviation s___init_libc_p44 := 0xbc0b8%Z (only parsing).
Abbreviation s___init_libc_pfc := 0xbc170%Z (only parsing).
Abbreviation s___init_libc_p108 := 0xbc17c%Z (only parsing).
Abbreviation s___libc_start_init := 0xbc2a0%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0xbc34c%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0xbc390%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0xbc77c%Z (only parsing).
Abbreviation s____errno_location := 0xbc784%Z (only parsing).
Abbreviation s_abort := 0xbc7cc%Z (only parsing).
Abbreviation s__Exit := 0xbc860%Z (only parsing).
Abbreviation s___assert_fail := 0xbc87c%Z (only parsing).
Abbreviation s___funcs_on_exit := 0xbc8ac%Z (only parsing).
Abbreviation s___cxa_finalize := 0xbc974%Z (only parsing).
Abbreviation s_atexit := 0xbc978%Z (only parsing).
Abbreviation s_call := 0xbca3c%Z (only parsing).
Abbreviation s___libc_exit_fini := 0xbca44%Z (only parsing).
Abbreviation s_exit := 0xbca90%Z (only parsing).
Abbreviation s_open := 0xbcd04%Z (only parsing).
Abbreviation s___syscall_ret := 0xbcde8%Z (only parsing).
Abbreviation s___libc_calloc := 0xbd58c%Z (only parsing).
Abbreviation s___libc_malloc := 0xbd6c4%Z (only parsing).
Abbreviation s___malloc_allzerop := 0xbedb8%Z (only parsing).
Abbreviation s___cmptf2 := 0xbf008%Z (only parsing).
Abbreviation s___multf3 := 0xbf0d0%Z (only parsing).
Abbreviation s___fpclassifyl := 0xbf7d0%Z (only parsing).
Abbreviation s___addtf3 := 0xbf814%Z (only parsing).
Abbreviation s___subtf3 := 0xc001c%Z (only parsing).
Abbreviation s___floatsitf := 0xc002c%Z (only parsing).
Abbreviation s___divtf3 := 0xc0134%Z (only parsing).
Abbreviation s_scalbn := 0xc0a38%Z (only parsing).
Abbreviation s___fixtfsi := 0xc0ad0%Z (only parsing).
Abbreviation s___aio_close := 0xc1e50%Z (only parsing).
Abbreviation s___stdio_close := 0xc1e54%Z (only parsing).
Abbreviation s___stdio_read := 0xc1e80%Z (only parsing).
Abbreviation s___stdio_seek := 0xc1f98%Z (only parsing).
Abbreviation s___stdio_write := 0xc1fa0%Z (only parsing).
Abbreviation s___lockfile := 0xc2194%Z (only parsing).
Abbreviation s___unlockfile := 0xc2290%Z (only parsing).
Abbreviation s___stdio_exit := 0xc2580%Z (only parsing).
Abbreviation s___fwritex := 0xc2998%Z (only parsing).
Abbreviation s_fwrite := 0xc2ad0%Z (only parsing).
Abbreviation s___towrite := 0xc2944%Z (only parsing).
Abbreviation s___ofl_lock := 0xc2b88%Z (only parsing).
Abbreviation s___stdout_write := 0xc2bc4%Z (only parsing).
Abbreviation s_vfprintf := 0xc2d04%Z (only parsing).
Abbreviation s_printf_core := 0xc2eb4%Z (only parsing).
Abbreviation s_pop_arg := 0xc3ce4%Z (only parsing).
Abbreviation s_pad := 0xc3e18%Z (only parsing).
Abbreviation s_fmt_fp := 0xc3eec%Z (only parsing).
Abbreviation s___signbitl := 0xc55b4%Z (only parsing).
Abbreviation s___fixunstfsi := 0xc55bc%Z (only parsing).
Abbreviation s___floatunsitf := 0xc5650%Z (only parsing).
Abbreviation s_vprintf := 0xc5e14%Z (only parsing).
Abbreviation s_memchr := 0xc63cc%Z (only parsing).
Abbreviation s_memcpy := 0xc64c8%Z (only parsing).
Abbreviation s_memcpy_p18 := 0xc64e0%Z (only parsing).
Abbreviation s_memcpy_p48 := 0xc6510%Z (only parsing).
Abbreviation s_memcpy_p50 := 0xc6518%Z (only parsing).
Abbreviation s_memcpy_p58 := 0xc6520%Z (only parsing).
Abbreviation s_memcpy_p60 := 0xc6528%Z (only parsing).
Abbreviation s_memcpy_p68 := 0xc6530%Z (only parsing).
Abbreviation s_memcpy_p74 := 0xc653c%Z (only parsing).
Abbreviation s_memcpy_pa4 := 0xc656c%Z (only parsing).
Abbreviation s_memcpy_p104 := 0xc65cc%Z (only parsing).
Abbreviation s_memcpy_p120 := 0xc65e8%Z (only parsing).
Abbreviation s_memcpy_p12c := 0xc65f4%Z (only parsing).
Abbreviation s_memcpy_p15c := 0xc6624%Z (only parsing).
Abbreviation s_memcpy_p17c := 0xc6644%Z (only parsing).
Abbreviation s_memcpy_p1ac := 0xc6674%Z (only parsing).
Abbreviation s_memcpy_p20c := 0xc66d4%Z (only parsing).
Abbreviation s_memcpy_p240 := 0xc6708%Z (only parsing).
Abbreviation s_memcpy_p2a0 := 0xc6768%Z (only parsing).
Abbreviation s_memcpy_p2ac := 0xc6774%Z (only parsing).
Abbreviation s_memcpy_p338 := 0xc6800%Z (only parsing).
Abbreviation s_memcpy_p340 := 0xc6808%Z (only parsing).
Abbreviation s_memcpy_p38c := 0xc6854%Z (only parsing).
Abbreviation s_memcpy_p394 := 0xc685c%Z (only parsing).
Abbreviation s_memcpy_p3c0 := 0xc6888%Z (only parsing).
Abbreviation s_memcpy_p3f8 := 0xc68c0%Z (only parsing).
Abbreviation s_memset := 0xc68cc%Z (only parsing).
Abbreviation s_strnlen := 0xc6d54%Z (only parsing).
Abbreviation s___lock := 0xc6d98%Z (only parsing).
Abbreviation s___unlock := 0xc7020%Z (only parsing).
Abbreviation s___syscall_cp_c := 0xc7094%Z (only parsing).
Abbreviation s___syscall_cp := 0xc70b8%Z (only parsing).
Abbreviation s___pthread_getspecific := 0xc8170%Z (only parsing).
Abbreviation s_close := 0xcbaec%Z (only parsing).
Abbreviation s___lseek := 0xcbb98%Z (only parsing).
Abbreviation s_read := 0xcbbcc%Z (only parsing).
Abbreviation s__ZL7preinit := 0xccd60%Z (only parsing).
Abbreviation s___dso_handle := 0xd1ed0%Z (only parsing).
Abbreviation s__ZN14__interception11real_memchrE := 0xd1f00%Z (only parsing).
Abbreviation s__ZN14__interception9real_readE := 0xd1f10%Z (only parsing).
Abbreviation s__ZN14__interception11real_fwriteE := 0xd1f18%Z (only parsing).
Abbreviation s__ZN14__interception12real_vprintfE := 0xd1f30%Z (only parsing).
Abbreviation s__ZN14__interception13real_vfprintfE := 0xd1f38%Z (only parsing).
Abbreviation s__ZN14__interception19real___tls_get_addrE := 0xd1f78%Z (only parsing).
Abbreviation s__ZN14__interception12real_strnlenE := 0xd1ff0%Z (only parsing).
Abbreviation s__ZN14__interception11real_memcpyE := 0xd2040%Z (only parsing).
Abbreviation s__ZN14__interception11real_memsetE := 0xd2048%Z (only parsing).
Abbreviation s__ZN6__asanL17kSuppressionTypesE := 0xd2050%Z (only parsing).
Abbreviation s__ZN11__sanitizer22SecondaryAllocatorNameE := 0xd2080%Z (only parsing).
Abbreviation s__ZN11__sanitizer11report_fileE := 0xd2098%Z (only parsing).
Abbreviation s_oft_argc := 0xd4758%Z (only parsing).
Abbreviation s___stderr_FILE := 0xd47b8%Z (only parsing).
Abbreviation s___stderr_used := 0xd48a0%Z (only parsing).
Abbreviation s___stdout_FILE := 0xd48a8%Z (only parsing).
Abbreviation s___stdout_used := 0xd4990%Z (only parsing).
Abbreviation s___stdin_used := 0xd4a80%Z (only parsing).
Abbreviation s____asan_globals_registered := 0xd52c0%Z (only parsing).
Abbreviation s___do_init___initialized := 0xd52c8%Z (only parsing).
Abbreviation s___do_fini___finalized := 0xd5310%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE := 0xd5318%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p20 := 0xd5338%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p28 := 0xd5340%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p30 := 0xd5348%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p38 := 0xd5350%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p40 := 0xd5358%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p50 := 0xd5368%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p58 := 0xd5370%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p70 := 0xd5388%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p80 := 0xd5398%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p88 := 0xd53a0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_pa8 := 0xd53c0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2a8 := 0xd55c0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2a9 := 0xd55c1%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2b0 := 0xd55c8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2c0 := 0xd55d8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2d8 := 0xd55f0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p318 := 0xd5630%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p370 := 0xd5688%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p378 := 0xd5690%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p398 := 0xd56b0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_pe20 := 0xd6138%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE := 0xd6178%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p2c := 0xd61a4%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p55 := 0xd61cd%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p60 := 0xd61d8%Z (only parsing).
Abbreviation s_allow_after_dynamic_init := 0xd61f0%Z (only parsing).
Abbreviation s__ZL11ioctl_table_p1908 := 0xd7b80%Z (only parsing).
Abbreviation s__ZN6__asanL17can_poison_memoryE := 0xd81dc%Z (only parsing).
Abbreviation s__ZN6__asanL14tsd_key_initedE := 0xd81e0%Z (only parsing).
Abbreviation s__ZN6__asanL7tsd_keyE := 0xd81e4%Z (only parsing).
Abbreviation s__ZN6__asanL20error_message_bufferE := 0xd81e8%Z (only parsing).
Abbreviation s___asan_shadow_memory_dynamic_address := 0xd8978%Z (only parsing).
Abbreviation s___asan_option_detect_stack_use_after_return := 0xd8980%Z (only parsing).
Abbreviation s__ZN6__asanL11asan_initedE := 0xd9658%Z (only parsing).
Abbreviation s__ZN6__asan21replace_intrin_cachedE := 0xd9659%Z (only parsing).
Abbreviation s__ZN6__asan11kHighMemEndE := 0xd9660%Z (only parsing).
Abbreviation s__ZN6__asan10kMidMemBegE := 0xd9668%Z (only parsing).
Abbreviation s__ZN6__asan10kMidMemEndE := 0xd9670%Z (only parsing).
Abbreviation s__ZN6__asanL19malloc_context_sizeE := 0xd967c%Z (only parsing).
Abbreviation s__ZN6__asanL20unknown_thread_statsE := 0xd96a8%Z (only parsing).
Abbreviation s__ZN11__sanitizerL26internal_alloc_placeholderE := 0xd9b80%Z (only parsing).
Abbreviation s__ZN11__sanitizerL27internal_allocator_cache_muE := 0x15abc0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL23allocator_out_of_memoryE := 0x15abe0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL18rss_limit_exceededE := 0x15abe2%Z (only parsing).
Abbreviation s__ZN11__sanitizerL24internal_allocator_cacheE := 0x15abe8%Z (only parsing).
Abbreviation s__ZN11__sanitizerL30internal_allocator_initializedE := 0x168408%Z (only parsing).
Abbreviation s__ZN11__sanitizer17sealed_init_frameE := 0x168410%Z (only parsing).
Abbreviation s__ZN11__sanitizer17current_verbosityE := 0x168418%Z (only parsing).
Abbreviation s__ZN11__sanitizer14PageSizeCachedE := 0x168420%Z (only parsing).
Abbreviation s__ZN11__sanitizerL7MFHooksE := 0x16a440%Z (only parsing).
Abbreviation s__ZN11__sanitizerL7MFHooksE_p8 := 0x16a448%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE := 0x16a4a8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p20 := 0x16a4c8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p22 := 0x16a4ca%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p50 := 0x16a4f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p78 := 0x16a520%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p80 := 0x16a528%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p89 := 0x16a531%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p90 := 0x16a538%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pd8 := 0x16a580%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pf0 := 0x16a598%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pf8 := 0x16a5a0%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p100 := 0x16a5a8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p104 := 0x16a5ac%Z (only parsing).
Abbreviation s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE := 0x16a820%Z (only parsing).
Abbreviation s__ZN11__sanitizerL10stackStoreE := 0x1aa848%Z (only parsing).
Abbreviation s__ZN11__sanitizerL8theDepotE := 0x1ba858%Z (only parsing).
Abbreviation s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu := 0x5fa888%Z (only parsing).
Abbreviation s_read_stage := 0x5fafd0%Z (only parsing).
Abbreviation s_target_run_initialized := 0x60afd0%Z (only parsing).
Abbreviation s_oft_in_callback := 0x60afd4%Z (only parsing).
Abbreviation s____environ := 0x65ba68%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x67bb78%Z (only parsing).
Abbreviation s___abort_lock := 0x67bb80%Z (only parsing).
Abbreviation s_finished_atexit := 0x67bb88%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x67bda8%Z (only parsing).
Abbreviation s___libc := 0x67bdc8%Z (only parsing).
Abbreviation s___libc_p30 := 0x67bdf8%Z (only parsing).
Abbreviation s___malloc_replaced := 0x67c1e8%Z (only parsing).
Abbreviation s_ofl_lock := 0x67c228%Z (only parsing).
Abbreviation s___pthread_tsd_main := 0x67cee0%Z (only parsing).
Abbreviation s___stdin_FILE := 0xd4998%Z (only parsing).
Abbreviation s_ofl_head := 0x67c230%Z (only parsing).
Module Sec.
Abbreviation s_rodata := 0x102e0%Z (only parsing).
Abbreviation s_rodata_p2dc := 0x105bc%Z (only parsing).
Abbreviation s_rodata_p2fb := 0x105db%Z (only parsing).
Abbreviation s_rodata_p520 := 0x10800%Z (only parsing).
Abbreviation s_rodata_p9cd := 0x10cad%Z (only parsing).
Abbreviation s_rodata_p1349 := 0x11629%Z (only parsing).
Abbreviation s_rodata_p168b := 0x1196b%Z (only parsing).
Abbreviation s_rodata_p1707 := 0x119e7%Z (only parsing).
Abbreviation s_rodata_p1b9d := 0x11e7d%Z (only parsing).
Abbreviation s_rodata_p244c := 0x1272c%Z (only parsing).
Abbreviation s_rodata_p3f69 := 0x14249%Z (only parsing).
Abbreviation s_rodata_p4916 := 0x14bf6%Z (only parsing).
Abbreviation s_rodata_p4b2e := 0x14e0e%Z (only parsing).
Abbreviation s_rodata_p4d06 := 0x14fe6%Z (only parsing).
Abbreviation s_rodata_p5388 := 0x15668%Z (only parsing).
Abbreviation s_rodata_p53f5 := 0x156d5%Z (only parsing).
Abbreviation s_rodata_p5be4 := 0x15ec4%Z (only parsing).
Abbreviation s_rodata_p5d4c := 0x1602c%Z (only parsing).
Abbreviation s_rodata_p5e28 := 0x16108%Z (only parsing).
Abbreviation s_rodata_p6438 := 0x16718%Z (only parsing).
Abbreviation s_rodata_p74f7 := 0x177d7%Z (only parsing).
Abbreviation s_rodata_p7517 := 0x177f7%Z (only parsing).
Abbreviation s_rodata_p7e3d := 0x1811d%Z (only parsing).
Abbreviation s_rodata_p7e78 := 0x18158%Z (only parsing).
Abbreviation s_rodata_p8147 := 0x18427%Z (only parsing).
Abbreviation s_rodata_p8b3a := 0x18e1a%Z (only parsing).
Abbreviation s_rodata_p9d98 := 0x1a078%Z (only parsing).
Abbreviation s_rodata_pa216 := 0x1a4f6%Z (only parsing).
Abbreviation s_rodata_pa3a9 := 0x1a689%Z (only parsing).
Abbreviation s_rodata_pa3f7 := 0x1a6d7%Z (only parsing).
Abbreviation s_rodata_pa415 := 0x1a6f5%Z (only parsing).
Abbreviation s_rodata_pab33 := 0x1ae13%Z (only parsing).
Abbreviation s_rodata_pacf8 := 0x1afd8%Z (only parsing).
Abbreviation s_rodata_pb2fc := 0x1b5dc%Z (only parsing).
Abbreviation s_rodata_pb332 := 0x1b612%Z (only parsing).
Abbreviation s_rodata_pb355 := 0x1b635%Z (only parsing).
Abbreviation s_rodata_pb6f4 := 0x1b9d4%Z (only parsing).
Abbreviation s_rodata_pbb32 := 0x1be12%Z (only parsing).
Abbreviation s_rodata_pbfc1 := 0x1c2a1%Z (only parsing).
Abbreviation s_rodata_pd080 := 0x1d360%Z (only parsing).
Abbreviation s_rodata_pe283 := 0x1e563%Z (only parsing).
Abbreviation s_rodata_pe458 := 0x1e738%Z (only parsing).
Abbreviation s_rodata_pe6f2 := 0x1e9d2%Z (only parsing).
Abbreviation s_rodata_pe7cc := 0x1eaac%Z (only parsing).
Abbreviation s_rodata_pe7e1 := 0x1eac1%Z (only parsing).
Abbreviation s_rodata_p10e5e := 0x2113e%Z (only parsing).
Abbreviation s_rodata_p10e94 := 0x21174%Z (only parsing).
Abbreviation s_rodata_p10eaa := 0x2118a%Z (only parsing).
Abbreviation s_rodata_p116b2 := 0x21992%Z (only parsing).
Abbreviation s_rodata_p1173a := 0x21a1a%Z (only parsing).
Abbreviation s_rodata_p11872 := 0x21b52%Z (only parsing).
Abbreviation s_text := 0x3bf50%Z (only parsing).
Abbreviation s_text_p241b0 := 0x60100%Z (only parsing).
Abbreviation s_fini_array := 0xccd50%Z (only parsing).
Abbreviation s_got := 0xd0130%Z (only parsing).
Abbreviation s_got_p40 := 0xd0170%Z (only parsing).
Abbreviation s_got_p48 := 0xd0178%Z (only parsing).
Abbreviation s_got_p50 := 0xd0180%Z (only parsing).
Abbreviation s_got_p58 := 0xd0188%Z (only parsing).
Abbreviation s_got_p60 := 0xd0190%Z (only parsing).
Abbreviation s_got_p68 := 0xd0198%Z (only parsing).
Abbreviation s_got_p70 := 0xd01a0%Z (only parsing).
Abbreviation s_got_p78 := 0xd01a8%Z (only parsing).
Abbreviation s_got_p80 := 0xd01b0%Z (only parsing).
Abbreviation s_got_p98 := 0xd01c8%Z (only parsing).
Abbreviation s_got_pa0 := 0xd01d0%Z (only parsing).
Abbreviation s_got_pa8 := 0xd01d8%Z (only parsing).
Abbreviation s_bss := 0xd52c0%Z (only parsing).
Abbreviation s_bss_pf70 := 0xd6230%Z (only parsing).
Abbreviation s_bss_p9314c := 0x16840c%Z (only parsing).
Abbreviation s_bss_p5a6f80 := 0x67c240%Z (only parsing).
Abbreviation s_bss_p5a6f88 := 0x67c248%Z (only parsing).
End Sec.
End Asan.

Module AsanUbsan.
(* The harness's static buffer. *)
Abbreviation s__ZL6buffer := 0x60c540%Z (only parsing).
Abbreviation s_crc_table := 0x22da0%Z (only parsing).
Abbreviation s_crc_braid_table := 0x232a0%Z (only parsing).
Abbreviation s_states := 0x28228%Z (only parsing).
Abbreviation s_xdigits := 0x283f8%Z (only parsing).
Abbreviation s___do_fini := 0x3c034%Z (only parsing).
Abbreviation s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE := 0x3ce80%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE :=
  0x3cea8%Z (only parsing).
Abbreviation s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE := 0x3d160%Z (only parsing).
Abbreviation s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_p2c := 0x3d18c%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb :=
  0x3d1bc%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_p2a0 :=
  0x3d45c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_ :=
  0x3ee88%Z (only parsing).
Abbreviation s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ :=
  0x3f02c%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ :=
  0x3f210%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_
  := 0x3f394%Z (only parsing).
Abbreviation s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE := 0x3f4cc%Z (only parsing).
Abbreviation
  s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv
  := 0x3f750%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv
  := 0x3f8d0%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv
  := 0x3fa98%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  := 0x40130%Z (only parsing).
Abbreviation s__ZN11__sanitizer29SealedHangOnAllocationFailureEv_p24 := 0x4029c%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE :=
  0x41408%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  := 0x41580%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_p1a4
  := 0x41724%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm :=
  0x41730%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p154 :=
  0x41884%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p190 :=
  0x418c0%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
  := 0x41914%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_p2b0
  := 0x41bc4%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  := 0x41bec%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  := 0x42064%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  := 0x42164%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  := 0x4246c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_p1bc
  := 0x42628%Z (only parsing).
Abbreviation s__ZN6__asanL10RZSize2LogEj := 0x427dc%Z (only parsing).
Abbreviation s__ZN6__asan18AddressDescriptionC1Emmb := 0x44b74%Z (only parsing).
Abbreviation s__ZN6__asan12ErrorGenericC1Ejmmmmbm := 0x46c40%Z (only parsing).
Abbreviation s__ZN6__asan9FakeStack14HandleNoReturnEv := 0x486a0%Z (only parsing).
Abbreviation s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc := 0x4a1e4%Z (only parsing).
Abbreviation s___asan_register_globals := 0x4a518%Z (only parsing).
Abbreviation s___asan_register_globals_pd0 := 0x4a5e8%Z (only parsing).
Abbreviation s___asan_unregister_globals := 0x4b334%Z (only parsing).
Abbreviation s___asan_register_elf_globals_p38 := 0x4b938%Z (only parsing).
Abbreviation s___asan_unregister_elf_globals := 0x4b96c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm
  := 0x4c5cc%Z (only parsing).
Abbreviation s__ZN11__sanitizer19RoundUpToPowerOfTwoEm := 0x4cd40%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3_
  := 0x4cfdc%Z (only parsing).
Abbreviation s___interceptor_trampoline_strnlen := 0x4d9c8%Z (only parsing).
Abbreviation s___interceptor_trampoline_memchr := 0x4d9dc%Z (only parsing).
Abbreviation s___interceptor_trampoline_frexpl := 0x4d9e0%Z (only parsing).
Abbreviation s___interceptor_trampoline_read := 0x4d9e4%Z (only parsing).
Abbreviation s___interceptor_trampoline_fwrite := 0x4d9e8%Z (only parsing).
Abbreviation s___interceptor_trampoline_vprintf := 0x4d9f4%Z (only parsing).
Abbreviation s___interceptor_trampoline_vfprintf := 0x4d9f8%Z (only parsing).
Abbreviation s___interceptor_trampoline_fprintf := 0x4da00%Z (only parsing).
Abbreviation s___interceptor_trampoline_wctomb := 0x4da10%Z (only parsing).
Abbreviation s___interceptor_trampoline_strerror := 0x4da14%Z (only parsing).
Abbreviation s___interceptor_trampoline__exit := 0x4da18%Z (only parsing).
Abbreviation s___interceptor_trampoline_fflush := 0x4da24%Z (only parsing).
Abbreviation s____interceptor_strnlen := 0x4dcec%Z (only parsing).
Abbreviation s____interceptor_memchr := 0x4f1a4%Z (only parsing).
Abbreviation s____interceptor_read := 0x4f6ec%Z (only parsing).
Abbreviation s____interceptor_fwrite := 0x4f95c%Z (only parsing).
Abbreviation s____interceptor_vprintf := 0x502b4%Z (only parsing).
Abbreviation s__ZL13printf_commonPvPKcS_ := 0x50350%Z (only parsing).
Abbreviation s____interceptor_vfprintf := 0x50e18%Z (only parsing).
Abbreviation s____interceptor_fprintf := 0x511e4%Z (only parsing).
Abbreviation s__ZL21format_get_value_sizecPKcb := 0x53574%Z (only parsing).
Abbreviation s___interceptor_trampoline_memset := 0x5d0ec%Z (only parsing).
Abbreviation s___interceptor_trampoline_memcpy := 0x5d0f4%Z (only parsing).
Abbreviation s____interceptor_memset := 0x5d7d4%Z (only parsing).
Abbreviation s____interceptor_memcpy := 0x5df84%Z (only parsing).
Abbreviation s___interceptor_trampoline_free := 0x5e908%Z (only parsing).
Abbreviation s___interceptor_trampoline_malloc := 0x5e90c%Z (only parsing).
Abbreviation s____interceptor_free := 0x5e918%Z (only parsing).
Abbreviation s____interceptor_free_p138 := 0x5ea50%Z (only parsing).
Abbreviation s____interceptor_free_p1a8 := 0x5eac0%Z (only parsing).
Abbreviation s____interceptor_malloc := 0x5eae8%Z (only parsing).
Abbreviation s____interceptor_malloc_pc8 := 0x5ebb0%Z (only parsing).
Abbreviation s____interceptor_malloc_p134 := 0x5ec1c%Z (only parsing).
Abbreviation s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm := 0x5ec44%Z (only parsing).
Abbreviation s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm :=
  0x5f18c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv
  := 0x5f28c%Z (only parsing).
Abbreviation s__ZN6__asan15CanPoisonMemoryEv := 0x5fc18%Z (only parsing).
Abbreviation s__ZN6__asan12PoisonShadowEmmh := 0x5fc2c%Z (only parsing).
Abbreviation s___asan_region_is_poisoned := 0x605b4%Z (only parsing).
Abbreviation s__ZN6__asan22PlatformUnpoisonStacksEv := 0x60c28%Z (only parsing).
Abbreviation s__ZN6__asan10AsanTSDGetEv := 0x60d94%Z (only parsing).
Abbreviation s__ZN6__asan19ScopedInErrorReportD2Ev := 0x61a30%Z (only parsing).
Abbreviation s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE := 0x61f84%Z (only parsing).
Abbreviation s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE :=
  0x62214%Z (only parsing).
Abbreviation s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE := 0x62490%Z (only parsing).
Abbreviation s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_ :=
  0x626fc%Z (only parsing).
Abbreviation s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE :=
  0x62e38%Z (only parsing).
Abbreviation s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE := 0x63094%Z (only parsing).
Abbreviation s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE := 0x632cc%Z (only parsing).
Abbreviation s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE :=
  0x63514%Z (only parsing).
Abbreviation s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE :=
  0x637e8%Z (only parsing).
Abbreviation s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j := 0x63a5c%Z (only parsing).
Abbreviation s__ZN6__asan18ReportGenericErrorEmmmmbmjb := 0x63d40%Z (only parsing).
Abbreviation s__ZN6__asan10AsanInitedEv := 0x64d88%Z (only parsing).
Abbreviation s___asan_report_load1 := 0x64da0%Z (only parsing).
Abbreviation s___asan_report_load4 := 0x64ee0%Z (only parsing).
Abbreviation s__ZN6__asan15AsanInitFromRtlEv := 0x65954%Z (only parsing).
Abbreviation s__ZN6__asanL16AsanInitInternalEv := 0x659e4%Z (only parsing).
Abbreviation s__ZN6__asan18TryAsanInitFromRtlEv := 0x65c98%Z (only parsing).
Abbreviation s___asan_handle_no_return := 0x65d9c%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1b0 := 0x666d8%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1c4 := 0x666ec%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1d8 := 0x66700%Z (only parsing).
Abbreviation s__ZN6__asan20GetMallocContextSizeEv := 0x66a20%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj := 0x66a30%Z (only parsing).
Abbreviation s__ZN6__asan21GetCurrentThreadStatsEv := 0x67664%Z (only parsing).
Abbreviation s__ZN6__asan23IsInterceptorSuppressedEPKc := 0x679dc%Z (only parsing).
Abbreviation s__ZN6__asan31HaveStackTraceBasedSuppressionsEv := 0x67a44%Z (only parsing).
Abbreviation s__ZN6__asan24IsODRViolationSuppressedEPKc := 0x67abc%Z (only parsing).
Abbreviation s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE := 0x67c70%Z (only parsing).
Abbreviation s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE := 0x67d4c%Z (only parsing).
Abbreviation s__ZN6__asan18asanThreadRegistryEv := 0x67f10%Z (only parsing).
Abbreviation s__ZN6__asan16GetCurrentThreadEv := 0x68498%Z (only parsing).
Abbreviation s__ZN6__asan10AsanThread9stack_topEv := 0x6865c%Z (only parsing).
Abbreviation s__ZN6__asan10AsanThread12stack_bottomEv := 0x686b4%Z (only parsing).
Abbreviation s__ZN6__asan22GetCurrentTidOrInvalidEv := 0x68e3c%Z (only parsing).
Abbreviation s__ZN11__sanitizer18internal_allocatorEv := 0x6a514%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm :=
  0x6a66c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE :=
  0x6a790%Z (only parsing).
Abbreviation s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv := 0x6a858%Z (only parsing).
Abbreviation s__ZN11__sanitizer17LowLevelAllocator8AllocateEm := 0x6a864%Z (only parsing).
Abbreviation s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv := 0x6aa18%Z (only parsing).
Abbreviation s__ZN11__sanitizer22AllocatorMayReturnNullEv := 0x6aa28%Z (only parsing).
Abbreviation s__ZN11__sanitizer18IsRssLimitExceededEv := 0x6aa50%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv
  := 0x6bd34%Z (only parsing).
Abbreviation s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib := 0x6c060%Z (only parsing).
Abbreviation s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib_p30 := 0x6c090%Z (only parsing).
Abbreviation s__ZN11__sanitizer17IncreaseTotalMmapEm := 0x6c6f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer14RunMallocHooksEPvm := 0x6cc6c%Z (only parsing).
Abbreviation s___sanitizer_malloc_hook := 0x6cd24%Z (only parsing).
Abbreviation s__ZN11__sanitizer12RunFreeHooksEPv := 0x6cd28%Z (only parsing).
Abbreviation s___sanitizer_ignore_free_hook := 0x6cdd4%Z (only parsing).
Abbreviation s___sanitizer_free_hook := 0x6cddc%Z (only parsing).
Abbreviation s__ZN11__sanitizer8RawWriteEPKc := 0x6cec8%Z (only parsing).
Abbreviation s__ZN11__sanitizer14internal_atollEPKc := 0x6fcf8%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_memchrEPKvim := 0x6ff40%Z (only parsing).
Abbreviation s___sanitizer_internal_memcpy := 0x6ff98%Z (only parsing).
Abbreviation s___sanitizer_internal_memset := 0x70014%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_strchrEPKci := 0x700c8%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_strlenEPKc := 0x70168%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strlcatEPcPKcm := 0x7029c%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strnlenEPKcm := 0x703cc%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strncpyEPcPKcm := 0x70440%Z (only parsing).
Abbreviation s__ZN11__sanitizer11mem_is_zeroEPKcm := 0x70544%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_iserrorEmPi := 0x707f4%Z (only parsing).
Abbreviation s__ZN11__sanitizer13internal_mmapEPvmiiiy := 0x70814%Z (only parsing).
Abbreviation s__ZN11__sanitizer20internal_sched_yieldEv := 0x70974%Z (only parsing).
Abbreviation s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34 := 0x7165c%Z (only parsing).
Abbreviation s__ZN11__sanitizer11GetPageSizeEv := 0x71740%Z (only parsing).
Abbreviation s__ZN11__sanitizer19GetHandleSignalModeEi := 0x71a5c%Z (only parsing).
Abbreviation s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv := 0x71d90%Z (only parsing).
Abbreviation s__ZN11__sanitizer9Semaphore4WaitEv := 0x71e50%Z (only parsing).
Abbreviation s__ZN11__sanitizer9Semaphore4PostEj := 0x71ea0%Z (only parsing).
Abbreviation s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc := 0x720e0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL13MmapFixedImplEmmbPKc := 0x7252c%Z (only parsing).
Abbreviation s__ZN11__sanitizer10ReportFile5WriteEPKcm := 0x72a98%Z (only parsing).
Abbreviation s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi := 0x72bc0%Z (only parsing).
Abbreviation s__ZN11__sanitizer6PrintfEPKcz := 0x73394%Z (only parsing).
Abbreviation s__ZN11__sanitizer6ReportEPKcz := 0x7343c%Z (only parsing).
Abbreviation s__ZN11__sanitizer17internal_snprintfEPcmPKcz := 0x73488%Z (only parsing).
Abbreviation s__ZN11__sanitizer3DieEv := 0x77c50%Z (only parsing).
Abbreviation s__ZN11__sanitizer11CheckFailedEPKciS1_yy := 0x77d1c%Z (only parsing).
Abbreviation s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb := 0x78524%Z (only parsing).
Abbreviation s__ZN11__sanitizer16SetErrnoToENOMEMEv := 0x788f4%Z (only parsing).
Abbreviation s__ZN11__sanitizer18internal_sigactionEiPKvPv := 0x78914%Z (only parsing).
Abbreviation s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_ := 0x79004%Z (only parsing).
Abbreviation s__ZN11__sanitizer17MonotonicNanoTimeEv := 0x794ec%Z (only parsing).
Abbreviation s__ZN11__sanitizer5AbortEv := 0x79d78%Z (only parsing).
Abbreviation s__ZN11__sanitizer18MmapFixedNoReserveEmmPKc_pc4 := 0x7a598%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_pc4 := 0x7a728%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc := 0x7a764%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc := 0x7a8b0%Z (only parsing).
Abbreviation s___sanitizer_cov_dump := 0x7c0fc%Z (only parsing).
Abbreviation s___sanitizer_dump_coverage := 0x7c12c%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm := 0x7c560%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackStore5AllocEmPmS1_ := 0x7c684%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy := 0x7e874%Z (only parsing).
Abbreviation s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv := 0x7e8d0%Z (only parsing).
Abbreviation s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE := 0x7eb5c%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb :=
  0x7eb7c%Z (only parsing).
Abbreviation s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy :=
  0x7f23c%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE :=
  0x7f2f0%Z (only parsing).
Abbreviation s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm
  := 0x7f380%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackTrace12GetCurrentPcEv := 0x7f4e0%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj := 0x7f4e8%Z (only parsing).
Abbreviation s__ZNK11__sanitizer10StackTrace5PrintEv := 0x7fa88%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb := 0x7fb44%Z (only parsing).
Abbreviation s__ZN11__sanitizer21ScopedErrorReportLock4LockEv := 0x85584%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj := 0x85eac%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj := 0x86040%Z (only parsing).
Abbreviation s___lsan_register_root_region := 0x88ce0%Z (only parsing).
Abbreviation s___lsan_unregister_root_region := 0x89010%Z (only parsing).
Abbreviation s__ZN6__lsan20DisabledInThisThreadEv := 0x8c05c%Z (only parsing).
Abbreviation s_main := 0x8c69c%Z (only parsing).
Abbreviation s_target_alloc_init := 0x8c960%Z (only parsing).
Abbreviation s_target_alloc_count := 0x8c964%Z (only parsing).
Abbreviation s_target_run := 0x8c96c%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x8cac4%Z (only parsing).
Abbreviation s_emit_printf := 0x8caf4%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x8cb3c%Z (only parsing).
Abbreviation s_asan_module_dtor := 0x8ce58%Z (only parsing).
Abbreviation s_crc32_z := 0x95070%Z (only parsing).
Abbreviation s_crc32 := 0x962a4%Z (only parsing).
Abbreviation s_adler32_z := 0x962b0%Z (only parsing).
Abbreviation s_adler32 := 0x96db4%Z (only parsing).
Abbreviation s___extenddftf2 := 0xbd1e4%Z (only parsing).
Abbreviation s___init_libc_p38 := 0xbd5d8%Z (only parsing).
Abbreviation s___init_libc_p44 := 0xbd5e4%Z (only parsing).
Abbreviation s___init_libc_pfc := 0xbd69c%Z (only parsing).
Abbreviation s___init_libc_p108 := 0xbd6a8%Z (only parsing).
Abbreviation s___libc_start_init := 0xbd7cc%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0xbd878%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0xbd8bc%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0xbdca8%Z (only parsing).
Abbreviation s____errno_location := 0xbdcb0%Z (only parsing).
Abbreviation s_abort := 0xbdcf8%Z (only parsing).
Abbreviation s__Exit := 0xbdd8c%Z (only parsing).
Abbreviation s___assert_fail := 0xbdda8%Z (only parsing).
Abbreviation s___funcs_on_exit := 0xbddd8%Z (only parsing).
Abbreviation s___cxa_finalize := 0xbdea0%Z (only parsing).
Abbreviation s_atexit := 0xbdea4%Z (only parsing).
Abbreviation s_call := 0xbdf68%Z (only parsing).
Abbreviation s___libc_exit_fini := 0xbdf70%Z (only parsing).
Abbreviation s_exit := 0xbdfbc%Z (only parsing).
Abbreviation s_open := 0xbe230%Z (only parsing).
Abbreviation s___syscall_ret := 0xbe314%Z (only parsing).
Abbreviation s___libc_calloc := 0xbeab8%Z (only parsing).
Abbreviation s___libc_malloc := 0xbebf0%Z (only parsing).
Abbreviation s___malloc_allzerop := 0xc02e4%Z (only parsing).
Abbreviation s___cmptf2 := 0xc0534%Z (only parsing).
Abbreviation s___multf3 := 0xc05fc%Z (only parsing).
Abbreviation s___fpclassifyl := 0xc0cfc%Z (only parsing).
Abbreviation s___addtf3 := 0xc0d40%Z (only parsing).
Abbreviation s___subtf3 := 0xc1548%Z (only parsing).
Abbreviation s___floatsitf := 0xc1558%Z (only parsing).
Abbreviation s___divtf3 := 0xc1660%Z (only parsing).
Abbreviation s_scalbn := 0xc1f64%Z (only parsing).
Abbreviation s___fixtfsi := 0xc1ffc%Z (only parsing).
Abbreviation s___aio_close := 0xc337c%Z (only parsing).
Abbreviation s___stdio_close := 0xc3380%Z (only parsing).
Abbreviation s___stdio_read := 0xc33ac%Z (only parsing).
Abbreviation s___stdio_seek := 0xc34c4%Z (only parsing).
Abbreviation s___stdio_write := 0xc34cc%Z (only parsing).
Abbreviation s___lockfile := 0xc36c0%Z (only parsing).
Abbreviation s___unlockfile := 0xc37bc%Z (only parsing).
Abbreviation s___stdio_exit := 0xc3aac%Z (only parsing).
Abbreviation s___fwritex := 0xc3ec4%Z (only parsing).
Abbreviation s_fwrite := 0xc3ffc%Z (only parsing).
Abbreviation s___towrite := 0xc3e70%Z (only parsing).
Abbreviation s___ofl_lock := 0xc40b4%Z (only parsing).
Abbreviation s___stdout_write := 0xc40f0%Z (only parsing).
Abbreviation s_vfprintf := 0xc4230%Z (only parsing).
Abbreviation s_printf_core := 0xc43e0%Z (only parsing).
Abbreviation s_pop_arg := 0xc5210%Z (only parsing).
Abbreviation s_pad := 0xc5344%Z (only parsing).
Abbreviation s_fmt_fp := 0xc5418%Z (only parsing).
Abbreviation s___signbitl := 0xc6ae0%Z (only parsing).
Abbreviation s___fixunstfsi := 0xc6ae8%Z (only parsing).
Abbreviation s___floatunsitf := 0xc6b7c%Z (only parsing).
Abbreviation s_vprintf := 0xc7340%Z (only parsing).
Abbreviation s_memchr := 0xc78f8%Z (only parsing).
Abbreviation s_memcpy := 0xc79f4%Z (only parsing).
Abbreviation s_memcpy_p18 := 0xc7a0c%Z (only parsing).
Abbreviation s_memcpy_p48 := 0xc7a3c%Z (only parsing).
Abbreviation s_memcpy_p50 := 0xc7a44%Z (only parsing).
Abbreviation s_memcpy_p58 := 0xc7a4c%Z (only parsing).
Abbreviation s_memcpy_p60 := 0xc7a54%Z (only parsing).
Abbreviation s_memcpy_p68 := 0xc7a5c%Z (only parsing).
Abbreviation s_memcpy_p74 := 0xc7a68%Z (only parsing).
Abbreviation s_memcpy_pa4 := 0xc7a98%Z (only parsing).
Abbreviation s_memcpy_p104 := 0xc7af8%Z (only parsing).
Abbreviation s_memcpy_p120 := 0xc7b14%Z (only parsing).
Abbreviation s_memcpy_p12c := 0xc7b20%Z (only parsing).
Abbreviation s_memcpy_p15c := 0xc7b50%Z (only parsing).
Abbreviation s_memcpy_p17c := 0xc7b70%Z (only parsing).
Abbreviation s_memcpy_p1ac := 0xc7ba0%Z (only parsing).
Abbreviation s_memcpy_p20c := 0xc7c00%Z (only parsing).
Abbreviation s_memcpy_p240 := 0xc7c34%Z (only parsing).
Abbreviation s_memcpy_p2a0 := 0xc7c94%Z (only parsing).
Abbreviation s_memcpy_p2ac := 0xc7ca0%Z (only parsing).
Abbreviation s_memcpy_p338 := 0xc7d2c%Z (only parsing).
Abbreviation s_memcpy_p340 := 0xc7d34%Z (only parsing).
Abbreviation s_memcpy_p38c := 0xc7d80%Z (only parsing).
Abbreviation s_memcpy_p394 := 0xc7d88%Z (only parsing).
Abbreviation s_memcpy_p3c0 := 0xc7db4%Z (only parsing).
Abbreviation s_memcpy_p3f8 := 0xc7dec%Z (only parsing).
Abbreviation s_memset := 0xc7df8%Z (only parsing).
Abbreviation s_strnlen := 0xc8280%Z (only parsing).
Abbreviation s___lock := 0xc82c4%Z (only parsing).
Abbreviation s___unlock := 0xc854c%Z (only parsing).
Abbreviation s___syscall_cp_c := 0xc85c0%Z (only parsing).
Abbreviation s___syscall_cp := 0xc85e4%Z (only parsing).
Abbreviation s___pthread_getspecific := 0xc969c%Z (only parsing).
Abbreviation s_close := 0xcd018%Z (only parsing).
Abbreviation s___lseek := 0xcd0c4%Z (only parsing).
Abbreviation s_read := 0xcd0f8%Z (only parsing).
Abbreviation s__ZL7preinit := 0xce288%Z (only parsing).
Abbreviation s___dso_handle := 0xd33f8%Z (only parsing).
Abbreviation s__ZN14__interception11real_memchrE := 0xd3428%Z (only parsing).
Abbreviation s__ZN14__interception9real_readE := 0xd3438%Z (only parsing).
Abbreviation s__ZN14__interception11real_fwriteE := 0xd3440%Z (only parsing).
Abbreviation s__ZN14__interception12real_vprintfE := 0xd3458%Z (only parsing).
Abbreviation s__ZN14__interception13real_vfprintfE := 0xd3460%Z (only parsing).
Abbreviation s__ZN14__interception19real___tls_get_addrE := 0xd34a0%Z (only parsing).
Abbreviation s__ZN14__interception12real_strnlenE := 0xd3518%Z (only parsing).
Abbreviation s__ZN14__interception11real_memcpyE := 0xd3568%Z (only parsing).
Abbreviation s__ZN14__interception11real_memsetE := 0xd3570%Z (only parsing).
Abbreviation s__ZN6__asanL17kSuppressionTypesE := 0xd3578%Z (only parsing).
Abbreviation s__ZN11__sanitizer22SecondaryAllocatorNameE := 0xd35a8%Z (only parsing).
Abbreviation s__ZN11__sanitizer11report_fileE := 0xd35c0%Z (only parsing).
Abbreviation s_oft_argc := 0xd5c80%Z (only parsing).
Abbreviation s___stderr_FILE := 0xd5ce0%Z (only parsing).
Abbreviation s___stderr_used := 0xd5dc8%Z (only parsing).
Abbreviation s___stdout_FILE := 0xd5dd0%Z (only parsing).
Abbreviation s___stdout_used := 0xd5eb8%Z (only parsing).
Abbreviation s___stdin_used := 0xd5fa8%Z (only parsing).
Abbreviation s____asan_globals_registered := 0xd6800%Z (only parsing).
Abbreviation s___do_init___initialized := 0xd6808%Z (only parsing).
Abbreviation s___do_fini___finalized := 0xd6850%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE := 0xd6858%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p20 := 0xd6878%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p28 := 0xd6880%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p30 := 0xd6888%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p38 := 0xd6890%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p40 := 0xd6898%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p50 := 0xd68a8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p58 := 0xd68b0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p70 := 0xd68c8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p80 := 0xd68d8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p88 := 0xd68e0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_pa8 := 0xd6900%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2a8 := 0xd6b00%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2a9 := 0xd6b01%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2b0 := 0xd6b08%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2c0 := 0xd6b18%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2d8 := 0xd6b30%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p318 := 0xd6b70%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p370 := 0xd6bc8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p378 := 0xd6bd0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p398 := 0xd6bf0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_pe20 := 0xd7678%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE := 0xd76b8%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p2c := 0xd76e4%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p55 := 0xd770d%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p60 := 0xd7718%Z (only parsing).
Abbreviation s_allow_after_dynamic_init := 0xd7730%Z (only parsing).
Abbreviation s__ZL11ioctl_table_p1908 := 0xd90c0%Z (only parsing).
Abbreviation s__ZN6__asanL17can_poison_memoryE := 0xd971c%Z (only parsing).
Abbreviation s__ZN6__asanL14tsd_key_initedE := 0xd9720%Z (only parsing).
Abbreviation s__ZN6__asanL7tsd_keyE := 0xd9724%Z (only parsing).
Abbreviation s__ZN6__asanL20error_message_bufferE := 0xd9728%Z (only parsing).
Abbreviation s___asan_shadow_memory_dynamic_address := 0xd9eb8%Z (only parsing).
Abbreviation s___asan_option_detect_stack_use_after_return := 0xd9ec0%Z (only parsing).
Abbreviation s__ZN6__asanL11asan_initedE := 0xdab98%Z (only parsing).
Abbreviation s__ZN6__asan21replace_intrin_cachedE := 0xdab99%Z (only parsing).
Abbreviation s__ZN6__asan11kHighMemEndE := 0xdaba0%Z (only parsing).
Abbreviation s__ZN6__asan10kMidMemBegE := 0xdaba8%Z (only parsing).
Abbreviation s__ZN6__asan10kMidMemEndE := 0xdabb0%Z (only parsing).
Abbreviation s__ZN6__asanL19malloc_context_sizeE := 0xdabbc%Z (only parsing).
Abbreviation s__ZN6__asanL20unknown_thread_statsE := 0xdabe8%Z (only parsing).
Abbreviation s__ZN11__sanitizerL26internal_alloc_placeholderE := 0xdb0c0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL26internal_alloc_placeholderE_p81030 := 0x15c0f0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL27internal_allocator_cache_muE := 0x15c100%Z (only parsing).
Abbreviation s__ZN11__sanitizerL23allocator_out_of_memoryE := 0x15c120%Z (only parsing).
Abbreviation s__ZN11__sanitizerL18rss_limit_exceededE := 0x15c122%Z (only parsing).
Abbreviation s__ZN11__sanitizerL24internal_allocator_cacheE := 0x15c128%Z (only parsing).
Abbreviation s__ZN11__sanitizerL30internal_allocator_initializedE := 0x169948%Z (only parsing).
Abbreviation s__ZN11__sanitizer17sealed_init_frameE := 0x169950%Z (only parsing).
Abbreviation s__ZN11__sanitizer17current_verbosityE := 0x169958%Z (only parsing).
Abbreviation s__ZN11__sanitizer14PageSizeCachedE := 0x169960%Z (only parsing).
Abbreviation s__ZN11__sanitizerL7MFHooksE := 0x16b980%Z (only parsing).
Abbreviation s__ZN11__sanitizerL7MFHooksE_p8 := 0x16b988%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE := 0x16b9e8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p20 := 0x16ba08%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p22 := 0x16ba0a%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p50 := 0x16ba38%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p78 := 0x16ba60%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p80 := 0x16ba68%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p89 := 0x16ba71%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p90 := 0x16ba78%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pd8 := 0x16bac0%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pf0 := 0x16bad8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pf8 := 0x16bae0%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p100 := 0x16bae8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p104 := 0x16baec%Z (only parsing).
Abbreviation s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE := 0x16bd60%Z (only parsing).
Abbreviation s__ZN11__sanitizerL10stackStoreE := 0x1abd88%Z (only parsing).
Abbreviation s__ZN11__sanitizerL8theDepotE := 0x1bbd98%Z (only parsing).
Abbreviation s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu := 0x5fbdc8%Z (only parsing).
Abbreviation s_read_stage := 0x5fc510%Z (only parsing).
Abbreviation s_target_run_initialized := 0x60c510%Z (only parsing).
Abbreviation s_oft_in_callback := 0x60c514%Z (only parsing).
Abbreviation s____environ := 0x65cfa8%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x67d0b8%Z (only parsing).
Abbreviation s___abort_lock := 0x67d0c0%Z (only parsing).
Abbreviation s_finished_atexit := 0x67d0c8%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x67d2e8%Z (only parsing).
Abbreviation s___libc := 0x67d308%Z (only parsing).
Abbreviation s___libc_p30 := 0x67d338%Z (only parsing).
Abbreviation s___malloc_replaced := 0x67d728%Z (only parsing).
Abbreviation s_ofl_lock := 0x67d768%Z (only parsing).
Abbreviation s___pthread_tsd_main := 0x67e420%Z (only parsing).
Module Sec.
Abbreviation s_rodata := 0x102e0%Z (only parsing).
Abbreviation s_rodata_p2dc := 0x105bc%Z (only parsing).
Abbreviation s_rodata_p2fb := 0x105db%Z (only parsing).
Abbreviation s_rodata_p520 := 0x10800%Z (only parsing).
Abbreviation s_rodata_p9cd := 0x10cad%Z (only parsing).
Abbreviation s_rodata_p1349 := 0x11629%Z (only parsing).
Abbreviation s_rodata_p168b := 0x1196b%Z (only parsing).
Abbreviation s_rodata_p1707 := 0x119e7%Z (only parsing).
Abbreviation s_rodata_p1b9d := 0x11e7d%Z (only parsing).
Abbreviation s_rodata_p244c := 0x1272c%Z (only parsing).
Abbreviation s_rodata_p3f69 := 0x14249%Z (only parsing).
Abbreviation s_rodata_p4916 := 0x14bf6%Z (only parsing).
Abbreviation s_rodata_p4b2e := 0x14e0e%Z (only parsing).
Abbreviation s_rodata_p4d06 := 0x14fe6%Z (only parsing).
Abbreviation s_rodata_p5388 := 0x15668%Z (only parsing).
Abbreviation s_rodata_p53f5 := 0x156d5%Z (only parsing).
Abbreviation s_rodata_p5be4 := 0x15ec4%Z (only parsing).
Abbreviation s_rodata_p5d4c := 0x1602c%Z (only parsing).
Abbreviation s_rodata_p5e28 := 0x16108%Z (only parsing).
Abbreviation s_rodata_p6438 := 0x16718%Z (only parsing).
Abbreviation s_rodata_p74f7 := 0x177d7%Z (only parsing).
Abbreviation s_rodata_p7517 := 0x177f7%Z (only parsing).
Abbreviation s_rodata_p7e3d := 0x1811d%Z (only parsing).
Abbreviation s_rodata_p7e78 := 0x18158%Z (only parsing).
Abbreviation s_rodata_p8147 := 0x18427%Z (only parsing).
Abbreviation s_rodata_p8b3a := 0x18e1a%Z (only parsing).
Abbreviation s_rodata_p9d98 := 0x1a078%Z (only parsing).
Abbreviation s_rodata_pa216 := 0x1a4f6%Z (only parsing).
Abbreviation s_rodata_pa3a9 := 0x1a689%Z (only parsing).
Abbreviation s_rodata_pa3f7 := 0x1a6d7%Z (only parsing).
Abbreviation s_rodata_pa415 := 0x1a6f5%Z (only parsing).
Abbreviation s_rodata_pab33 := 0x1ae13%Z (only parsing).
Abbreviation s_rodata_pacf8 := 0x1afd8%Z (only parsing).
Abbreviation s_rodata_pb2fc := 0x1b5dc%Z (only parsing).
Abbreviation s_rodata_pb332 := 0x1b612%Z (only parsing).
Abbreviation s_rodata_pb355 := 0x1b635%Z (only parsing).
Abbreviation s_rodata_pb6f4 := 0x1b9d4%Z (only parsing).
Abbreviation s_rodata_pbb32 := 0x1be12%Z (only parsing).
Abbreviation s_rodata_pbfc1 := 0x1c2a1%Z (only parsing).
Abbreviation s_rodata_pd080 := 0x1d360%Z (only parsing).
Abbreviation s_rodata_pe283 := 0x1e563%Z (only parsing).
Abbreviation s_rodata_pe458 := 0x1e738%Z (only parsing).
Abbreviation s_rodata_pe6f2 := 0x1e9d2%Z (only parsing).
Abbreviation s_rodata_pe7cc := 0x1eaac%Z (only parsing).
Abbreviation s_rodata_pe7e1 := 0x1eac1%Z (only parsing).
Abbreviation s_rodata_p10e5e := 0x2113e%Z (only parsing).
Abbreviation s_rodata_p10e94 := 0x21174%Z (only parsing).
Abbreviation s_rodata_p10eaa := 0x2118a%Z (only parsing).
Abbreviation s_rodata_p116b2 := 0x21992%Z (only parsing).
Abbreviation s_rodata_p1173a := 0x21a1a%Z (only parsing).
Abbreviation s_rodata_p11872 := 0x21b52%Z (only parsing).
Abbreviation s_text := 0x3bf78%Z (only parsing).
Abbreviation s_text_p241b0 := 0x60128%Z (only parsing).
Abbreviation s_fini_array := 0xce278%Z (only parsing).
Abbreviation s_got := 0xd1658%Z (only parsing).
Abbreviation s_bss := 0xd6800%Z (only parsing).
Abbreviation s_bss_pf70 := 0xd7770%Z (only parsing).
Abbreviation s_bss_p9314c := 0x16994c%Z (only parsing).
Abbreviation s_bss_p5255d0 := 0x5fbdd0%Z (only parsing).
End Sec.
End AsanUbsan.

Module Classifier.
Abbreviation s_f_113a8 := 0x113a8%Z (only parsing).
Abbreviation s___do_init := 0x113f0%Z (only parsing).
Abbreviation s___do_init_p70 := 0x11460%Z (only parsing).
Abbreviation s_main := 0x114f4%Z (only parsing).
Abbreviation s__init := 0x11504%Z (only parsing).
Abbreviation s___init_libc := 0x1150c%Z (only parsing).
Abbreviation s___init_libc_p2c := 0x11538%Z (only parsing).
Abbreviation s___init_libc_p38 := 0x11544%Z (only parsing).
Abbreviation s___init_libc_p44 := 0x11550%Z (only parsing).
Abbreviation s___init_libc_pbc := 0x115c8%Z (only parsing).
Abbreviation s___init_libc_pfc := 0x11608%Z (only parsing).
Abbreviation s___init_libc_p108 := 0x11614%Z (only parsing).
Abbreviation s___libc_start_init := 0x11738%Z (only parsing).
Abbreviation s___libc_start_init_p48 := 0x11780%Z (only parsing).
Abbreviation s___libc_start_main := 0x11784%Z (only parsing).
Abbreviation s___libc_start_main_p5c := 0x117e0%Z (only parsing).
Abbreviation s___init_tls := 0x1182c%Z (only parsing).
Abbreviation s___init_tls_pd8 := 0x11904%Z (only parsing).
Abbreviation s___init_tls_p25c := 0x11a88%Z (only parsing).
Abbreviation s___init_tls_p2ac := 0x11ad8%Z (only parsing).
Abbreviation s__Exit_p8 := 0x11ae4%Z (only parsing).
Abbreviation s__fini := 0x11af8%Z (only parsing).
Abbreviation s_memset := 0x11fc0%Z (only parsing).
Abbreviation s_memset_pd8 := 0x12098%Z (only parsing).
Abbreviation s___init := 0x130c8%Z (only parsing).
Abbreviation s___fini := 0x130d0%Z (only parsing).
Abbreviation s___do_init___initialized := 0x14160%Z (only parsing).
Abbreviation s____environ := 0x141b0%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x342c0%Z (only parsing).
Abbreviation s___sysinfo := 0x342c8%Z (only parsing).
Abbreviation s___progname := 0x342d0%Z (only parsing).
Abbreviation s___progname_full := 0x342d8%Z (only parsing).
Abbreviation s___libc := 0x342e0%Z (only parsing).
Abbreviation s___libc_p38 := 0x34318%Z (only parsing).
Abbreviation s___hwcap := 0x34348%Z (only parsing).
Module Sec.
Abbreviation s_data_p8 := 0x14158%Z (only parsing).
Abbreviation s_bss_p1 := 0x14161%Z (only parsing).
Abbreviation s_bss_p58 := 0x141b8%Z (only parsing).
Abbreviation s_bss_pd0 := 0x14230%Z (only parsing).
Abbreviation s_bss_p120 := 0x14280%Z (only parsing).
Abbreviation s_bss_p130 := 0x14290%Z (only parsing).
Abbreviation s_bss_pbea0 := 0x20000%Z (only parsing).
Abbreviation s_bss_p20128 := 0x34288%Z (only parsing).
Abbreviation s_bss_p20130 := 0x34290%Z (only parsing).
Abbreviation e_bss := 0x34350%Z (only parsing).
End Sec.
Module Seg.
Abbreviation top := 0x35000%Z (only parsing).
End Seg.
End Classifier.

Module OrigPlain.
Abbreviation s__ZL6buffer := 0x32f60%Z (only parsing).
Abbreviation s_zcalloc := 0x172c8%Z (only parsing).
Abbreviation s_zcfree := 0x172d8%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p58 := 0x14dcc%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p7c := 0x14df0%Z (only parsing).
Abbreviation s_uncompress2_p34 := 0x14fcc%Z (only parsing).
Abbreviation s_inflateInit__p60 := 0x151d4%Z (only parsing).
Abbreviation s_updatewindow_p4c := 0x1711c%Z (only parsing).
Abbreviation s_updatewindow_p50 := 0x17120%Z (only parsing).
Abbreviation s_inflateEnd_p68 := 0x17294%Z (only parsing).
Abbreviation s_inflateEnd_p6c := 0x17298%Z (only parsing).
Abbreviation s_inflateEnd_p80 := 0x172ac%Z (only parsing).
Abbreviation s_inflateEnd_p84 := 0x172b0%Z (only parsing).
Abbreviation s_crc_table := 0x10fe0%Z (only parsing).
Abbreviation s_gp := 0x10800%Z (only parsing).
Abbreviation s_crc_braid_table := 0x113e0%Z (only parsing).
Abbreviation s___malloc_size_classes := 0x1245c%Z (only parsing).
Abbreviation s_small_cnt_tab := 0x124bc%Z (only parsing).
Abbreviation s_med_cnt_tab := 0x124d7%Z (only parsing).
Abbreviation s_states := 0x12624%Z (only parsing).
Abbreviation s_xdigits := 0x127f4%Z (only parsing).
Abbreviation s___EH_FRAME_LIST_END__ := 0x131f8%Z (only parsing).
Abbreviation s__start_c := 0x147a4%Z (only parsing).
Abbreviation s___do_init := 0x147d0%Z (only parsing).
Abbreviation s___do_fini := 0x14844%Z (only parsing).
Abbreviation s_main := 0x148d4%Z (only parsing).
Abbreviation s_target_alloc_init := 0x14b98%Z (only parsing).
Abbreviation s_target_alloc_count := 0x14b9c%Z (only parsing).
Abbreviation s_target_run := 0x14ba4%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x14cfc%Z (only parsing).
Abbreviation s_emit_printf := 0x14d2c%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x14d74%Z (only parsing).
Abbreviation s_crc32_z := 0x17de8%Z (only parsing).
Abbreviation s_crc32 := 0x1844c%Z (only parsing).
Abbreviation s_adler32_z := 0x172e0%Z (only parsing).
Abbreviation s_adler32 := 0x176a4%Z (only parsing).
Abbreviation s__init := 0x189b4%Z (only parsing).
Abbreviation s___init_libc := 0x189b8%Z (only parsing).
Abbreviation s___libc_start_init := 0x18be4%Z (only parsing).
Abbreviation s___libc_start_main := 0x18c30%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0x18c90%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0x18cd4%Z (only parsing).
Abbreviation s_static_init_tls := 0x18cd8%Z (only parsing).
Abbreviation s__Exit := 0x191e0%Z (only parsing).
Abbreviation s___funcs_on_exit := 0x18f88%Z (only parsing).
Abbreviation s___cxa_finalize := 0x19050%Z (only parsing).
Abbreviation s_atexit := 0x19054%Z (only parsing).
Abbreviation s_call := 0x19118%Z (only parsing).
Abbreviation s__fini := 0x1911c%Z (only parsing).
Abbreviation s___libc_exit_fini := 0x19120%Z (only parsing).
Abbreviation s_exit := 0x1916c%Z (only parsing).
Abbreviation s_open := 0x191fc%Z (only parsing).
Abbreviation s___init_ssp := 0x192e0%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0x19340%Z (only parsing).
Abbreviation s___syscall_ret := 0x19348%Z (only parsing).
Abbreviation s____errno_location := 0x19380%Z (only parsing).
Abbreviation s_free := 0x1938c%Z (only parsing).
Abbreviation s___libc_calloc := 0x19390%Z (only parsing).
Abbreviation s___libc_malloc := 0x194c8%Z (only parsing).
Abbreviation s_malloc := 0x194cc%Z (only parsing).
Abbreviation s___libc_free := 0x194d0%Z (only parsing).
Abbreviation s_get_meta := 0x1969c%Z (only parsing).
Abbreviation s_nontrivial_free := 0x197ac%Z (only parsing).
Abbreviation s___malloc_alloc_meta := 0x19b84%Z (only parsing).
Abbreviation s___malloc_alloc_meta_pb4 := 0x19c38%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p108 := 0x19c8c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p12c := 0x19cb0%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p168 := 0x19cec%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p18c := 0x19d10%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1b8 := 0x19d3c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1e4 := 0x19d68%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p218 := 0x19d9c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2a8 := 0x19e2c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2b8 := 0x19e3c%Z (only parsing).
Abbreviation s___libc_malloc_impl := 0x19e5c%Z (only parsing).
Abbreviation s_alloc_slot := 0x1a1cc%Z (only parsing).
Abbreviation s_alloc_slot_pc8 := 0x1a294%Z (only parsing).
Abbreviation s_alloc_slot_pf4 := 0x1a2c0%Z (only parsing).
Abbreviation s_alloc_slot_p11c := 0x1a2e8%Z (only parsing).
Abbreviation s_alloc_slot_p128 := 0x1a2f4%Z (only parsing).
Abbreviation s_alloc_slot_p1a0 := 0x1a36c%Z (only parsing).
Abbreviation s_alloc_slot_p1e0 := 0x1a3ac%Z (only parsing).
Abbreviation s_alloc_slot_p1f8 := 0x1a3c4%Z (only parsing).
Abbreviation s_alloc_slot_p204 := 0x1a3d0%Z (only parsing).
Abbreviation s_alloc_slot_p2cc := 0x1a498%Z (only parsing).
Abbreviation s_alloc_slot_p310 := 0x1a4dc%Z (only parsing).
Abbreviation s_alloc_slot_p3e0 := 0x1a5ac%Z (only parsing).
Abbreviation s_alloc_slot_p3e4 := 0x1a5b0%Z (only parsing).
Abbreviation s_alloc_slot_p458 := 0x1a624%Z (only parsing).
Abbreviation s_alloc_slot_p6b0 := 0x1a87c%Z (only parsing).
Abbreviation s_enframe := 0x1aa70%Z (only parsing).
Abbreviation s___malloc_allzerop := 0x1abc0%Z (only parsing).
Abbreviation s___vm_wait := 0x1ad38%Z (only parsing).
Abbreviation s___mmap := 0x1ad3c%Z (only parsing).
Abbreviation s___mprotect := 0x1ae28%Z (only parsing).
Abbreviation s___munmap := 0x1ae70%Z (only parsing).
Abbreviation s_fflush_unlocked := 0x1aeb8%Z (only parsing).
Abbreviation s___lockfile := 0x1b028%Z (only parsing).
Abbreviation s___unlockfile := 0x1b124%Z (only parsing).
Abbreviation s_fprintf := 0x1b184%Z (only parsing).
Abbreviation s___fwritex := 0x1b1e8%Z (only parsing).
Abbreviation s_fwrite_unlocked := 0x1b320%Z (only parsing).
Abbreviation s___towrite := 0x1b3d8%Z (only parsing).
Abbreviation s___stdio_exit := 0x1b42c%Z (only parsing).
Abbreviation s___ofl_lock := 0x1b5d0%Z (only parsing).
Abbreviation s___aio_close := 0x1b60c%Z (only parsing).
Abbreviation s___stdio_close := 0x1b610%Z (only parsing).
Abbreviation s___stdio_write := 0x1b63c%Z (only parsing).
Abbreviation s___stdio_seek := 0x1b7cc%Z (only parsing).
Abbreviation s___stdout_write := 0x1b7d4%Z (only parsing).
Abbreviation s_vfprintf := 0x1b874%Z (only parsing).
Abbreviation s_printf_core := 0x1ba24%Z (only parsing).
Abbreviation s_pop_arg := 0x1c854%Z (only parsing).
Abbreviation s_pad := 0x1c988%Z (only parsing).
Abbreviation s_fmt_fp := 0x1ca5c%Z (only parsing).
Abbreviation s_strerror := 0x1e124%Z (only parsing).
Abbreviation s_wctomb := 0x1e168%Z (only parsing).
Abbreviation s___extenddftf2 := 0x1e2b8%Z (only parsing).
Abbreviation s___signbitl := 0x1e448%Z (only parsing).
Abbreviation s___fpclassifyl := 0x1e450%Z (only parsing).
Abbreviation s_frexpl := 0x1e494%Z (only parsing).
Abbreviation s___cmptf2 := 0x1e56c%Z (only parsing).
Abbreviation s___multf3 := 0x1e634%Z (only parsing).
Abbreviation s___floatsitf := 0x1ed34%Z (only parsing).
Abbreviation s_scalbn := 0x1ee3c%Z (only parsing).
Abbreviation s___subtf3 := 0x1eed4%Z (only parsing).
Abbreviation s___addtf3 := 0x1eee4%Z (only parsing).
Abbreviation s___fixunstfsi := 0x1f6ec%Z (only parsing).
Abbreviation s___floatunsitf := 0x1f780%Z (only parsing).
Abbreviation s___fixtfsi := 0x1f86c%Z (only parsing).
Abbreviation s___divtf3 := 0x1f914%Z (only parsing).
Abbreviation s_vprintf := 0x20218%Z (only parsing).
Abbreviation s_memcpy := 0x20234%Z (only parsing).
Abbreviation s_memset := 0x20638%Z (only parsing).
Abbreviation s_strnlen := 0x20730%Z (only parsing).
Abbreviation s_memchr := 0x20774%Z (only parsing).
Abbreviation s___lock := 0x20840%Z (only parsing).
Abbreviation s___unlock := 0x20ac8%Z (only parsing).
Abbreviation s___syscall_cp_c := 0x20b3c%Z (only parsing).
Abbreviation s___syscall_cp := 0x20b60%Z (only parsing).
Abbreviation s__exit := 0x20b70%Z (only parsing).
Abbreviation s_close := 0x20b7c%Z (only parsing).
Abbreviation s___lseek := 0x20bd0%Z (only parsing).
Abbreviation s_read := 0x20bdc%Z (only parsing).
Abbreviation s___init := 0x21c10%Z (only parsing).
Abbreviation s___fini := 0x21c18%Z (only parsing).
Abbreviation s_stderr := 0x21c20%Z (only parsing).
Abbreviation s___dso_handle := 0x22cc8%Z (only parsing).
Abbreviation s_oft_argc := 0x22cd8%Z (only parsing).
Abbreviation s___stderr_used := 0x22dd8%Z (only parsing).
Abbreviation s___stdout_FILE := 0x22de0%Z (only parsing).
Abbreviation s___stdout_used := 0x22ec8%Z (only parsing).
Abbreviation s___do_init___initialized := 0x22ee0%Z (only parsing).
Abbreviation s___do_fini___finalized := 0x22f28%Z (only parsing).
Abbreviation s_read_stage := 0x22f29%Z (only parsing).
Abbreviation s_target_run_initialized := 0x32f30%Z (only parsing).
Abbreviation s_oft_in_callback := 0x32f34%Z (only parsing).
Abbreviation s____environ := 0x72f60%Z (only parsing).
Abbreviation s_finished_atexit := 0x93070%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x93290%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x93298%Z (only parsing).
Abbreviation s___sysinfo := 0x932a0%Z (only parsing).
Abbreviation s___progname := 0x932a8%Z (only parsing).
Abbreviation s___progname_full := 0x932b0%Z (only parsing).
Abbreviation s___libc := 0x932b8%Z (only parsing).
Abbreviation s___libc_p1 := 0x932b9%Z (only parsing).
Abbreviation s___libc_p2 := 0x932ba%Z (only parsing).
Abbreviation s___libc_p3 := 0x932bb%Z (only parsing).
Abbreviation s___libc_p4 := 0x932bc%Z (only parsing).
Abbreviation s___libc_p5 := 0x932bd%Z (only parsing).
Abbreviation s___libc_p6 := 0x932be%Z (only parsing).
Abbreviation s___libc_p7 := 0x932bf%Z (only parsing).
Abbreviation s___libc_p8 := 0x932c0%Z (only parsing).
Abbreviation s___libc_p30 := 0x932e8%Z (only parsing).
Abbreviation s___hwcap := 0x93320%Z (only parsing).
Abbreviation s___malloc_lock := 0x93328%Z (only parsing).
Abbreviation s___malloc_context := 0x93330%Z (only parsing).
Abbreviation s___malloc_replaced := 0x936d0%Z (only parsing).
Abbreviation s___stdin_used := 0x936d8%Z (only parsing).
Abbreviation s_ofl_lock := 0x936e0%Z (only parsing).
Abbreviation s_builtin_tls := 0x72f68%Z (only parsing).
Abbreviation s_builtin_tls_p24 := 0x72f8c%Z (only parsing).
Abbreviation s_builtin_tls_p28 := 0x72f90%Z (only parsing).
Abbreviation s_builtin_tls_p78 := 0x72fe0%Z (only parsing).
Abbreviation s_builtin_tls_pc8 := 0x73030%Z (only parsing).
Abbreviation s_builtin_tls_pd8 := 0x73040%Z (only parsing).
Abbreviation s___thread_list_lock := 0x93038%Z (only parsing).
Abbreviation s_main_tls := 0x93040%Z (only parsing).
Abbreviation s_ofl_head := 0x936e8%Z (only parsing).
Module Sec.
Abbreviation s_rodata := 0x10298%Z (only parsing).
Abbreviation s_rodata_p21a4 := 0x1243c%Z (only parsing).
Abbreviation s_text := 0x14788%Z (only parsing).
Abbreviation s_got := 0x21c30%Z (only parsing).
Abbreviation s_data := 0x22cc8%Z (only parsing).
Abbreviation s_bss := 0x22ee0%Z (only parsing).
Abbreviation s_bss_p10060 := 0x32f40%Z (only parsing).
Abbreviation s_bss_p70818 := 0x936f8%Z (only parsing).
Abbreviation s_bss_p70820 := 0x93700%Z (only parsing).
Abbreviation e_bss := 0x93b00%Z (only parsing).
End Sec.
Module Seg.
Abbreviation text := 0x14000%Z (only parsing).
Abbreviation rw := 0x21000%Z (only parsing).
Abbreviation data := 0x22000%Z (only parsing).
Abbreviation top := 0x94000%Z (only parsing).
End Seg.
End OrigPlain.

Module OrigUbsan.
Abbreviation s__ZL6buffer := 0x34230%Z (only parsing).
Abbreviation s_zcalloc := 0x17e24%Z (only parsing).
Abbreviation s_zcfree := 0x17e34%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p48 := 0x14dec%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p6c := 0x14e10%Z (only parsing).
Abbreviation s_uncompress2_p4c := 0x15050%Z (only parsing).
Abbreviation s_inflateInit__p6c := 0x1526c%Z (only parsing).
Abbreviation s_updatewindow_p6c := 0x17c20%Z (only parsing).
Abbreviation s_updatewindow_p70 := 0x17c24%Z (only parsing).
Abbreviation s_inflateEnd_p74 := 0x17dec%Z (only parsing).
Abbreviation s_inflateEnd_p78 := 0x17df0%Z (only parsing).
Abbreviation s_inflateEnd_p8c := 0x17e04%Z (only parsing).
Abbreviation s_inflateEnd_p90 := 0x17e08%Z (only parsing).
Abbreviation s_crc_table := 0x10fe0%Z (only parsing).
Abbreviation s_gp := 0x10800%Z (only parsing).
Abbreviation s_crc_braid_table := 0x113e0%Z (only parsing).
Abbreviation s___malloc_size_classes := 0x1245c%Z (only parsing).
Abbreviation s_small_cnt_tab := 0x124bc%Z (only parsing).
Abbreviation s_med_cnt_tab := 0x124d7%Z (only parsing).
Abbreviation s_states := 0x12624%Z (only parsing).
Abbreviation s_xdigits := 0x127f4%Z (only parsing).
Abbreviation s___EH_FRAME_LIST_END__ := 0x131f8%Z (only parsing).
Abbreviation s__start_c := 0x147d4%Z (only parsing).
Abbreviation s___do_init := 0x14800%Z (only parsing).
Abbreviation s___do_fini := 0x14874%Z (only parsing).
Abbreviation s_main := 0x14904%Z (only parsing).
Abbreviation s_target_alloc_init := 0x14bc8%Z (only parsing).
Abbreviation s_target_alloc_count := 0x14bcc%Z (only parsing).
Abbreviation s_target_run := 0x14bd4%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x14d2c%Z (only parsing).
Abbreviation s_emit_printf := 0x14d5c%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x14da4%Z (only parsing).
Abbreviation s_crc32_z := 0x18cb0%Z (only parsing).
Abbreviation s_crc32 := 0x1942c%Z (only parsing).
Abbreviation s_adler32_z := 0x17e3c%Z (only parsing).
Abbreviation s_adler32 := 0x1836c%Z (only parsing).
Abbreviation s__init := 0x19c8c%Z (only parsing).
Abbreviation s___init_libc := 0x19c90%Z (only parsing).
Abbreviation s___libc_start_init := 0x19ebc%Z (only parsing).
Abbreviation s___libc_start_main := 0x19f08%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0x19f68%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0x19fac%Z (only parsing).
Abbreviation s_static_init_tls := 0x19fb0%Z (only parsing).
Abbreviation s__Exit := 0x1a4b8%Z (only parsing).
Abbreviation s___funcs_on_exit := 0x1a260%Z (only parsing).
Abbreviation s___cxa_finalize := 0x1a328%Z (only parsing).
Abbreviation s_atexit := 0x1a32c%Z (only parsing).
Abbreviation s_call := 0x1a3f0%Z (only parsing).
Abbreviation s__fini := 0x1a3f4%Z (only parsing).
Abbreviation s___libc_exit_fini := 0x1a3f8%Z (only parsing).
Abbreviation s_exit := 0x1a444%Z (only parsing).
Abbreviation s_open := 0x1a4d4%Z (only parsing).
Abbreviation s___init_ssp := 0x1a5b8%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0x1a618%Z (only parsing).
Abbreviation s___syscall_ret := 0x1a620%Z (only parsing).
Abbreviation s____errno_location := 0x1a658%Z (only parsing).
Abbreviation s_free := 0x1a664%Z (only parsing).
Abbreviation s___libc_calloc := 0x1a668%Z (only parsing).
Abbreviation s___libc_malloc := 0x1a7a0%Z (only parsing).
Abbreviation s_malloc := 0x1a7a4%Z (only parsing).
Abbreviation s___libc_free := 0x1a7a8%Z (only parsing).
Abbreviation s_get_meta := 0x1a974%Z (only parsing).
Abbreviation s_nontrivial_free := 0x1aa84%Z (only parsing).
Abbreviation s___malloc_alloc_meta := 0x1ae5c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_pb4 := 0x1af10%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p108 := 0x1af64%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p12c := 0x1af88%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p168 := 0x1afc4%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p18c := 0x1afe8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1b8 := 0x1b014%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1e4 := 0x1b040%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p218 := 0x1b074%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2a8 := 0x1b104%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2b8 := 0x1b114%Z (only parsing).
Abbreviation s___libc_malloc_impl := 0x1b134%Z (only parsing).
Abbreviation s_alloc_slot := 0x1b4a4%Z (only parsing).
Abbreviation s_alloc_slot_pc8 := 0x1b56c%Z (only parsing).
Abbreviation s_alloc_slot_pf4 := 0x1b598%Z (only parsing).
Abbreviation s_alloc_slot_p11c := 0x1b5c0%Z (only parsing).
Abbreviation s_alloc_slot_p128 := 0x1b5cc%Z (only parsing).
Abbreviation s_alloc_slot_p1a0 := 0x1b644%Z (only parsing).
Abbreviation s_alloc_slot_p1e0 := 0x1b684%Z (only parsing).
Abbreviation s_alloc_slot_p1f8 := 0x1b69c%Z (only parsing).
Abbreviation s_alloc_slot_p204 := 0x1b6a8%Z (only parsing).
Abbreviation s_alloc_slot_p2cc := 0x1b770%Z (only parsing).
Abbreviation s_alloc_slot_p310 := 0x1b7b4%Z (only parsing).
Abbreviation s_alloc_slot_p3e0 := 0x1b884%Z (only parsing).
Abbreviation s_alloc_slot_p3e4 := 0x1b888%Z (only parsing).
Abbreviation s_alloc_slot_p458 := 0x1b8fc%Z (only parsing).
Abbreviation s_alloc_slot_p6b0 := 0x1bb54%Z (only parsing).
Abbreviation s_enframe := 0x1bd48%Z (only parsing).
Abbreviation s___malloc_allzerop := 0x1be98%Z (only parsing).
Abbreviation s___vm_wait := 0x1c010%Z (only parsing).
Abbreviation s___mmap := 0x1c014%Z (only parsing).
Abbreviation s___mprotect := 0x1c100%Z (only parsing).
Abbreviation s___munmap := 0x1c148%Z (only parsing).
Abbreviation s_fflush_unlocked := 0x1c190%Z (only parsing).
Abbreviation s___lockfile := 0x1c300%Z (only parsing).
Abbreviation s___unlockfile := 0x1c3fc%Z (only parsing).
Abbreviation s_fprintf := 0x1c45c%Z (only parsing).
Abbreviation s___fwritex := 0x1c4c0%Z (only parsing).
Abbreviation s_fwrite_unlocked := 0x1c5f8%Z (only parsing).
Abbreviation s___towrite := 0x1c6b0%Z (only parsing).
Abbreviation s___stdio_exit := 0x1c704%Z (only parsing).
Abbreviation s___ofl_lock := 0x1c8a8%Z (only parsing).
Abbreviation s___aio_close := 0x1c8e4%Z (only parsing).
Abbreviation s___stdio_close := 0x1c8e8%Z (only parsing).
Abbreviation s___stdio_write := 0x1c914%Z (only parsing).
Abbreviation s___stdio_seek := 0x1caa4%Z (only parsing).
Abbreviation s___stdout_write := 0x1caac%Z (only parsing).
Abbreviation s_vfprintf := 0x1cb4c%Z (only parsing).
Abbreviation s_printf_core := 0x1ccfc%Z (only parsing).
Abbreviation s_pop_arg := 0x1db2c%Z (only parsing).
Abbreviation s_pad := 0x1dc60%Z (only parsing).
Abbreviation s_fmt_fp := 0x1dd34%Z (only parsing).
Abbreviation s_strerror := 0x1f3fc%Z (only parsing).
Abbreviation s_wctomb := 0x1f440%Z (only parsing).
Abbreviation s___extenddftf2 := 0x1f590%Z (only parsing).
Abbreviation s___signbitl := 0x1f720%Z (only parsing).
Abbreviation s___fpclassifyl := 0x1f728%Z (only parsing).
Abbreviation s_frexpl := 0x1f76c%Z (only parsing).
Abbreviation s___cmptf2 := 0x1f844%Z (only parsing).
Abbreviation s___multf3 := 0x1f90c%Z (only parsing).
Abbreviation s___floatsitf := 0x2000c%Z (only parsing).
Abbreviation s_scalbn := 0x20114%Z (only parsing).
Abbreviation s___subtf3 := 0x201ac%Z (only parsing).
Abbreviation s___addtf3 := 0x201bc%Z (only parsing).
Abbreviation s___fixunstfsi := 0x209c4%Z (only parsing).
Abbreviation s___floatunsitf := 0x20a58%Z (only parsing).
Abbreviation s___fixtfsi := 0x20b44%Z (only parsing).
Abbreviation s___divtf3 := 0x20bec%Z (only parsing).
Abbreviation s_vprintf := 0x214f0%Z (only parsing).
Abbreviation s_memcpy := 0x2150c%Z (only parsing).
Abbreviation s_memset := 0x21910%Z (only parsing).
Abbreviation s_strnlen := 0x21a08%Z (only parsing).
Abbreviation s_memchr := 0x21a4c%Z (only parsing).
Abbreviation s___lock := 0x21b18%Z (only parsing).
Abbreviation s___unlock := 0x21da0%Z (only parsing).
Abbreviation s___syscall_cp_c := 0x21e14%Z (only parsing).
Abbreviation s___syscall_cp := 0x21e38%Z (only parsing).
Abbreviation s__exit := 0x21e48%Z (only parsing).
Abbreviation s_close := 0x21e54%Z (only parsing).
Abbreviation s___lseek := 0x21ea8%Z (only parsing).
Abbreviation s_read := 0x21eb4%Z (only parsing).
Abbreviation s___init := 0x22ee8%Z (only parsing).
Abbreviation s___fini := 0x22ef0%Z (only parsing).
Abbreviation s_stderr := 0x22ef8%Z (only parsing).
Abbreviation s___dso_handle := 0x23fa0%Z (only parsing).
Abbreviation s_oft_argc := 0x23fb0%Z (only parsing).
Abbreviation s___stderr_used := 0x240b0%Z (only parsing).
Abbreviation s___stdout_FILE := 0x240b8%Z (only parsing).
Abbreviation s___stdout_used := 0x241a0%Z (only parsing).
Abbreviation s___do_init___initialized := 0x241b0%Z (only parsing).
Abbreviation s___do_fini___finalized := 0x241f8%Z (only parsing).
Abbreviation s_read_stage := 0x241f9%Z (only parsing).
Abbreviation s_target_run_initialized := 0x34200%Z (only parsing).
Abbreviation s_oft_in_callback := 0x34204%Z (only parsing).
Abbreviation s____environ := 0x74230%Z (only parsing).
Abbreviation s_finished_atexit := 0x94340%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x94560%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x94568%Z (only parsing).
Abbreviation s___sysinfo := 0x94570%Z (only parsing).
Abbreviation s___progname := 0x94578%Z (only parsing).
Abbreviation s___progname_full := 0x94580%Z (only parsing).
Abbreviation s___libc := 0x94588%Z (only parsing).
Abbreviation s___libc_p1 := 0x94589%Z (only parsing).
Abbreviation s___libc_p2 := 0x9458a%Z (only parsing).
Abbreviation s___libc_p3 := 0x9458b%Z (only parsing).
Abbreviation s___libc_p4 := 0x9458c%Z (only parsing).
Abbreviation s___libc_p5 := 0x9458d%Z (only parsing).
Abbreviation s___libc_p6 := 0x9458e%Z (only parsing).
Abbreviation s___libc_p7 := 0x9458f%Z (only parsing).
Abbreviation s___libc_p8 := 0x94590%Z (only parsing).
Abbreviation s___libc_p30 := 0x945b8%Z (only parsing).
Abbreviation s___libc_p38 := 0x945c0%Z (only parsing).
Abbreviation s___hwcap := 0x945f0%Z (only parsing).
Abbreviation s___malloc_lock := 0x945f8%Z (only parsing).
Abbreviation s___malloc_context := 0x94600%Z (only parsing).
Abbreviation s___malloc_replaced := 0x949a0%Z (only parsing).
Abbreviation s___stdin_used := 0x949a8%Z (only parsing).
Abbreviation s_ofl_lock := 0x949b0%Z (only parsing).
Abbreviation s_ofl_head := 0x949b8%Z (only parsing).
Module Sec.
Abbreviation s_bss_p10060 := 0x34210%Z (only parsing).
Abbreviation s_rodata := 0x10298%Z (only parsing).
Abbreviation s_rodata_p21a4 := 0x1243c%Z (only parsing).
Abbreviation s_text := 0x147b8%Z (only parsing).
Abbreviation s_got := 0x22f08%Z (only parsing).
Abbreviation s_data := 0x23fa0%Z (only parsing).
Abbreviation s_data_p28 := 0x23fc8%Z (only parsing).
Abbreviation s_data_p208 := 0x241a8%Z (only parsing).
Abbreviation s_bss := 0x241b0%Z (only parsing).
Abbreviation s_bss_p1 := 0x241b1%Z (only parsing).
Abbreviation s_bss_p70818 := 0x949c8%Z (only parsing).
Abbreviation s_bss_p70820 := 0x949d0%Z (only parsing).
Abbreviation e_bss := 0x94dd0%Z (only parsing).
End Sec.
Module Seg.
Abbreviation text := 0x14000%Z (only parsing).
Abbreviation rw := 0x22000%Z (only parsing).
Abbreviation data := 0x23000%Z (only parsing).
Abbreviation top := 0x95000%Z (only parsing).
End Seg.
End OrigUbsan.
