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
   eed262defc836d6b65bcaaf56ca1d7b251235902f7b031f47d520ba1377d4cb4; with the module paths and addresses of this target.
   *)
(** * zlib / zlib_uncompress_fuzzer: the symbols the contracts' records use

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
Abbreviation s__ZL6buffer := 0x32e90%Z (only parsing).
Abbreviation s_zcalloc := 0x171fc%Z (only parsing).
Abbreviation s_zcfree := 0x1720c%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p28 := 0x14d94%Z (only parsing).
Abbreviation s_uncompress_p28 := 0x14f54%Z (only parsing).
Abbreviation s_inflateInit__p60 := 0x15150%Z (only parsing).
Abbreviation s_updatewindow_p4c := 0x17050%Z (only parsing).
Abbreviation s_updatewindow_p50 := 0x17054%Z (only parsing).
Abbreviation s_inflateEnd_p68 := 0x171c8%Z (only parsing).
Abbreviation s_inflateEnd_p6c := 0x171cc%Z (only parsing).
Abbreviation s_inflateEnd_p80 := 0x171e0%Z (only parsing).
Abbreviation s_inflateEnd_p84 := 0x171e4%Z (only parsing).
Abbreviation s_crc_table := 0x10fe0%Z (only parsing).
Abbreviation s_gp := 0x10800%Z (only parsing).
Abbreviation s_crc_braid_table := 0x113e0%Z (only parsing).
Abbreviation s___malloc_size_classes := 0x1245c%Z (only parsing).
Abbreviation s_small_cnt_tab := 0x124bc%Z (only parsing).
Abbreviation s_med_cnt_tab := 0x124d7%Z (only parsing).
Abbreviation s_states := 0x12624%Z (only parsing).
Abbreviation s_xdigits := 0x127f4%Z (only parsing).
Abbreviation s___EH_FRAME_LIST_END__ := 0x131f8%Z (only parsing).
Abbreviation s__start_c := 0x1479c%Z (only parsing).
Abbreviation s___do_init := 0x147c8%Z (only parsing).
Abbreviation s___do_fini := 0x1483c%Z (only parsing).
Abbreviation s_main := 0x148cc%Z (only parsing).
Abbreviation s_target_alloc_init := 0x14b90%Z (only parsing).
Abbreviation s_target_alloc_count := 0x14b94%Z (only parsing).
Abbreviation s_target_run := 0x14b9c%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x14cf4%Z (only parsing).
Abbreviation s_emit_printf := 0x14d24%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x14d6c%Z (only parsing).
Abbreviation s_crc32_z := 0x17d1c%Z (only parsing).
Abbreviation s_crc32 := 0x18380%Z (only parsing).
Abbreviation s_adler32_z := 0x17214%Z (only parsing).
Abbreviation s_adler32 := 0x175d8%Z (only parsing).
Abbreviation s__init := 0x188e8%Z (only parsing).
Abbreviation s___init_libc := 0x188ec%Z (only parsing).
Abbreviation s___libc_start_init := 0x18b18%Z (only parsing).
Abbreviation s___libc_start_main := 0x18b64%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0x18bc4%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0x18c08%Z (only parsing).
Abbreviation s_static_init_tls := 0x18c0c%Z (only parsing).
Abbreviation s__Exit := 0x19114%Z (only parsing).
Abbreviation s___funcs_on_exit := 0x18ebc%Z (only parsing).
Abbreviation s___cxa_finalize := 0x18f84%Z (only parsing).
Abbreviation s_atexit := 0x18f88%Z (only parsing).
Abbreviation s_call := 0x1904c%Z (only parsing).
Abbreviation s__fini := 0x19050%Z (only parsing).
Abbreviation s___libc_exit_fini := 0x19054%Z (only parsing).
Abbreviation s_exit := 0x190a0%Z (only parsing).
Abbreviation s_open := 0x19130%Z (only parsing).
Abbreviation s___init_ssp := 0x19214%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0x19274%Z (only parsing).
Abbreviation s___syscall_ret := 0x1927c%Z (only parsing).
Abbreviation s____errno_location := 0x192b4%Z (only parsing).
Abbreviation s_free := 0x192c0%Z (only parsing).
Abbreviation s___libc_calloc := 0x192c4%Z (only parsing).
Abbreviation s___libc_malloc := 0x193fc%Z (only parsing).
Abbreviation s_malloc := 0x19400%Z (only parsing).
Abbreviation s___libc_free := 0x19404%Z (only parsing).
Abbreviation s_get_meta := 0x195d0%Z (only parsing).
Abbreviation s_nontrivial_free := 0x196e0%Z (only parsing).
Abbreviation s___malloc_alloc_meta := 0x19ab8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_pb4 := 0x19b6c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p108 := 0x19bc0%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p12c := 0x19be4%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p168 := 0x19c20%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p18c := 0x19c44%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1b8 := 0x19c70%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1e4 := 0x19c9c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p218 := 0x19cd0%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2a8 := 0x19d60%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2b8 := 0x19d70%Z (only parsing).
Abbreviation s___libc_malloc_impl := 0x19d90%Z (only parsing).
Abbreviation s_alloc_slot := 0x1a100%Z (only parsing).
Abbreviation s_alloc_slot_pc8 := 0x1a1c8%Z (only parsing).
Abbreviation s_alloc_slot_pf4 := 0x1a1f4%Z (only parsing).
Abbreviation s_alloc_slot_p11c := 0x1a21c%Z (only parsing).
Abbreviation s_alloc_slot_p128 := 0x1a228%Z (only parsing).
Abbreviation s_alloc_slot_p1a0 := 0x1a2a0%Z (only parsing).
Abbreviation s_alloc_slot_p1e0 := 0x1a2e0%Z (only parsing).
Abbreviation s_alloc_slot_p1f8 := 0x1a2f8%Z (only parsing).
Abbreviation s_alloc_slot_p204 := 0x1a304%Z (only parsing).
Abbreviation s_alloc_slot_p2cc := 0x1a3cc%Z (only parsing).
Abbreviation s_alloc_slot_p310 := 0x1a410%Z (only parsing).
Abbreviation s_alloc_slot_p3e0 := 0x1a4e0%Z (only parsing).
Abbreviation s_alloc_slot_p3e4 := 0x1a4e4%Z (only parsing).
Abbreviation s_alloc_slot_p458 := 0x1a558%Z (only parsing).
Abbreviation s_alloc_slot_p6b0 := 0x1a7b0%Z (only parsing).
Abbreviation s_enframe := 0x1a9a4%Z (only parsing).
Abbreviation s___malloc_allzerop := 0x1aaf4%Z (only parsing).
Abbreviation s___vm_wait := 0x1ac6c%Z (only parsing).
Abbreviation s___mmap := 0x1ac70%Z (only parsing).
Abbreviation s___mprotect := 0x1ad5c%Z (only parsing).
Abbreviation s___munmap := 0x1ada4%Z (only parsing).
Abbreviation s_fflush_unlocked := 0x1adec%Z (only parsing).
Abbreviation s___lockfile := 0x1af5c%Z (only parsing).
Abbreviation s___unlockfile := 0x1b058%Z (only parsing).
Abbreviation s_fprintf := 0x1b0b8%Z (only parsing).
Abbreviation s___fwritex := 0x1b11c%Z (only parsing).
Abbreviation s_fwrite_unlocked := 0x1b254%Z (only parsing).
Abbreviation s___towrite := 0x1b30c%Z (only parsing).
Abbreviation s___stdio_exit := 0x1b360%Z (only parsing).
Abbreviation s___ofl_lock := 0x1b504%Z (only parsing).
Abbreviation s___aio_close := 0x1b540%Z (only parsing).
Abbreviation s___stdio_close := 0x1b544%Z (only parsing).
Abbreviation s___stdio_write := 0x1b570%Z (only parsing).
Abbreviation s___stdio_seek := 0x1b700%Z (only parsing).
Abbreviation s___stdout_write := 0x1b708%Z (only parsing).
Abbreviation s_vfprintf := 0x1b7a8%Z (only parsing).
Abbreviation s_printf_core := 0x1b958%Z (only parsing).
Abbreviation s_pop_arg := 0x1c788%Z (only parsing).
Abbreviation s_pad := 0x1c8bc%Z (only parsing).
Abbreviation s_fmt_fp := 0x1c990%Z (only parsing).
Abbreviation s_strerror := 0x1e058%Z (only parsing).
Abbreviation s_wctomb := 0x1e09c%Z (only parsing).
Abbreviation s___extenddftf2 := 0x1e1ec%Z (only parsing).
Abbreviation s___signbitl := 0x1e37c%Z (only parsing).
Abbreviation s___fpclassifyl := 0x1e384%Z (only parsing).
Abbreviation s_frexpl := 0x1e3c8%Z (only parsing).
Abbreviation s___cmptf2 := 0x1e4a0%Z (only parsing).
Abbreviation s___multf3 := 0x1e568%Z (only parsing).
Abbreviation s___floatsitf := 0x1ec68%Z (only parsing).
Abbreviation s_scalbn := 0x1ed70%Z (only parsing).
Abbreviation s___subtf3 := 0x1ee08%Z (only parsing).
Abbreviation s___addtf3 := 0x1ee18%Z (only parsing).
Abbreviation s___fixunstfsi := 0x1f620%Z (only parsing).
Abbreviation s___floatunsitf := 0x1f6b4%Z (only parsing).
Abbreviation s___fixtfsi := 0x1f7a0%Z (only parsing).
Abbreviation s___divtf3 := 0x1f848%Z (only parsing).
Abbreviation s_vprintf := 0x2014c%Z (only parsing).
Abbreviation s_memcpy := 0x20168%Z (only parsing).
Abbreviation s_memset := 0x2056c%Z (only parsing).
Abbreviation s_strnlen := 0x20664%Z (only parsing).
Abbreviation s_memchr := 0x206a8%Z (only parsing).
Abbreviation s___lock := 0x20774%Z (only parsing).
Abbreviation s___unlock := 0x209fc%Z (only parsing).
Abbreviation s___syscall_cp_c := 0x20a70%Z (only parsing).
Abbreviation s___syscall_cp := 0x20a94%Z (only parsing).
Abbreviation s__exit := 0x20aa4%Z (only parsing).
Abbreviation s_close := 0x20ab0%Z (only parsing).
Abbreviation s___lseek := 0x20b04%Z (only parsing).
Abbreviation s_read := 0x20b10%Z (only parsing).
Abbreviation s___init := 0x21b48%Z (only parsing).
Abbreviation s___fini := 0x21b50%Z (only parsing).
Abbreviation s_stderr := 0x21b58%Z (only parsing).
Abbreviation s___dso_handle := 0x22c00%Z (only parsing).
Abbreviation s_oft_argc := 0x22c10%Z (only parsing).
Abbreviation s___stderr_used := 0x22d10%Z (only parsing).
Abbreviation s___stdout_FILE := 0x22d18%Z (only parsing).
Abbreviation s___stdout_used := 0x22e00%Z (only parsing).
Abbreviation s___do_init___initialized := 0x22e10%Z (only parsing).
Abbreviation s___do_fini___finalized := 0x22e58%Z (only parsing).
Abbreviation s_read_stage := 0x22e59%Z (only parsing).
Abbreviation s_target_run_initialized := 0x32e60%Z (only parsing).
Abbreviation s_oft_in_callback := 0x32e64%Z (only parsing).
Abbreviation s____environ := 0x72e90%Z (only parsing).
Abbreviation s_finished_atexit := 0x92fa0%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x931c0%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x931c8%Z (only parsing).
Abbreviation s___sysinfo := 0x931d0%Z (only parsing).
Abbreviation s___progname := 0x931d8%Z (only parsing).
Abbreviation s___progname_full := 0x931e0%Z (only parsing).
Abbreviation s___libc := 0x931e8%Z (only parsing).
Abbreviation s___libc_p1 := 0x931e9%Z (only parsing).
Abbreviation s___libc_p2 := 0x931ea%Z (only parsing).
Abbreviation s___libc_p3 := 0x931eb%Z (only parsing).
Abbreviation s___libc_p4 := 0x931ec%Z (only parsing).
Abbreviation s___libc_p5 := 0x931ed%Z (only parsing).
Abbreviation s___libc_p6 := 0x931ee%Z (only parsing).
Abbreviation s___libc_p7 := 0x931ef%Z (only parsing).
Abbreviation s___libc_p8 := 0x931f0%Z (only parsing).
Abbreviation s___libc_p30 := 0x93218%Z (only parsing).
Abbreviation s___hwcap := 0x93250%Z (only parsing).
Abbreviation s___malloc_lock := 0x93258%Z (only parsing).
Abbreviation s___malloc_context := 0x93260%Z (only parsing).
Abbreviation s___malloc_replaced := 0x93600%Z (only parsing).
Abbreviation s___stdin_used := 0x93608%Z (only parsing).
Abbreviation s_ofl_lock := 0x93610%Z (only parsing).
Abbreviation s_builtin_tls := 0x72e98%Z (only parsing).
Abbreviation s_builtin_tls_p24 := 0x72ebc%Z (only parsing).
Abbreviation s_builtin_tls_p28 := 0x72ec0%Z (only parsing).
Abbreviation s_builtin_tls_p78 := 0x72f10%Z (only parsing).
Abbreviation s_builtin_tls_pc8 := 0x72f60%Z (only parsing).
Abbreviation s_builtin_tls_pd8 := 0x72f70%Z (only parsing).
Abbreviation s___thread_list_lock := 0x92f68%Z (only parsing).
Abbreviation s_main_tls := 0x92f70%Z (only parsing).
Abbreviation s_ofl_head := 0x93618%Z (only parsing).
Module Sec.
Abbreviation s_rodata := 0x10298%Z (only parsing).
Abbreviation s_rodata_p21a4 := 0x1243c%Z (only parsing).
Abbreviation s_text := 0x14780%Z (only parsing).
Abbreviation s_got := 0x21b68%Z (only parsing).
Abbreviation s_data := 0x22c00%Z (only parsing).
Abbreviation s_bss := 0x22e10%Z (only parsing).
Abbreviation s_bss_p10060 := 0x32e70%Z (only parsing).
Abbreviation s_bss_p70818 := 0x93628%Z (only parsing).
Abbreviation s_bss_p70820 := 0x93630%Z (only parsing).
Abbreviation e_bss := 0x93a30%Z (only parsing).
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
Abbreviation s__ZL6buffer := 0x34170%Z (only parsing).
Abbreviation s_zcalloc := 0x17d5c%Z (only parsing).
Abbreviation s_zcfree := 0x17d6c%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p28 := 0x14dc0%Z (only parsing).
Abbreviation s_uncompress_p34 := 0x14fa0%Z (only parsing).
Abbreviation s_inflateInit__p6c := 0x151b0%Z (only parsing).
Abbreviation s_updatewindow_p6c := 0x17b58%Z (only parsing).
Abbreviation s_updatewindow_p70 := 0x17b5c%Z (only parsing).
Abbreviation s_inflateEnd_p74 := 0x17d24%Z (only parsing).
Abbreviation s_inflateEnd_p78 := 0x17d28%Z (only parsing).
Abbreviation s_inflateEnd_p8c := 0x17d3c%Z (only parsing).
Abbreviation s_inflateEnd_p90 := 0x17d40%Z (only parsing).
Abbreviation s_crc_table := 0x10fe0%Z (only parsing).
Abbreviation s_gp := 0x10800%Z (only parsing).
Abbreviation s_crc_braid_table := 0x113e0%Z (only parsing).
Abbreviation s___malloc_size_classes := 0x1245c%Z (only parsing).
Abbreviation s_small_cnt_tab := 0x124bc%Z (only parsing).
Abbreviation s_med_cnt_tab := 0x124d7%Z (only parsing).
Abbreviation s_states := 0x12624%Z (only parsing).
Abbreviation s_xdigits := 0x127f4%Z (only parsing).
Abbreviation s___EH_FRAME_LIST_END__ := 0x131f8%Z (only parsing).
Abbreviation s__start_c := 0x147c8%Z (only parsing).
Abbreviation s___do_init := 0x147f4%Z (only parsing).
Abbreviation s___do_fini := 0x14868%Z (only parsing).
Abbreviation s_main := 0x148f8%Z (only parsing).
Abbreviation s_target_alloc_init := 0x14bbc%Z (only parsing).
Abbreviation s_target_alloc_count := 0x14bc0%Z (only parsing).
Abbreviation s_target_run := 0x14bc8%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x14d20%Z (only parsing).
Abbreviation s_emit_printf := 0x14d50%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x14d98%Z (only parsing).
Abbreviation s_crc32_z := 0x18be8%Z (only parsing).
Abbreviation s_crc32 := 0x19364%Z (only parsing).
Abbreviation s_adler32_z := 0x17d74%Z (only parsing).
Abbreviation s_adler32 := 0x182a4%Z (only parsing).
Abbreviation s__init := 0x19bc4%Z (only parsing).
Abbreviation s___init_libc := 0x19bc8%Z (only parsing).
Abbreviation s___libc_start_init := 0x19df4%Z (only parsing).
Abbreviation s___libc_start_main := 0x19e40%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0x19ea0%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0x19ee4%Z (only parsing).
Abbreviation s_static_init_tls := 0x19ee8%Z (only parsing).
Abbreviation s__Exit := 0x1a3f0%Z (only parsing).
Abbreviation s___funcs_on_exit := 0x1a198%Z (only parsing).
Abbreviation s___cxa_finalize := 0x1a260%Z (only parsing).
Abbreviation s_atexit := 0x1a264%Z (only parsing).
Abbreviation s_call := 0x1a328%Z (only parsing).
Abbreviation s__fini := 0x1a32c%Z (only parsing).
Abbreviation s___libc_exit_fini := 0x1a330%Z (only parsing).
Abbreviation s_exit := 0x1a37c%Z (only parsing).
Abbreviation s_open := 0x1a40c%Z (only parsing).
Abbreviation s___init_ssp := 0x1a4f0%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0x1a550%Z (only parsing).
Abbreviation s___syscall_ret := 0x1a558%Z (only parsing).
Abbreviation s____errno_location := 0x1a590%Z (only parsing).
Abbreviation s_free := 0x1a59c%Z (only parsing).
Abbreviation s___libc_calloc := 0x1a5a0%Z (only parsing).
Abbreviation s___libc_malloc := 0x1a6d8%Z (only parsing).
Abbreviation s_malloc := 0x1a6dc%Z (only parsing).
Abbreviation s___libc_free := 0x1a6e0%Z (only parsing).
Abbreviation s_get_meta := 0x1a8ac%Z (only parsing).
Abbreviation s_nontrivial_free := 0x1a9bc%Z (only parsing).
Abbreviation s___malloc_alloc_meta := 0x1ad94%Z (only parsing).
Abbreviation s___malloc_alloc_meta_pb4 := 0x1ae48%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p108 := 0x1ae9c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p12c := 0x1aec0%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p168 := 0x1aefc%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p18c := 0x1af20%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1b8 := 0x1af4c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1e4 := 0x1af78%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p218 := 0x1afac%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2a8 := 0x1b03c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2b8 := 0x1b04c%Z (only parsing).
Abbreviation s___libc_malloc_impl := 0x1b06c%Z (only parsing).
Abbreviation s_alloc_slot := 0x1b3dc%Z (only parsing).
Abbreviation s_alloc_slot_pc8 := 0x1b4a4%Z (only parsing).
Abbreviation s_alloc_slot_pf4 := 0x1b4d0%Z (only parsing).
Abbreviation s_alloc_slot_p11c := 0x1b4f8%Z (only parsing).
Abbreviation s_alloc_slot_p128 := 0x1b504%Z (only parsing).
Abbreviation s_alloc_slot_p1a0 := 0x1b57c%Z (only parsing).
Abbreviation s_alloc_slot_p1e0 := 0x1b5bc%Z (only parsing).
Abbreviation s_alloc_slot_p1f8 := 0x1b5d4%Z (only parsing).
Abbreviation s_alloc_slot_p204 := 0x1b5e0%Z (only parsing).
Abbreviation s_alloc_slot_p2cc := 0x1b6a8%Z (only parsing).
Abbreviation s_alloc_slot_p310 := 0x1b6ec%Z (only parsing).
Abbreviation s_alloc_slot_p3e0 := 0x1b7bc%Z (only parsing).
Abbreviation s_alloc_slot_p3e4 := 0x1b7c0%Z (only parsing).
Abbreviation s_alloc_slot_p458 := 0x1b834%Z (only parsing).
Abbreviation s_alloc_slot_p6b0 := 0x1ba8c%Z (only parsing).
Abbreviation s_enframe := 0x1bc80%Z (only parsing).
Abbreviation s___malloc_allzerop := 0x1bdd0%Z (only parsing).
Abbreviation s___vm_wait := 0x1bf48%Z (only parsing).
Abbreviation s___mmap := 0x1bf4c%Z (only parsing).
Abbreviation s___mprotect := 0x1c038%Z (only parsing).
Abbreviation s___munmap := 0x1c080%Z (only parsing).
Abbreviation s_fflush_unlocked := 0x1c0c8%Z (only parsing).
Abbreviation s___lockfile := 0x1c238%Z (only parsing).
Abbreviation s___unlockfile := 0x1c334%Z (only parsing).
Abbreviation s_fprintf := 0x1c394%Z (only parsing).
Abbreviation s___fwritex := 0x1c3f8%Z (only parsing).
Abbreviation s_fwrite_unlocked := 0x1c530%Z (only parsing).
Abbreviation s___towrite := 0x1c5e8%Z (only parsing).
Abbreviation s___stdio_exit := 0x1c63c%Z (only parsing).
Abbreviation s___ofl_lock := 0x1c7e0%Z (only parsing).
Abbreviation s___aio_close := 0x1c81c%Z (only parsing).
Abbreviation s___stdio_close := 0x1c820%Z (only parsing).
Abbreviation s___stdio_write := 0x1c84c%Z (only parsing).
Abbreviation s___stdio_seek := 0x1c9dc%Z (only parsing).
Abbreviation s___stdout_write := 0x1c9e4%Z (only parsing).
Abbreviation s_vfprintf := 0x1ca84%Z (only parsing).
Abbreviation s_printf_core := 0x1cc34%Z (only parsing).
Abbreviation s_pop_arg := 0x1da64%Z (only parsing).
Abbreviation s_pad := 0x1db98%Z (only parsing).
Abbreviation s_fmt_fp := 0x1dc6c%Z (only parsing).
Abbreviation s_strerror := 0x1f334%Z (only parsing).
Abbreviation s_wctomb := 0x1f378%Z (only parsing).
Abbreviation s___extenddftf2 := 0x1f4c8%Z (only parsing).
Abbreviation s___signbitl := 0x1f658%Z (only parsing).
Abbreviation s___fpclassifyl := 0x1f660%Z (only parsing).
Abbreviation s_frexpl := 0x1f6a4%Z (only parsing).
Abbreviation s___cmptf2 := 0x1f77c%Z (only parsing).
Abbreviation s___multf3 := 0x1f844%Z (only parsing).
Abbreviation s___floatsitf := 0x1ff44%Z (only parsing).
Abbreviation s_scalbn := 0x2004c%Z (only parsing).
Abbreviation s___subtf3 := 0x200e4%Z (only parsing).
Abbreviation s___addtf3 := 0x200f4%Z (only parsing).
Abbreviation s___fixunstfsi := 0x208fc%Z (only parsing).
Abbreviation s___floatunsitf := 0x20990%Z (only parsing).
Abbreviation s___fixtfsi := 0x20a7c%Z (only parsing).
Abbreviation s___divtf3 := 0x20b24%Z (only parsing).
Abbreviation s_vprintf := 0x21428%Z (only parsing).
Abbreviation s_memcpy := 0x21444%Z (only parsing).
Abbreviation s_memset := 0x21848%Z (only parsing).
Abbreviation s_strnlen := 0x21940%Z (only parsing).
Abbreviation s_memchr := 0x21984%Z (only parsing).
Abbreviation s___lock := 0x21a50%Z (only parsing).
Abbreviation s___unlock := 0x21cd8%Z (only parsing).
Abbreviation s___syscall_cp_c := 0x21d4c%Z (only parsing).
Abbreviation s___syscall_cp := 0x21d70%Z (only parsing).
Abbreviation s__exit := 0x21d80%Z (only parsing).
Abbreviation s_close := 0x21d8c%Z (only parsing).
Abbreviation s___lseek := 0x21de0%Z (only parsing).
Abbreviation s_read := 0x21dec%Z (only parsing).
Abbreviation s___init := 0x22e20%Z (only parsing).
Abbreviation s___fini := 0x22e28%Z (only parsing).
Abbreviation s_stderr := 0x22e30%Z (only parsing).
Abbreviation s___dso_handle := 0x23ed8%Z (only parsing).
Abbreviation s_oft_argc := 0x23ee8%Z (only parsing).
Abbreviation s___stderr_used := 0x23fe8%Z (only parsing).
Abbreviation s___stdout_FILE := 0x23ff0%Z (only parsing).
Abbreviation s___stdout_used := 0x240d8%Z (only parsing).
Abbreviation s___do_init___initialized := 0x240f0%Z (only parsing).
Abbreviation s___do_fini___finalized := 0x24138%Z (only parsing).
Abbreviation s_read_stage := 0x24139%Z (only parsing).
Abbreviation s_target_run_initialized := 0x34140%Z (only parsing).
Abbreviation s_oft_in_callback := 0x34144%Z (only parsing).
Abbreviation s____environ := 0x74170%Z (only parsing).
Abbreviation s_finished_atexit := 0x94280%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x944a0%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x944a8%Z (only parsing).
Abbreviation s___sysinfo := 0x944b0%Z (only parsing).
Abbreviation s___progname := 0x944b8%Z (only parsing).
Abbreviation s___progname_full := 0x944c0%Z (only parsing).
Abbreviation s___libc := 0x944c8%Z (only parsing).
Abbreviation s___libc_p1 := 0x944c9%Z (only parsing).
Abbreviation s___libc_p2 := 0x944ca%Z (only parsing).
Abbreviation s___libc_p3 := 0x944cb%Z (only parsing).
Abbreviation s___libc_p4 := 0x944cc%Z (only parsing).
Abbreviation s___libc_p5 := 0x944cd%Z (only parsing).
Abbreviation s___libc_p6 := 0x944ce%Z (only parsing).
Abbreviation s___libc_p7 := 0x944cf%Z (only parsing).
Abbreviation s___libc_p8 := 0x944d0%Z (only parsing).
Abbreviation s___libc_p30 := 0x944f8%Z (only parsing).
Abbreviation s___libc_p38 := 0x94500%Z (only parsing).
Abbreviation s___hwcap := 0x94530%Z (only parsing).
Abbreviation s___malloc_lock := 0x94538%Z (only parsing).
Abbreviation s___malloc_context := 0x94540%Z (only parsing).
Abbreviation s___malloc_replaced := 0x948e0%Z (only parsing).
Abbreviation s___stdin_used := 0x948e8%Z (only parsing).
Abbreviation s_ofl_lock := 0x948f0%Z (only parsing).
Abbreviation s_ofl_head := 0x948f8%Z (only parsing).
Module Sec.
Abbreviation s_bss_p10060 := 0x34150%Z (only parsing).
Abbreviation s_rodata := 0x10298%Z (only parsing).
Abbreviation s_rodata_p21a4 := 0x1243c%Z (only parsing).
Abbreviation s_text := 0x147ac%Z (only parsing).
Abbreviation s_got := 0x22e40%Z (only parsing).
Abbreviation s_data := 0x23ed8%Z (only parsing).
Abbreviation s_data_p28 := 0x23f00%Z (only parsing).
Abbreviation s_data_p208 := 0x240e0%Z (only parsing).
Abbreviation s_bss := 0x240f0%Z (only parsing).
Abbreviation s_bss_p1 := 0x240f1%Z (only parsing).
Abbreviation s_bss_p70818 := 0x94908%Z (only parsing).
Abbreviation s_bss_p70820 := 0x94910%Z (only parsing).
Abbreviation e_bss := 0x94d10%Z (only parsing).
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
Abbreviation s__ZL6buffer := 0x60acc0%Z (only parsing).
Abbreviation s_crc_table := 0x22da0%Z (only parsing).
Abbreviation s_crc_braid_table := 0x232a0%Z (only parsing).
Abbreviation s_states := 0x28228%Z (only parsing).
Abbreviation s_xdigits := 0x283f8%Z (only parsing).
Abbreviation s___do_fini := 0x3bfa8%Z (only parsing).
Abbreviation s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE := 0x3cdf4%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE :=
  0x3ce1c%Z (only parsing).
Abbreviation s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE := 0x3d0d4%Z (only parsing).
Abbreviation s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_p2c := 0x3d100%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb :=
  0x3d130%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_p2a0 :=
  0x3d3d0%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_ :=
  0x3edfc%Z (only parsing).
Abbreviation s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ :=
  0x3efa0%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ :=
  0x3f184%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_
  := 0x3f308%Z (only parsing).
Abbreviation s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE := 0x3f440%Z (only parsing).
Abbreviation
  s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv
  := 0x3f6c4%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv
  := 0x3f844%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv
  := 0x3fa0c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  := 0x400a4%Z (only parsing).
Abbreviation s__ZN11__sanitizer29SealedHangOnAllocationFailureEv_p24 := 0x40210%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE :=
  0x4137c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  := 0x414f4%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_p1a4
  := 0x41698%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm :=
  0x416a4%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p154 :=
  0x417f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p190 :=
  0x41834%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
  := 0x41888%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_p2b0
  := 0x41b38%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  := 0x41b60%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  := 0x41fd8%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  := 0x420d8%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  := 0x423e0%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_p1bc
  := 0x4259c%Z (only parsing).
Abbreviation s__ZN6__asanL10RZSize2LogEj := 0x42750%Z (only parsing).
Abbreviation s__ZN6__asan18AddressDescriptionC1Emmb := 0x44ae8%Z (only parsing).
Abbreviation s__ZN6__asan12ErrorGenericC1Ejmmmmbm := 0x46bb4%Z (only parsing).
Abbreviation s__ZN6__asan9FakeStack14HandleNoReturnEv := 0x48614%Z (only parsing).
Abbreviation s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc := 0x49fc8%Z (only parsing).
Abbreviation s___asan_register_globals := 0x4a2fc%Z (only parsing).
Abbreviation s___asan_register_globals_pd0 := 0x4a3cc%Z (only parsing).
Abbreviation s___asan_unregister_globals := 0x4b118%Z (only parsing).
Abbreviation s___asan_register_elf_globals_p38 := 0x4b71c%Z (only parsing).
Abbreviation s___asan_unregister_elf_globals := 0x4b750%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm
  := 0x4c3b0%Z (only parsing).
Abbreviation s__ZN11__sanitizer19RoundUpToPowerOfTwoEm := 0x4cb24%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3_
  := 0x4cdc0%Z (only parsing).
Abbreviation s___interceptor_trampoline_strnlen := 0x4d7ac%Z (only parsing).
Abbreviation s___interceptor_trampoline_memchr := 0x4d7c0%Z (only parsing).
Abbreviation s___interceptor_trampoline_frexpl := 0x4d7c4%Z (only parsing).
Abbreviation s___interceptor_trampoline_read := 0x4d7c8%Z (only parsing).
Abbreviation s___interceptor_trampoline_fwrite := 0x4d7cc%Z (only parsing).
Abbreviation s___interceptor_trampoline_vprintf := 0x4d7d8%Z (only parsing).
Abbreviation s___interceptor_trampoline_vfprintf := 0x4d7dc%Z (only parsing).
Abbreviation s___interceptor_trampoline_fprintf := 0x4d7e4%Z (only parsing).
Abbreviation s___interceptor_trampoline_wctomb := 0x4d7f4%Z (only parsing).
Abbreviation s___interceptor_trampoline_strerror := 0x4d7f8%Z (only parsing).
Abbreviation s___interceptor_trampoline__exit := 0x4d7fc%Z (only parsing).
Abbreviation s___interceptor_trampoline_fflush := 0x4d808%Z (only parsing).
Abbreviation s____interceptor_strnlen := 0x4dad0%Z (only parsing).
Abbreviation s____interceptor_memchr := 0x4ef88%Z (only parsing).
Abbreviation s____interceptor_read := 0x4f4d0%Z (only parsing).
Abbreviation s____interceptor_fwrite := 0x4f740%Z (only parsing).
Abbreviation s____interceptor_vprintf := 0x50098%Z (only parsing).
Abbreviation s__ZL13printf_commonPvPKcS_ := 0x50134%Z (only parsing).
Abbreviation s____interceptor_vfprintf := 0x50bfc%Z (only parsing).
Abbreviation s____interceptor_fprintf := 0x50fc8%Z (only parsing).
Abbreviation s__ZL21format_get_value_sizecPKcb := 0x53358%Z (only parsing).
Abbreviation s___interceptor_trampoline_memset := 0x5ced0%Z (only parsing).
Abbreviation s___interceptor_trampoline_memcpy := 0x5ced8%Z (only parsing).
Abbreviation s____interceptor_memset := 0x5d5b8%Z (only parsing).
Abbreviation s____interceptor_memcpy := 0x5dd68%Z (only parsing).
Abbreviation s___interceptor_trampoline_free := 0x5e6ec%Z (only parsing).
Abbreviation s___interceptor_trampoline_malloc := 0x5e6f0%Z (only parsing).
Abbreviation s____interceptor_free := 0x5e6fc%Z (only parsing).
Abbreviation s____interceptor_free_p138 := 0x5e834%Z (only parsing).
Abbreviation s____interceptor_free_p1a8 := 0x5e8a4%Z (only parsing).
Abbreviation s____interceptor_malloc := 0x5e8cc%Z (only parsing).
Abbreviation s____interceptor_malloc_pc8 := 0x5e994%Z (only parsing).
Abbreviation s____interceptor_malloc_p134 := 0x5ea00%Z (only parsing).
Abbreviation s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm := 0x5ea28%Z (only parsing).
Abbreviation s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm :=
  0x5ef70%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv
  := 0x5f070%Z (only parsing).
Abbreviation s__ZN6__asan15CanPoisonMemoryEv := 0x5f9fc%Z (only parsing).
Abbreviation s__ZN6__asan12PoisonShadowEmmh := 0x5fa10%Z (only parsing).
Abbreviation s___asan_region_is_poisoned := 0x60398%Z (only parsing).
Abbreviation s__ZN6__asan22PlatformUnpoisonStacksEv := 0x60a0c%Z (only parsing).
Abbreviation s__ZN6__asan10AsanTSDGetEv := 0x60b78%Z (only parsing).
Abbreviation s__ZN6__asan19ScopedInErrorReportD2Ev := 0x61814%Z (only parsing).
Abbreviation s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE := 0x61d68%Z (only parsing).
Abbreviation s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE :=
  0x61ff8%Z (only parsing).
Abbreviation s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE := 0x62274%Z (only parsing).
Abbreviation s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_ :=
  0x624e0%Z (only parsing).
Abbreviation s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE :=
  0x62c1c%Z (only parsing).
Abbreviation s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE := 0x62e78%Z (only parsing).
Abbreviation s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE := 0x630b0%Z (only parsing).
Abbreviation s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE :=
  0x632f8%Z (only parsing).
Abbreviation s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE :=
  0x635cc%Z (only parsing).
Abbreviation s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j := 0x63840%Z (only parsing).
Abbreviation s__ZN6__asan18ReportGenericErrorEmmmmbmjb := 0x63b24%Z (only parsing).
Abbreviation s__ZN6__asan10AsanInitedEv := 0x64b6c%Z (only parsing).
Abbreviation s___asan_report_load1 := 0x64b84%Z (only parsing).
Abbreviation s___asan_report_load4 := 0x64cc4%Z (only parsing).
Abbreviation s__ZN6__asan15AsanInitFromRtlEv := 0x65738%Z (only parsing).
Abbreviation s__ZN6__asanL16AsanInitInternalEv := 0x657c8%Z (only parsing).
Abbreviation s__ZN6__asan18TryAsanInitFromRtlEv := 0x65a7c%Z (only parsing).
Abbreviation s___asan_handle_no_return := 0x65b80%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1b0 := 0x664bc%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1c4 := 0x664d0%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1d8 := 0x664e4%Z (only parsing).
Abbreviation s__ZN6__asan20GetMallocContextSizeEv := 0x66804%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj := 0x66814%Z (only parsing).
Abbreviation s__ZN6__asan21GetCurrentThreadStatsEv := 0x67448%Z (only parsing).
Abbreviation s__ZN6__asan23IsInterceptorSuppressedEPKc := 0x677c0%Z (only parsing).
Abbreviation s__ZN6__asan31HaveStackTraceBasedSuppressionsEv := 0x67828%Z (only parsing).
Abbreviation s__ZN6__asan24IsODRViolationSuppressedEPKc := 0x678a0%Z (only parsing).
Abbreviation s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE := 0x67a54%Z (only parsing).
Abbreviation s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE := 0x67b30%Z (only parsing).
Abbreviation s__ZN6__asan18asanThreadRegistryEv := 0x67cf4%Z (only parsing).
Abbreviation s__ZN6__asan16GetCurrentThreadEv := 0x6827c%Z (only parsing).
Abbreviation s__ZN6__asan10AsanThread9stack_topEv := 0x68440%Z (only parsing).
Abbreviation s__ZN6__asan10AsanThread12stack_bottomEv := 0x68498%Z (only parsing).
Abbreviation s__ZN6__asan22GetCurrentTidOrInvalidEv := 0x68c20%Z (only parsing).
Abbreviation s__ZN11__sanitizer18internal_allocatorEv := 0x6a2f8%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm :=
  0x6a450%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE :=
  0x6a574%Z (only parsing).
Abbreviation s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv := 0x6a63c%Z (only parsing).
Abbreviation s__ZN11__sanitizer17LowLevelAllocator8AllocateEm := 0x6a648%Z (only parsing).
Abbreviation s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv := 0x6a7fc%Z (only parsing).
Abbreviation s__ZN11__sanitizer22AllocatorMayReturnNullEv := 0x6a80c%Z (only parsing).
Abbreviation s__ZN11__sanitizer18IsRssLimitExceededEv := 0x6a834%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv
  := 0x6bb18%Z (only parsing).
Abbreviation s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib := 0x6be44%Z (only parsing).
Abbreviation s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib_p30 := 0x6be74%Z (only parsing).
Abbreviation s__ZN11__sanitizer17IncreaseTotalMmapEm := 0x6c4dc%Z (only parsing).
Abbreviation s__ZN11__sanitizer14RunMallocHooksEPvm := 0x6ca50%Z (only parsing).
Abbreviation s___sanitizer_malloc_hook := 0x6cb08%Z (only parsing).
Abbreviation s__ZN11__sanitizer12RunFreeHooksEPv := 0x6cb0c%Z (only parsing).
Abbreviation s___sanitizer_ignore_free_hook := 0x6cbb8%Z (only parsing).
Abbreviation s___sanitizer_free_hook := 0x6cbc0%Z (only parsing).
Abbreviation s__ZN11__sanitizer8RawWriteEPKc := 0x6ccac%Z (only parsing).
Abbreviation s__ZN11__sanitizer14internal_atollEPKc := 0x6fadc%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_memchrEPKvim := 0x6fd24%Z (only parsing).
Abbreviation s___sanitizer_internal_memcpy := 0x6fd7c%Z (only parsing).
Abbreviation s___sanitizer_internal_memset := 0x6fdf8%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_strchrEPKci := 0x6feac%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_strlenEPKc := 0x6ff4c%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strlcatEPcPKcm := 0x70080%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strnlenEPKcm := 0x701b0%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strncpyEPcPKcm := 0x70224%Z (only parsing).
Abbreviation s__ZN11__sanitizer11mem_is_zeroEPKcm := 0x70328%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_iserrorEmPi := 0x705d8%Z (only parsing).
Abbreviation s__ZN11__sanitizer13internal_mmapEPvmiiiy := 0x705f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer20internal_sched_yieldEv := 0x70758%Z (only parsing).
Abbreviation s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34 := 0x71440%Z (only parsing).
Abbreviation s__ZN11__sanitizer11GetPageSizeEv := 0x71524%Z (only parsing).
Abbreviation s__ZN11__sanitizer19GetHandleSignalModeEi := 0x71840%Z (only parsing).
Abbreviation s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv := 0x71b74%Z (only parsing).
Abbreviation s__ZN11__sanitizer9Semaphore4WaitEv := 0x71c34%Z (only parsing).
Abbreviation s__ZN11__sanitizer9Semaphore4PostEj := 0x71c84%Z (only parsing).
Abbreviation s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc := 0x71ec4%Z (only parsing).
Abbreviation s__ZN11__sanitizerL13MmapFixedImplEmmbPKc := 0x72310%Z (only parsing).
Abbreviation s__ZN11__sanitizer10ReportFile5WriteEPKcm := 0x7287c%Z (only parsing).
Abbreviation s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi := 0x729a4%Z (only parsing).
Abbreviation s__ZN11__sanitizer6PrintfEPKcz := 0x73178%Z (only parsing).
Abbreviation s__ZN11__sanitizer6ReportEPKcz := 0x73220%Z (only parsing).
Abbreviation s__ZN11__sanitizer17internal_snprintfEPcmPKcz := 0x7326c%Z (only parsing).
Abbreviation s__ZN11__sanitizer3DieEv := 0x77a34%Z (only parsing).
Abbreviation s__ZN11__sanitizer11CheckFailedEPKciS1_yy := 0x77b00%Z (only parsing).
Abbreviation s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb := 0x78308%Z (only parsing).
Abbreviation s__ZN11__sanitizer16SetErrnoToENOMEMEv := 0x786d8%Z (only parsing).
Abbreviation s__ZN11__sanitizer18internal_sigactionEiPKvPv := 0x786f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_ := 0x78de8%Z (only parsing).
Abbreviation s__ZN11__sanitizer17MonotonicNanoTimeEv := 0x792d0%Z (only parsing).
Abbreviation s__ZN11__sanitizer5AbortEv := 0x79b5c%Z (only parsing).
Abbreviation s__ZN11__sanitizer18MmapFixedNoReserveEmmPKc_pc4 := 0x7a37c%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_pc4 := 0x7a50c%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc := 0x7a548%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc := 0x7a694%Z (only parsing).
Abbreviation s___sanitizer_cov_dump := 0x7bee0%Z (only parsing).
Abbreviation s___sanitizer_dump_coverage := 0x7bf10%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm := 0x7c344%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackStore5AllocEmPmS1_ := 0x7c468%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy := 0x7e658%Z (only parsing).
Abbreviation s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv := 0x7e6b4%Z (only parsing).
Abbreviation s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE := 0x7e940%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb :=
  0x7e960%Z (only parsing).
Abbreviation s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy :=
  0x7f020%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE :=
  0x7f0d4%Z (only parsing).
Abbreviation s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm
  := 0x7f164%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackTrace12GetCurrentPcEv := 0x7f2c4%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj := 0x7f2cc%Z (only parsing).
Abbreviation s__ZNK11__sanitizer10StackTrace5PrintEv := 0x7f86c%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb := 0x7f928%Z (only parsing).
Abbreviation s__ZN11__sanitizer21ScopedErrorReportLock4LockEv := 0x85368%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj := 0x85c90%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj := 0x85e24%Z (only parsing).
Abbreviation s___lsan_register_root_region := 0x88ac4%Z (only parsing).
Abbreviation s___lsan_unregister_root_region := 0x88df4%Z (only parsing).
Abbreviation s__ZN6__lsan20DisabledInThisThreadEv := 0x8be40%Z (only parsing).
Abbreviation s_main := 0x8c480%Z (only parsing).
Abbreviation s_target_alloc_init := 0x8c744%Z (only parsing).
Abbreviation s_target_alloc_count := 0x8c748%Z (only parsing).
Abbreviation s_target_run := 0x8c750%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x8c8a8%Z (only parsing).
Abbreviation s_emit_printf := 0x8c8d8%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x8c920%Z (only parsing).
Abbreviation s_asan_module_dtor := 0x8caf8%Z (only parsing).
Abbreviation s_crc32_z := 0x93d3c%Z (only parsing).
Abbreviation s_crc32 := 0x94ebc%Z (only parsing).
Abbreviation s_adler32_z := 0x94ec8%Z (only parsing).
Abbreviation s_adler32 := 0x95890%Z (only parsing).
Abbreviation s___extenddftf2 := 0xbb958%Z (only parsing).
Abbreviation s___init_libc_p38 := 0xbbd4c%Z (only parsing).
Abbreviation s___init_libc_p44 := 0xbbd58%Z (only parsing).
Abbreviation s___init_libc_pfc := 0xbbe10%Z (only parsing).
Abbreviation s___init_libc_p108 := 0xbbe1c%Z (only parsing).
Abbreviation s___libc_start_init := 0xbbf40%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0xbbfec%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0xbc030%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0xbc41c%Z (only parsing).
Abbreviation s____errno_location := 0xbc424%Z (only parsing).
Abbreviation s_abort := 0xbc46c%Z (only parsing).
Abbreviation s__Exit := 0xbc500%Z (only parsing).
Abbreviation s___assert_fail := 0xbc51c%Z (only parsing).
Abbreviation s___funcs_on_exit := 0xbc54c%Z (only parsing).
Abbreviation s___cxa_finalize := 0xbc614%Z (only parsing).
Abbreviation s_atexit := 0xbc618%Z (only parsing).
Abbreviation s_call := 0xbc6dc%Z (only parsing).
Abbreviation s___libc_exit_fini := 0xbc6e4%Z (only parsing).
Abbreviation s_exit := 0xbc730%Z (only parsing).
Abbreviation s_open := 0xbc9a4%Z (only parsing).
Abbreviation s___syscall_ret := 0xbca88%Z (only parsing).
Abbreviation s___libc_calloc := 0xbd22c%Z (only parsing).
Abbreviation s___libc_malloc := 0xbd364%Z (only parsing).
Abbreviation s___malloc_allzerop := 0xbea58%Z (only parsing).
Abbreviation s___cmptf2 := 0xbeca8%Z (only parsing).
Abbreviation s___multf3 := 0xbed70%Z (only parsing).
Abbreviation s___fpclassifyl := 0xbf470%Z (only parsing).
Abbreviation s___addtf3 := 0xbf4b4%Z (only parsing).
Abbreviation s___subtf3 := 0xbfcbc%Z (only parsing).
Abbreviation s___floatsitf := 0xbfccc%Z (only parsing).
Abbreviation s___divtf3 := 0xbfdd4%Z (only parsing).
Abbreviation s_scalbn := 0xc06d8%Z (only parsing).
Abbreviation s___fixtfsi := 0xc0770%Z (only parsing).
Abbreviation s___aio_close := 0xc1af0%Z (only parsing).
Abbreviation s___stdio_close := 0xc1af4%Z (only parsing).
Abbreviation s___stdio_read := 0xc1b20%Z (only parsing).
Abbreviation s___stdio_seek := 0xc1c38%Z (only parsing).
Abbreviation s___stdio_write := 0xc1c40%Z (only parsing).
Abbreviation s___lockfile := 0xc1e34%Z (only parsing).
Abbreviation s___unlockfile := 0xc1f30%Z (only parsing).
Abbreviation s___stdio_exit := 0xc2220%Z (only parsing).
Abbreviation s___fwritex := 0xc2638%Z (only parsing).
Abbreviation s_fwrite := 0xc2770%Z (only parsing).
Abbreviation s___towrite := 0xc25e4%Z (only parsing).
Abbreviation s___ofl_lock := 0xc2828%Z (only parsing).
Abbreviation s___stdout_write := 0xc2864%Z (only parsing).
Abbreviation s_vfprintf := 0xc29a4%Z (only parsing).
Abbreviation s_printf_core := 0xc2b54%Z (only parsing).
Abbreviation s_pop_arg := 0xc3984%Z (only parsing).
Abbreviation s_pad := 0xc3ab8%Z (only parsing).
Abbreviation s_fmt_fp := 0xc3b8c%Z (only parsing).
Abbreviation s___signbitl := 0xc5254%Z (only parsing).
Abbreviation s___fixunstfsi := 0xc525c%Z (only parsing).
Abbreviation s___floatunsitf := 0xc52f0%Z (only parsing).
Abbreviation s_vprintf := 0xc5ab4%Z (only parsing).
Abbreviation s_memchr := 0xc606c%Z (only parsing).
Abbreviation s_memcpy := 0xc6168%Z (only parsing).
Abbreviation s_memcpy_p18 := 0xc6180%Z (only parsing).
Abbreviation s_memcpy_p48 := 0xc61b0%Z (only parsing).
Abbreviation s_memcpy_p50 := 0xc61b8%Z (only parsing).
Abbreviation s_memcpy_p58 := 0xc61c0%Z (only parsing).
Abbreviation s_memcpy_p60 := 0xc61c8%Z (only parsing).
Abbreviation s_memcpy_p68 := 0xc61d0%Z (only parsing).
Abbreviation s_memcpy_p74 := 0xc61dc%Z (only parsing).
Abbreviation s_memcpy_pa4 := 0xc620c%Z (only parsing).
Abbreviation s_memcpy_p104 := 0xc626c%Z (only parsing).
Abbreviation s_memcpy_p120 := 0xc6288%Z (only parsing).
Abbreviation s_memcpy_p12c := 0xc6294%Z (only parsing).
Abbreviation s_memcpy_p15c := 0xc62c4%Z (only parsing).
Abbreviation s_memcpy_p17c := 0xc62e4%Z (only parsing).
Abbreviation s_memcpy_p1ac := 0xc6314%Z (only parsing).
Abbreviation s_memcpy_p20c := 0xc6374%Z (only parsing).
Abbreviation s_memcpy_p240 := 0xc63a8%Z (only parsing).
Abbreviation s_memcpy_p2a0 := 0xc6408%Z (only parsing).
Abbreviation s_memcpy_p2ac := 0xc6414%Z (only parsing).
Abbreviation s_memcpy_p338 := 0xc64a0%Z (only parsing).
Abbreviation s_memcpy_p340 := 0xc64a8%Z (only parsing).
Abbreviation s_memcpy_p38c := 0xc64f4%Z (only parsing).
Abbreviation s_memcpy_p394 := 0xc64fc%Z (only parsing).
Abbreviation s_memcpy_p3c0 := 0xc6528%Z (only parsing).
Abbreviation s_memcpy_p3f8 := 0xc6560%Z (only parsing).
Abbreviation s_memset := 0xc656c%Z (only parsing).
Abbreviation s_strnlen := 0xc69f4%Z (only parsing).
Abbreviation s___lock := 0xc6a38%Z (only parsing).
Abbreviation s___unlock := 0xc6cc0%Z (only parsing).
Abbreviation s___syscall_cp_c := 0xc6d34%Z (only parsing).
Abbreviation s___syscall_cp := 0xc6d58%Z (only parsing).
Abbreviation s___pthread_getspecific := 0xc7e10%Z (only parsing).
Abbreviation s_close := 0xcb78c%Z (only parsing).
Abbreviation s___lseek := 0xcb838%Z (only parsing).
Abbreviation s_read := 0xcb86c%Z (only parsing).
Abbreviation s__ZL7preinit := 0xcca00%Z (only parsing).
Abbreviation s___dso_handle := 0xd1b70%Z (only parsing).
Abbreviation s__ZN14__interception11real_memchrE := 0xd1ba0%Z (only parsing).
Abbreviation s__ZN14__interception9real_readE := 0xd1bb0%Z (only parsing).
Abbreviation s__ZN14__interception11real_fwriteE := 0xd1bb8%Z (only parsing).
Abbreviation s__ZN14__interception12real_vprintfE := 0xd1bd0%Z (only parsing).
Abbreviation s__ZN14__interception13real_vfprintfE := 0xd1bd8%Z (only parsing).
Abbreviation s__ZN14__interception19real___tls_get_addrE := 0xd1c18%Z (only parsing).
Abbreviation s__ZN14__interception12real_strnlenE := 0xd1c90%Z (only parsing).
Abbreviation s__ZN14__interception11real_memcpyE := 0xd1ce0%Z (only parsing).
Abbreviation s__ZN14__interception11real_memsetE := 0xd1ce8%Z (only parsing).
Abbreviation s__ZN6__asanL17kSuppressionTypesE := 0xd1cf0%Z (only parsing).
Abbreviation s__ZN11__sanitizer22SecondaryAllocatorNameE := 0xd1d20%Z (only parsing).
Abbreviation s__ZN11__sanitizer11report_fileE := 0xd1d38%Z (only parsing).
Abbreviation s_oft_argc := 0xd43f8%Z (only parsing).
Abbreviation s___stderr_FILE := 0xd4458%Z (only parsing).
Abbreviation s___stderr_used := 0xd4540%Z (only parsing).
Abbreviation s___stdout_FILE := 0xd4548%Z (only parsing).
Abbreviation s___stdout_used := 0xd4630%Z (only parsing).
Abbreviation s___stdin_used := 0xd4720%Z (only parsing).
Abbreviation s____asan_globals_registered := 0xd4f80%Z (only parsing).
Abbreviation s___do_init___initialized := 0xd4f88%Z (only parsing).
Abbreviation s___do_fini___finalized := 0xd4fd0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE := 0xd4fd8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p20 := 0xd4ff8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p28 := 0xd5000%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p30 := 0xd5008%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p38 := 0xd5010%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p40 := 0xd5018%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p50 := 0xd5028%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p58 := 0xd5030%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p70 := 0xd5048%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p80 := 0xd5058%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p88 := 0xd5060%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_pa8 := 0xd5080%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2a8 := 0xd5280%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2a9 := 0xd5281%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2b0 := 0xd5288%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2c0 := 0xd5298%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2d8 := 0xd52b0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p318 := 0xd52f0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p370 := 0xd5348%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p378 := 0xd5350%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p398 := 0xd5370%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_pe20 := 0xd5df8%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE := 0xd5e38%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p2c := 0xd5e64%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p55 := 0xd5e8d%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p60 := 0xd5e98%Z (only parsing).
Abbreviation s_allow_after_dynamic_init := 0xd5eb0%Z (only parsing).
Abbreviation s__ZL11ioctl_table_p1908 := 0xd7840%Z (only parsing).
Abbreviation s__ZN6__asanL17can_poison_memoryE := 0xd7e9c%Z (only parsing).
Abbreviation s__ZN6__asanL14tsd_key_initedE := 0xd7ea0%Z (only parsing).
Abbreviation s__ZN6__asanL7tsd_keyE := 0xd7ea4%Z (only parsing).
Abbreviation s__ZN6__asanL20error_message_bufferE := 0xd7ea8%Z (only parsing).
Abbreviation s___asan_shadow_memory_dynamic_address := 0xd8638%Z (only parsing).
Abbreviation s___asan_option_detect_stack_use_after_return := 0xd8640%Z (only parsing).
Abbreviation s__ZN6__asanL11asan_initedE := 0xd9318%Z (only parsing).
Abbreviation s__ZN6__asan21replace_intrin_cachedE := 0xd9319%Z (only parsing).
Abbreviation s__ZN6__asan11kHighMemEndE := 0xd9320%Z (only parsing).
Abbreviation s__ZN6__asan10kMidMemBegE := 0xd9328%Z (only parsing).
Abbreviation s__ZN6__asan10kMidMemEndE := 0xd9330%Z (only parsing).
Abbreviation s__ZN6__asanL19malloc_context_sizeE := 0xd933c%Z (only parsing).
Abbreviation s__ZN6__asanL20unknown_thread_statsE := 0xd9368%Z (only parsing).
Abbreviation s__ZN11__sanitizerL26internal_alloc_placeholderE := 0xd9840%Z (only parsing).
Abbreviation s__ZN11__sanitizerL27internal_allocator_cache_muE := 0x15a880%Z (only parsing).
Abbreviation s__ZN11__sanitizerL23allocator_out_of_memoryE := 0x15a8a0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL18rss_limit_exceededE := 0x15a8a2%Z (only parsing).
Abbreviation s__ZN11__sanitizerL24internal_allocator_cacheE := 0x15a8a8%Z (only parsing).
Abbreviation s__ZN11__sanitizerL30internal_allocator_initializedE := 0x1680c8%Z (only parsing).
Abbreviation s__ZN11__sanitizer17sealed_init_frameE := 0x1680d0%Z (only parsing).
Abbreviation s__ZN11__sanitizer17current_verbosityE := 0x1680d8%Z (only parsing).
Abbreviation s__ZN11__sanitizer14PageSizeCachedE := 0x1680e0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL7MFHooksE := 0x16a100%Z (only parsing).
Abbreviation s__ZN11__sanitizerL7MFHooksE_p8 := 0x16a108%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE := 0x16a168%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p20 := 0x16a188%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p22 := 0x16a18a%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p50 := 0x16a1b8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p78 := 0x16a1e0%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p80 := 0x16a1e8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p89 := 0x16a1f1%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p90 := 0x16a1f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pd8 := 0x16a240%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pf0 := 0x16a258%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pf8 := 0x16a260%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p100 := 0x16a268%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p104 := 0x16a26c%Z (only parsing).
Abbreviation s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE := 0x16a4e0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL10stackStoreE := 0x1aa508%Z (only parsing).
Abbreviation s__ZN11__sanitizerL8theDepotE := 0x1ba518%Z (only parsing).
Abbreviation s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu := 0x5fa548%Z (only parsing).
Abbreviation s_read_stage := 0x5fac90%Z (only parsing).
Abbreviation s_target_run_initialized := 0x60ac90%Z (only parsing).
Abbreviation s_oft_in_callback := 0x60ac94%Z (only parsing).
Abbreviation s____environ := 0x65b728%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x67b838%Z (only parsing).
Abbreviation s___abort_lock := 0x67b840%Z (only parsing).
Abbreviation s_finished_atexit := 0x67b848%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x67ba68%Z (only parsing).
Abbreviation s___libc := 0x67ba88%Z (only parsing).
Abbreviation s___libc_p30 := 0x67bab8%Z (only parsing).
Abbreviation s___malloc_replaced := 0x67bea8%Z (only parsing).
Abbreviation s_ofl_lock := 0x67bee8%Z (only parsing).
Abbreviation s___pthread_tsd_main := 0x67cba0%Z (only parsing).
Abbreviation s___stdin_FILE := 0xd4638%Z (only parsing).
Abbreviation s_ofl_head := 0x67bef0%Z (only parsing).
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
Abbreviation s_rodata_p7512 := 0x177f2%Z (only parsing).
Abbreviation s_rodata_p7532 := 0x17812%Z (only parsing).
Abbreviation s_rodata_p7e58 := 0x18138%Z (only parsing).
Abbreviation s_rodata_p7e93 := 0x18173%Z (only parsing).
Abbreviation s_rodata_p8162 := 0x18442%Z (only parsing).
Abbreviation s_rodata_p8b55 := 0x18e35%Z (only parsing).
Abbreviation s_rodata_p9db3 := 0x1a093%Z (only parsing).
Abbreviation s_rodata_pa231 := 0x1a511%Z (only parsing).
Abbreviation s_rodata_pa3c4 := 0x1a6a4%Z (only parsing).
Abbreviation s_rodata_pa412 := 0x1a6f2%Z (only parsing).
Abbreviation s_rodata_pa430 := 0x1a710%Z (only parsing).
Abbreviation s_rodata_pab4e := 0x1ae2e%Z (only parsing).
Abbreviation s_rodata_pad13 := 0x1aff3%Z (only parsing).
Abbreviation s_rodata_pb317 := 0x1b5f7%Z (only parsing).
Abbreviation s_rodata_pb34d := 0x1b62d%Z (only parsing).
Abbreviation s_rodata_pb370 := 0x1b650%Z (only parsing).
Abbreviation s_rodata_pb70f := 0x1b9ef%Z (only parsing).
Abbreviation s_rodata_pbb4d := 0x1be2d%Z (only parsing).
Abbreviation s_rodata_pbfdc := 0x1c2bc%Z (only parsing).
Abbreviation s_rodata_pd09b := 0x1d37b%Z (only parsing).
Abbreviation s_rodata_pe26f := 0x1e54f%Z (only parsing).
Abbreviation s_rodata_pe444 := 0x1e724%Z (only parsing).
Abbreviation s_rodata_pe6de := 0x1e9be%Z (only parsing).
Abbreviation s_rodata_pe7b8 := 0x1ea98%Z (only parsing).
Abbreviation s_rodata_pe7cd := 0x1eaad%Z (only parsing).
Abbreviation s_rodata_p10e4a := 0x2112a%Z (only parsing).
Abbreviation s_rodata_p10e80 := 0x21160%Z (only parsing).
Abbreviation s_rodata_p10e96 := 0x21176%Z (only parsing).
Abbreviation s_rodata_p1169e := 0x2197e%Z (only parsing).
Abbreviation s_rodata_p11726 := 0x21a06%Z (only parsing).
Abbreviation s_rodata_p1185e := 0x21b3e%Z (only parsing).
Abbreviation s_text := 0x3beec%Z (only parsing).
Abbreviation s_text_p24020 := 0x5ff0c%Z (only parsing).
Abbreviation s_fini_array := 0xcc9f0%Z (only parsing).
Abbreviation s_got := 0xcfdd0%Z (only parsing).
Abbreviation s_got_p40 := 0xcfe10%Z (only parsing).
Abbreviation s_got_p48 := 0xcfe18%Z (only parsing).
Abbreviation s_got_p50 := 0xcfe20%Z (only parsing).
Abbreviation s_got_p58 := 0xcfe28%Z (only parsing).
Abbreviation s_got_p60 := 0xcfe30%Z (only parsing).
Abbreviation s_got_p68 := 0xcfe38%Z (only parsing).
Abbreviation s_got_p70 := 0xcfe40%Z (only parsing).
Abbreviation s_got_p78 := 0xcfe48%Z (only parsing).
Abbreviation s_got_p80 := 0xcfe50%Z (only parsing).
Abbreviation s_got_p98 := 0xcfe68%Z (only parsing).
Abbreviation s_got_pa0 := 0xcfe70%Z (only parsing).
Abbreviation s_got_pa8 := 0xcfe78%Z (only parsing).
Abbreviation s_bss := 0xd4f80%Z (only parsing).
Abbreviation s_bss_pf70 := 0xd5ef0%Z (only parsing).
Abbreviation s_bss_p9314c := 0x1680cc%Z (only parsing).
Abbreviation s_bss_p5a6f80 := 0x67bf00%Z (only parsing).
Abbreviation s_bss_p5a6f88 := 0x67bf08%Z (only parsing).
End Sec.
End Asan.

Module AsanUbsan.
(* The harness's static buffer. *)
Abbreviation s__ZL6buffer := 0x60c1c0%Z (only parsing).
Abbreviation s_crc_table := 0x22da0%Z (only parsing).
Abbreviation s_crc_braid_table := 0x232a0%Z (only parsing).
Abbreviation s_states := 0x28228%Z (only parsing).
Abbreviation s_xdigits := 0x283f8%Z (only parsing).
Abbreviation s___do_fini := 0x3bfd0%Z (only parsing).
Abbreviation s__ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE := 0x3ce1c%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE :=
  0x3ce44%Z (only parsing).
Abbreviation s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE := 0x3d0fc%Z (only parsing).
Abbreviation s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_p2c := 0x3d128%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb :=
  0x3d158%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_p2a0 :=
  0x3d3f8%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_ :=
  0x3ee24%Z (only parsing).
Abbreviation s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ :=
  0x3efc8%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ :=
  0x3f1ac%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_
  := 0x3f330%Z (only parsing).
Abbreviation s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE := 0x3f468%Z (only parsing).
Abbreviation
  s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv
  := 0x3f6ec%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv
  := 0x3f86c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv
  := 0x3fa34%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm
  := 0x400cc%Z (only parsing).
Abbreviation s__ZN11__sanitizer29SealedHangOnAllocationFailureEv_p24 := 0x40238%Z (only parsing).
Abbreviation s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE :=
  0x413a4%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  := 0x4151c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_p1a4
  := 0x416c0%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm :=
  0x416cc%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p154 :=
  0x41820%Z (only parsing).
Abbreviation s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p190 :=
  0x4185c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
  := 0x418b0%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_p2b0
  := 0x41b60%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  := 0x41b88%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  := 0x42000%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  := 0x42100%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  := 0x42408%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_p1bc
  := 0x425c4%Z (only parsing).
Abbreviation s__ZN6__asanL10RZSize2LogEj := 0x42778%Z (only parsing).
Abbreviation s__ZN6__asan18AddressDescriptionC1Emmb := 0x44b10%Z (only parsing).
Abbreviation s__ZN6__asan12ErrorGenericC1Ejmmmmbm := 0x46bdc%Z (only parsing).
Abbreviation s__ZN6__asan9FakeStack14HandleNoReturnEv := 0x4863c%Z (only parsing).
Abbreviation s__ZN6__asanL12ReportGlobalERK13__asan_globalPKc := 0x49ff0%Z (only parsing).
Abbreviation s___asan_register_globals := 0x4a324%Z (only parsing).
Abbreviation s___asan_register_globals_pd0 := 0x4a3f4%Z (only parsing).
Abbreviation s___asan_unregister_globals := 0x4b140%Z (only parsing).
Abbreviation s___asan_register_elf_globals_p38 := 0x4b744%Z (only parsing).
Abbreviation s___asan_unregister_elf_globals := 0x4b778%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS5_EEEEmS5_S7_SA_E16FindAndConstructERKm
  := 0x4c3d8%Z (only parsing).
Abbreviation s__ZN11__sanitizer19RoundUpToPowerOfTwoEm := 0x4cb4c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapIPKcNS_13IntrusiveListIN6__asan13DynInitGlobalEEENS_12DenseMapInfoIS3_EENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E16FindAndConstructERKS3_
  := 0x4cde8%Z (only parsing).
Abbreviation s___interceptor_trampoline_strnlen := 0x4d7d4%Z (only parsing).
Abbreviation s___interceptor_trampoline_memchr := 0x4d7e8%Z (only parsing).
Abbreviation s___interceptor_trampoline_frexpl := 0x4d7ec%Z (only parsing).
Abbreviation s___interceptor_trampoline_read := 0x4d7f0%Z (only parsing).
Abbreviation s___interceptor_trampoline_fwrite := 0x4d7f4%Z (only parsing).
Abbreviation s___interceptor_trampoline_vprintf := 0x4d800%Z (only parsing).
Abbreviation s___interceptor_trampoline_vfprintf := 0x4d804%Z (only parsing).
Abbreviation s___interceptor_trampoline_fprintf := 0x4d80c%Z (only parsing).
Abbreviation s___interceptor_trampoline_wctomb := 0x4d81c%Z (only parsing).
Abbreviation s___interceptor_trampoline_strerror := 0x4d820%Z (only parsing).
Abbreviation s___interceptor_trampoline__exit := 0x4d824%Z (only parsing).
Abbreviation s___interceptor_trampoline_fflush := 0x4d830%Z (only parsing).
Abbreviation s____interceptor_strnlen := 0x4daf8%Z (only parsing).
Abbreviation s____interceptor_memchr := 0x4efb0%Z (only parsing).
Abbreviation s____interceptor_read := 0x4f4f8%Z (only parsing).
Abbreviation s____interceptor_fwrite := 0x4f768%Z (only parsing).
Abbreviation s____interceptor_vprintf := 0x500c0%Z (only parsing).
Abbreviation s__ZL13printf_commonPvPKcS_ := 0x5015c%Z (only parsing).
Abbreviation s____interceptor_vfprintf := 0x50c24%Z (only parsing).
Abbreviation s____interceptor_fprintf := 0x50ff0%Z (only parsing).
Abbreviation s__ZL21format_get_value_sizecPKcb := 0x53380%Z (only parsing).
Abbreviation s___interceptor_trampoline_memset := 0x5cef8%Z (only parsing).
Abbreviation s___interceptor_trampoline_memcpy := 0x5cf00%Z (only parsing).
Abbreviation s____interceptor_memset := 0x5d5e0%Z (only parsing).
Abbreviation s____interceptor_memcpy := 0x5dd90%Z (only parsing).
Abbreviation s___interceptor_trampoline_free := 0x5e714%Z (only parsing).
Abbreviation s___interceptor_trampoline_malloc := 0x5e718%Z (only parsing).
Abbreviation s____interceptor_free := 0x5e724%Z (only parsing).
Abbreviation s____interceptor_free_p138 := 0x5e85c%Z (only parsing).
Abbreviation s____interceptor_free_p1a8 := 0x5e8cc%Z (only parsing).
Abbreviation s____interceptor_malloc := 0x5e8f4%Z (only parsing).
Abbreviation s____interceptor_malloc_pc8 := 0x5e9bc%Z (only parsing).
Abbreviation s____interceptor_malloc_p134 := 0x5ea28%Z (only parsing).
Abbreviation s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm := 0x5ea50%Z (only parsing).
Abbreviation s__ZNK11__sanitizer11TwoLevelMapIhLy32768ELy4096ENS_21LocalAddressSpaceViewEE6CreateEm :=
  0x5ef98%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE24GetActuallyAllocatedSizeEPv
  := 0x5f098%Z (only parsing).
Abbreviation s__ZN6__asan15CanPoisonMemoryEv := 0x5fa24%Z (only parsing).
Abbreviation s__ZN6__asan12PoisonShadowEmmh := 0x5fa38%Z (only parsing).
Abbreviation s___asan_region_is_poisoned := 0x603c0%Z (only parsing).
Abbreviation s__ZN6__asan22PlatformUnpoisonStacksEv := 0x60a34%Z (only parsing).
Abbreviation s__ZN6__asan10AsanTSDGetEv := 0x60ba0%Z (only parsing).
Abbreviation s__ZN6__asan19ScopedInErrorReportD2Ev := 0x6183c%Z (only parsing).
Abbreviation s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE := 0x61d90%Z (only parsing).
Abbreviation s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE :=
  0x62020%Z (only parsing).
Abbreviation s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE := 0x6229c%Z (only parsing).
Abbreviation s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_ :=
  0x62508%Z (only parsing).
Abbreviation s__ZN6__asan26ReportAllocationSizeTooBigEmmmPN11__sanitizer18BufferedStackTraceE :=
  0x62c44%Z (only parsing).
Abbreviation s__ZN6__asan22ReportRssLimitExceededEPN11__sanitizer18BufferedStackTraceE := 0x62ea0%Z (only parsing).
Abbreviation s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE := 0x630d8%Z (only parsing).
Abbreviation s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE :=
  0x63320%Z (only parsing).
Abbreviation s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE :=
  0x635f4%Z (only parsing).
Abbreviation s__ZN6__asan18ReportODRViolationEPK13__asan_globaljS2_j := 0x63868%Z (only parsing).
Abbreviation s__ZN6__asan18ReportGenericErrorEmmmmbmjb := 0x63b4c%Z (only parsing).
Abbreviation s__ZN6__asan10AsanInitedEv := 0x64b94%Z (only parsing).
Abbreviation s___asan_report_load1 := 0x64bac%Z (only parsing).
Abbreviation s___asan_report_load4 := 0x64cec%Z (only parsing).
Abbreviation s__ZN6__asan15AsanInitFromRtlEv := 0x65760%Z (only parsing).
Abbreviation s__ZN6__asanL16AsanInitInternalEv := 0x657f0%Z (only parsing).
Abbreviation s__ZN6__asan18TryAsanInitFromRtlEv := 0x65aa4%Z (only parsing).
Abbreviation s___asan_handle_no_return := 0x65ba8%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1b0 := 0x664e4%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1c4 := 0x664f8%Z (only parsing).
Abbreviation s__ZN6__asan19SealedReserveShadowEv_p1d8 := 0x6650c%Z (only parsing).
Abbreviation s__ZN6__asan20GetMallocContextSizeEv := 0x6682c%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj := 0x6683c%Z (only parsing).
Abbreviation s__ZN6__asan21GetCurrentThreadStatsEv := 0x67470%Z (only parsing).
Abbreviation s__ZN6__asan23IsInterceptorSuppressedEPKc := 0x677e8%Z (only parsing).
Abbreviation s__ZN6__asan31HaveStackTraceBasedSuppressionsEv := 0x67850%Z (only parsing).
Abbreviation s__ZN6__asan24IsODRViolationSuppressedEPKc := 0x678c8%Z (only parsing).
Abbreviation s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE := 0x67a7c%Z (only parsing).
Abbreviation s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE := 0x67b58%Z (only parsing).
Abbreviation s__ZN6__asan18asanThreadRegistryEv := 0x67d1c%Z (only parsing).
Abbreviation s__ZN6__asan16GetCurrentThreadEv := 0x682a4%Z (only parsing).
Abbreviation s__ZN6__asan10AsanThread9stack_topEv := 0x68468%Z (only parsing).
Abbreviation s__ZN6__asan10AsanThread12stack_bottomEv := 0x684c0%Z (only parsing).
Abbreviation s__ZN6__asan22GetCurrentTidOrInvalidEv := 0x68c48%Z (only parsing).
Abbreviation s__ZN11__sanitizer18internal_allocatorEv := 0x6a320%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer13InternalAllocEmPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEEm :=
  0x6a478%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE :=
  0x6a59c%Z (only parsing).
Abbreviation s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv := 0x6a664%Z (only parsing).
Abbreviation s__ZN11__sanitizer17LowLevelAllocator8AllocateEm := 0x6a670%Z (only parsing).
Abbreviation s__ZN11__sanitizer23SetAllocatorOutOfMemoryEv := 0x6a824%Z (only parsing).
Abbreviation s__ZN11__sanitizer22AllocatorMayReturnNullEv := 0x6a834%Z (only parsing).
Abbreviation s__ZN11__sanitizer18IsRssLimitExceededEv := 0x6a85c%Z (only parsing).
Abbreviation
  s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator32INS_4AP32EEENS_32LargeMmapAllocatorPtrArrayStaticEE10DeallocateEPNS_30SizeClassAllocator32LocalCacheIS3_EEPv
  := 0x6bb40%Z (only parsing).
Abbreviation s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib := 0x6be6c%Z (only parsing).
Abbreviation s__ZN11__sanitizer23ReportMmapFailureAndDieEmPKcS1_ib_p30 := 0x6be9c%Z (only parsing).
Abbreviation s__ZN11__sanitizer17IncreaseTotalMmapEm := 0x6c504%Z (only parsing).
Abbreviation s__ZN11__sanitizer14RunMallocHooksEPvm := 0x6ca78%Z (only parsing).
Abbreviation s___sanitizer_malloc_hook := 0x6cb30%Z (only parsing).
Abbreviation s__ZN11__sanitizer12RunFreeHooksEPv := 0x6cb34%Z (only parsing).
Abbreviation s___sanitizer_ignore_free_hook := 0x6cbe0%Z (only parsing).
Abbreviation s___sanitizer_free_hook := 0x6cbe8%Z (only parsing).
Abbreviation s__ZN11__sanitizer8RawWriteEPKc := 0x6ccd4%Z (only parsing).
Abbreviation s__ZN11__sanitizer14internal_atollEPKc := 0x6fb04%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_memchrEPKvim := 0x6fd4c%Z (only parsing).
Abbreviation s___sanitizer_internal_memcpy := 0x6fda4%Z (only parsing).
Abbreviation s___sanitizer_internal_memset := 0x6fe20%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_strchrEPKci := 0x6fed4%Z (only parsing).
Abbreviation s__ZN11__sanitizer15internal_strlenEPKc := 0x6ff74%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strlcatEPcPKcm := 0x700a8%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strnlenEPKcm := 0x701d8%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_strncpyEPcPKcm := 0x7024c%Z (only parsing).
Abbreviation s__ZN11__sanitizer11mem_is_zeroEPKcm := 0x70350%Z (only parsing).
Abbreviation s__ZN11__sanitizer16internal_iserrorEmPi := 0x70600%Z (only parsing).
Abbreviation s__ZN11__sanitizer13internal_mmapEPvmiiiy := 0x70620%Z (only parsing).
Abbreviation s__ZN11__sanitizer20internal_sched_yieldEv := 0x70780%Z (only parsing).
Abbreviation s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34 := 0x71468%Z (only parsing).
Abbreviation s__ZN11__sanitizer11GetPageSizeEv := 0x7154c%Z (only parsing).
Abbreviation s__ZN11__sanitizer19GetHandleSignalModeEi := 0x71868%Z (only parsing).
Abbreviation s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv := 0x71b9c%Z (only parsing).
Abbreviation s__ZN11__sanitizer9Semaphore4WaitEv := 0x71c5c%Z (only parsing).
Abbreviation s__ZN11__sanitizer9Semaphore4PostEj := 0x71cac%Z (only parsing).
Abbreviation s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc := 0x71eec%Z (only parsing).
Abbreviation s__ZN11__sanitizerL13MmapFixedImplEmmbPKc := 0x72338%Z (only parsing).
Abbreviation s__ZN11__sanitizer10ReportFile5WriteEPKcm := 0x728a4%Z (only parsing).
Abbreviation s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi := 0x729cc%Z (only parsing).
Abbreviation s__ZN11__sanitizer6PrintfEPKcz := 0x731a0%Z (only parsing).
Abbreviation s__ZN11__sanitizer6ReportEPKcz := 0x73248%Z (only parsing).
Abbreviation s__ZN11__sanitizer17internal_snprintfEPcmPKcz := 0x73294%Z (only parsing).
Abbreviation s__ZN11__sanitizer3DieEv := 0x77a5c%Z (only parsing).
Abbreviation s__ZN11__sanitizer11CheckFailedEPKciS1_yy := 0x77b28%Z (only parsing).
Abbreviation s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb := 0x78330%Z (only parsing).
Abbreviation s__ZN11__sanitizer16SetErrnoToENOMEMEv := 0x78700%Z (only parsing).
Abbreviation s__ZN11__sanitizer18internal_sigactionEiPKvPv := 0x78720%Z (only parsing).
Abbreviation s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_ := 0x78e10%Z (only parsing).
Abbreviation s__ZN11__sanitizer17MonotonicNanoTimeEv := 0x792f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer5AbortEv := 0x79b84%Z (only parsing).
Abbreviation s__ZN11__sanitizer18MmapFixedNoReserveEmmPKc_pc4 := 0x7a3a4%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_pc4 := 0x7a534%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc := 0x7a570%Z (only parsing).
Abbreviation s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc := 0x7a6bc%Z (only parsing).
Abbreviation s___sanitizer_cov_dump := 0x7bf08%Z (only parsing).
Abbreviation s___sanitizer_dump_coverage := 0x7bf38%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackStore5StoreERKNS_10StackTraceEPm := 0x7c36c%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackStore5AllocEmPmS1_ := 0x7c490%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy := 0x7e680%Z (only parsing).
Abbreviation s__ZN11__sanitizer12_GLOBAL__N_114CompressThread13NewWorkNotifyEv := 0x7e6dc%Z (only parsing).
Abbreviation s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE := 0x7e968%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE3PutENS_10StackTraceEPb :=
  0x7e988%Z (only parsing).
Abbreviation s__ZNK11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4findEjNS_10StackTraceEy :=
  0x7f048%Z (only parsing).
Abbreviation s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE :=
  0x7f0fc%Z (only parsing).
Abbreviation s__ZNK11__sanitizer11TwoLevelMapINS_14StackDepotNodeELy32768ELy65536ENS_21LocalAddressSpaceViewEE6CreateEm
  := 0x7f18c%Z (only parsing).
Abbreviation s__ZN11__sanitizer10StackTrace12GetCurrentPcEv := 0x7f2ec%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj := 0x7f2f4%Z (only parsing).
Abbreviation s__ZNK11__sanitizer10StackTrace5PrintEv := 0x7f894%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb := 0x7f950%Z (only parsing).
Abbreviation s__ZN11__sanitizer21ScopedErrorReportLock4LockEv := 0x85390%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj := 0x85cb8%Z (only parsing).
Abbreviation s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj := 0x85e4c%Z (only parsing).
Abbreviation s___lsan_register_root_region := 0x88aec%Z (only parsing).
Abbreviation s___lsan_unregister_root_region := 0x88e1c%Z (only parsing).
Abbreviation s__ZN6__lsan20DisabledInThisThreadEv := 0x8be68%Z (only parsing).
Abbreviation s_main := 0x8c4a8%Z (only parsing).
Abbreviation s_target_alloc_init := 0x8c76c%Z (only parsing).
Abbreviation s_target_alloc_count := 0x8c770%Z (only parsing).
Abbreviation s_target_run := 0x8c778%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x8c8d0%Z (only parsing).
Abbreviation s_emit_printf := 0x8c900%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x8c948%Z (only parsing).
Abbreviation s_asan_module_dtor := 0x8cb20%Z (only parsing).
Abbreviation s_crc32_z := 0x94ce4%Z (only parsing).
Abbreviation s_crc32 := 0x95f18%Z (only parsing).
Abbreviation s_adler32_z := 0x95f24%Z (only parsing).
Abbreviation s_adler32 := 0x96a28%Z (only parsing).
Abbreviation s___extenddftf2 := 0xbce58%Z (only parsing).
Abbreviation s___init_libc_p38 := 0xbd24c%Z (only parsing).
Abbreviation s___init_libc_p44 := 0xbd258%Z (only parsing).
Abbreviation s___init_libc_pfc := 0xbd310%Z (only parsing).
Abbreviation s___init_libc_p108 := 0xbd31c%Z (only parsing).
Abbreviation s___libc_start_init := 0xbd440%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0xbd4ec%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0xbd530%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0xbd91c%Z (only parsing).
Abbreviation s____errno_location := 0xbd924%Z (only parsing).
Abbreviation s_abort := 0xbd96c%Z (only parsing).
Abbreviation s__Exit := 0xbda00%Z (only parsing).
Abbreviation s___assert_fail := 0xbda1c%Z (only parsing).
Abbreviation s___funcs_on_exit := 0xbda4c%Z (only parsing).
Abbreviation s___cxa_finalize := 0xbdb14%Z (only parsing).
Abbreviation s_atexit := 0xbdb18%Z (only parsing).
Abbreviation s_call := 0xbdbdc%Z (only parsing).
Abbreviation s___libc_exit_fini := 0xbdbe4%Z (only parsing).
Abbreviation s_exit := 0xbdc30%Z (only parsing).
Abbreviation s_open := 0xbdea4%Z (only parsing).
Abbreviation s___syscall_ret := 0xbdf88%Z (only parsing).
Abbreviation s___libc_calloc := 0xbe72c%Z (only parsing).
Abbreviation s___libc_malloc := 0xbe864%Z (only parsing).
Abbreviation s___malloc_allzerop := 0xbff58%Z (only parsing).
Abbreviation s___cmptf2 := 0xc01a8%Z (only parsing).
Abbreviation s___multf3 := 0xc0270%Z (only parsing).
Abbreviation s___fpclassifyl := 0xc0970%Z (only parsing).
Abbreviation s___addtf3 := 0xc09b4%Z (only parsing).
Abbreviation s___subtf3 := 0xc11bc%Z (only parsing).
Abbreviation s___floatsitf := 0xc11cc%Z (only parsing).
Abbreviation s___divtf3 := 0xc12d4%Z (only parsing).
Abbreviation s_scalbn := 0xc1bd8%Z (only parsing).
Abbreviation s___fixtfsi := 0xc1c70%Z (only parsing).
Abbreviation s___aio_close := 0xc2ff0%Z (only parsing).
Abbreviation s___stdio_close := 0xc2ff4%Z (only parsing).
Abbreviation s___stdio_read := 0xc3020%Z (only parsing).
Abbreviation s___stdio_seek := 0xc3138%Z (only parsing).
Abbreviation s___stdio_write := 0xc3140%Z (only parsing).
Abbreviation s___lockfile := 0xc3334%Z (only parsing).
Abbreviation s___unlockfile := 0xc3430%Z (only parsing).
Abbreviation s___stdio_exit := 0xc3720%Z (only parsing).
Abbreviation s___fwritex := 0xc3b38%Z (only parsing).
Abbreviation s_fwrite := 0xc3c70%Z (only parsing).
Abbreviation s___towrite := 0xc3ae4%Z (only parsing).
Abbreviation s___ofl_lock := 0xc3d28%Z (only parsing).
Abbreviation s___stdout_write := 0xc3d64%Z (only parsing).
Abbreviation s_vfprintf := 0xc3ea4%Z (only parsing).
Abbreviation s_printf_core := 0xc4054%Z (only parsing).
Abbreviation s_pop_arg := 0xc4e84%Z (only parsing).
Abbreviation s_pad := 0xc4fb8%Z (only parsing).
Abbreviation s_fmt_fp := 0xc508c%Z (only parsing).
Abbreviation s___signbitl := 0xc6754%Z (only parsing).
Abbreviation s___fixunstfsi := 0xc675c%Z (only parsing).
Abbreviation s___floatunsitf := 0xc67f0%Z (only parsing).
Abbreviation s_vprintf := 0xc6fb4%Z (only parsing).
Abbreviation s_memchr := 0xc756c%Z (only parsing).
Abbreviation s_memcpy := 0xc7668%Z (only parsing).
Abbreviation s_memcpy_p18 := 0xc7680%Z (only parsing).
Abbreviation s_memcpy_p48 := 0xc76b0%Z (only parsing).
Abbreviation s_memcpy_p50 := 0xc76b8%Z (only parsing).
Abbreviation s_memcpy_p58 := 0xc76c0%Z (only parsing).
Abbreviation s_memcpy_p60 := 0xc76c8%Z (only parsing).
Abbreviation s_memcpy_p68 := 0xc76d0%Z (only parsing).
Abbreviation s_memcpy_p74 := 0xc76dc%Z (only parsing).
Abbreviation s_memcpy_pa4 := 0xc770c%Z (only parsing).
Abbreviation s_memcpy_p104 := 0xc776c%Z (only parsing).
Abbreviation s_memcpy_p120 := 0xc7788%Z (only parsing).
Abbreviation s_memcpy_p12c := 0xc7794%Z (only parsing).
Abbreviation s_memcpy_p15c := 0xc77c4%Z (only parsing).
Abbreviation s_memcpy_p17c := 0xc77e4%Z (only parsing).
Abbreviation s_memcpy_p1ac := 0xc7814%Z (only parsing).
Abbreviation s_memcpy_p20c := 0xc7874%Z (only parsing).
Abbreviation s_memcpy_p240 := 0xc78a8%Z (only parsing).
Abbreviation s_memcpy_p2a0 := 0xc7908%Z (only parsing).
Abbreviation s_memcpy_p2ac := 0xc7914%Z (only parsing).
Abbreviation s_memcpy_p338 := 0xc79a0%Z (only parsing).
Abbreviation s_memcpy_p340 := 0xc79a8%Z (only parsing).
Abbreviation s_memcpy_p38c := 0xc79f4%Z (only parsing).
Abbreviation s_memcpy_p394 := 0xc79fc%Z (only parsing).
Abbreviation s_memcpy_p3c0 := 0xc7a28%Z (only parsing).
Abbreviation s_memcpy_p3f8 := 0xc7a60%Z (only parsing).
Abbreviation s_memset := 0xc7a6c%Z (only parsing).
Abbreviation s_strnlen := 0xc7ef4%Z (only parsing).
Abbreviation s___lock := 0xc7f38%Z (only parsing).
Abbreviation s___unlock := 0xc81c0%Z (only parsing).
Abbreviation s___syscall_cp_c := 0xc8234%Z (only parsing).
Abbreviation s___syscall_cp := 0xc8258%Z (only parsing).
Abbreviation s___pthread_getspecific := 0xc9310%Z (only parsing).
Abbreviation s_close := 0xccc8c%Z (only parsing).
Abbreviation s___lseek := 0xccd38%Z (only parsing).
Abbreviation s_read := 0xccd6c%Z (only parsing).
Abbreviation s__ZL7preinit := 0xcdf00%Z (only parsing).
Abbreviation s___dso_handle := 0xd3070%Z (only parsing).
Abbreviation s__ZN14__interception11real_memchrE := 0xd30a0%Z (only parsing).
Abbreviation s__ZN14__interception9real_readE := 0xd30b0%Z (only parsing).
Abbreviation s__ZN14__interception11real_fwriteE := 0xd30b8%Z (only parsing).
Abbreviation s__ZN14__interception12real_vprintfE := 0xd30d0%Z (only parsing).
Abbreviation s__ZN14__interception13real_vfprintfE := 0xd30d8%Z (only parsing).
Abbreviation s__ZN14__interception19real___tls_get_addrE := 0xd3118%Z (only parsing).
Abbreviation s__ZN14__interception12real_strnlenE := 0xd3190%Z (only parsing).
Abbreviation s__ZN14__interception11real_memcpyE := 0xd31e0%Z (only parsing).
Abbreviation s__ZN14__interception11real_memsetE := 0xd31e8%Z (only parsing).
Abbreviation s__ZN6__asanL17kSuppressionTypesE := 0xd31f0%Z (only parsing).
Abbreviation s__ZN11__sanitizer22SecondaryAllocatorNameE := 0xd3220%Z (only parsing).
Abbreviation s__ZN11__sanitizer11report_fileE := 0xd3238%Z (only parsing).
Abbreviation s_oft_argc := 0xd58f8%Z (only parsing).
Abbreviation s___stderr_FILE := 0xd5958%Z (only parsing).
Abbreviation s___stderr_used := 0xd5a40%Z (only parsing).
Abbreviation s___stdout_FILE := 0xd5a48%Z (only parsing).
Abbreviation s___stdout_used := 0xd5b30%Z (only parsing).
Abbreviation s___stdin_used := 0xd5c20%Z (only parsing).
Abbreviation s____asan_globals_registered := 0xd6480%Z (only parsing).
Abbreviation s___do_init___initialized := 0xd6488%Z (only parsing).
Abbreviation s___do_fini___finalized := 0xd64d0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE := 0xd64d8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p20 := 0xd64f8%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p28 := 0xd6500%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p30 := 0xd6508%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p38 := 0xd6510%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p40 := 0xd6518%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p50 := 0xd6528%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p58 := 0xd6530%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p70 := 0xd6548%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p80 := 0xd6558%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p88 := 0xd6560%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_pa8 := 0xd6580%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2a8 := 0xd6780%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2a9 := 0xd6781%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2b0 := 0xd6788%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2c0 := 0xd6798%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p2d8 := 0xd67b0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p318 := 0xd67f0%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p370 := 0xd6848%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p378 := 0xd6850%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_p398 := 0xd6870%Z (only parsing).
Abbreviation s__ZN6__asanL8instanceE_pe20 := 0xd72f8%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE := 0xd7338%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p2c := 0xd7364%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p55 := 0xd738d%Z (only parsing).
Abbreviation s__ZN6__asan28asan_flags_dont_use_directlyE_p60 := 0xd7398%Z (only parsing).
Abbreviation s_allow_after_dynamic_init := 0xd73b0%Z (only parsing).
Abbreviation s__ZL11ioctl_table_p1908 := 0xd8d40%Z (only parsing).
Abbreviation s__ZN6__asanL17can_poison_memoryE := 0xd939c%Z (only parsing).
Abbreviation s__ZN6__asanL14tsd_key_initedE := 0xd93a0%Z (only parsing).
Abbreviation s__ZN6__asanL7tsd_keyE := 0xd93a4%Z (only parsing).
Abbreviation s__ZN6__asanL20error_message_bufferE := 0xd93a8%Z (only parsing).
Abbreviation s___asan_shadow_memory_dynamic_address := 0xd9b38%Z (only parsing).
Abbreviation s___asan_option_detect_stack_use_after_return := 0xd9b40%Z (only parsing).
Abbreviation s__ZN6__asanL11asan_initedE := 0xda818%Z (only parsing).
Abbreviation s__ZN6__asan21replace_intrin_cachedE := 0xda819%Z (only parsing).
Abbreviation s__ZN6__asan11kHighMemEndE := 0xda820%Z (only parsing).
Abbreviation s__ZN6__asan10kMidMemBegE := 0xda828%Z (only parsing).
Abbreviation s__ZN6__asan10kMidMemEndE := 0xda830%Z (only parsing).
Abbreviation s__ZN6__asanL19malloc_context_sizeE := 0xda83c%Z (only parsing).
Abbreviation s__ZN6__asanL20unknown_thread_statsE := 0xda868%Z (only parsing).
Abbreviation s__ZN11__sanitizerL26internal_alloc_placeholderE := 0xdad40%Z (only parsing).
Abbreviation s__ZN11__sanitizerL26internal_alloc_placeholderE_p81030 := 0x15bd70%Z (only parsing).
Abbreviation s__ZN11__sanitizerL27internal_allocator_cache_muE := 0x15bd80%Z (only parsing).
Abbreviation s__ZN11__sanitizerL23allocator_out_of_memoryE := 0x15bda0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL18rss_limit_exceededE := 0x15bda2%Z (only parsing).
Abbreviation s__ZN11__sanitizerL24internal_allocator_cacheE := 0x15bda8%Z (only parsing).
Abbreviation s__ZN11__sanitizerL30internal_allocator_initializedE := 0x1695c8%Z (only parsing).
Abbreviation s__ZN11__sanitizer17sealed_init_frameE := 0x1695d0%Z (only parsing).
Abbreviation s__ZN11__sanitizer17current_verbosityE := 0x1695d8%Z (only parsing).
Abbreviation s__ZN11__sanitizer14PageSizeCachedE := 0x1695e0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL7MFHooksE := 0x16b600%Z (only parsing).
Abbreviation s__ZN11__sanitizerL7MFHooksE_p8 := 0x16b608%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE := 0x16b668%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p20 := 0x16b688%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p22 := 0x16b68a%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p50 := 0x16b6b8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p78 := 0x16b6e0%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p80 := 0x16b6e8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p89 := 0x16b6f1%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p90 := 0x16b6f8%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pd8 := 0x16b740%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pf0 := 0x16b758%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_pf8 := 0x16b760%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p100 := 0x16b768%Z (only parsing).
Abbreviation s__ZN11__sanitizer21common_flags_dont_useE_p104 := 0x16b76c%Z (only parsing).
Abbreviation s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE := 0x16b9e0%Z (only parsing).
Abbreviation s__ZN11__sanitizerL10stackStoreE := 0x1aba08%Z (only parsing).
Abbreviation s__ZN11__sanitizerL8theDepotE := 0x1bba18%Z (only parsing).
Abbreviation s__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE7init_mu := 0x5fba48%Z (only parsing).
Abbreviation s_read_stage := 0x5fc190%Z (only parsing).
Abbreviation s_target_run_initialized := 0x60c190%Z (only parsing).
Abbreviation s_oft_in_callback := 0x60c194%Z (only parsing).
Abbreviation s____environ := 0x65cc28%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x67cd38%Z (only parsing).
Abbreviation s___abort_lock := 0x67cd40%Z (only parsing).
Abbreviation s_finished_atexit := 0x67cd48%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x67cf68%Z (only parsing).
Abbreviation s___libc := 0x67cf88%Z (only parsing).
Abbreviation s___libc_p30 := 0x67cfb8%Z (only parsing).
Abbreviation s___malloc_replaced := 0x67d3a8%Z (only parsing).
Abbreviation s_ofl_lock := 0x67d3e8%Z (only parsing).
Abbreviation s___pthread_tsd_main := 0x67e0a0%Z (only parsing).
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
Abbreviation s_rodata_p7512 := 0x177f2%Z (only parsing).
Abbreviation s_rodata_p7532 := 0x17812%Z (only parsing).
Abbreviation s_rodata_p7e58 := 0x18138%Z (only parsing).
Abbreviation s_rodata_p7e93 := 0x18173%Z (only parsing).
Abbreviation s_rodata_p8162 := 0x18442%Z (only parsing).
Abbreviation s_rodata_p8b55 := 0x18e35%Z (only parsing).
Abbreviation s_rodata_p9db3 := 0x1a093%Z (only parsing).
Abbreviation s_rodata_pa231 := 0x1a511%Z (only parsing).
Abbreviation s_rodata_pa3c4 := 0x1a6a4%Z (only parsing).
Abbreviation s_rodata_pa412 := 0x1a6f2%Z (only parsing).
Abbreviation s_rodata_pa430 := 0x1a710%Z (only parsing).
Abbreviation s_rodata_pab4e := 0x1ae2e%Z (only parsing).
Abbreviation s_rodata_pad13 := 0x1aff3%Z (only parsing).
Abbreviation s_rodata_pb317 := 0x1b5f7%Z (only parsing).
Abbreviation s_rodata_pb34d := 0x1b62d%Z (only parsing).
Abbreviation s_rodata_pb370 := 0x1b650%Z (only parsing).
Abbreviation s_rodata_pb70f := 0x1b9ef%Z (only parsing).
Abbreviation s_rodata_pbb4d := 0x1be2d%Z (only parsing).
Abbreviation s_rodata_pbfdc := 0x1c2bc%Z (only parsing).
Abbreviation s_rodata_pd09b := 0x1d37b%Z (only parsing).
Abbreviation s_rodata_pe26f := 0x1e54f%Z (only parsing).
Abbreviation s_rodata_pe444 := 0x1e724%Z (only parsing).
Abbreviation s_rodata_pe6de := 0x1e9be%Z (only parsing).
Abbreviation s_rodata_pe7b8 := 0x1ea98%Z (only parsing).
Abbreviation s_rodata_pe7cd := 0x1eaad%Z (only parsing).
Abbreviation s_rodata_p10e4a := 0x2112a%Z (only parsing).
Abbreviation s_rodata_p10e80 := 0x21160%Z (only parsing).
Abbreviation s_rodata_p10e96 := 0x21176%Z (only parsing).
Abbreviation s_rodata_p1169e := 0x2197e%Z (only parsing).
Abbreviation s_rodata_p11726 := 0x21a06%Z (only parsing).
Abbreviation s_rodata_p1185e := 0x21b3e%Z (only parsing).
Abbreviation s_text := 0x3bf14%Z (only parsing).
Abbreviation s_text_p24020 := 0x5ff34%Z (only parsing).
Abbreviation s_fini_array := 0xcdef0%Z (only parsing).
Abbreviation s_got := 0xd12d0%Z (only parsing).
Abbreviation s_bss := 0xd6480%Z (only parsing).
Abbreviation s_bss_pf70 := 0xd73f0%Z (only parsing).
Abbreviation s_bss_p9314c := 0x1695cc%Z (only parsing).
Abbreviation s_bss_p5255d0 := 0x5fba50%Z (only parsing).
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
Abbreviation s__ZL6buffer := 0x32ee0%Z (only parsing).
Abbreviation s_zcalloc := 0x17244%Z (only parsing).
Abbreviation s_zcfree := 0x17254%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p28 := 0x14d94%Z (only parsing).
Abbreviation s_uncompress_p28 := 0x14f54%Z (only parsing).
Abbreviation s_inflateInit__p60 := 0x15150%Z (only parsing).
Abbreviation s_updatewindow_p4c := 0x17098%Z (only parsing).
Abbreviation s_updatewindow_p50 := 0x1709c%Z (only parsing).
Abbreviation s_inflateEnd_p68 := 0x17210%Z (only parsing).
Abbreviation s_inflateEnd_p6c := 0x17214%Z (only parsing).
Abbreviation s_inflateEnd_p80 := 0x17228%Z (only parsing).
Abbreviation s_inflateEnd_p84 := 0x1722c%Z (only parsing).
Abbreviation s_crc_table := 0x10fe0%Z (only parsing).
Abbreviation s_gp := 0x10800%Z (only parsing).
Abbreviation s_crc_braid_table := 0x113e0%Z (only parsing).
Abbreviation s___malloc_size_classes := 0x1245c%Z (only parsing).
Abbreviation s_small_cnt_tab := 0x124bc%Z (only parsing).
Abbreviation s_med_cnt_tab := 0x124d7%Z (only parsing).
Abbreviation s_states := 0x12624%Z (only parsing).
Abbreviation s_xdigits := 0x127f4%Z (only parsing).
Abbreviation s___EH_FRAME_LIST_END__ := 0x131f8%Z (only parsing).
Abbreviation s__start_c := 0x1479c%Z (only parsing).
Abbreviation s___do_init := 0x147c8%Z (only parsing).
Abbreviation s___do_fini := 0x1483c%Z (only parsing).
Abbreviation s_main := 0x148cc%Z (only parsing).
Abbreviation s_target_alloc_init := 0x14b90%Z (only parsing).
Abbreviation s_target_alloc_count := 0x14b94%Z (only parsing).
Abbreviation s_target_run := 0x14b9c%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x14cf4%Z (only parsing).
Abbreviation s_emit_printf := 0x14d24%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x14d6c%Z (only parsing).
Abbreviation s_crc32_z := 0x17d64%Z (only parsing).
Abbreviation s_crc32 := 0x183c8%Z (only parsing).
Abbreviation s_adler32_z := 0x1725c%Z (only parsing).
Abbreviation s_adler32 := 0x17620%Z (only parsing).
Abbreviation s__init := 0x18930%Z (only parsing).
Abbreviation s___init_libc := 0x18934%Z (only parsing).
Abbreviation s___libc_start_init := 0x18b60%Z (only parsing).
Abbreviation s___libc_start_main := 0x18bac%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0x18c0c%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0x18c50%Z (only parsing).
Abbreviation s_static_init_tls := 0x18c54%Z (only parsing).
Abbreviation s__Exit := 0x1915c%Z (only parsing).
Abbreviation s___funcs_on_exit := 0x18f04%Z (only parsing).
Abbreviation s___cxa_finalize := 0x18fcc%Z (only parsing).
Abbreviation s_atexit := 0x18fd0%Z (only parsing).
Abbreviation s_call := 0x19094%Z (only parsing).
Abbreviation s__fini := 0x19098%Z (only parsing).
Abbreviation s___libc_exit_fini := 0x1909c%Z (only parsing).
Abbreviation s_exit := 0x190e8%Z (only parsing).
Abbreviation s_open := 0x19178%Z (only parsing).
Abbreviation s___init_ssp := 0x1925c%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0x192bc%Z (only parsing).
Abbreviation s___syscall_ret := 0x192c4%Z (only parsing).
Abbreviation s____errno_location := 0x192fc%Z (only parsing).
Abbreviation s_free := 0x19308%Z (only parsing).
Abbreviation s___libc_calloc := 0x1930c%Z (only parsing).
Abbreviation s___libc_malloc := 0x19444%Z (only parsing).
Abbreviation s_malloc := 0x19448%Z (only parsing).
Abbreviation s___libc_free := 0x1944c%Z (only parsing).
Abbreviation s_get_meta := 0x19618%Z (only parsing).
Abbreviation s_nontrivial_free := 0x19728%Z (only parsing).
Abbreviation s___malloc_alloc_meta := 0x19b00%Z (only parsing).
Abbreviation s___malloc_alloc_meta_pb4 := 0x19bb4%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p108 := 0x19c08%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p12c := 0x19c2c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p168 := 0x19c68%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p18c := 0x19c8c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1b8 := 0x19cb8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1e4 := 0x19ce4%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p218 := 0x19d18%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2a8 := 0x19da8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2b8 := 0x19db8%Z (only parsing).
Abbreviation s___libc_malloc_impl := 0x19dd8%Z (only parsing).
Abbreviation s_alloc_slot := 0x1a148%Z (only parsing).
Abbreviation s_alloc_slot_pc8 := 0x1a210%Z (only parsing).
Abbreviation s_alloc_slot_pf4 := 0x1a23c%Z (only parsing).
Abbreviation s_alloc_slot_p11c := 0x1a264%Z (only parsing).
Abbreviation s_alloc_slot_p128 := 0x1a270%Z (only parsing).
Abbreviation s_alloc_slot_p1a0 := 0x1a2e8%Z (only parsing).
Abbreviation s_alloc_slot_p1e0 := 0x1a328%Z (only parsing).
Abbreviation s_alloc_slot_p1f8 := 0x1a340%Z (only parsing).
Abbreviation s_alloc_slot_p204 := 0x1a34c%Z (only parsing).
Abbreviation s_alloc_slot_p2cc := 0x1a414%Z (only parsing).
Abbreviation s_alloc_slot_p310 := 0x1a458%Z (only parsing).
Abbreviation s_alloc_slot_p3e0 := 0x1a528%Z (only parsing).
Abbreviation s_alloc_slot_p3e4 := 0x1a52c%Z (only parsing).
Abbreviation s_alloc_slot_p458 := 0x1a5a0%Z (only parsing).
Abbreviation s_alloc_slot_p6b0 := 0x1a7f8%Z (only parsing).
Abbreviation s_enframe := 0x1a9ec%Z (only parsing).
Abbreviation s___malloc_allzerop := 0x1ab3c%Z (only parsing).
Abbreviation s___vm_wait := 0x1acb4%Z (only parsing).
Abbreviation s___mmap := 0x1acb8%Z (only parsing).
Abbreviation s___mprotect := 0x1ada4%Z (only parsing).
Abbreviation s___munmap := 0x1adec%Z (only parsing).
Abbreviation s_fflush_unlocked := 0x1ae34%Z (only parsing).
Abbreviation s___lockfile := 0x1afa4%Z (only parsing).
Abbreviation s___unlockfile := 0x1b0a0%Z (only parsing).
Abbreviation s_fprintf := 0x1b100%Z (only parsing).
Abbreviation s___fwritex := 0x1b164%Z (only parsing).
Abbreviation s_fwrite_unlocked := 0x1b29c%Z (only parsing).
Abbreviation s___towrite := 0x1b354%Z (only parsing).
Abbreviation s___stdio_exit := 0x1b3a8%Z (only parsing).
Abbreviation s___ofl_lock := 0x1b54c%Z (only parsing).
Abbreviation s___aio_close := 0x1b588%Z (only parsing).
Abbreviation s___stdio_close := 0x1b58c%Z (only parsing).
Abbreviation s___stdio_write := 0x1b5b8%Z (only parsing).
Abbreviation s___stdio_seek := 0x1b748%Z (only parsing).
Abbreviation s___stdout_write := 0x1b750%Z (only parsing).
Abbreviation s_vfprintf := 0x1b7f0%Z (only parsing).
Abbreviation s_printf_core := 0x1b9a0%Z (only parsing).
Abbreviation s_pop_arg := 0x1c7d0%Z (only parsing).
Abbreviation s_pad := 0x1c904%Z (only parsing).
Abbreviation s_fmt_fp := 0x1c9d8%Z (only parsing).
Abbreviation s_strerror := 0x1e0a0%Z (only parsing).
Abbreviation s_wctomb := 0x1e0e4%Z (only parsing).
Abbreviation s___extenddftf2 := 0x1e234%Z (only parsing).
Abbreviation s___signbitl := 0x1e3c4%Z (only parsing).
Abbreviation s___fpclassifyl := 0x1e3cc%Z (only parsing).
Abbreviation s_frexpl := 0x1e410%Z (only parsing).
Abbreviation s___cmptf2 := 0x1e4e8%Z (only parsing).
Abbreviation s___multf3 := 0x1e5b0%Z (only parsing).
Abbreviation s___floatsitf := 0x1ecb0%Z (only parsing).
Abbreviation s_scalbn := 0x1edb8%Z (only parsing).
Abbreviation s___subtf3 := 0x1ee50%Z (only parsing).
Abbreviation s___addtf3 := 0x1ee60%Z (only parsing).
Abbreviation s___fixunstfsi := 0x1f668%Z (only parsing).
Abbreviation s___floatunsitf := 0x1f6fc%Z (only parsing).
Abbreviation s___fixtfsi := 0x1f7e8%Z (only parsing).
Abbreviation s___divtf3 := 0x1f890%Z (only parsing).
Abbreviation s_vprintf := 0x20194%Z (only parsing).
Abbreviation s_memcpy := 0x201b0%Z (only parsing).
Abbreviation s_memset := 0x205b4%Z (only parsing).
Abbreviation s_strnlen := 0x206ac%Z (only parsing).
Abbreviation s_memchr := 0x206f0%Z (only parsing).
Abbreviation s___lock := 0x207bc%Z (only parsing).
Abbreviation s___unlock := 0x20a44%Z (only parsing).
Abbreviation s___syscall_cp_c := 0x20ab8%Z (only parsing).
Abbreviation s___syscall_cp := 0x20adc%Z (only parsing).
Abbreviation s__exit := 0x20aec%Z (only parsing).
Abbreviation s_close := 0x20af8%Z (only parsing).
Abbreviation s___lseek := 0x20b4c%Z (only parsing).
Abbreviation s_read := 0x20b58%Z (only parsing).
Abbreviation s___init := 0x21b90%Z (only parsing).
Abbreviation s___fini := 0x21b98%Z (only parsing).
Abbreviation s_stderr := 0x21ba0%Z (only parsing).
Abbreviation s___dso_handle := 0x22c48%Z (only parsing).
Abbreviation s_oft_argc := 0x22c58%Z (only parsing).
Abbreviation s___stderr_used := 0x22d58%Z (only parsing).
Abbreviation s___stdout_FILE := 0x22d60%Z (only parsing).
Abbreviation s___stdout_used := 0x22e48%Z (only parsing).
Abbreviation s___do_init___initialized := 0x22e60%Z (only parsing).
Abbreviation s___do_fini___finalized := 0x22ea8%Z (only parsing).
Abbreviation s_read_stage := 0x22ea9%Z (only parsing).
Abbreviation s_target_run_initialized := 0x32eb0%Z (only parsing).
Abbreviation s_oft_in_callback := 0x32eb4%Z (only parsing).
Abbreviation s____environ := 0x72ee0%Z (only parsing).
Abbreviation s_finished_atexit := 0x92ff0%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x93210%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x93218%Z (only parsing).
Abbreviation s___sysinfo := 0x93220%Z (only parsing).
Abbreviation s___progname := 0x93228%Z (only parsing).
Abbreviation s___progname_full := 0x93230%Z (only parsing).
Abbreviation s___libc := 0x93238%Z (only parsing).
Abbreviation s___libc_p1 := 0x93239%Z (only parsing).
Abbreviation s___libc_p2 := 0x9323a%Z (only parsing).
Abbreviation s___libc_p3 := 0x9323b%Z (only parsing).
Abbreviation s___libc_p4 := 0x9323c%Z (only parsing).
Abbreviation s___libc_p5 := 0x9323d%Z (only parsing).
Abbreviation s___libc_p6 := 0x9323e%Z (only parsing).
Abbreviation s___libc_p7 := 0x9323f%Z (only parsing).
Abbreviation s___libc_p8 := 0x93240%Z (only parsing).
Abbreviation s___libc_p30 := 0x93268%Z (only parsing).
Abbreviation s___hwcap := 0x932a0%Z (only parsing).
Abbreviation s___malloc_lock := 0x932a8%Z (only parsing).
Abbreviation s___malloc_context := 0x932b0%Z (only parsing).
Abbreviation s___malloc_replaced := 0x93650%Z (only parsing).
Abbreviation s___stdin_used := 0x93658%Z (only parsing).
Abbreviation s_ofl_lock := 0x93660%Z (only parsing).
Abbreviation s_builtin_tls := 0x72ee8%Z (only parsing).
Abbreviation s_builtin_tls_p24 := 0x72f0c%Z (only parsing).
Abbreviation s_builtin_tls_p28 := 0x72f10%Z (only parsing).
Abbreviation s_builtin_tls_p78 := 0x72f60%Z (only parsing).
Abbreviation s_builtin_tls_pc8 := 0x72fb0%Z (only parsing).
Abbreviation s_builtin_tls_pd8 := 0x72fc0%Z (only parsing).
Abbreviation s___thread_list_lock := 0x92fb8%Z (only parsing).
Abbreviation s_main_tls := 0x92fc0%Z (only parsing).
Abbreviation s_ofl_head := 0x93668%Z (only parsing).
Module Sec.
Abbreviation s_rodata := 0x10298%Z (only parsing).
Abbreviation s_rodata_p21a4 := 0x1243c%Z (only parsing).
Abbreviation s_text := 0x14780%Z (only parsing).
Abbreviation s_got := 0x21bb0%Z (only parsing).
Abbreviation s_data := 0x22c48%Z (only parsing).
Abbreviation s_bss := 0x22e60%Z (only parsing).
Abbreviation s_bss_p10060 := 0x32ec0%Z (only parsing).
Abbreviation s_bss_p70818 := 0x93678%Z (only parsing).
Abbreviation s_bss_p70820 := 0x93680%Z (only parsing).
Abbreviation e_bss := 0x93a80%Z (only parsing).
End Sec.
Module Seg.
Abbreviation text := 0x14000%Z (only parsing).
Abbreviation rw := 0x21000%Z (only parsing).
Abbreviation data := 0x22000%Z (only parsing).
Abbreviation top := 0x94000%Z (only parsing).
End Seg.
End OrigPlain.

Module OrigUbsan.
Abbreviation s__ZL6buffer := 0x34180%Z (only parsing).
Abbreviation s_zcalloc := 0x17d68%Z (only parsing).
Abbreviation s_zcfree := 0x17d78%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput_p28 := 0x14dc0%Z (only parsing).
Abbreviation s_uncompress_p34 := 0x14fa0%Z (only parsing).
Abbreviation s_inflateInit__p6c := 0x151b0%Z (only parsing).
Abbreviation s_updatewindow_p6c := 0x17b64%Z (only parsing).
Abbreviation s_updatewindow_p70 := 0x17b68%Z (only parsing).
Abbreviation s_inflateEnd_p74 := 0x17d30%Z (only parsing).
Abbreviation s_inflateEnd_p78 := 0x17d34%Z (only parsing).
Abbreviation s_inflateEnd_p8c := 0x17d48%Z (only parsing).
Abbreviation s_inflateEnd_p90 := 0x17d4c%Z (only parsing).
Abbreviation s_crc_table := 0x10fe0%Z (only parsing).
Abbreviation s_gp := 0x10800%Z (only parsing).
Abbreviation s_crc_braid_table := 0x113e0%Z (only parsing).
Abbreviation s___malloc_size_classes := 0x1245c%Z (only parsing).
Abbreviation s_small_cnt_tab := 0x124bc%Z (only parsing).
Abbreviation s_med_cnt_tab := 0x124d7%Z (only parsing).
Abbreviation s_states := 0x12624%Z (only parsing).
Abbreviation s_xdigits := 0x127f4%Z (only parsing).
Abbreviation s___EH_FRAME_LIST_END__ := 0x131f8%Z (only parsing).
Abbreviation s__start_c := 0x147c8%Z (only parsing).
Abbreviation s___do_init := 0x147f4%Z (only parsing).
Abbreviation s___do_fini := 0x14868%Z (only parsing).
Abbreviation s_main := 0x148f8%Z (only parsing).
Abbreviation s_target_alloc_init := 0x14bbc%Z (only parsing).
Abbreviation s_target_alloc_count := 0x14bc0%Z (only parsing).
Abbreviation s_target_run := 0x14bc8%Z (only parsing).
Abbreviation s_oft_exit_guard := 0x14d20%Z (only parsing).
Abbreviation s_emit_printf := 0x14d50%Z (only parsing).
Abbreviation s_LLVMFuzzerTestOneInput := 0x14d98%Z (only parsing).
Abbreviation s_crc32_z := 0x18bf4%Z (only parsing).
Abbreviation s_crc32 := 0x19370%Z (only parsing).
Abbreviation s_adler32_z := 0x17d80%Z (only parsing).
Abbreviation s_adler32 := 0x182b0%Z (only parsing).
Abbreviation s__init := 0x19bd0%Z (only parsing).
Abbreviation s___init_libc := 0x19bd4%Z (only parsing).
Abbreviation s___libc_start_init := 0x19e00%Z (only parsing).
Abbreviation s___libc_start_main := 0x19e4c%Z (only parsing).
Abbreviation s_libc_start_main_stage2 := 0x19eac%Z (only parsing).
Abbreviation s_libc_start_main_stage2_p44 := 0x19ef0%Z (only parsing).
Abbreviation s_static_init_tls := 0x19ef4%Z (only parsing).
Abbreviation s__Exit := 0x1a3fc%Z (only parsing).
Abbreviation s___funcs_on_exit := 0x1a1a4%Z (only parsing).
Abbreviation s___cxa_finalize := 0x1a26c%Z (only parsing).
Abbreviation s_atexit := 0x1a270%Z (only parsing).
Abbreviation s_call := 0x1a334%Z (only parsing).
Abbreviation s__fini := 0x1a338%Z (only parsing).
Abbreviation s___libc_exit_fini := 0x1a33c%Z (only parsing).
Abbreviation s_exit := 0x1a388%Z (only parsing).
Abbreviation s_open := 0x1a418%Z (only parsing).
Abbreviation s___init_ssp := 0x1a4fc%Z (only parsing).
Abbreviation s___stack_chk_fail_local := 0x1a55c%Z (only parsing).
Abbreviation s___syscall_ret := 0x1a564%Z (only parsing).
Abbreviation s____errno_location := 0x1a59c%Z (only parsing).
Abbreviation s_free := 0x1a5a8%Z (only parsing).
Abbreviation s___libc_calloc := 0x1a5ac%Z (only parsing).
Abbreviation s___libc_malloc := 0x1a6e4%Z (only parsing).
Abbreviation s_malloc := 0x1a6e8%Z (only parsing).
Abbreviation s___libc_free := 0x1a6ec%Z (only parsing).
Abbreviation s_get_meta := 0x1a8b8%Z (only parsing).
Abbreviation s_nontrivial_free := 0x1a9c8%Z (only parsing).
Abbreviation s___malloc_alloc_meta := 0x1ada0%Z (only parsing).
Abbreviation s___malloc_alloc_meta_pb4 := 0x1ae54%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p108 := 0x1aea8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p12c := 0x1aecc%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p168 := 0x1af08%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p18c := 0x1af2c%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1b8 := 0x1af58%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p1e4 := 0x1af84%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p218 := 0x1afb8%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2a8 := 0x1b048%Z (only parsing).
Abbreviation s___malloc_alloc_meta_p2b8 := 0x1b058%Z (only parsing).
Abbreviation s___libc_malloc_impl := 0x1b078%Z (only parsing).
Abbreviation s_alloc_slot := 0x1b3e8%Z (only parsing).
Abbreviation s_alloc_slot_pc8 := 0x1b4b0%Z (only parsing).
Abbreviation s_alloc_slot_pf4 := 0x1b4dc%Z (only parsing).
Abbreviation s_alloc_slot_p11c := 0x1b504%Z (only parsing).
Abbreviation s_alloc_slot_p128 := 0x1b510%Z (only parsing).
Abbreviation s_alloc_slot_p1a0 := 0x1b588%Z (only parsing).
Abbreviation s_alloc_slot_p1e0 := 0x1b5c8%Z (only parsing).
Abbreviation s_alloc_slot_p1f8 := 0x1b5e0%Z (only parsing).
Abbreviation s_alloc_slot_p204 := 0x1b5ec%Z (only parsing).
Abbreviation s_alloc_slot_p2cc := 0x1b6b4%Z (only parsing).
Abbreviation s_alloc_slot_p310 := 0x1b6f8%Z (only parsing).
Abbreviation s_alloc_slot_p3e0 := 0x1b7c8%Z (only parsing).
Abbreviation s_alloc_slot_p3e4 := 0x1b7cc%Z (only parsing).
Abbreviation s_alloc_slot_p458 := 0x1b840%Z (only parsing).
Abbreviation s_alloc_slot_p6b0 := 0x1ba98%Z (only parsing).
Abbreviation s_enframe := 0x1bc8c%Z (only parsing).
Abbreviation s___malloc_allzerop := 0x1bddc%Z (only parsing).
Abbreviation s___vm_wait := 0x1bf54%Z (only parsing).
Abbreviation s___mmap := 0x1bf58%Z (only parsing).
Abbreviation s___mprotect := 0x1c044%Z (only parsing).
Abbreviation s___munmap := 0x1c08c%Z (only parsing).
Abbreviation s_fflush_unlocked := 0x1c0d4%Z (only parsing).
Abbreviation s___lockfile := 0x1c244%Z (only parsing).
Abbreviation s___unlockfile := 0x1c340%Z (only parsing).
Abbreviation s_fprintf := 0x1c3a0%Z (only parsing).
Abbreviation s___fwritex := 0x1c404%Z (only parsing).
Abbreviation s_fwrite_unlocked := 0x1c53c%Z (only parsing).
Abbreviation s___towrite := 0x1c5f4%Z (only parsing).
Abbreviation s___stdio_exit := 0x1c648%Z (only parsing).
Abbreviation s___ofl_lock := 0x1c7ec%Z (only parsing).
Abbreviation s___aio_close := 0x1c828%Z (only parsing).
Abbreviation s___stdio_close := 0x1c82c%Z (only parsing).
Abbreviation s___stdio_write := 0x1c858%Z (only parsing).
Abbreviation s___stdio_seek := 0x1c9e8%Z (only parsing).
Abbreviation s___stdout_write := 0x1c9f0%Z (only parsing).
Abbreviation s_vfprintf := 0x1ca90%Z (only parsing).
Abbreviation s_printf_core := 0x1cc40%Z (only parsing).
Abbreviation s_pop_arg := 0x1da70%Z (only parsing).
Abbreviation s_pad := 0x1dba4%Z (only parsing).
Abbreviation s_fmt_fp := 0x1dc78%Z (only parsing).
Abbreviation s_strerror := 0x1f340%Z (only parsing).
Abbreviation s_wctomb := 0x1f384%Z (only parsing).
Abbreviation s___extenddftf2 := 0x1f4d4%Z (only parsing).
Abbreviation s___signbitl := 0x1f664%Z (only parsing).
Abbreviation s___fpclassifyl := 0x1f66c%Z (only parsing).
Abbreviation s_frexpl := 0x1f6b0%Z (only parsing).
Abbreviation s___cmptf2 := 0x1f788%Z (only parsing).
Abbreviation s___multf3 := 0x1f850%Z (only parsing).
Abbreviation s___floatsitf := 0x1ff50%Z (only parsing).
Abbreviation s_scalbn := 0x20058%Z (only parsing).
Abbreviation s___subtf3 := 0x200f0%Z (only parsing).
Abbreviation s___addtf3 := 0x20100%Z (only parsing).
Abbreviation s___fixunstfsi := 0x20908%Z (only parsing).
Abbreviation s___floatunsitf := 0x2099c%Z (only parsing).
Abbreviation s___fixtfsi := 0x20a88%Z (only parsing).
Abbreviation s___divtf3 := 0x20b30%Z (only parsing).
Abbreviation s_vprintf := 0x21434%Z (only parsing).
Abbreviation s_memcpy := 0x21450%Z (only parsing).
Abbreviation s_memset := 0x21854%Z (only parsing).
Abbreviation s_strnlen := 0x2194c%Z (only parsing).
Abbreviation s_memchr := 0x21990%Z (only parsing).
Abbreviation s___lock := 0x21a5c%Z (only parsing).
Abbreviation s___unlock := 0x21ce4%Z (only parsing).
Abbreviation s___syscall_cp_c := 0x21d58%Z (only parsing).
Abbreviation s___syscall_cp := 0x21d7c%Z (only parsing).
Abbreviation s__exit := 0x21d8c%Z (only parsing).
Abbreviation s_close := 0x21d98%Z (only parsing).
Abbreviation s___lseek := 0x21dec%Z (only parsing).
Abbreviation s_read := 0x21df8%Z (only parsing).
Abbreviation s___init := 0x22e30%Z (only parsing).
Abbreviation s___fini := 0x22e38%Z (only parsing).
Abbreviation s_stderr := 0x22e40%Z (only parsing).
Abbreviation s___dso_handle := 0x23ee8%Z (only parsing).
Abbreviation s_oft_argc := 0x23ef8%Z (only parsing).
Abbreviation s___stderr_used := 0x23ff8%Z (only parsing).
Abbreviation s___stdout_FILE := 0x24000%Z (only parsing).
Abbreviation s___stdout_used := 0x240e8%Z (only parsing).
Abbreviation s___do_init___initialized := 0x24100%Z (only parsing).
Abbreviation s___do_fini___finalized := 0x24148%Z (only parsing).
Abbreviation s_read_stage := 0x24149%Z (only parsing).
Abbreviation s_target_run_initialized := 0x34150%Z (only parsing).
Abbreviation s_oft_in_callback := 0x34154%Z (only parsing).
Abbreviation s____environ := 0x74180%Z (only parsing).
Abbreviation s_finished_atexit := 0x94290%Z (only parsing).
Abbreviation s_exit_exit_lock := 0x944b0%Z (only parsing).
Abbreviation s___stack_chk_guard := 0x944b8%Z (only parsing).
Abbreviation s___sysinfo := 0x944c0%Z (only parsing).
Abbreviation s___progname := 0x944c8%Z (only parsing).
Abbreviation s___progname_full := 0x944d0%Z (only parsing).
Abbreviation s___libc := 0x944d8%Z (only parsing).
Abbreviation s___libc_p1 := 0x944d9%Z (only parsing).
Abbreviation s___libc_p2 := 0x944da%Z (only parsing).
Abbreviation s___libc_p3 := 0x944db%Z (only parsing).
Abbreviation s___libc_p4 := 0x944dc%Z (only parsing).
Abbreviation s___libc_p5 := 0x944dd%Z (only parsing).
Abbreviation s___libc_p6 := 0x944de%Z (only parsing).
Abbreviation s___libc_p7 := 0x944df%Z (only parsing).
Abbreviation s___libc_p8 := 0x944e0%Z (only parsing).
Abbreviation s___libc_p30 := 0x94508%Z (only parsing).
Abbreviation s___libc_p38 := 0x94510%Z (only parsing).
Abbreviation s___hwcap := 0x94540%Z (only parsing).
Abbreviation s___malloc_lock := 0x94548%Z (only parsing).
Abbreviation s___malloc_context := 0x94550%Z (only parsing).
Abbreviation s___malloc_replaced := 0x948f0%Z (only parsing).
Abbreviation s___stdin_used := 0x948f8%Z (only parsing).
Abbreviation s_ofl_lock := 0x94900%Z (only parsing).
Abbreviation s_ofl_head := 0x94908%Z (only parsing).
Module Sec.
Abbreviation s_bss_p10060 := 0x34160%Z (only parsing).
Abbreviation s_rodata := 0x10298%Z (only parsing).
Abbreviation s_rodata_p21a4 := 0x1243c%Z (only parsing).
Abbreviation s_text := 0x147ac%Z (only parsing).
Abbreviation s_got := 0x22e50%Z (only parsing).
Abbreviation s_data := 0x23ee8%Z (only parsing).
Abbreviation s_data_p28 := 0x23f10%Z (only parsing).
Abbreviation s_data_p208 := 0x240f0%Z (only parsing).
Abbreviation s_bss := 0x24100%Z (only parsing).
Abbreviation s_bss_p1 := 0x24101%Z (only parsing).
Abbreviation s_bss_p70818 := 0x94918%Z (only parsing).
Abbreviation s_bss_p70820 := 0x94920%Z (only parsing).
Abbreviation e_bss := 0x94d20%Z (only parsing).
End Sec.
Module Seg.
Abbreviation text := 0x14000%Z (only parsing).
Abbreviation rw := 0x22000%Z (only parsing).
Abbreviation data := 0x23000%Z (only parsing).
Abbreviation top := 0x95000%Z (only parsing).
End Seg.
End OrigUbsan.
