(* Machine-generated data computed from the task's compiled program image.                       
                                                                                               
                                       
                                         
                                                                                                               
                                                                                      
                                                                                                    
                                                                                      
                                                                                                                                       
                                                                     
                                                                     
                                                                     
                                                                     
                                                                                                                                                                  
                                                                                                                                                                              
                                                                                                        
                                                                                                       
                                                                                                         
                                                                                                         
                                                                                              
                                                                            *)
From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

(** * Layout *)
Notation entry_pc := (0x16df0)%Z (only parsing).
Notation phdr_addr := (0x10040)%Z (only parsing).
Notation gp_val := (0x10800)%Z (only parsing).  (* __global_pointer$ *)
Notation tp_val := (0x4c480)%Z (only parsing).  (* builtin_tls         + 200 *)
Notation seg0_lo := (0x10000)%Z (only parsing).  (* r-- *)
Notation seg0_hi := (0x16000)%Z (only parsing).
Notation seg1_lo := (0x16000)%Z (only parsing).  (* r-x *)
Notation seg1_hi := (0x31000)%Z (only parsing).
Notation seg2_lo := (0x31000)%Z (only parsing).  (* rw- *)
Notation seg2_hi := (0x33000)%Z (only parsing).
Notation seg3_lo := (0x33000)%Z (only parsing).  (* rw- *)
Notation seg3_hi := (0x6d000)%Z (only parsing).
Notation img_lo := (0x10000)%Z (only parsing).
Notation img_hi := (0x6d000)%Z (only parsing).  (* Run.reserved_top *)
Notation sec_note__gnu__build_id_lo := (0x10270)%Z (only parsing).  (* .note.gnu.build-id *)
Notation sec_note__gnu__build_id_hi := (0x10294)%Z (only parsing).
Notation sec_rodata_lo := (0x10298)%Z (only parsing).  (* .rodata *)
Notation sec_rodata_hi := (0x147d4)%Z (only parsing).
Notation sec_eh_frame_hdr_lo := (0x147d4)%Z (only parsing).  (* .eh_frame_hdr *)
Notation sec_eh_frame_hdr_hi := (0x14bb0)%Z (only parsing).
Notation sec_eh_frame_lo := (0x14bb0)%Z (only parsing).  (* .eh_frame *)
Notation sec_eh_frame_hi := (0x15df0)%Z (only parsing).
Notation sec_text_lo := (0x16df0)%Z (only parsing).  (* .text *)
Notation sec_text_hi := (0x30ef8)%Z (only parsing).
Notation sec_init_array_lo := (0x31ef8)%Z (only parsing).  (* .init_array *)
Notation sec_init_array_hi := (0x31f00)%Z (only parsing).
Notation sec_fini_array_lo := (0x31f00)%Z (only parsing).  (* .fini_array *)
Notation sec_fini_array_hi := (0x31f08)%Z (only parsing).
Notation sec_data__rel__ro_lo := (0x31f08)%Z (only parsing).  (* .data.rel.ro *)
Notation sec_data__rel__ro_hi := (0x32068)%Z (only parsing).
Notation sec_got_lo := (0x32068)%Z (only parsing).  (* .got *)
Notation sec_got_hi := (0x32100)%Z (only parsing).
Notation sec_relro_padding_lo := (0x32100)%Z (only parsing).  (* .relro_padding *)
Notation sec_relro_padding_hi := (0x33000)%Z (only parsing).
Notation sec_data_lo := (0x33100)%Z (only parsing).  (* .data *)
Notation sec_data_hi := (0x332ec)%Z (only parsing).
Notation sec_bss_lo := (0x332f0)%Z (only parsing).  (* .bss *)
Notation sec_bss_hi := (0x6cd28)%Z (only parsing).

(** * Linker symbols *)
Notation l___fini_array_end := (0x31f08)%Z (only parsing).
Notation l___fini_array_start := (0x31f00)%Z (only parsing).
Notation l___global_pointer_ := (0x10800)%Z (only parsing).
Notation l___init_array_end := (0x31f00)%Z (only parsing).
Notation l___init_array_start := (0x31ef8)%Z (only parsing).

(** * Functions: f_<fn> entry, fz_<fn> size in bytes *)
Notation f__Exit := (0x29694)%Z (only parsing). Notation fz__Exit := (28)%Z (only parsing).  (* GLOBAL *)
Notation f____errno_location := (0x295c4)%Z (only parsing). Notation fz____errno_location := (12)%Z (only parsing).  (* LOCAL __errno_location.c *)
Notation f___addtf3 := (0x2efbc)%Z (only parsing). Notation fz___addtf3 := (1996)%Z (only parsing).  (* LOCAL addtf3.c *)
Notation f___aio_close := (0x2b6e4)%Z (only parsing). Notation fz___aio_close := (4)%Z (only parsing).  (* LOCAL __stdio_close.c *)
Notation f___cmptf2 := (0x2e644)%Z (only parsing). Notation fz___cmptf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___divtf3 := (0x2f9ec)%Z (only parsing). Notation fz___divtf3 := (2308)%Z (only parsing).  (* LOCAL divtf3.c *)
Notation f___do_fini := (0x16eac)%Z (only parsing). Notation fz___do_fini := (144)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation f___do_init := (0x16e38)%Z (only parsing). Notation fz___do_init := (116)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation f___eqtf2 := (0x2e644)%Z (only parsing). Notation fz___eqtf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___errno_location := (0x295c4)%Z (only parsing). Notation fz___errno_location := (12)%Z (only parsing).  (* GLOBAL *)
Notation f___extenddftf2 := (0x2e390)%Z (only parsing). Notation fz___extenddftf2 := (400)%Z (only parsing).  (* LOCAL extenddftf2.c *)
Notation f___fe_getround := (0x2f788)%Z (only parsing). Notation fz___fe_getround := (48)%Z (only parsing).  (* LOCAL fp_mode.c *)
Notation f___fe_raise_inexact := (0x2f7b8)%Z (only parsing). Notation fz___fe_raise_inexact := (12)%Z (only parsing).  (* LOCAL fp_mode.c *)
Notation f___fixtfsi := (0x2f944)%Z (only parsing). Notation fz___fixtfsi := (168)%Z (only parsing).  (* LOCAL fixtfsi.c *)
Notation f___fixunstfsi := (0x2f7c4)%Z (only parsing). Notation fz___fixunstfsi := (148)%Z (only parsing).  (* LOCAL fixunstfsi.c *)
Notation f___floatsitf := (0x2ee0c)%Z (only parsing). Notation fz___floatsitf := (264)%Z (only parsing).  (* LOCAL floatsitf.c *)
Notation f___floatunsitf := (0x2f858)%Z (only parsing). Notation fz___floatunsitf := (236)%Z (only parsing).  (* LOCAL floatunsitf.c *)
Notation f___fpclassifyl := (0x2e528)%Z (only parsing). Notation fz___fpclassifyl := (68)%Z (only parsing).  (* GLOBAL *)
Notation f___funcs_on_exit := (0x295d0)%Z (only parsing). Notation fz___funcs_on_exit := (4)%Z (only parsing).  (* LOCAL exit.c *)
Notation f___fwritex := (0x2b110)%Z (only parsing). Notation fz___fwritex := (312)%Z (only parsing).  (* LOCAL fwrite.c *)
Notation f___init_libc := (0x28ff4)%Z (only parsing). Notation fz___init_libc := (556)%Z (only parsing).  (* LOCAL __libc_start_main.c *)
Notation f___init_ssp := (0x29794)%Z (only parsing). Notation fz___init_ssp := (96)%Z (only parsing).  (* LOCAL __stack_chk_fail.c *)
Notation f___init_tls := (0x29314)%Z (only parsing). Notation fz___init_tls := (688)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation f___lctrans := (0x2e23c)%Z (only parsing). Notation fz___lctrans := (4)%Z (only parsing).  (* LOCAL __lctrans.c *)
Notation f___lctrans__dummy := (0x2e238)%Z (only parsing). Notation fz___lctrans__dummy := (4)%Z (only parsing).  (* LOCAL __lctrans.c, symbol dummy *)
Notation f___lctrans_impl := (0x2e238)%Z (only parsing). Notation fz___lctrans_impl := (4)%Z (only parsing).  (* LOCAL __lctrans.c *)
Notation f___letf2 := (0x2e644)%Z (only parsing). Notation fz___letf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___libc_exit_fini := (0x295d4)%Z (only parsing). Notation fz___libc_exit_fini := (76)%Z (only parsing).  (* LOCAL exit.c *)
Notation f___libc_free := (0x2983c)%Z (only parsing). Notation fz___libc_free := (460)%Z (only parsing).  (* LOCAL free.c *)
Notation f___libc_malloc_impl := (0x2a1c8)%Z (only parsing). Notation fz___libc_malloc_impl := (880)%Z (only parsing).  (* LOCAL malloc.c *)
Notation f___libc_start_init := (0x29220)%Z (only parsing). Notation fz___libc_start_init := (76)%Z (only parsing).  (* LOCAL __libc_start_main.c *)
Notation f___libc_start_main := (0x2926c)%Z (only parsing). Notation fz___libc_start_main := (96)%Z (only parsing).  (* GLOBAL *)
Notation f___libc_start_main__dummy := (0x28ff0)%Z (only parsing). Notation fz___libc_start_main__dummy := (4)%Z (only parsing).  (* LOCAL __libc_start_main.c, symbol dummy *)
Notation f___lock := (0x30b34)%Z (only parsing). Notation fz___lock := (648)%Z (only parsing).  (* LOCAL __lock.c *)
Notation f___lockfile := (0x2b4f8)%Z (only parsing). Notation fz___lockfile := (252)%Z (only parsing).  (* LOCAL __lockfile.c *)
Notation f___lseek := (0x30eb8)%Z (only parsing). Notation fz___lseek := (12)%Z (only parsing).  (* LOCAL lseek.c *)
Notation f___lttf2 := (0x2e644)%Z (only parsing). Notation fz___lttf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___malloc_alloc_meta := (0x29ef0)%Z (only parsing). Notation fz___malloc_alloc_meta := (728)%Z (only parsing).  (* LOCAL malloc.c *)
Notation f___mmap := (0x2af30)%Z (only parsing). Notation fz___mmap := (236)%Z (only parsing).  (* LOCAL mmap.c *)
Notation f___mprotect := (0x2b01c)%Z (only parsing). Notation fz___mprotect := (72)%Z (only parsing).  (* LOCAL mprotect.c *)
Notation f___multf3 := (0x2e70c)%Z (only parsing). Notation fz___multf3 := (1792)%Z (only parsing).  (* LOCAL multf3.c *)
Notation f___munmap := (0x2b064)%Z (only parsing). Notation fz___munmap := (72)%Z (only parsing).  (* LOCAL munmap.c *)
Notation f___netf2 := (0x2e644)%Z (only parsing). Notation fz___netf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___ofl_lock := (0x2b654)%Z (only parsing). Notation fz___ofl_lock := (48)%Z (only parsing).  (* LOCAL ofl.c *)
Notation f___set_thread_area := (0x30e58)%Z (only parsing). Notation fz___set_thread_area := (12)%Z (only parsing).  (* LOCAL default_attr.c, derived *)
Notation f___signbitl := (0x2e520)%Z (only parsing). Notation fz___signbitl := (8)%Z (only parsing).  (* GLOBAL *)
Notation f___stack_chk_fail := (0x297f4)%Z (only parsing). Notation fz___stack_chk_fail := (8)%Z (only parsing).  (* GLOBAL *)
Notation f___stack_chk_fail_local := (0x297f4)%Z (only parsing). Notation fz___stack_chk_fail_local := (8)%Z (only parsing).  (* LOCAL __stack_chk_fail.c *)
Notation f___stdio_close := (0x2b6e8)%Z (only parsing). Notation fz___stdio_close := (44)%Z (only parsing).  (* LOCAL __stdio_close.c *)
Notation f___stdio_close__dummy := (0x2b6e4)%Z (only parsing). Notation fz___stdio_close__dummy := (4)%Z (only parsing).  (* LOCAL __stdio_close.c, symbol dummy *)
Notation f___stdio_exit := (0x2b354)%Z (only parsing). Notation fz___stdio_exit := (420)%Z (only parsing).  (* LOCAL __stdio_exit.c *)
Notation f___stdio_exit_needed := (0x2b354)%Z (only parsing). Notation fz___stdio_exit_needed := (420)%Z (only parsing).  (* LOCAL __stdio_exit.c *)
Notation f___stdio_seek := (0x2b8a4)%Z (only parsing). Notation fz___stdio_seek := (8)%Z (only parsing).  (* LOCAL __stdio_seek.c *)
Notation f___stdio_write := (0x2b714)%Z (only parsing). Notation fz___stdio_write := (400)%Z (only parsing).  (* LOCAL __stdio_write.c *)
Notation f___stdout_write := (0x2b8ac)%Z (only parsing). Notation fz___stdout_write := (160)%Z (only parsing).  (* LOCAL __stdout_write.c *)
Notation f___subtf3 := (0x2efac)%Z (only parsing). Notation fz___subtf3 := (16)%Z (only parsing).  (* LOCAL subtf3.c *)
Notation f___syscall_cp := (0x30e54)%Z (only parsing). Notation fz___syscall_cp := (4)%Z (only parsing).  (* LOCAL __syscall_cp.c *)
Notation f___syscall_cp_c := (0x30e30)%Z (only parsing). Notation fz___syscall_cp_c := (36)%Z (only parsing).  (* LOCAL __syscall_cp.c *)
Notation f___syscall_ret := (0x297fc)%Z (only parsing). Notation fz___syscall_ret := (56)%Z (only parsing).  (* LOCAL syscall_ret.c *)
Notation f___towrite := (0x2b300)%Z (only parsing). Notation fz___towrite := (84)%Z (only parsing).  (* LOCAL __towrite.c *)
Notation f___unlock := (0x30dbc)%Z (only parsing). Notation fz___unlock := (116)%Z (only parsing).  (* LOCAL __lock.c *)
Notation f___unlockfile := (0x2b5f4)%Z (only parsing). Notation fz___unlockfile := (96)%Z (only parsing).  (* LOCAL __lockfile.c *)
Notation f___vm_wait := (0x2af2c)%Z (only parsing). Notation fz___vm_wait := (4)%Z (only parsing).  (* LOCAL mmap.c *)
Notation f__fini := (0x295d0)%Z (only parsing). Notation fz__fini := (4)%Z (only parsing).  (* WEAK *)
Notation f__init := (0x28ff0)%Z (only parsing). Notation fz__init := (4)%Z (only parsing).  (* WEAK *)
Notation f__start := (0x16df0)%Z (only parsing). Notation fz__start := (28)%Z (only parsing).  (* GLOBAL, derived *)
Notation f__start_c := (0x16e0c)%Z (only parsing). Notation fz__start_c := (44)%Z (only parsing).  (* LOCAL crt1.c *)
Notation f__tr_align := (0x26e30)%Z (only parsing). Notation fz__tr_align := (364)%Z (only parsing).  (* LOCAL trees.c *)
Notation f__tr_flush_bits := (0x26d98)%Z (only parsing). Notation fz__tr_flush_bits := (152)%Z (only parsing).  (* LOCAL trees.c *)
Notation f__tr_flush_block := (0x26f9c)%Z (only parsing). Notation fz__tr_flush_block := (2484)%Z (only parsing).  (* LOCAL trees.c *)
Notation f__tr_init := (0x26a54)%Z (only parsing). Notation fz__tr_init := (92)%Z (only parsing).  (* LOCAL trees.c *)
Notation f__tr_stored_block := (0x26bc0)%Z (only parsing). Notation fz__tr_stored_block := (472)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_adler32 := (0x1c7f4)%Z (only parsing). Notation fz_adler32 := (12)%Z (only parsing).  (* GLOBAL *)
Notation f_adler32_combine := (0x1c800)%Z (only parsing). Notation fz_adler32_combine := (264)%Z (only parsing).  (* GLOBAL *)
Notation f_adler32_z := (0x1c430)%Z (only parsing). Notation fz_adler32_z := (964)%Z (only parsing).  (* GLOBAL *)
Notation f_alloc_slot := (0x2a538)%Z (only parsing). Notation fz_alloc_slot := (2212)%Z (only parsing).  (* LOCAL malloc.c *)
Notation f_build_tree := (0x27950)%Z (only parsing). Notation fz_build_tree := (2396)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_close := (0x30e64)%Z (only parsing). Notation fz_close := (84)%Z (only parsing).  (* GLOBAL *)
Notation f_compress := (0x1ca94)%Z (only parsing). Notation fz_compress := (60)%Z (only parsing).  (* GLOBAL *)
Notation f_compress2 := (0x1ca5c)%Z (only parsing). Notation fz_compress2 := (56)%Z (only parsing).  (* GLOBAL *)
Notation f_compress2_z := (0x1c908)%Z (only parsing). Notation fz_compress2_z := (340)%Z (only parsing).  (* GLOBAL *)
Notation f_compressBound := (0x1cad0)%Z (only parsing). Notation fz_compressBound := (44)%Z (only parsing).  (* GLOBAL *)
Notation f_compress_block := (0x282ac)%Z (only parsing). Notation fz_compress_block := (1108)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_crc32 := (0x1d160)%Z (only parsing). Notation fz_crc32 := (12)%Z (only parsing).  (* GLOBAL *)
Notation f_crc32_combine := (0x1d294)%Z (only parsing). Notation fz_crc32_combine := (252)%Z (only parsing).  (* GLOBAL *)
Notation f_crc32_combine_gen := (0x1d16c)%Z (only parsing). Notation fz_crc32_combine_gen := (180)%Z (only parsing).  (* GLOBAL *)
Notation f_crc32_combine_op := (0x1d220)%Z (only parsing). Notation fz_crc32_combine_op := (116)%Z (only parsing).  (* GLOBAL *)
Notation f_crc32_z := (0x1cafc)%Z (only parsing). Notation fz_crc32_z := (1636)%Z (only parsing).  (* GLOBAL *)
Notation f_default_malloc := (0x29838)%Z (only parsing). Notation fz_default_malloc := (4)%Z (only parsing).  (* LOCAL lite_malloc.c *)
Notation f_deflate := (0x1e64c)%Z (only parsing). Notation fz_deflate := (4096)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateBound := (0x1f954)%Z (only parsing). Notation fz_deflateBound := (4)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateBound_z := (0x1f778)%Z (only parsing). Notation fz_deflateBound_z := (476)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateCopy := (0x20ba8)%Z (only parsing). Notation fz_deflateCopy := (744)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateEnd := (0x1d6e4)%Z (only parsing). Notation fz_deflateEnd := (304)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateGetDictionary := (0x1df70)%Z (only parsing). Notation fz_deflateGetDictionary := (228)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateInit2_ := (0x1d3ac)%Z (only parsing). Notation fz_deflateInit2_ := (824)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateInit_ := (0x1d390)%Z (only parsing). Notation fz_deflateInit_ := (28)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateParams := (0x1e45c)%Z (only parsing). Notation fz_deflateParams := (496)%Z (only parsing).  (* GLOBAL *)
Notation f_deflatePending := (0x1e238)%Z (only parsing). Notation fz_deflatePending := (168)%Z (only parsing).  (* GLOBAL *)
Notation f_deflatePrime := (0x1e2e0)%Z (only parsing). Notation fz_deflatePrime := (380)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateReset := (0x1d814)%Z (only parsing). Notation fz_deflateReset := (244)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateResetKeep := (0x1e054)%Z (only parsing). Notation fz_deflateResetKeep := (356)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateSetDictionary := (0x1d908)%Z (only parsing). Notation fz_deflateSetDictionary := (692)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateSetHeader := (0x1e1b8)%Z (only parsing). Notation fz_deflateSetHeader := (128)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateTune := (0x1f6f8)%Z (only parsing). Notation fz_deflateTune := (128)%Z (only parsing).  (* GLOBAL *)
Notation f_deflate_fast := (0x20e90)%Z (only parsing). Notation fz_deflate_fast := (1672)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_deflate_huff := (0x201f0)%Z (only parsing). Notation fz_deflate_huff := (944)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_deflate_rle := (0x205a0)%Z (only parsing). Notation fz_deflate_rle := (1544)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_deflate_slow := (0x21518)%Z (only parsing). Notation fz_deflate_slow := (2120)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_deflate_stored := (0x1fa00)%Z (only parsing). Notation fz_deflate_stored := (2032)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_dsl_cstr := (0x1c064)%Z (only parsing). Notation fz_dsl_cstr := (136)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_frame_hdr := (0x1b030)%Z (only parsing). Notation fz_dsl_frame_hdr := (180)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_hclear := (0x1b0e4)%Z (only parsing). Notation fz_dsl_hclear := (68)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_hget := (0x1c344)%Z (only parsing). Notation fz_dsl_hget := (112)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_hput := (0x1bc78)%Z (only parsing). Notation fz_dsl_hput := (160)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_note := (0x1b984)%Z (only parsing). Notation fz_dsl_note := (72)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_report := (0x1b9cc)%Z (only parsing). Notation fz_dsl_report := (80)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_ser_str := (0x1b7f8)%Z (only parsing). Notation fz_dsl_ser_str := (260)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_ser_u32 := (0x1b760)%Z (only parsing). Notation fz_dsl_ser_u32 := (152)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_serialize := (0x1b1e4)%Z (only parsing). Notation fz_dsl_serialize := (1124)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_take := (0x1bfd4)%Z (only parsing). Notation fz_dsl_take := (144)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_u16 := (0x1b70c)%Z (only parsing). Notation fz_dsl_u16 := (84)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_vnote := (0x1b128)%Z (only parsing). Notation fz_dsl_vnote := (72)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_vnote_v := (0x1b648)%Z (only parsing). Notation fz_dsl_vnote_v := (196)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_vop_u64 := (0x1b170)%Z (only parsing). Notation fz_dsl_vop_u64 := (116)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_zalloc := (0x1b8fc)%Z (only parsing). Notation fz_dsl_zalloc := (136)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_enframe := (0x2addc)%Z (only parsing). Notation fz_enframe := (336)%Z (only parsing).  (* LOCAL malloc.c *)
Notation f_exit := (0x29620)%Z (only parsing). Notation fz_exit := (116)%Z (only parsing).  (* GLOBAL *)
Notation f_exit__dummy := (0x295d0)%Z (only parsing). Notation fz_exit__dummy := (4)%Z (only parsing).  (* LOCAL exit.c, symbol dummy *)
Notation f_fa_zalloc_hook := (0x1c3b4)%Z (only parsing). Notation fz_fa_zalloc_hook := (108)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_fa_zfree_hook := (0x1c420)%Z (only parsing). Notation fz_fa_zfree_hook := (16)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_fill_window := (0x1dbbc)%Z (only parsing). Notation fz_fill_window := (948)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_flush_pending := (0x1f958)%Z (only parsing). Notation fz_flush_pending := (168)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_fmt_fp := (0x2cb34)%Z (only parsing). Notation fz_fmt_fp := (5832)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation f_fprintf := (0x2b0ac)%Z (only parsing). Notation fz_fprintf := (100)%Z (only parsing).  (* GLOBAL *)
Notation f_free := (0x29834)%Z (only parsing). Notation fz_free := (4)%Z (only parsing).  (* GLOBAL *)
Notation f_frexpl := (0x2e56c)%Z (only parsing). Notation fz_frexpl := (216)%Z (only parsing).  (* GLOBAL *)
Notation f_fwrite := (0x2b248)%Z (only parsing). Notation fz_fwrite := (184)%Z (only parsing).  (* GLOBAL *)
Notation f_fwrite_unlocked := (0x2b248)%Z (only parsing). Notation fz_fwrite_unlocked := (184)%Z (only parsing).  (* WEAK *)
Notation f_get_meta := (0x29a08)%Z (only parsing). Notation fz_get_meta := (272)%Z (only parsing).  (* LOCAL free.c *)
Notation f_ib_in := (0x1c2a0)%Z (only parsing). Notation fz_ib_in := (48)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_ib_out := (0x1c2d0)%Z (only parsing). Notation fz_ib_out := (116)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_inflate := (0x225e0)%Z (only parsing). Notation fz_inflate := (7612)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateBack := (0x24df8)%Z (only parsing). Notation fz_inflateBack := (3968)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateBackEnd := (0x25d78)%Z (only parsing). Notation fz_inflateBackEnd := (72)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateBackInit_ := (0x24cf0)%Z (only parsing). Notation fz_inflateBackInit_ := (264)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateCopy := (0x24a70)%Z (only parsing). Notation fz_inflateCopy := (464)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateEnd := (0x244f8)%Z (only parsing). Notation fz_inflateEnd := (156)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateGetDictionary := (0x24594)%Z (only parsing). Notation fz_inflateGetDictionary := (216)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateGetHeader := (0x24780)%Z (only parsing). Notation fz_inflateGetHeader := (100)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateInit2_ := (0x2224c)%Z (only parsing). Notation fz_inflateInit2_ := (396)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateInit_ := (0x223d8)%Z (only parsing). Notation fz_inflateInit_ := (344)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateMark := (0x24c40)%Z (only parsing). Notation fz_inflateMark := (176)%Z (only parsing).  (* GLOBAL *)
Notation f_inflatePrime := (0x22530)%Z (only parsing). Notation fz_inflatePrime := (176)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateReset := (0x21fb8)%Z (only parsing). Notation fz_inflateReset := (388)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateReset2 := (0x2213c)%Z (only parsing). Notation fz_inflateReset2 := (272)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateSetDictionary := (0x2466c)%Z (only parsing). Notation fz_inflateSetDictionary := (276)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateSync := (0x247e4)%Z (only parsing). Notation fz_inflateSync := (652)%Z (only parsing).  (* GLOBAL *)
Notation f_inflate_fast := (0x264f8)%Z (only parsing). Notation fz_inflate_fast := (1372)%Z (only parsing).  (* LOCAL inffast.c *)
Notation f_inflate_fixed := (0x264cc)%Z (only parsing). Notation fz_inflate_fixed := (44)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation f_inflate_table := (0x25dc0)%Z (only parsing). Notation fz_inflate_table := (1804)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation f_init_block := (0x26ab0)%Z (only parsing). Notation fz_init_block := (272)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_keep := (0x1bb5c)%Z (only parsing). Notation fz_keep := (172)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_libc_exit_fini := (0x295d4)%Z (only parsing). Notation fz_libc_exit_fini := (76)%Z (only parsing).  (* LOCAL exit.c *)
Notation f_libc_start_init := (0x29220)%Z (only parsing). Notation fz_libc_start_init := (76)%Z (only parsing).  (* LOCAL __libc_start_main.c *)
Notation f_libc_start_main_stage2 := (0x292cc)%Z (only parsing). Notation fz_libc_start_main_stage2 := (72)%Z (only parsing).  (* LOCAL __libc_start_main.c *)
Notation f_longest_match := (0x21d60)%Z (only parsing). Notation fz_longest_match := (600)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_lseek := (0x30eb8)%Z (only parsing). Notation fz_lseek := (12)%Z (only parsing).  (* WEAK *)
Notation f_main := (0x16f3c)%Z (only parsing). Notation fz_main := (708)%Z (only parsing).  (* GLOBAL *)
Notation f_malloc := (0x29838)%Z (only parsing). Notation fz_malloc := (4)%Z (only parsing).  (* WEAK *)
Notation f_memchr := (0x30a68)%Z (only parsing). Notation fz_memchr := (204)%Z (only parsing).  (* GLOBAL *)
Notation f_memcpy := (0x30498)%Z (only parsing). Notation fz_memcpy := (1028)%Z (only parsing).  (* GLOBAL *)
Notation f_memset := (0x3089c)%Z (only parsing). Notation fz_memset := (248)%Z (only parsing).  (* GLOBAL *)
Notation f_mmap := (0x2af30)%Z (only parsing). Notation fz_mmap := (236)%Z (only parsing).  (* WEAK *)
Notation f_mmap__dummy := (0x2af2c)%Z (only parsing). Notation fz_mmap__dummy := (4)%Z (only parsing).  (* LOCAL mmap.c, symbol dummy *)
Notation f_mprotect := (0x2b01c)%Z (only parsing). Notation fz_mprotect := (72)%Z (only parsing).  (* WEAK *)
Notation f_munmap := (0x2b064)%Z (only parsing). Notation fz_munmap := (72)%Z (only parsing).  (* WEAK *)
Notation f_nontrivial_free := (0x29b18)%Z (only parsing). Notation fz_nontrivial_free := (984)%Z (only parsing).  (* LOCAL free.c *)
Notation f_note_msg := (0x1bc08)%Z (only parsing). Notation fz_note_msg := (112)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_open := (0x296b0)%Z (only parsing). Notation fz_open := (228)%Z (only parsing).  (* GLOBAL *)
Notation f_pad := (0x2ca60)%Z (only parsing). Notation fz_pad := (212)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation f_pop_arg := (0x2c92c)%Z (only parsing). Notation fz_pop_arg := (308)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation f_printf_core := (0x2bafc)%Z (only parsing). Notation fz_printf_core := (3632)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation f_read := (0x30ec4)%Z (only parsing). Notation fz_read := (52)%Z (only parsing).  (* GLOBAL *)
Notation f_scalbn := (0x2ef14)%Z (only parsing). Notation fz_scalbn := (152)%Z (only parsing).  (* GLOBAL *)
Notation f_sccp := (0x30e30)%Z (only parsing). Notation fz_sccp := (36)%Z (only parsing).  (* LOCAL __syscall_cp.c *)
Notation f_send_tree := (0x28700)%Z (only parsing). Notation fz_send_tree := (1392)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_slide_hash := (0x1f64c)%Z (only parsing). Notation fz_slide_hash := (172)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_sn_write := (0x303bc)%Z (only parsing). Notation fz_sn_write := (220)%Z (only parsing).  (* LOCAL vsnprintf.c *)
Notation f_snprintf := (0x2b684)%Z (only parsing). Notation fz_snprintf := (96)%Z (only parsing).  (* GLOBAL *)
Notation f_stage_bytes := (0x1ba1c)%Z (only parsing). Notation fz_stage_bytes := (320)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_static_init_tls := (0x29314)%Z (only parsing). Notation fz_static_init_tls := (688)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation f_strerror := (0x2e1fc)%Z (only parsing). Notation fz_strerror := (60)%Z (only parsing).  (* GLOBAL *)
Notation f_strlen := (0x30994)%Z (only parsing). Notation fz_strlen := (144)%Z (only parsing).  (* GLOBAL *)
Notation f_strnlen := (0x30a24)%Z (only parsing). Notation fz_strnlen := (68)%Z (only parsing).  (* GLOBAL *)
Notation f_target_alloc_count := (0x17224)%Z (only parsing). Notation fz_target_alloc_count := (4)%Z (only parsing).  (* GLOBAL *)
Notation f_target_alloc_init := (0x17200)%Z (only parsing). Notation fz_target_alloc_init := (36)%Z (only parsing).  (* GLOBAL *)
Notation f_target_run := (0x17228)%Z (only parsing). Notation fz_target_run := (15880)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_arm := (0x28ebc)%Z (only parsing). Notation fz_tramp_alloc_arm := (28)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_count := (0x28f94)%Z (only parsing). Notation fz_tramp_alloc_count := (12)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_deny := (0x28f30)%Z (only parsing). Notation fz_tramp_alloc_deny := (100)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_extend := (0x28ed8)%Z (only parsing). Notation fz_tramp_alloc_extend := (88)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_raw_malloc := (0x28fa0)%Z (only parsing). Notation fz_tramp_alloc_raw_malloc := (4)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_malloc := (0x28fa4)%Z (only parsing). Notation fz_tramp_malloc := (76)%Z (only parsing).  (* GLOBAL *)
Notation f_uncompress := (0x28e50)%Z (only parsing). Notation fz_uncompress := (64)%Z (only parsing).  (* GLOBAL *)
Notation f_uncompress2 := (0x28df8)%Z (only parsing). Notation fz_uncompress2 := (88)%Z (only parsing).  (* GLOBAL *)
Notation f_uncompress2_z := (0x28c70)%Z (only parsing). Notation fz_uncompress2_z := (392)%Z (only parsing).  (* GLOBAL *)
Notation f_updatewindow := (0x2439c)%Z (only parsing). Notation fz_updatewindow := (348)%Z (only parsing).  (* LOCAL inflate.c *)
Notation f_vfprintf := (0x2b94c)%Z (only parsing). Notation fz_vfprintf := (432)%Z (only parsing).  (* GLOBAL *)
Notation f_vsnprintf := (0x302f0)%Z (only parsing). Notation fz_vsnprintf := (204)%Z (only parsing).  (* GLOBAL *)
Notation f_want_def := (0x1bd18)%Z (only parsing). Notation fz_want_def := (700)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_want_inf := (0x1c0ec)%Z (only parsing). Notation fz_want_inf := (436)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_wcrtomb := (0x2e264)%Z (only parsing). Notation fz_wcrtomb := (300)%Z (only parsing).  (* GLOBAL *)
Notation f_wctomb := (0x2e240)%Z (only parsing). Notation fz_wctomb := (36)%Z (only parsing).  (* GLOBAL *)
Notation f_zcalloc := (0x28ea4)%Z (only parsing). Notation fz_zcalloc := (16)%Z (only parsing).  (* LOCAL zutil.c *)
Notation f_zcfree := (0x28eb4)%Z (only parsing). Notation fz_zcfree := (8)%Z (only parsing).  (* LOCAL zutil.c *)
Notation f_zlibCompileFlags := (0x28e9c)%Z (only parsing). Notation fz_zlibCompileFlags := (8)%Z (only parsing).  (* GLOBAL *)
Notation f_zlibVersion := (0x28e90)%Z (only parsing). Notation fz_zlibVersion := (12)%Z (only parsing).  (* GLOBAL *)

(** * Objects: d_<obj> address, dz_<obj> size in bytes *)
Notation d___EH_FRAME_LIST_END__ := (0x14bb0)%Z (only parsing). Notation dz___EH_FRAME_LIST_END__ := (4)%Z (only parsing).  (* LOCAL crtend.c *)
Notation d___EH_FRAME_LIST__ := (0x14bb0)%Z (only parsing). Notation dz___EH_FRAME_LIST__ := (0)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d____environ := (0x4c3b0)%Z (only parsing). Notation dz____environ := (8)%Z (only parsing).  (* WEAK *)
Notation d___default_stacksize := (0x332e8)%Z (only parsing). Notation dz___default_stacksize := (4)%Z (only parsing).  (* LOCAL default_attr.c *)
Notation d___do_fini____finalized := (0x33338)%Z (only parsing). Notation dz___do_fini____finalized := (1)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___do_init____initialized := (0x332f0)%Z (only parsing). Notation dz___do_init____initialized := (1)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___do_init____object := (0x332f8)%Z (only parsing). Notation dz___do_init____object := (64)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___dso_handle := (0x33100)%Z (only parsing). Notation dz___dso_handle := (8)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___environ := (0x4c3b0)%Z (only parsing). Notation dz___environ := (8)%Z (only parsing).  (* GLOBAL *)
Notation d___fini := (0x31f00)%Z (only parsing). Notation dz___fini := (8)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___hwcap := (0x6c550)%Z (only parsing). Notation dz___hwcap := (8)%Z (only parsing).  (* LOCAL libc.c *)
Notation d___init := (0x31ef8)%Z (only parsing). Notation dz___init := (8)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___libc := (0x6c4e8)%Z (only parsing). Notation dz___libc := (104)%Z (only parsing).  (* LOCAL libc.c *)
Notation d___malloc_context := (0x6c560)%Z (only parsing). Notation dz___malloc_context := (928)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d___malloc_lock := (0x6c558)%Z (only parsing). Notation dz___malloc_lock := (4)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d___malloc_size_classes := (0x13b70)%Z (only parsing). Notation dz___malloc_size_classes := (96)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d___progname := (0x6c4d8)%Z (only parsing). Notation dz___progname := (8)%Z (only parsing).  (* GLOBAL *)
Notation d___progname_full := (0x6c4e0)%Z (only parsing). Notation dz___progname_full := (8)%Z (only parsing).  (* GLOBAL *)
Notation d___stack_chk_guard := (0x6c4c8)%Z (only parsing). Notation dz___stack_chk_guard := (8)%Z (only parsing).  (* GLOBAL *)
Notation d___stderr_FILE := (0x33108)%Z (only parsing). Notation dz___stderr_FILE := (232)%Z (only parsing).  (* LOCAL stderr.c *)
Notation d___stderr_used := (0x331f0)%Z (only parsing). Notation dz___stderr_used := (8)%Z (only parsing).  (* LOCAL stderr.c *)
Notation d___stdin_used := (0x6c900)%Z (only parsing). Notation dz___stdin_used := (8)%Z (only parsing).  (* LOCAL __stdio_exit.c *)
Notation d___stdout_FILE := (0x331f8)%Z (only parsing). Notation dz___stdout_FILE := (232)%Z (only parsing).  (* LOCAL stdout.c *)
Notation d___stdout_used := (0x332e0)%Z (only parsing). Notation dz___stdout_used := (8)%Z (only parsing).  (* LOCAL stdout.c *)
Notation d___sysinfo := (0x6c4d0)%Z (only parsing). Notation dz___sysinfo := (8)%Z (only parsing).  (* LOCAL defsysinfo.c *)
Notation d___thread_list_lock := (0x6c488)%Z (only parsing). Notation dz___thread_list_lock := (4)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation d__dist_code := (0x130c2)%Z (only parsing). Notation dz__dist_code := (512)%Z (only parsing).  (* LOCAL trees.c *)
Notation d__environ := (0x4c3b0)%Z (only parsing). Notation dz__environ := (8)%Z (only parsing).  (* WEAK *)
Notation d__length_code := (0x132c2)%Z (only parsing). Notation dz__length_code := (256)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_base_dist := (0x13a7c)%Z (only parsing). Notation dz_base_dist := (120)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_base_length := (0x13a08)%Z (only parsing). Notation dz_base_length := (116)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_bl_order := (0x139f4)%Z (only parsing). Notation dz_bl_order := (19)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_builtin_tls := (0x4c3b8)%Z (only parsing). Notation dz_builtin_tls := (131280)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation d_configuration_table := (0x31f08)%Z (only parsing). Notation dz_configuration_table := (160)%Z (only parsing).  (* LOCAL deflate.c *)
Notation d_crc_braid_table := (0x115b0)%Z (only parsing). Notation dz_crc_braid_table := (4096)%Z (only parsing).  (* LOCAL crc32.c *)
Notation d_crc_table := (0x111b0)%Z (only parsing). Notation dz_crc_table := (1024)%Z (only parsing).  (* LOCAL crc32.c *)
Notation d_distfix := (0x13042)%Z (only parsing). Notation dz_distfix := (128)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_dsl_alloc_armed := (0x4b340)%Z (only parsing). Notation dz_dsl_alloc_armed := (1)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_dsl_step__flushes := (0x11164)%Z (only parsing). Notation dz_dsl_step__flushes := (28)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_dsl_step__flushes__61 := (0x11180)%Z (only parsing). Notation dz_dsl_step__flushes__61 := (20)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_dummy_file := (0x6c900)%Z (only parsing). Notation dz_dummy_file := (8)%Z (only parsing).  (* LOCAL __stdio_exit.c *)
Notation d_environ := (0x4c3b0)%Z (only parsing). Notation dz_environ := (8)%Z (only parsing).  (* WEAK *)
Notation d_errmsgidx := (0x146c0)%Z (only parsing). Notation dz_errmsgidx := (264)%Z (only parsing).  (* LOCAL strerror.c *)
Notation d_errmsgstr := (0x13f18)%Z (only parsing). Notation dz_errmsgstr := (1960)%Z (only parsing).  (* LOCAL strerror.c *)
Notation d_exit__exit_lock := (0x6c4c0)%Z (only parsing). Notation dz_exit__exit_lock := (4)%Z (only parsing).  (* LOCAL exit.c *)
Notation d_extra_blbits := (0x139a8)%Z (only parsing). Notation dz_extra_blbits := (76)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_extra_dbits := (0x13930)%Z (only parsing). Notation dz_extra_dbits := (120)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_extra_lbits := (0x138bc)%Z (only parsing). Notation dz_extra_lbits := (116)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_fa_n := (0x4333c)%Z (only parsing). Notation dz_fa_n := (4)%Z (only parsing).  (* GLOBAL *)
Notation d_fa_ready := (0x4b344)%Z (only parsing). Notation dz_fa_ready := (1)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_ihdr := (0x4b368)%Z (only parsing). Notation dz_ihdr := (48)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_inflateBack__order := (0x12720)%Z (only parsing). Notation dz_inflateBack__order := (38)%Z (only parsing).  (* LOCAL infback.c *)
Notation d_inflate__order := (0x126ac)%Z (only parsing). Notation dz_inflate__order := (38)%Z (only parsing).  (* LOCAL inflate.c *)
Notation d_inflate_table__dbase := (0x127c2)%Z (only parsing). Notation dz_inflate_table__dbase := (64)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_inflate_table__dext := (0x12802)%Z (only parsing). Notation dz_inflate_table__dext := (64)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_inflate_table__lbase := (0x12746)%Z (only parsing). Notation dz_inflate_table__lbase := (62)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_inflate_table__lext := (0x12784)%Z (only parsing). Notation dz_inflate_table__lext := (62)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_lenfix := (0x12842)%Z (only parsing). Notation dz_lenfix := (2048)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_main_tls := (0x6c490)%Z (only parsing). Notation dz_main_tls := (48)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation d_med_cnt_tab := (0x13beb)%Z (only parsing). Notation dz_med_cnt_tab := (4)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d_ofl_head := (0x6c910)%Z (only parsing). Notation dz_ofl_head := (8)%Z (only parsing).  (* LOCAL ofl.c *)
Notation d_ofl_lock := (0x6c908)%Z (only parsing). Notation dz_ofl_lock := (4)%Z (only parsing).  (* LOCAL ofl.c *)
Notation d_program_invocation_name := (0x6c4e0)%Z (only parsing). Notation dz_program_invocation_name := (8)%Z (only parsing).  (* WEAK *)
Notation d_program_invocation_short_name := (0x6c4d8)%Z (only parsing). Notation dz_program_invocation_short_name := (8)%Z (only parsing).  (* WEAK *)
Notation d_read_stage := (0x33339)%Z (only parsing). Notation dz_read_stage := (65536)%Z (only parsing).  (* LOCAL cli.c *)
Notation d_sc_dict := (0x4b358)%Z (only parsing). Notation dz_sc_dict := (8)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_sc_in := (0x4b348)%Z (only parsing). Notation dz_sc_in := (8)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_sc_out := (0x4b350)%Z (only parsing). Notation dz_sc_out := (8)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_sc_win := (0x4b360)%Z (only parsing). Notation dz_sc_win := (8)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_ser_win := (0x43340)%Z (only parsing). Notation dz_ser_win := (32768)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_small_cnt_tab := (0x13bd0)%Z (only parsing). Notation dz_small_cnt_tab := (27)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d_states := (0x13d38)%Z (only parsing). Notation dz_states := (464)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation d_static_bl_desc := (0x31fe8)%Z (only parsing). Notation dz_static_bl_desc := (32)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_static_d_desc := (0x31fc8)%Z (only parsing). Notation dz_static_d_desc := (32)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_static_dtree := (0x13842)%Z (only parsing). Notation dz_static_dtree := (120)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_static_init_tls__msg := (0x13af4)%Z (only parsing). Notation dz_static_init_tls__msg := (92)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation d_static_l_desc := (0x31fa8)%Z (only parsing). Notation dz_static_l_desc := (32)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_static_ltree := (0x133c2)%Z (only parsing). Notation dz_static_ltree := (1152)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_stderr := (0x32058)%Z (only parsing). Notation dz_stderr := (8)%Z (only parsing).  (* GLOBAL *)
Notation d_stderr__buf := (0x6c918)%Z (only parsing). Notation dz_stderr__buf := (8)%Z (only parsing).  (* LOCAL stderr.c, symbol buf *)
Notation d_stdout := (0x32060)%Z (only parsing). Notation dz_stdout := (8)%Z (only parsing).  (* GLOBAL *)
Notation d_stdout__buf := (0x6c920)%Z (only parsing). Notation dz_stdout__buf := (1032)%Z (only parsing).  (* LOCAL stdout.c, symbol buf *)
Notation d_tramp_armed := (0x4c398)%Z (only parsing). Notation dz_tramp_armed := (1)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_tramp_bits32 := (0x4c39c)%Z (only parsing). Notation dz_tramp_bits32 := (4)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_tramp_ext := (0x4b398)%Z (only parsing). Notation dz_tramp_ext := (4096)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_tramp_ext_len := (0x4c3a8)%Z (only parsing). Notation dz_tramp_ext_len := (8)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_tramp_n := (0x4c3a0)%Z (only parsing). Notation dz_tramp_n := (4)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_x2n_table := (0x125b0)%Z (only parsing). Notation dz_x2n_table := (128)%Z (only parsing).  (* LOCAL crc32.c *)
Notation d_xdigits := (0x13f08)%Z (only parsing). Notation dz_xdigits := (16)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation d_z_errmsg := (0x32008)%Z (only parsing). Notation dz_z_errmsg := (80)%Z (only parsing).  (* GLOBAL *)

(** * Anonymous data addressed by code: a_<fn>_<k> *)
Notation a___do_fini_1 := (0x32098)%Z (only parsing).  (* .got 8-byte datum 0000000000000000 *)
Notation a___do_fini_2 := (0x320a0)%Z (only parsing).  (* .got 8-byte datum 0000000000000000 *)
Notation a___do_init_1 := (0x32090)%Z (only parsing).  (* .got 8-byte datum 0000000000000000 *)
Notation a___fe_getround_1 := (0x147c8)%Z (only parsing).  (* .rodata bytes 030000000100000002000000011b033b *)
Notation a___init_libc_1 := (0x320c0)%Z (only parsing).  (* .got 8-byte datum b0c3040000000000 *)
Notation a___init_libc_2 := (0x1065d)%Z (only parsing).  (* .rodata bytes 006465665f6865616465722077623d25 *)
Notation a___init_libc_3 := (0x320c8)%Z (only parsing).  (* .got 8-byte datum e0c4060000000000 *)
Notation a___init_libc_4 := (0x320d0)%Z (only parsing).  (* .got 8-byte datum d8c4060000000000 *)
Notation a___init_libc_5 := (0x1102b)%Z (only parsing).  (* .rodata "/dev/null" *)
Notation a___init_ssp_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a___init_tls_1 := (0x32070)%Z (only parsing).  (* .got 8-byte datum 0000000000000000 *)
Notation a___libc_exit_fini_1 := (0x320f0)%Z (only parsing).  (* .got 8-byte datum 081f030000000000 *)
Notation a___libc_exit_fini_2 := (0x320f8)%Z (only parsing).  (* .got 8-byte datum 001f030000000000 *)
Notation a___libc_malloc_impl_1 := (0x13b50)%Z (only parsing).  (* .rodata bytes 00011c021d0e18031e16140f19110408 *)
Notation a___libc_start_init_1 := (0x320d8)%Z (only parsing).  (* .got 8-byte datum 001f030000000000 *)
Notation a___libc_start_init_2 := (0x320e0)%Z (only parsing).  (* .got 8-byte datum f81e030000000000 *)
Notation a___malloc_alloc_meta_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a___stdio_write_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a___stdout_write_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a__start_c_1 := (0x32078)%Z (only parsing).  (* .got 8-byte datum 3c6f010000000000 *)
Notation a__start_c_2 := (0x32080)%Z (only parsing).  (* .got 8-byte datum f08f020000000000 *)
Notation a__start_c_3 := (0x32088)%Z (only parsing).  (* .got 8-byte datum d095020000000000 *)
Notation a_adler32_combine_1 := (0x11050)%Z (only parsing).  (* .rodata 8-byte datum cdc52f0de1000f00 *)
Notation a_adler32_z_1 := (0x11050)%Z (only parsing).  (* .rodata 8-byte datum cdc52f0de1000f00 *)
Notation a_alloc_slot_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_alloc_slot_2 := (0x13b50)%Z (only parsing).  (* .rodata bytes 00011c021d0e18031e16140f19110408 *)
Notation a_compress2_z_1 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_deflate_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflate_2 := (0x320b8)%Z (only parsing).  (* .got 8-byte datum 0820030000000000 *)
Notation a_deflateBound_z_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateCopy_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateEnd_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateGetDictionary_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateInit2__1 := (0x320b8)%Z (only parsing).  (* .got 8-byte datum 0820030000000000 *)
Notation a_deflateParams_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflatePending_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflatePrime_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateResetKeep_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateSetDictionary_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateSetHeader_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateTune_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_dsl_report_1 := (0x110b8)%Z (only parsing).  (* .rodata 8-byte datum 83039d73b00f6514 *)
Notation a_dsl_report_2 := (0x108c8)%Z (only parsing).  (* .rodata "%s rc=%d n=%lu h=%016llx." *)
Notation a_dsl_take_1 := (0x1065d)%Z (only parsing).  (* .rodata bytes 006465665f6865616465722077623d25 *)
Notation a_dsl_vnote_v_1 := (0x320b0)%Z (only parsing).  (* .got 8-byte datum 6020030000000000 *)
Notation a_fmt_fp_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_fmt_fp_2 := (0x105c5)%Z (only parsing).  (* .rodata "-0X+0X 0X-0x+0x 0x" *)
Notation a_fmt_fp_3 := (0x11040)%Z (only parsing).  (* .rodata 8-byte datum 000000000000b041 *)
Notation a_fmt_fp_4 := (0x10909)%Z (only parsing).  (* .rodata "inf" *)
Notation a_fmt_fp_5 := (0x10e13)%Z (only parsing).  (* .rodata "nan" *)
Notation a_fmt_fp_6 := (0x10b0a)%Z (only parsing).  (* .rodata "INF" *)
Notation a_fmt_fp_7 := (0x10dfa)%Z (only parsing).  (* .rodata "NAN" *)
Notation a_fmt_fp_8 := (0x110b0)%Z (only parsing).  (* .rodata 8-byte datum 535a9ba02fb84400 *)
Notation a_fmt_fp_9 := (0x11090)%Z (only parsing).  (* .rodata 8-byte datum 000000000000e03f *)
Notation a_fmt_fp_10 := (0x11078)%Z (only parsing).  (* .rodata 8-byte datum 000000000000f03f *)
Notation a_fmt_fp_11 := (0x110a8)%Z (only parsing).  (* .rodata 8-byte datum 000000000000f83f *)
Notation a_fmt_fp_12 := (0x1069c)%Z (only parsing).  (* .rodata "." *)
Notation a_fprintf_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_frexpl_1 := (0x110d0)%Z (only parsing).  (* .rodata 8-byte datum 0000000000007047 *)
Notation a_inflate_1 := (0x12630)%Z (only parsing).  (* .rodata jump table (rel), 31 entries into inflate *)
Notation a_inflate_2 := (0x10775)%Z (only parsing).  (* .rodata "unknown header flags set" *)
Notation a_inflate_3 := (0x11012)%Z (only parsing).  (* .rodata "invalid code lengths set" *)
Notation a_inflate_4 := (0x106bb)%Z (only parsing).  (* .rodata "invalid literal/lengths set" *)
Notation a_inflate_5 := (0x105a8)%Z (only parsing).  (* .rodata "invalid stored block lengths" *)
Notation a_inflate_6 := (0x10967)%Z (only parsing).  (* .rodata "too many length or distance symbols" *)
Notation a_inflate_7 := (0x10e57)%Z (only parsing).  (* .rodata "unknown compression method" *)
Notation a_inflate_8 := (0x10b8b)%Z (only parsing).  (* .rodata "invalid block type" *)
Notation a_inflate_9 := (0x10d51)%Z (only parsing).  (* .rodata "invalid code -- missing end-of-block" *)
Notation a_inflate_10 := (0x11070)%Z (only parsing).  (* .rodata 8-byte datum 1142082184104208 *)
Notation a_inflate_11 := (0x10d3a)%Z (only parsing).  (* .rodata "incorrect header check" *)
Notation a_inflate_12 := (0x10de4)%Z (only parsing).  (* .rodata "invalid distances set" *)
Notation a_inflate_13 := (0x10bec)%Z (only parsing).  (* .rodata "incorrect length check" *)
Notation a_inflate_14 := (0x10e72)%Z (only parsing).  (* .rodata "incorrect data check" *)
Notation a_inflate_15 := (0x10fdb)%Z (only parsing).  (* .rodata "header crc mismatch" *)
Notation a_inflate_16 := (0x10633)%Z (only parsing).  (* .rodata "invalid distance code" *)
Notation a_inflate_17 := (0x1042d)%Z (only parsing).  (* .rodata "invalid distance too far back" *)
Notation a_inflate_18 := (0x10ccb)%Z (only parsing).  (* .rodata "invalid literal/length code" *)
Notation a_inflate_19 := (0x10bd8)%Z (only parsing).  (* .rodata "invalid window size" *)
Notation a_inflate_20 := (0x10413)%Z (only parsing).  (* .rodata "invalid bit length repeat" *)
Notation a_inflateBack_1 := (0x126d4)%Z (only parsing).  (* .rodata jump table (rel), 19 entries into inflateBack *)
Notation a_inflateBack_2 := (0x10967)%Z (only parsing).  (* .rodata "too many length or distance symbols" *)
Notation a_inflateBack_3 := (0x105a8)%Z (only parsing).  (* .rodata "invalid stored block lengths" *)
Notation a_inflateBack_4 := (0x11012)%Z (only parsing).  (* .rodata "invalid code lengths set" *)
Notation a_inflateBack_5 := (0x10b8b)%Z (only parsing).  (* .rodata "invalid block type" *)
Notation a_inflateBack_6 := (0x106bb)%Z (only parsing).  (* .rodata "invalid literal/lengths set" *)
Notation a_inflateBack_7 := (0x10d51)%Z (only parsing).  (* .rodata "invalid code -- missing end-of-block" *)
Notation a_inflateBack_8 := (0x10de4)%Z (only parsing).  (* .rodata "invalid distances set" *)
Notation a_inflateBack_9 := (0x10413)%Z (only parsing).  (* .rodata "invalid bit length repeat" *)
Notation a_inflateBack_10 := (0x10ccb)%Z (only parsing).  (* .rodata "invalid literal/length code" *)
Notation a_inflateBack_11 := (0x10633)%Z (only parsing).  (* .rodata "invalid distance code" *)
Notation a_inflateBack_12 := (0x1042d)%Z (only parsing).  (* .rodata "invalid distance too far back" *)
Notation a_inflate_fast_1 := (0x10ccb)%Z (only parsing).  (* .rodata "invalid literal/length code" *)
Notation a_inflate_fast_2 := (0x10633)%Z (only parsing).  (* .rodata "invalid distance code" *)
Notation a_inflate_fast_3 := (0x1042d)%Z (only parsing).  (* .rodata "invalid distance too far back" *)
Notation a_main_1 := (0x320a8)%Z (only parsing).  (* .got 8-byte datum 5820030000000000 *)
Notation a_main_2 := (0x106d7)%Z (only parsing).  (* .rodata "usage: %s INPUT." *)
Notation a_main_3 := (0x10e87)%Z (only parsing).  (* .rodata "cli: input shorter than header." *)
Notation a_main_4 := (0x106e8)%Z (only parsing).  (* .rodata "cli: config_len overruns input." *)
Notation a_main_5 := (0x10d8b)%Z (only parsing).  (* .rodata "cli: read error on %s." *)
Notation a_main_6 := (0x10b0e)%Z (only parsing).  (* .rodata "cli: input >= %u bytes, refused." *)
Notation a_main_7 := (0x10649)%Z (only parsing).  (* .rodata "cli: out of memory." *)
Notation a_main_8 := (0x10d76)%Z (only parsing).  (* .rodata "cli: cannot open %s." *)
Notation a_memchr_1 := (0x11098)%Z (only parsing).  (* .rodata 8-byte datum 0001010101010101 *)
Notation a_memchr_2 := (0x11080)%Z (only parsing).  (* .rodata 8-byte datum 8080808080808080 *)
Notation a_nontrivial_free_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_note_msg_1 := (0x10957)%Z (only parsing).  (* .rodata "  msg" *)
Notation a_note_msg_2 := (0x1090d)%Z (only parsing).  (* .rodata "  msg none." *)
Notation a_open_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_pad_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_pop_arg_1 := (0x13cf0)%Z (only parsing).  (* .rodata jump table (rel), 18 entries into pop_arg@vfprintf.c *)
Notation a_printf_core_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_printf_core_2 := (0x13bf0)%Z (only parsing).  (* .rodata jump table (rel), 61 entries into printf_core@vfprintf.c *)
Notation a_printf_core_3 := (0x102fc)%Z (only parsing).  (* .rodata "-+   0X0x" *)
Notation a_printf_core_4 := (0x11035)%Z (only parsing).  (* .rodata "(null)" *)
Notation a_printf_core_5 := (0x13cd0)%Z (only parsing).  (* .rodata jump table (rel), 8 entries into printf_core@vfprintf.c *)
Notation a_scalbn_1 := (0x110a0)%Z (only parsing).  (* .rodata 8-byte datum 000000000000e07f *)
Notation a_scalbn_2 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0000000000006003 *)
Notation a_snprintf_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_strlen_1 := (0x11098)%Z (only parsing).  (* .rodata 8-byte datum 0001010101010101 *)
Notation a_strlen_2 := (0x11080)%Z (only parsing).  (* .rodata 8-byte datum 8080808080808080 *)
Notation a_target_run_1 := (0x11088)%Z (only parsing).  (* .rodata 8-byte datum 157c4a7fb979379e *)
Notation a_target_run_2 := (0x110b8)%Z (only parsing).  (* .rodata 8-byte datum 83039d73b00f6514 *)
Notation a_target_run_3 := (0x320b0)%Z (only parsing).  (* .got 8-byte datum 6020030000000000 *)
Notation a_target_run_4 := (0x10f46)%Z (only parsing).  (* .rodata "expect short sub=- FAIL." *)
Notation a_target_run_5 := (0x110d8)%Z (only parsing).  (* .rodata jump table (rel), 35 entries into target_run *)
Notation a_target_run_6 := (0x10da2)%Z (only parsing).  (* .rodata " trunc" *)
Notation a_target_run_7 := (0x1065d)%Z (only parsing).  (* .rodata bytes 006465665f6865616465722077623d25 *)
Notation a_target_run_8 := (0x10f5f)%Z (only parsing).  (* .rodata "     digest=%016llx steps=%lu ok=%lu ..." *)
Notation a_target_run_9 := (0x104ad)%Z (only parsing).  (* .rodata "     slot=%d kind=%d ser=-." *)
Notation a_target_run_10 := (0x10576)%Z (only parsing).  (* .rodata "     slot=%d kind=%d ser=%lu/%016llx%s." *)
Notation a_target_run_11 := (0x10c03)%Z (only parsing).  (* .rodata "allocs n=%u." *)
Notation a_target_run_12 := (0x11148)%Z (only parsing).  (* .rodata jump table (rel), 7 entries into target_run *)
Notation a_target_run_13 := (0x10ea7)%Z (only parsing).  (* .rodata "expect digest short FAIL." *)
Notation a_target_run_14 := (0x10da9)%Z (only parsing).  (* .rodata "inf_setdict n=%lu rc=%d." *)
Notation a_target_run_15 := (0x104ee)%Z (only parsing).  (* .rodata "def_copy rc=%d." *)
Notation a_target_run_16 := (0x1093b)%Z (only parsing).  (* .rodata "def_getdict rc=%d n=%u." *)
Notation a_target_run_17 := (0x10c59)%Z (only parsing).  (* .rodata "  dict" *)
Notation a_target_run_18 := (0x106a3)%Z (only parsing).  (* .rodata "inf_getdict rc=%d n=%u." *)
Notation a_target_run_19 := (0x10eea)%Z (only parsing).  (* .rodata "inf_query mark=%ld." *)
Notation a_target_run_20 := (0x104c9)%Z (only parsing).  (* .rodata "def_setdict n=%lu rc=%d adler=%08lx." *)
Notation a_target_run_21 := (0x103eb)%Z (only parsing).  (* .rodata "inf_sync in=%lu rc=%d left=%lu tin=%lu." *)
Notation a_target_run_22 := (0x1075a)%Z (only parsing).  (* .rodata "inf_copy rc=%d." *)
Notation a_target_run_23 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_target_run_24 := (0x10ac6)%Z (only parsing).  (* .rodata "def_query wb=%d len=%lu bound=%lu cbo..." *)
Notation a_target_run_25 := (0x10832)%Z (only parsing).  (* .rodata "def_prime bits=%d val=%d rc=%d pend=%..." *)
Notation a_target_run_26 := (0x10953)%Z (only parsing).  (* .rodata "def" *)
Notation a_target_run_27 := (0x105ef)%Z (only parsing).  (* .rodata "inf_back init wb=%d rc=%d." *)
Notation a_target_run_28 := (0x11058)%Z (only parsing).  (* .rodata 8-byte datum 5655555555555555 *)
Notation a_target_run_29 := (0x10c3c)%Z (only parsing).  (* .rodata "info flags=%08lx cbound=%lu." *)
Notation a_target_run_30 := (0x1095d)%Z (only parsing).  (* .rodata "  version" *)
Notation a_target_run_31 := (0x1078e)%Z (only parsing).  (* .rodata "def_tune g=%d l=%d n=%d c=%d rc=%d." *)
Notation a_target_run_32 := (0x1038d)%Z (only parsing).  (* .rodata "inf_prime bits=%d val=%d rc=%d." *)
Notation a_target_run_33 := (0x10d03)%Z (only parsing).  (* .rodata "checksum n=%lu cut=%lu adler=%08lx cr..." *)
Notation a_target_run_34 := (0x10469)%Z (only parsing).  (* .rodata "  adler_z=%08lx a1=%08lx a2=%08lx com..." *)
Notation a_target_run_35 := (0x10efe)%Z (only parsing).  (* .rodata "  crc_z=%08lx c1=%08lx c2=%08lx comb=..." *)
Notation a_target_run_36 := (0x10545)%Z (only parsing).  (* .rodata "expect slot short FAIL." *)
Notation a_target_run_37 := (0x10b9e)%Z (only parsing).  (* .rodata "expect last short FAIL." *)
Notation a_target_run_38 := (0x10ce7)%Z (only parsing).  (* .rodata "expect live short FAIL." *)
Notation a_target_run_39 := (0x103cf)%Z (only parsing).  (* .rodata "expect unknown sub=%u FAIL." *)
Notation a_target_run_40 := (0x107f5)%Z (only parsing).  (* .rodata "expect count short FAIL." *)
Notation a_target_run_41 := (0x105d8)%Z (only parsing).  (* .rodata "expect obj short FAIL." *)
Notation a_target_run_42 := (0x1055d)%Z (only parsing).  (* .rodata "expect alloc short FAIL." *)
Notation a_target_run_43 := (0x10909)%Z (only parsing).  (* .rodata "inf" *)
Notation a_target_run_44 := (0x104fe)%Z (only parsing).  (* .rodata "end kind=%s dropped=%d." *)
Notation a_target_run_45 := (0x10e17)%Z (only parsing).  (* .rodata "inf_push wb=%d flush=%d in=%lu cap=%l..." *)
Notation a_target_run_46 := (0x10e4e)%Z (only parsing).  (* .rodata "inf_push" *)
Notation a_target_run_47 := (0x10fa6)%Z (only parsing).  (* .rodata "  tin=%lu tout=%lu adler=%08lx dtype=%d." *)
Notation a_target_run_48 := (0x102c1)%Z (only parsing).  (* .rodata "  %s done=%d text=%d time=%lu xf=%d o..." *)
Notation a_target_run_49 := (0x10cff)%Z (only parsing).  (* .rodata "hdr" *)
Notation a_target_run_50 := (0x10fcf)%Z (only parsing).  (* .rodata "  hdr_extra" *)
Notation a_target_run_51 := (0x107dd)%Z (only parsing).  (* .rodata "  hdr_name" *)
Notation a_target_run_52 := (0x1076a)%Z (only parsing).  (* .rodata "  hdr_comm" *)
Notation a_target_run_53 := (0x10a97)%Z (only parsing).  (* .rodata "def_params lvl=%d st=%d rc=%d pend=%u..." *)
Notation a_target_run_54 := (0x1059e)%Z (only parsing).  (* .rodata "  out" *)
Notation a_target_run_55 := (0x10c94)%Z (only parsing).  (* .rodata "def_push wb=%d flush=%d in=%lu cap=%l..." *)
Notation a_target_run_56 := (0x10f3d)%Z (only parsing).  (* .rodata "def_push" *)
Notation a_target_run_57 := (0x11194)%Z (only parsing).  (* .rodata bytes 01000000010000000100000001000000 *)
Notation a_target_run_58 := (0x10b5a)%Z (only parsing).  (* .rodata "def_new lvl=%d wb=%d ml=%d st=%d plai..." *)
Notation a_target_run_59 := (0x103ad)%Z (only parsing).  (* .rodata "expect last want=%u unknown FAIL." *)
Notation a_target_run_60 := (0x1069e)%Z (only parsing).  (* .rodata "FAIL" *)
Notation a_target_run_61 := (0x1036f)%Z (only parsing).  (* .rodata "inf_new wb=%d plain=%d rc=%d." *)
Notation a_target_run_62 := (0x11068)%Z (only parsing).  (* .rodata 8-byte datum 0001ff00ff00ff00 *)
Notation a_target_run_63 := (0x107b2)%Z (only parsing).  (* .rodata "inf_back wb=%d in=%lu pre=%d rc=%d en..." *)
Notation a_target_run_64 := (0x10863)%Z (only parsing).  (* .rodata "  outn=%lu calls=%lu stopped=%d h=%01..." *)
Notation a_target_run_65 := (0x10298)%Z (only parsing).  (* .rodata "uncompress two=%d in=%lu used=%lu rc=%d." *)
Notation a_target_run_66 := (0x10ffa)%Z (only parsing).  (* .rodata "compress lvl=%d in=%lu." *)
Notation a_target_run_67 := (0x10bbb)%Z (only parsing).  (* .rodata "  rc=%d dlen=%lu." *)
Notation a_target_run_68 := (0x10dc7)%Z (only parsing).  (* .rodata "def_reset rc=%d adler=%08lx." *)
Notation a_target_run_69 := (0x11048)%Z (only parsing).  (* .rodata 8-byte datum 3433333333333333 *)
Notation a_target_run_70 := (0x109f0)%Z (only parsing).  (* .rodata "expect slot slot=%u range FAIL." *)
Notation a_target_run_71 := (0x1080e)%Z (only parsing).  (* .rodata "expect live kind=%u range FAIL." *)
Notation a_target_run_72 := (0x10bb6)%Z (only parsing).  (* .rodata "pass" *)
Notation a_target_run_73 := (0x10b2f)%Z (only parsing).  (* .rodata "expect digest want=%016llx got=%016ll..." *)
Notation a_target_run_74 := (0x10c10)%Z (only parsing).  (* .rodata "expect obj slot=%u range FAIL." *)
Notation a_target_run_75 := (0x10a42)%Z (only parsing).  (* .rodata "expect obj slot=%u kind=%u unsupporte..." *)
Notation a_target_run_76 := (0x10708)%Z (only parsing).  (* .rodata "expect alloc want=%lu got=%lu %s." *)
Notation a_target_run_77 := (0x10526)%Z (only parsing).  (* .rodata "expect last want=%u got=%d %s." *)
Notation a_target_run_78 := (0x10ec1)%Z (only parsing).  (* .rodata "expect count sel=%u want=%lu got=%lu %s." *)
Notation a_target_run_79 := (0x108e2)%Z (only parsing).  (* .rodata "expect slot slot=%u want=%u got=%d %s." *)
Notation a_target_run_80 := (0x10306)%Z (only parsing).  (* .rodata "expect live kind=%u want=%u got=%u %s." *)
Notation a_target_run_81 := (0x10919)%Z (only parsing).  (* .rodata "expect count sel=%u unknown FAIL." *)
Notation a_target_run_82 := (0x1044b)%Z (only parsing).  (* .rodata "expect obj slot=%u dead FAIL." *)
Notation a_target_run_83 := (0x10dc2)%Z (only parsing).  (* .rodata "zbuf" *)
Notation a_target_run_84 := (0x105a4)%Z (only parsing).  (* .rodata "raw" *)
Notation a_target_run_85 := (0x1088e)%Z (only parsing).  (* .rodata "mutate kind=%s mode=%u src=%lu off=%l..." *)
Notation a_target_run_86 := (0x11060)%Z (only parsing).  (* .rodata 8-byte datum 027fc01ff007fc01 *)
Notation a_target_run_87 := (0x1072a)%Z (only parsing).  (* .rodata "inf_header wb=%d emax=%u nmax=%u cmax..." *)
Notation a_target_run_88 := (0x10a10)%Z (only parsing).  (* .rodata "expect obj slot=%u want kind=%u got k..." *)
Notation a_target_run_89 := (0x10c60)%Z (only parsing).  (* .rodata "inf_reset which=%u wb=%d rc=%d." *)
Notation a_target_run_90 := (0x1065e)%Z (only parsing).  (* .rodata "def_header wb=%d xlen=%u name=%d comm..." *)
Notation a_target_run_91 := (0x1032d)%Z (only parsing).  (* .rodata "expect obj slot=%u kind=%u want=%lu/%..." *)
Notation a_target_run_92 := (0x10a6f)%Z (only parsing).  (* .rodata "expect unreached n=%lu budget=%lu FAIL." *)
Notation a_target_run_93 := (0x1099b)%Z (only parsing).  (* .rodata "%s rep=%u steps=%lu ok=%lu err=%lu sk..." *)
Notation a_target_run_94 := (0x10521)%Z (only parsing).  (* .rodata "zlib" *)
Notation a_uncompress2_z_1 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_vfprintf_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_vsnprintf_1 := (0x320e8)%Z (only parsing).  (* .got 8-byte datum c8c4060000000000 *)
Notation a_want_def_1 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_want_def_2 := (0x1060a)%Z (only parsing).  (* .rodata "want_def lvl=%d wb=%d ml=%d st=%d rc=%d." *)
Notation a_want_inf_1 := (0x11048)%Z (only parsing).  (* .rodata 8-byte datum 3433333333333333 *)
Notation a_want_inf_2 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_want_inf_3 := (0x10497)%Z (only parsing).  (* .rodata "want_inf wb=%d rc=%d." *)
Notation a_zlibVersion_1 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)

(** * AUIPC results: p_<fn>__<off> = the value the auipc at f_<fn> + 0x<off> leaves in its register *)
Notation p___do_fini__10 := (0x32ebc)%Z (only parsing).
Notation p___do_fini__2c := (0x32ed8)%Z (only parsing).
Notation p___do_fini__3c := (0x31ee8)%Z (only parsing).
Notation p___do_fini__4c := (0x32ef8)%Z (only parsing).
Notation p___do_fini__60 := (0x31f0c)%Z (only parsing).
Notation p___do_fini__70 := (0x14f1c)%Z (only parsing).
Notation p___do_init__10 := (0x32e48)%Z (only parsing).
Notation p___do_init__2c := (0x32e64)%Z (only parsing).
Notation p___do_init__3c := (0x31e74)%Z (only parsing).
Notation p___do_init__4c := (0x14e84)%Z (only parsing).
Notation p___do_init__54 := (0x32e8c)%Z (only parsing).
Notation p___fe_getround__14 := (0x1479c)%Z (only parsing).
Notation p___init_libc__2c := (0x32020)%Z (only parsing).
Notation p___init_libc__44 := (0x6c038)%Z (only parsing).
Notation p___init_libc__94 := (0x6c088)%Z (only parsing).
Notation p___init_libc__a0 := (0x6c094)%Z (only parsing).
Notation p___init_libc__ac := (0x6c0a0)%Z (only parsing).
Notation p___init_libc__c8 := (0x100bc)%Z (only parsing).
Notation p___init_libc__d0 := (0x320c4)%Z (only parsing).
Notation p___init_libc__d8 := (0x320cc)%Z (only parsing).
Notation p___init_libc__188 := (0x1117c)%Z (only parsing).
Notation p___init_libc__1b8 := (0x111ac)%Z (only parsing).
Notation p___init_libc__1e8 := (0x111dc)%Z (only parsing).
Notation p___init_ssp__10 := (0x327a4)%Z (only parsing).
Notation p___init_ssp__24 := (0x327b8)%Z (only parsing).
Notation p___init_ssp__3c := (0x327d0)%Z (only parsing).
Notation p___init_tls__24 := (0x6c338)%Z (only parsing).
Notation p___init_tls__2c := (0x6c340)%Z (only parsing).
Notation p___init_tls__40 := (0x33354)%Z (only parsing).
Notation p___init_tls__50 := (0x32364)%Z (only parsing).
Notation p___init_tls__170 := (0x13484)%Z (only parsing).
Notation p___init_tls__1a0 := (0x4c4b4)%Z (only parsing).
Notation p___init_tls__248 := (0x6c55c)%Z (only parsing).
Notation p___init_tls__270 := (0x6c584)%Z (only parsing).
Notation p___libc_exit_fini__10 := (0x325e4)%Z (only parsing).
Notation p___libc_exit_fini__14 := (0x325e8)%Z (only parsing).
Notation p___libc_free__54 := (0x13890)%Z (only parsing).
Notation p___libc_free__100 := (0x6c93c)%Z (only parsing).
Notation p___libc_free__154 := (0x6c990)%Z (only parsing).
Notation p___libc_free__17c := (0x6c9b8)%Z (only parsing).
Notation p___libc_malloc_impl__68 := (0x6c230)%Z (only parsing).
Notation p___libc_malloc_impl__a0 := (0x6c268)%Z (only parsing).
Notation p___libc_malloc_impl__ac := (0x6c274)%Z (only parsing).
Notation p___libc_malloc_impl__e4 := (0x142ac)%Z (only parsing).
Notation p___libc_malloc_impl__154 := (0x1431c)%Z (only parsing).
Notation p___libc_malloc_impl__1f4 := (0x6c3bc)%Z (only parsing).
Notation p___libc_malloc_impl__200 := (0x6c3c8)%Z (only parsing).
Notation p___libc_malloc_impl__24c := (0x6c414)%Z (only parsing).
Notation p___libc_malloc_impl__360 := (0x6c528)%Z (only parsing).
Notation p___libc_start_init__14 := (0x32234)%Z (only parsing).
Notation p___libc_start_init__18 := (0x32238)%Z (only parsing).
Notation p___libc_start_main__34 := (0x292a0)%Z (only parsing).
Notation p___lock__0 := (0x6cb34)%Z (only parsing).
Notation p___malloc_alloc_meta__1c := (0x31f0c)%Z (only parsing).
Notation p___malloc_alloc_meta__28 := (0x6bf18)%Z (only parsing).
Notation p___malloc_alloc_meta__38 := (0x6bf28)%Z (only parsing).
Notation p___mprotect__8 := (0x6c024)%Z (only parsing).
Notation p___ofl_lock__c := (0x6c660)%Z (only parsing).
Notation p___stdio_exit__18 := (0x6c36c)%Z (only parsing).
Notation p___stdio_exit__74 := (0x333c8)%Z (only parsing).
Notation p___stdio_exit__d0 := (0x33424)%Z (only parsing).
Notation p___stdio_exit_needed__18 := (0x6c36c)%Z (only parsing).
Notation p___stdio_exit_needed__74 := (0x333c8)%Z (only parsing).
Notation p___stdio_exit_needed__d0 := (0x33424)%Z (only parsing).
Notation p___stdio_write__2c := (0x32740)%Z (only parsing).
Notation p___stdout_write__c := (0x328b8)%Z (only parsing).
Notation p___stdout_write__20 := (0x2b8cc)%Z (only parsing).
Notation p__start__0 := (0x10df0)%Z (only parsing).
Notation p__start__c := (0xfffffffffffffdfc)%Z (only parsing).
Notation p__start_c__4 := (0x31e10)%Z (only parsing).
Notation p__start_c__8 := (0x31e14)%Z (only parsing).
Notation p__start_c__c := (0x31e18)%Z (only parsing).
Notation p__tr_flush_block__628 := (0x135c4)%Z (only parsing).
Notation p__tr_flush_block__62c := (0x135c8)%Z (only parsing).
Notation p__tr_flush_block__7fc := (0x13798)%Z (only parsing).
Notation p__tr_init__c := (0x31a60)%Z (only parsing).
Notation p__tr_init__10 := (0x31a64)%Z (only parsing).
Notation p__tr_init__14 := (0x31a68)%Z (only parsing).
Notation p_adler32_combine__4 := (0x11804)%Z (only parsing).
Notation p_adler32_z__a8 := (0x114d8)%Z (only parsing).
Notation p_adler32_z__10c := (0x1153c)%Z (only parsing).
Notation p_alloc_slot__38 := (0x32570)%Z (only parsing).
Notation p_alloc_slot__48 := (0x6c580)%Z (only parsing).
Notation p_alloc_slot__1c8 := (0x13700)%Z (only parsing).
Notation p_alloc_slot__1e4 := (0x1371c)%Z (only parsing).
Notation p_alloc_slot__208 := (0x6c740)%Z (only parsing).
Notation p_alloc_slot__220 := (0x13758)%Z (only parsing).
Notation p_alloc_slot__250 := (0x13788)%Z (only parsing).
Notation p_alloc_slot__368 := (0x138a0)%Z (only parsing).
Notation p_alloc_slot__4dc := (0x13a14)%Z (only parsing).
Notation p_compress2_z__5c := (0x10964)%Z (only parsing).
Notation p_compress_block__3c := (0x132e8)%Z (only parsing).
Notation p_compress_block__1d0 := (0x1347c)%Z (only parsing).
Notation p_compress_block__1d4 := (0x13480)%Z (only parsing).
Notation p_compress_block__280 := (0x1352c)%Z (only parsing).
Notation p_compress_block__318 := (0x135c4)%Z (only parsing).
Notation p_compress_block__31c := (0x135c8)%Z (only parsing).
Notation p_crc32_combine__30 := (0x122c4)%Z (only parsing).
Notation p_crc32_combine_gen__14 := (0x12180)%Z (only parsing).
Notation p_crc32_z__34 := (0x10b30)%Z (only parsing).
Notation p_crc32_z__d0 := (0x11bcc)%Z (only parsing).
Notation p_deflate__5c := (0x116a8)%Z (only parsing).
Notation p_deflate__a0 := (0x326ec)%Z (only parsing).
Notation p_deflate__180 := (0x327cc)%Z (only parsing).
Notation p_deflate__1b8 := (0x32804)%Z (only parsing).
Notation p_deflate__4f0 := (0x31b3c)%Z (only parsing).
Notation p_deflate__d2c := (0x32378)%Z (only parsing).
Notation p_deflateBound_z__a0 := (0x11818)%Z (only parsing).
Notation p_deflateCopy__98 := (0x10c40)%Z (only parsing).
Notation p_deflateEnd__48 := (0x1172c)%Z (only parsing).
Notation p_deflateGetDictionary__4c := (0x10fbc)%Z (only parsing).
Notation p_deflateInit2___94 := (0x29440)%Z (only parsing).
Notation p_deflateInit2___ac := (0x29458)%Z (only parsing).
Notation p_deflateInit2___2e4 := (0x32690)%Z (only parsing).
Notation p_deflateParams__70 := (0x114cc)%Z (only parsing).
Notation p_deflateParams__ac := (0x32508)%Z (only parsing).
Notation p_deflateParams__1b4 := (0x32610)%Z (only parsing).
Notation p_deflatePending__40 := (0x11278)%Z (only parsing).
Notation p_deflatePrime__68 := (0x11348)%Z (only parsing).
Notation p_deflateReset__90 := (0x318a4)%Z (only parsing).
Notation p_deflateResetKeep__4c := (0x110a0)%Z (only parsing).
Notation p_deflateSetDictionary__88 := (0x10990)%Z (only parsing).
Notation p_deflateSetHeader__40 := (0x111f8)%Z (only parsing).
Notation p_deflateTune__40 := (0x11738)%Z (only parsing).
Notation p_deflate_fast__5c := (0x12eec)%Z (only parsing).
Notation p_deflate_fast__60 := (0x12ef0)%Z (only parsing).
Notation p_deflate_rle__5c := (0x135fc)%Z (only parsing).
Notation p_deflate_rle__7c := (0x1361c)%Z (only parsing).
Notation p_deflate_slow__234 := (0x1374c)%Z (only parsing).
Notation p_deflate_slow__288 := (0x137a0)%Z (only parsing).
Notation p_dsl_report__8 := (0x109d4)%Z (only parsing).
Notation p_dsl_report__40 := (0x10a0c)%Z (only parsing).
Notation p_dsl_serialize__1d8 := (0x433bc)%Z (only parsing).
Notation p_dsl_serialize__398 := (0x4357c)%Z (only parsing).
Notation p_dsl_take__6c := (0x10040)%Z (only parsing).
Notation p_dsl_vnote_v__94 := (0x326dc)%Z (only parsing).
Notation p_enframe__28 := (0x13e04)%Z (only parsing).
Notation p_exit__18 := (0x6c638)%Z (only parsing).
Notation p_fa_zalloc_hook__18 := (0x433cc)%Z (only parsing).
Notation p_fmt_fp__5c := (0x31b90)%Z (only parsing).
Notation p_fmt_fp__c4 := (0x10bf8)%Z (only parsing).
Notation p_fmt_fp__e0 := (0x10c14)%Z (only parsing).
Notation p_fmt_fp__1b0 := (0x10ce4)%Z (only parsing).
Notation p_fmt_fp__204 := (0x10d38)%Z (only parsing).
Notation p_fmt_fp__208 := (0x10d3c)%Z (only parsing).
Notation p_fmt_fp__2c4 := (0x10df8)%Z (only parsing).
Notation p_fmt_fp__2c8 := (0x10dfc)%Z (only parsing).
Notation p_fmt_fp__51c := (0x11050)%Z (only parsing).
Notation p_fmt_fp__8c0 := (0x143f4)%Z (only parsing).
Notation p_fmt_fp__b3c := (0x11670)%Z (only parsing).
Notation p_fmt_fp__d4c := (0x10880)%Z (only parsing).
Notation p_fmt_fp__d58 := (0x1188c)%Z (only parsing).
Notation p_fmt_fp__1370 := (0xfea4)%Z (only parsing).
Notation p_fmt_fp__1524 := (0x10058)%Z (only parsing).
Notation p_fprintf__14 := (0x320c0)%Z (only parsing).
Notation p_frexpl__44 := (0x115b0)%Z (only parsing).
Notation p_get_meta__90 := (0x6ca98)%Z (only parsing).
Notation p_get_meta__bc := (0x13ac4)%Z (only parsing).
Notation p_inflate__124 := (0x12704)%Z (only parsing).
Notation p_inflate__3a0 := (0x10980)%Z (only parsing).
Notation p_inflate__684 := (0x12c64)%Z (only parsing).
Notation p_inflate__71c := (0x12cfc)%Z (only parsing).
Notation p_inflate__794 := (0x10d74)%Z (only parsing).
Notation p_inflate__a5c := (0x1003c)%Z (only parsing).
Notation p_inflate__a70 := (0x10050)%Z (only parsing).
Notation p_inflate__a7c := (0x1105c)%Z (only parsing).
Notation p_inflate__a88 := (0x11068)%Z (only parsing).
Notation p_inflate__b14 := (0x110f4)%Z (only parsing).
Notation p_inflate__c04 := (0x111e4)%Z (only parsing).
Notation p_inflate__c34 := (0x11214)%Z (only parsing).
Notation p_inflate__c58 := (0x11238)%Z (only parsing).
Notation p_inflate__ca0 := (0x11280)%Z (only parsing).
Notation p_inflate__10b0 := (0x10690)%Z (only parsing).
Notation p_inflate__10bc := (0x1069c)%Z (only parsing).
Notation p_inflate__1418 := (0x109f8)%Z (only parsing).
Notation p_inflate__1878 := (0xfe58)%Z (only parsing).
Notation p_inflate__1910 := (0xfef0)%Z (only parsing).
Notation p_inflate__19e8 := (0x10fc8)%Z (only parsing).
Notation p_inflate__1a28 := (0x11008)%Z (only parsing).
Notation p_inflate__1a48 := (0x11028)%Z (only parsing).
Notation p_inflate__1a64 := (0x10044)%Z (only parsing).
Notation p_inflate__1ab8 := (0x10098)%Z (only parsing).
Notation p_inflateBack__e0 := (0x11ed8)%Z (only parsing).
Notation p_inflateBack__10c := (0x10f04)%Z (only parsing).
Notation p_inflateBack__2d0 := (0x120c8)%Z (only parsing).
Notation p_inflateBack__3e8 := (0x101e0)%Z (only parsing).
Notation p_inflateBack__4d4 := (0x112cc)%Z (only parsing).
Notation p_inflateBack__528 := (0x11320)%Z (only parsing).
Notation p_inflateBack__830 := (0x10628)%Z (only parsing).
Notation p_inflateBack__83c := (0x10634)%Z (only parsing).
Notation p_inflateBack__880 := (0x10678)%Z (only parsing).
Notation p_inflateBack__88c := (0x10684)%Z (only parsing).
Notation p_inflateBack__b48 := (0x10940)%Z (only parsing).
Notation p_inflateBack__d58 := (0x10b50)%Z (only parsing).
Notation p_inflateBack__da4 := (0x10b9c)%Z (only parsing).
Notation p_inflateBack__e88 := (0xfc80)%Z (only parsing).
Notation p_inflateBackInit___44 := (0x28d34)%Z (only parsing).
Notation p_inflateBackInit___80 := (0x28d70)%Z (only parsing).
Notation p_inflateInit2___2c := (0x29278)%Z (only parsing).
Notation p_inflateInit2___5c := (0x292a8)%Z (only parsing).
Notation p_inflateInit___e4 := (0x294bc)%Z (only parsing).
Notation p_inflateInit___fc := (0x294d4)%Z (only parsing).
Notation p_inflate_fast__4a0 := (0x10998)%Z (only parsing).
Notation p_inflate_fast__4b8 := (0x109b0)%Z (only parsing).
Notation p_inflate_fast__550 := (0x10a48)%Z (only parsing).
Notation p_inflate_fixed__0 := (0x124cc)%Z (only parsing).
Notation p_inflate_fixed__8 := (0x134d4)%Z (only parsing).
Notation p_inflate_table__3dc := (0x1219c)%Z (only parsing).
Notation p_inflate_table__3e0 := (0x121a0)%Z (only parsing).
Notation p_inflate_table__40c := (0x121cc)%Z (only parsing).
Notation p_inflate_table__410 := (0x121d0)%Z (only parsing).
Notation p_libc_exit_fini__10 := (0x325e4)%Z (only parsing).
Notation p_libc_exit_fini__14 := (0x325e8)%Z (only parsing).
Notation p_libc_start_init__14 := (0x32234)%Z (only parsing).
Notation p_libc_start_init__18 := (0x32238)%Z (only parsing).
Notation p_main__60 := (0x32f9c)%Z (only parsing).
Notation p_main__198 := (0x320d4)%Z (only parsing).
Notation p_main__1a8 := (0x100e4)%Z (only parsing).
Notation p_main__1b8 := (0x320f4)%Z (only parsing).
Notation p_main__1c4 := (0x11100)%Z (only parsing).
Notation p_main__1d4 := (0x32110)%Z (only parsing).
Notation p_main__1e0 := (0x1011c)%Z (only parsing).
Notation p_main__22c := (0x32168)%Z (only parsing).
Notation p_main__238 := (0x11174)%Z (only parsing).
Notation p_main__248 := (0x32184)%Z (only parsing).
Notation p_main__254 := (0x11190)%Z (only parsing).
Notation p_main__268 := (0x321a4)%Z (only parsing).
Notation p_main__274 := (0x101b0)%Z (only parsing).
Notation p_main__290 := (0x321cc)%Z (only parsing).
Notation p_main__29c := (0x111d8)%Z (only parsing).
Notation p_main__2a8 := (0x321e4)%Z (only parsing).
Notation p_main__2b4 := (0x101f0)%Z (only parsing).
Notation p_memchr__58 := (0x10ac0)%Z (only parsing).
Notation p_memchr__60 := (0x10ac8)%Z (only parsing).
Notation p_mprotect__8 := (0x6c024)%Z (only parsing).
Notation p_nontrivial_free__18 := (0x31b30)%Z (only parsing).
Notation p_nontrivial_free__68 := (0x6cb80)%Z (only parsing).
Notation p_nontrivial_free__7c := (0x13b94)%Z (only parsing).
Notation p_nontrivial_free__174 := (0x6cc8c)%Z (only parsing).
Notation p_note_msg__24 := (0x10c2c)%Z (only parsing).
Notation p_note_msg__50 := (0x10c58)%Z (only parsing).
Notation p_open__20 := (0x326d0)%Z (only parsing).
Notation p_pad__1c := (0x31a7c)%Z (only parsing).
Notation p_pop_arg__10 := (0x1393c)%Z (only parsing).
Notation p_printf_core__58 := (0x31b54)%Z (only parsing).
Notation p_printf_core__464 := (0x13f60)%Z (only parsing).
Notation p_printf_core__530 := (0x1402c)%Z (only parsing).
Notation p_printf_core__5a0 := (0x1009c)%Z (only parsing).
Notation p_printf_core__5cc := (0x100c8)%Z (only parsing).
Notation p_printf_core__5e8 := (0x110e4)%Z (only parsing).
Notation p_printf_core__62c := (0x10128)%Z (only parsing).
Notation p_printf_core__670 := (0x1016c)%Z (only parsing).
Notation p_printf_core__6a8 := (0x141a4)%Z (only parsing).
Notation p_printf_core__6d8 := (0x101d4)%Z (only parsing).
Notation p_printf_core__714 := (0x10210)%Z (only parsing).
Notation p_printf_core__74c := (0x10248)%Z (only parsing).
Notation p_printf_core__764 := (0x14260)%Z (only parsing).
Notation p_printf_core__854 := (0x10350)%Z (only parsing).
Notation p_printf_core__87c := (0x10378)%Z (only parsing).
Notation p_scalbn__8 := (0x10f1c)%Z (only parsing).
Notation p_scalbn__40 := (0x10f54)%Z (only parsing).
Notation p_snprintf__10 := (0x32694)%Z (only parsing).
Notation p_static_init_tls__24 := (0x6c338)%Z (only parsing).
Notation p_static_init_tls__2c := (0x6c340)%Z (only parsing).
Notation p_static_init_tls__40 := (0x33354)%Z (only parsing).
Notation p_static_init_tls__50 := (0x32364)%Z (only parsing).
Notation p_static_init_tls__170 := (0x13484)%Z (only parsing).
Notation p_static_init_tls__1a0 := (0x4c4b4)%Z (only parsing).
Notation p_static_init_tls__248 := (0x6c55c)%Z (only parsing).
Notation p_static_init_tls__270 := (0x6c584)%Z (only parsing).
Notation p_strerror__10 := (0x1420c)%Z (only parsing).
Notation p_strerror__2c := (0x14228)%Z (only parsing).
Notation p_strlen__3c := (0x109d0)%Z (only parsing).
Notation p_strlen__40 := (0x109d4)%Z (only parsing).
Notation p_target_alloc_init__c := (0x4b20c)%Z (only parsing).
Notation p_target_run__44 := (0x1126c)%Z (only parsing).
Notation p_target_run__a0 := (0x4b2c8)%Z (only parsing).
Notation p_target_run__f8 := (0x11320)%Z (only parsing).
Notation p_target_run__110 := (0x32338)%Z (only parsing).
Notation p_target_run__120 := (0x11348)%Z (only parsing).
Notation p_target_run__404 := (0x1162c)%Z (only parsing).
Notation p_target_run__4d0 := (0x106f8)%Z (only parsing).
Notation p_target_run__4d4 := (0x106fc)%Z (only parsing).
Notation p_target_run__510 := (0x11738)%Z (only parsing).
Notation p_target_run__558 := (0x10780)%Z (only parsing).
Notation p_target_run__5a0 := (0x107c8)%Z (only parsing).
Notation p_target_run__5d0 := (0x107f8)%Z (only parsing).
Notation p_target_run__604 := (0x1182c)%Z (only parsing).
Notation p_target_run__62c := (0x10854)%Z (only parsing).
Notation p_target_run__6b4 := (0x108dc)%Z (only parsing).
Notation p_target_run__854 := (0x10a7c)%Z (only parsing).
Notation p_target_run__aac := (0x10cd4)%Z (only parsing).
Notation p_target_run__ad4 := (0x10cfc)%Z (only parsing).
Notation p_target_run__b64 := (0x10d8c)%Z (only parsing).
Notation p_target_run__b8c := (0x10db4)%Z (only parsing).
Notation p_target_run__ccc := (0x10ef4)%Z (only parsing).
Notation p_target_run__dac := (0xffd4)%Z (only parsing).
Notation p_target_run__1020 := (0x10248)%Z (only parsing).
Notation p_target_run__113c := (0x10364)%Z (only parsing).
Notation p_target_run__131c := (0x1c544)%Z (only parsing).
Notation p_target_run__1334 := (0x1c55c)%Z (only parsing).
Notation p_target_run__1360 := (0x10588)%Z (only parsing).
Notation p_target_run__142c := (0x10654)%Z (only parsing).
Notation p_target_run__15ac := (0x107d4)%Z (only parsing).
Notation p_target_run__1640 := (0x10868)%Z (only parsing).
Notation p_target_run__1658 := (0x10880)%Z (only parsing).
Notation p_target_run__16d0 := (0x1c8f8)%Z (only parsing).
Notation p_target_run__16d4 := (0x1c8fc)%Z (only parsing).
Notation p_target_run__16fc := (0x10924)%Z (only parsing).
Notation p_target_run__171c := (0x10944)%Z (only parsing).
Notation p_target_run__180c := (0x10a34)%Z (only parsing).
Notation p_target_run__18cc := (0x1caf4)%Z (only parsing).
Notation p_target_run__18e4 := (0x1cb0c)%Z (only parsing).
Notation p_target_run__190c := (0x10b34)%Z (only parsing).
Notation p_target_run__19a0 := (0x10bc8)%Z (only parsing).
Notation p_target_run__19c4 := (0x10bec)%Z (only parsing).
Notation p_target_run__1b5c := (0x10d84)%Z (only parsing).
Notation p_target_run__1be8 := (0xfe10)%Z (only parsing).
Notation p_target_run__1e38 := (0x11060)%Z (only parsing).
Notation p_target_run__1e50 := (0x10078)%Z (only parsing).
Notation p_target_run__1e70 := (0x11098)%Z (only parsing).
Notation p_target_run__1ebc := (0x100e4)%Z (only parsing).
Notation p_target_run__1ecc := (0x110f4)%Z (only parsing).
Notation p_target_run__1ee0 := (0x11108)%Z (only parsing).
Notation p_target_run__1eec := (0x10114)%Z (only parsing).
Notation p_target_run__1f04 := (0x1012c)%Z (only parsing).
Notation p_target_run__1f1c := (0x10144)%Z (only parsing).
Notation p_target_run__1f40 := (0x10168)%Z (only parsing).
Notation p_target_run__1f54 := (0x1017c)%Z (only parsing).
Notation p_target_run__1f5c := (0x10184)%Z (only parsing).
Notation p_target_run__21a4 := (0x113cc)%Z (only parsing).
Notation p_target_run__21e8 := (0x11410)%Z (only parsing).
Notation p_target_run__220c := (0x11434)%Z (only parsing).
Notation p_target_run__2234 := (0x1145c)%Z (only parsing).
Notation p_target_run__2288 := (0x104b0)%Z (only parsing).
Notation p_target_run__228c := (0x114b4)%Z (only parsing).
Notation p_target_run__22b4 := (0x114dc)%Z (only parsing).
Notation p_target_run__22d4 := (0x104fc)%Z (only parsing).
Notation p_target_run__22f4 := (0x1051c)%Z (only parsing).
Notation p_target_run__23f8 := (0x11620)%Z (only parsing).
Notation p_target_run__2454 := (0x1067c)%Z (only parsing).
Notation p_target_run__245c := (0x10684)%Z (only parsing).
Notation p_target_run__2640 := (0x10868)%Z (only parsing).
Notation p_target_run__266c := (0x10894)%Z (only parsing).
Notation p_target_run__26bc := (0x108e4)%Z (only parsing).
Notation p_target_run__26e0 := (0x10908)%Z (only parsing).
Notation p_target_run__2708 := (0x10930)%Z (only parsing).
Notation p_target_run__2758 := (0x11980)%Z (only parsing).
Notation p_target_run__2788 := (0x109b0)%Z (only parsing).
Notation p_target_run__27a8 := (0x109d0)%Z (only parsing).
Notation p_target_run__281c := (0x10a44)%Z (only parsing).
Notation p_target_run__2868 := (0x10a90)%Z (only parsing).
Notation p_target_run__2a10 := (0x10c38)%Z (only parsing).
Notation p_target_run__2a2c := (0xfc54)%Z (only parsing).
Notation p_target_run__2b60 := (0x10d88)%Z (only parsing).
Notation p_target_run__2bac := (0x1bdd4)%Z (only parsing).
Notation p_target_run__2bb0 := (0x1bdd8)%Z (only parsing).
Notation p_target_run__2bdc := (0x10e04)%Z (only parsing).
Notation p_target_run__2c0c := (0x10e34)%Z (only parsing).
Notation p_target_run__2c7c := (0xfea4)%Z (only parsing).
Notation p_target_run__2cac := (0xfed4)%Z (only parsing).
Notation p_target_run__2e0c := (0x11034)%Z (only parsing).
Notation p_target_run__2e38 := (0x10060)%Z (only parsing).
Notation p_target_run__2e64 := (0x1108c)%Z (only parsing).
Notation p_target_run__2e90 := (0x110b8)%Z (only parsing).
Notation p_target_run__2eb4 := (0x110dc)%Z (only parsing).
Notation p_target_run__2f40 := (0x10168)%Z (only parsing).
Notation p_target_run__2f54 := (0x1117c)%Z (only parsing).
Notation p_target_run__2f6c := (0x10194)%Z (only parsing).
Notation p_target_run__2f98 := (0x101c0)%Z (only parsing).
Notation p_target_run__2fd8 := (0x10200)%Z (only parsing).
Notation p_target_run__2fe4 := (0x1120c)%Z (only parsing).
Notation p_target_run__2fec := (0x11214)%Z (only parsing).
Notation p_target_run__300c := (0x10234)%Z (only parsing).
Notation p_target_run__309c := (0x112c4)%Z (only parsing).
Notation p_target_run__30ec := (0x10314)%Z (only parsing).
Notation p_target_run__3180 := (0x103a8)%Z (only parsing).
Notation p_target_run__318c := (0x113b4)%Z (only parsing).
Notation p_target_run__3194 := (0x103bc)%Z (only parsing).
Notation p_target_run__322c := (0x10454)%Z (only parsing).
Notation p_target_run__3234 := (0x1045c)%Z (only parsing).
Notation p_target_run__3254 := (0x1047c)%Z (only parsing).
Notation p_target_run__325c := (0x11484)%Z (only parsing).
Notation p_target_run__3314 := (0x1053c)%Z (only parsing).
Notation p_target_run__331c := (0x10544)%Z (only parsing).
Notation p_target_run__333c := (0x10564)%Z (only parsing).
Notation p_target_run__3344 := (0x1056c)%Z (only parsing).
Notation p_target_run__33b4 := (0x105dc)%Z (only parsing).
Notation p_target_run__33f4 := (0x1061c)%Z (only parsing).
Notation p_target_run__3488 := (0x106b0)%Z (only parsing).
Notation p_target_run__3494 := (0x106bc)%Z (only parsing).
Notation p_target_run__34ac := (0x106d4)%Z (only parsing).
Notation p_target_run__34c4 := (0x106ec)%Z (only parsing).
Notation p_target_run__37b8 := (0x109e0)%Z (only parsing).
Notation p_target_run__3930 := (0x10b58)%Z (only parsing).
Notation p_target_run__39a8 := (0x10bd0)%Z (only parsing).
Notation p_target_run__39e8 := (0x10c10)%Z (only parsing).
Notation p_target_run__3aa8 := (0x10cd0)%Z (only parsing).
Notation p_target_run__3b68 := (0x10d90)%Z (only parsing).
Notation p_target_run__3b74 := (0x10d9c)%Z (only parsing).
Notation p_target_run__3bb4 := (0x10ddc)%Z (only parsing).
Notation p_target_run__3bc0 := (0x10de8)%Z (only parsing).
Notation p_target_run__3bd4 := (0xfdfc)%Z (only parsing).
Notation p_target_run__3c70 := (0x10e98)%Z (only parsing).
Notation p_target_run__3d44 := (0x10f6c)%Z (only parsing).
Notation p_target_run__3d48 := (0xff70)%Z (only parsing).
Notation p_tramp_alloc_arm__0 := (0x4bebc)%Z (only parsing).
Notation p_tramp_alloc_count__0 := (0x4bf94)%Z (only parsing).
Notation p_tramp_alloc_deny__0 := (0x4bf30)%Z (only parsing).
Notation p_tramp_alloc_deny__3c := (0x4af6c)%Z (only parsing).
Notation p_tramp_alloc_extend__2c := (0x4af04)%Z (only parsing).
Notation p_tramp_alloc_extend__40 := (0x4bf18)%Z (only parsing).
Notation p_uncompress2_z__68 := (0x10cd8)%Z (only parsing).
Notation p_vfprintf__28 := (0x31974)%Z (only parsing).
Notation p_vsnprintf__20 := (0x32310)%Z (only parsing).
Notation p_vsnprintf__64 := (0x30354)%Z (only parsing).
Notation p_want_def__6c := (0x4ad84)%Z (only parsing).
Notation p_want_def__70 := (0x1bd88)%Z (only parsing).
Notation p_want_def__74 := (0x1bd8c)%Z (only parsing).
Notation p_want_def__214 := (0x10f2c)%Z (only parsing).
Notation p_want_def__240 := (0xff58)%Z (only parsing).
Notation p_want_inf__60 := (0x4b14c)%Z (only parsing).
Notation p_want_inf__64 := (0x1c150)%Z (only parsing).
Notation p_want_inf__68 := (0x1c154)%Z (only parsing).
Notation p_want_inf__d0 := (0x111bc)%Z (only parsing).
Notation p_want_inf__108 := (0x101f4)%Z (only parsing).
Notation p_want_inf__124 := (0x10210)%Z (only parsing).
Notation p_zlibVersion__0 := (0x10e90)%Z (only parsing).


(*                        the old tree table's hand section (struct offsets / sizes copied, d_lit_ strings
   recomputed by content in the new image) and the rename aliases follow. *)
(*         d_lit_fmt_def_query dropped: a driver string of the old build, used by no text *)
(*         d_lit_cli_short_header dropped: a driver string of the old build, used by no text *)
Notation d_lit_zerr_need_dictionary := (0x1098b)%Z (only parsing). Notation dz_lit_zerr_need_dictionary := (16)%Z (only parsing).  (* .rodata "need dictionary" *)
Notation d_lit_zerr_stream_end := (0x10fef)%Z (only parsing). Notation dz_lit_zerr_stream_end := (11)%Z (only parsing).  (* .rodata "stream end" *)
Notation d_lit_zerr_file_error := (0x10bcd)%Z (only parsing). Notation dz_lit_zerr_file_error := (11)%Z (only parsing).  (* .rodata "file error" *)
Notation d_lit_zerr_stream_error := (0x107e8)%Z (only parsing). Notation dz_lit_zerr_stream_error := (13)%Z (only parsing).  (* .rodata "stream error" *)
Notation d_lit_zerr_data_error := (0x10516)%Z (only parsing). Notation dz_lit_zerr_data_error := (11)%Z (only parsing).  (* .rodata "data error" *)
Notation d_lit_zerr_insufficient_memory := (0x10c80)%Z (only parsing). Notation dz_lit_zerr_insufficient_memory := (20)%Z (only parsing).  (* .rodata "insufficient memory" *)
Notation d_lit_zerr_buffer_error := (0x10c2f)%Z (only parsing). Notation dz_lit_zerr_buffer_error := (13)%Z (only parsing).  (* .rodata "buffer error" *)
Notation d_lit_zerr_incompatible_version := (0x10dfe)%Z (only parsing). Notation dz_lit_zerr_incompatible_version := (21)%Z (only parsing).  (* .rodata "incompatible version" *)
Notation d_lit_imsg_incorrect_header_check := (0x10d3a)%Z (only parsing). Notation dz_lit_imsg_incorrect_header_check := (23)%Z (only parsing).  (* .rodata "incorrect header check" *)
Notation d_lit_imsg_unknown_compression_method := (0x10e57)%Z (only parsing). Notation dz_lit_imsg_unknown_compression_method := (27)%Z (only parsing).  (* .rodata "unknown compression method" *)
Notation d_lit_imsg_invalid_window_size := (0x10bd8)%Z (only parsing). Notation dz_lit_imsg_invalid_window_size := (20)%Z (only parsing).  (* .rodata "invalid window size" *)
Notation d_lit_imsg_unknown_header_flags_set := (0x10775)%Z (only parsing). Notation dz_lit_imsg_unknown_header_flags_set := (25)%Z (only parsing).  (* .rodata "unknown header flags set" *)
Notation d_lit_imsg_header_crc_mismatch := (0x10fdb)%Z (only parsing). Notation dz_lit_imsg_header_crc_mismatch := (20)%Z (only parsing).  (* .rodata "header crc mismatch" *)
Notation d_lit_imsg_invalid_block_type := (0x10b8b)%Z (only parsing). Notation dz_lit_imsg_invalid_block_type := (19)%Z (only parsing).  (* .rodata "invalid block type" *)
Notation d_lit_imsg_invalid_stored_block_lengths := (0x105a8)%Z (only parsing). Notation dz_lit_imsg_invalid_stored_block_lengths := (29)%Z (only parsing).  (* .rodata "invalid stored block lengths" *)
Notation d_lit_imsg_too_many_length_or_distance_symbols := (0x10967)%Z (only parsing). Notation dz_lit_imsg_too_many_length_or_distance_symbols := (36)%Z (only parsing).  (* .rodata "too many length or distance symbols" *)
Notation d_lit_imsg_invalid_code_lengths_set := (0x11012)%Z (only parsing). Notation dz_lit_imsg_invalid_code_lengths_set := (25)%Z (only parsing).  (* .rodata "invalid code lengths set" *)
Notation d_lit_imsg_invalid_bit_length_repeat := (0x10413)%Z (only parsing). Notation dz_lit_imsg_invalid_bit_length_repeat := (26)%Z (only parsing).  (* .rodata "invalid bit length repeat" *)
Notation d_lit_imsg_invalid_code_missing_end_of_block := (0x10d51)%Z (only parsing). Notation dz_lit_imsg_invalid_code_missing_end_of_block := (37)%Z (only parsing).  (* .rodata "invalid code -- missing end-of-block" *)
Notation d_lit_imsg_invalid_literal_lengths_set := (0x106bb)%Z (only parsing). Notation dz_lit_imsg_invalid_literal_lengths_set := (28)%Z (only parsing).  (* .rodata "invalid literal/lengths set" *)
Notation d_lit_imsg_invalid_distances_set := (0x10de4)%Z (only parsing). Notation dz_lit_imsg_invalid_distances_set := (22)%Z (only parsing).  (* .rodata "invalid distances set" *)
Notation d_lit_imsg_invalid_literal_length_code := (0x10ccb)%Z (only parsing). Notation dz_lit_imsg_invalid_literal_length_code := (28)%Z (only parsing).  (* .rodata "invalid literal/length code" *)
Notation d_lit_imsg_invalid_distance_code := (0x10633)%Z (only parsing). Notation dz_lit_imsg_invalid_distance_code := (22)%Z (only parsing).  (* .rodata "invalid distance code" *)
Notation d_lit_imsg_invalid_distance_too_far_back := (0x1042d)%Z (only parsing). Notation dz_lit_imsg_invalid_distance_too_far_back := (30)%Z (only parsing).  (* .rodata "invalid distance too far back" *)
Notation d_lit_imsg_incorrect_data_check := (0x10e72)%Z (only parsing). Notation dz_lit_imsg_incorrect_data_check := (21)%Z (only parsing).  (* .rodata "incorrect data check" *)
Notation d_lit_imsg_incorrect_length_check := (0x10bec)%Z (only parsing). Notation dz_lit_imsg_incorrect_length_check := (23)%Z (only parsing).  (* .rodata "incorrect length check" *)
Notation osz_deflate_state := (5968)%Z (only parsing).
Notation o_deflate_state__strm := (0x0)%Z (only parsing).
Notation o_deflate_state__status := (0x8)%Z (only parsing).
Notation o_deflate_state__pending_buf := (0x10)%Z (only parsing).
Notation o_deflate_state__pending_buf_size := (0x18)%Z (only parsing).
Notation o_deflate_state__pending_out := (0x20)%Z (only parsing).
Notation o_deflate_state__pending := (0x28)%Z (only parsing).
Notation o_deflate_state__wrap := (0x30)%Z (only parsing).
Notation o_deflate_state__gzhead := (0x38)%Z (only parsing).
Notation o_deflate_state__gzindex := (0x40)%Z (only parsing).
Notation o_deflate_state__method := (0x48)%Z (only parsing).
Notation o_deflate_state__last_flush := (0x4c)%Z (only parsing).
Notation o_deflate_state__w_size := (0x50)%Z (only parsing).
Notation o_deflate_state__w_bits := (0x54)%Z (only parsing).
Notation o_deflate_state__w_mask := (0x58)%Z (only parsing).
Notation o_deflate_state__window := (0x60)%Z (only parsing).
Notation o_deflate_state__window_size := (0x68)%Z (only parsing).
Notation o_deflate_state__prev := (0x70)%Z (only parsing).
Notation o_deflate_state__head := (0x78)%Z (only parsing).
Notation o_deflate_state__ins_h := (0x80)%Z (only parsing).
Notation o_deflate_state__hash_size := (0x84)%Z (only parsing).
Notation o_deflate_state__hash_bits := (0x88)%Z (only parsing).
Notation o_deflate_state__hash_mask := (0x8c)%Z (only parsing).
Notation o_deflate_state__hash_shift := (0x90)%Z (only parsing).
Notation o_deflate_state__block_start := (0x98)%Z (only parsing).
Notation o_deflate_state__match_length := (0xa0)%Z (only parsing).
Notation o_deflate_state__prev_match := (0xa4)%Z (only parsing).
Notation o_deflate_state__match_available := (0xa8)%Z (only parsing).
Notation o_deflate_state__strstart := (0xac)%Z (only parsing).
Notation o_deflate_state__match_start := (0xb0)%Z (only parsing).
Notation o_deflate_state__lookahead := (0xb4)%Z (only parsing).
Notation o_deflate_state__prev_length := (0xb8)%Z (only parsing).
Notation o_deflate_state__max_chain_length := (0xbc)%Z (only parsing).
Notation o_deflate_state__max_lazy_match := (0xc0)%Z (only parsing).
Notation o_deflate_state__level := (0xc4)%Z (only parsing).
Notation o_deflate_state__strategy := (0xc8)%Z (only parsing).
Notation o_deflate_state__good_match := (0xcc)%Z (only parsing).
Notation o_deflate_state__nice_match := (0xd0)%Z (only parsing).
Notation o_deflate_state__dyn_ltree := (0xd4)%Z (only parsing).
Notation o_deflate_state__dyn_dtree := (0x9c8)%Z (only parsing).
Notation o_deflate_state__bl_tree := (0xabc)%Z (only parsing).
Notation o_deflate_state__l_desc := (0xb58)%Z (only parsing).
Notation o_deflate_state__d_desc := (0xb70)%Z (only parsing).
Notation o_deflate_state__bl_desc := (0xb88)%Z (only parsing).
Notation o_deflate_state__bl_count := (0xba0)%Z (only parsing).
Notation o_deflate_state__heap := (0xbc0)%Z (only parsing).
Notation o_deflate_state__heap_len := (0x14b4)%Z (only parsing).
Notation o_deflate_state__heap_max := (0x14b8)%Z (only parsing).
Notation o_deflate_state__depth := (0x14bc)%Z (only parsing).
Notation o_deflate_state__sym_buf := (0x1700)%Z (only parsing).
Notation o_deflate_state__lit_bufsize := (0x1708)%Z (only parsing).
Notation o_deflate_state__sym_next := (0x170c)%Z (only parsing).
Notation o_deflate_state__sym_end := (0x1710)%Z (only parsing).
Notation o_deflate_state__opt_len := (0x1718)%Z (only parsing).
Notation o_deflate_state__static_len := (0x1720)%Z (only parsing).
Notation o_deflate_state__matches := (0x1728)%Z (only parsing).
Notation o_deflate_state__insert := (0x172c)%Z (only parsing).
Notation o_deflate_state__bi_buf := (0x1730)%Z (only parsing).
Notation o_deflate_state__bi_valid := (0x1734)%Z (only parsing).
Notation o_deflate_state__high_water := (0x1740)%Z (only parsing).
Notation osz_gz_header := (80)%Z (only parsing).
Notation o_gz_header__text := (0x0)%Z (only parsing).
Notation o_gz_header__time := (0x8)%Z (only parsing).
Notation o_gz_header__xflags := (0x10)%Z (only parsing).
Notation o_gz_header__os := (0x14)%Z (only parsing).
Notation o_gz_header__extra := (0x18)%Z (only parsing).
Notation o_gz_header__extra_len := (0x20)%Z (only parsing).
Notation o_gz_header__extra_max := (0x24)%Z (only parsing).
Notation o_gz_header__name := (0x28)%Z (only parsing).
Notation o_gz_header__name_max := (0x30)%Z (only parsing).
Notation o_gz_header__comment := (0x38)%Z (only parsing).
Notation o_gz_header__comm_max := (0x40)%Z (only parsing).
Notation o_gz_header__hcrc := (0x44)%Z (only parsing).
Notation o_gz_header__done := (0x48)%Z (only parsing).
Notation osz_inflate_state := (7176)%Z (only parsing).
Notation o_inflate_state__strm := (0x0)%Z (only parsing).
Notation o_inflate_state__mode := (0x8)%Z (only parsing).
Notation o_inflate_state__last := (0xc)%Z (only parsing).
Notation o_inflate_state__wrap := (0x10)%Z (only parsing).
Notation o_inflate_state__havedict := (0x18)%Z (only parsing).
Notation o_inflate_state__flags := (0x1c)%Z (only parsing).
Notation o_inflate_state__dmax := (0x20)%Z (only parsing).
Notation o_inflate_state__check := (0x28)%Z (only parsing).
Notation o_inflate_state__total := (0x30)%Z (only parsing).
Notation o_inflate_state__head := (0x38)%Z (only parsing).
Notation o_inflate_state__wbits := (0x44)%Z (only parsing).
Notation o_inflate_state__wsize := (0x48)%Z (only parsing).
Notation o_inflate_state__whave := (0x4c)%Z (only parsing).
Notation o_inflate_state__wnext := (0x50)%Z (only parsing).
Notation o_inflate_state__window := (0x58)%Z (only parsing).
Notation o_inflate_state__hold := (0x60)%Z (only parsing).
Notation o_inflate_state__bits := (0x68)%Z (only parsing).
Notation o_inflate_state__length := (0x6c)%Z (only parsing).
Notation o_inflate_state__offset := (0x70)%Z (only parsing).
Notation o_inflate_state__extra := (0x74)%Z (only parsing).
Notation o_inflate_state__lencode := (0x78)%Z (only parsing).
Notation o_inflate_state__distcode := (0x80)%Z (only parsing).
Notation o_inflate_state__lenbits := (0x88)%Z (only parsing).
Notation o_inflate_state__distbits := (0x8c)%Z (only parsing).
Notation o_inflate_state__ncode := (0x90)%Z (only parsing).
Notation o_inflate_state__nlen := (0x94)%Z (only parsing).
Notation o_inflate_state__ndist := (0x98)%Z (only parsing).
Notation o_inflate_state__have := (0x9c)%Z (only parsing).
Notation o_inflate_state__next := (0xa0)%Z (only parsing).
Notation o_inflate_state__lens := (0xa8)%Z (only parsing).
Notation o_inflate_state__work := (0x328)%Z (only parsing).
Notation o_inflate_state__codes := (0x568)%Z (only parsing).
Notation o_inflate_state__sane := (0x1bf8)%Z (only parsing).
Notation o_inflate_state__back := (0x1bfc)%Z (only parsing).
Notation o_inflate_state__was := (0x1c00)%Z (only parsing).
Notation osz_z_stream := (112)%Z (only parsing).
Notation o_z_stream__next_in := (0x0)%Z (only parsing).
Notation o_z_stream__avail_in := (0x8)%Z (only parsing).
Notation o_z_stream__total_in := (0x10)%Z (only parsing).
Notation o_z_stream__next_out := (0x18)%Z (only parsing).
Notation o_z_stream__avail_out := (0x20)%Z (only parsing).
Notation o_z_stream__total_out := (0x28)%Z (only parsing).
Notation o_z_stream__msg := (0x30)%Z (only parsing).
Notation o_z_stream__state := (0x38)%Z (only parsing).
Notation o_z_stream__zalloc := (0x40)%Z (only parsing).
Notation o_z_stream__zfree := (0x48)%Z (only parsing).
Notation o_z_stream__opaque := (0x50)%Z (only parsing).
Notation o_z_stream__data_type := (0x58)%Z (only parsing).
Notation o_z_stream__adler := (0x60)%Z (only parsing).
Notation o_z_stream__reserved := (0x68)%Z (only parsing).
(*                         (1.4 dsl pilot): zlib's version string is "1.4" at 1.4 (4 bytes with its NUL; "1.3.1", 6 bytes,
   at 1.3.1), the datum a_zlibVersion_1 addresses; a walk that reads more than its first byte sees new content *)
Notation d_lit_zlib_version := (0x1082e)%Z (only parsing). Notation dz_lit_zlib_version := (4)%Z (only parsing).  (* .rodata "1.4" *)
(*                         (1.4 dsl pilot): zlib 1.4 keeps ONE pair of fixed Huffman tables (inftrees.c's lenfix /
   distfix, from inffixed.h, built by inflate_fixed) where 1.3.1 had a copy in inflate.c and one in infback.c, with the
   same contents; the 1.3.1 names stay as aliases, so a file that only names a table keeps its text *)
Notation d_inflate__fixedtables__lenfix := d_lenfix (only parsing). Notation dz_inflate__fixedtables__lenfix := dz_lenfix (only parsing).
Notation d_inflate__fixedtables__distfix := d_distfix (only parsing). Notation dz_inflate__fixedtables__distfix := dz_distfix (only parsing).
Notation d_infback__fixedtables__lenfix := d_lenfix (only parsing). Notation dz_infback__fixedtables__lenfix := dz_lenfix (only parsing).
Notation d_infback__fixedtables__distfix := d_distfix (only parsing). Notation dz_infback__fixedtables__distfix := dz_distfix (only parsing).

(*         rename aliases (the new build's names under the old ones) *)
Notation d_aef_armed := d_tramp_armed (only parsing).
Notation d_aef_bits32 := d_tramp_bits32 (only parsing).
Notation d_aef_ext := d_tramp_ext (only parsing).
Notation d_aef_ext_len := d_tramp_ext_len (only parsing).
Notation d_aef_n := d_tramp_n (only parsing).
Notation dz_aef_armed := dz_tramp_armed (only parsing).
Notation dz_aef_bits32 := dz_tramp_bits32 (only parsing).
Notation dz_aef_ext := dz_tramp_ext (only parsing).
Notation dz_aef_ext_len := dz_tramp_ext_len (only parsing).
Notation dz_aef_n := dz_tramp_n (only parsing).
Notation f_aef_alloc_arm := f_tramp_alloc_arm (only parsing).
Notation f_aef_alloc_count := f_tramp_alloc_count (only parsing).
Notation f_aef_alloc_deny := f_tramp_alloc_deny (only parsing).
Notation f_aef_alloc_extend := f_tramp_alloc_extend (only parsing).
Notation f_aef_alloc_raw_malloc := f_tramp_alloc_raw_malloc (only parsing).
Notation f_aef_malloc := f_tramp_malloc (only parsing).
Notation fz_aef_alloc_arm := fz_tramp_alloc_arm (only parsing).
Notation fz_aef_alloc_count := fz_tramp_alloc_count (only parsing).
Notation fz_aef_alloc_deny := fz_tramp_alloc_deny (only parsing).
Notation fz_aef_alloc_extend := fz_tramp_alloc_extend (only parsing).
Notation fz_aef_alloc_raw_malloc := fz_tramp_alloc_raw_malloc (only parsing).
Notation fz_aef_malloc := fz_tramp_malloc (only parsing).
