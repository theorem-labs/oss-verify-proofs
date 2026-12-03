(* Machine-generated data computed from the task's compiled program image.                       
                                                                                               
                                       
                                         
                                                                                                               
                                                                                      
                                                                                                    
                                                                                      
                                                                                                                                       
                                                                     
                                                                     
                                                                     
                                                                     
                                                                                                                                                                  
                                                                                                                                                                              
                                                                                                        
                                                                                                       
                                                                                                         
                                                                                                         
                                                                                              
                                                                            *)
From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

(** * Layout *)
Notation entry_pc := (0x170f8)%Z (only parsing).
Notation phdr_addr := (0x10040)%Z (only parsing).
Notation gp_val := (0x10800)%Z (only parsing).  (* __global_pointer$ *)
Notation tp_val := (0x4ece8)%Z (only parsing).  (* builtin_tls         + 200 *)
Notation seg0_lo := (0x10000)%Z (only parsing).  (* r-- *)
Notation seg0_hi := (0x17000)%Z (only parsing).
Notation seg1_lo := (0x17000)%Z (only parsing).  (* r-x *)
Notation seg1_hi := (0x34000)%Z (only parsing).
Notation seg2_lo := (0x34000)%Z (only parsing).  (* rw- *)
Notation seg2_hi := (0x35000)%Z (only parsing).
Notation seg3_lo := (0x35000)%Z (only parsing).  (* rw- *)
Notation seg3_hi := (0x70000)%Z (only parsing).
Notation img_lo := (0x10000)%Z (only parsing).
Notation img_hi := (0x70000)%Z (only parsing).  (* Run.reserved_top *)
Notation sec_note__gnu__build_id_lo := (0x10270)%Z (only parsing).  (* .note.gnu.build-id *)
Notation sec_note__gnu__build_id_hi := (0x10294)%Z (only parsing).
Notation sec_rodata_lo := (0x10298)%Z (only parsing).  (* .rodata *)
Notation sec_rodata_hi := (0x147b0)%Z (only parsing).
Notation sec_eh_frame_hdr_lo := (0x147b0)%Z (only parsing).  (* .eh_frame_hdr *)
Notation sec_eh_frame_hdr_hi := (0x14bfc)%Z (only parsing).
Notation sec_eh_frame_lo := (0x14c00)%Z (only parsing).  (* .eh_frame *)
Notation sec_eh_frame_hi := (0x160f8)%Z (only parsing).
Notation sec_text_lo := (0x170f8)%Z (only parsing).  (* .text *)
Notation sec_text_hi := (0x3375c)%Z (only parsing).
Notation sec_init_array_lo := (0x34760)%Z (only parsing).  (* .init_array *)
Notation sec_init_array_hi := (0x34768)%Z (only parsing).
Notation sec_fini_array_lo := (0x34768)%Z (only parsing).  (* .fini_array *)
Notation sec_fini_array_hi := (0x34770)%Z (only parsing).
Notation sec_data__rel__ro_lo := (0x34770)%Z (only parsing).  (* .data.rel.ro *)
Notation sec_data__rel__ro_hi := (0x348d0)%Z (only parsing).
Notation sec_got_lo := (0x348d0)%Z (only parsing).  (* .got *)
Notation sec_got_hi := (0x34968)%Z (only parsing).
Notation sec_relro_padding_lo := (0x34968)%Z (only parsing).  (* .relro_padding *)
Notation sec_relro_padding_hi := (0x35000)%Z (only parsing).
Notation sec_data_lo := (0x35968)%Z (only parsing).  (* .data *)
Notation sec_data_hi := (0x35b54)%Z (only parsing).
Notation sec_bss_lo := (0x35b58)%Z (only parsing).  (* .bss *)
Notation sec_bss_hi := (0x6f590)%Z (only parsing).

(** * Linker symbols *)
Notation l___fini_array_end := (0x34770)%Z (only parsing).
Notation l___fini_array_start := (0x34768)%Z (only parsing).
Notation l___global_pointer_ := (0x10800)%Z (only parsing).
Notation l___init_array_end := (0x34768)%Z (only parsing).
Notation l___init_array_start := (0x34760)%Z (only parsing).

(** * Functions: f_<fn> entry, fz_<fn> size in bytes *)
Notation f__Exit := (0x2bef8)%Z (only parsing). Notation fz__Exit := (28)%Z (only parsing).  (* GLOBAL *)
Notation f____errno_location := (0x2be28)%Z (only parsing). Notation fz____errno_location := (12)%Z (only parsing).  (* LOCAL __errno_location.c *)
Notation f___addtf3 := (0x31820)%Z (only parsing). Notation fz___addtf3 := (1996)%Z (only parsing).  (* LOCAL addtf3.c *)
Notation f___aio_close := (0x2df48)%Z (only parsing). Notation fz___aio_close := (4)%Z (only parsing).  (* LOCAL __stdio_close.c *)
Notation f___cmptf2 := (0x30ea8)%Z (only parsing). Notation fz___cmptf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___divtf3 := (0x32250)%Z (only parsing). Notation fz___divtf3 := (2308)%Z (only parsing).  (* LOCAL divtf3.c *)
Notation f___do_fini := (0x171b4)%Z (only parsing). Notation fz___do_fini := (144)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation f___do_init := (0x17140)%Z (only parsing). Notation fz___do_init := (116)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation f___eqtf2 := (0x30ea8)%Z (only parsing). Notation fz___eqtf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___errno_location := (0x2be28)%Z (only parsing). Notation fz___errno_location := (12)%Z (only parsing).  (* GLOBAL *)
Notation f___extenddftf2 := (0x30bf4)%Z (only parsing). Notation fz___extenddftf2 := (400)%Z (only parsing).  (* LOCAL extenddftf2.c *)
Notation f___fe_getround := (0x31fec)%Z (only parsing). Notation fz___fe_getround := (48)%Z (only parsing).  (* LOCAL fp_mode.c *)
Notation f___fe_raise_inexact := (0x3201c)%Z (only parsing). Notation fz___fe_raise_inexact := (12)%Z (only parsing).  (* LOCAL fp_mode.c *)
Notation f___fixtfsi := (0x321a8)%Z (only parsing). Notation fz___fixtfsi := (168)%Z (only parsing).  (* LOCAL fixtfsi.c *)
Notation f___fixunstfsi := (0x32028)%Z (only parsing). Notation fz___fixunstfsi := (148)%Z (only parsing).  (* LOCAL fixunstfsi.c *)
Notation f___floatsitf := (0x31670)%Z (only parsing). Notation fz___floatsitf := (264)%Z (only parsing).  (* LOCAL floatsitf.c *)
Notation f___floatunsitf := (0x320bc)%Z (only parsing). Notation fz___floatunsitf := (236)%Z (only parsing).  (* LOCAL floatunsitf.c *)
Notation f___fpclassifyl := (0x30d8c)%Z (only parsing). Notation fz___fpclassifyl := (68)%Z (only parsing).  (* GLOBAL *)
Notation f___funcs_on_exit := (0x2be34)%Z (only parsing). Notation fz___funcs_on_exit := (4)%Z (only parsing).  (* LOCAL exit.c *)
Notation f___fwritex := (0x2d974)%Z (only parsing). Notation fz___fwritex := (312)%Z (only parsing).  (* LOCAL fwrite.c *)
Notation f___init_libc := (0x2b858)%Z (only parsing). Notation fz___init_libc := (556)%Z (only parsing).  (* LOCAL __libc_start_main.c *)
Notation f___init_ssp := (0x2bff8)%Z (only parsing). Notation fz___init_ssp := (96)%Z (only parsing).  (* LOCAL __stack_chk_fail.c *)
Notation f___init_tls := (0x2bb78)%Z (only parsing). Notation fz___init_tls := (688)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation f___lctrans := (0x30aa0)%Z (only parsing). Notation fz___lctrans := (4)%Z (only parsing).  (* LOCAL __lctrans.c *)
Notation f___lctrans__dummy := (0x30a9c)%Z (only parsing). Notation fz___lctrans__dummy := (4)%Z (only parsing).  (* LOCAL __lctrans.c, symbol dummy *)
Notation f___lctrans_impl := (0x30a9c)%Z (only parsing). Notation fz___lctrans_impl := (4)%Z (only parsing).  (* LOCAL __lctrans.c *)
Notation f___letf2 := (0x30ea8)%Z (only parsing). Notation fz___letf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___libc_exit_fini := (0x2be38)%Z (only parsing). Notation fz___libc_exit_fini := (76)%Z (only parsing).  (* LOCAL exit.c *)
Notation f___libc_free := (0x2c0a0)%Z (only parsing). Notation fz___libc_free := (460)%Z (only parsing).  (* LOCAL free.c *)
Notation f___libc_malloc_impl := (0x2ca2c)%Z (only parsing). Notation fz___libc_malloc_impl := (880)%Z (only parsing).  (* LOCAL malloc.c *)
Notation f___libc_start_init := (0x2ba84)%Z (only parsing). Notation fz___libc_start_init := (76)%Z (only parsing).  (* LOCAL __libc_start_main.c *)
Notation f___libc_start_main := (0x2bad0)%Z (only parsing). Notation fz___libc_start_main := (96)%Z (only parsing).  (* GLOBAL *)
Notation f___libc_start_main__dummy := (0x2b854)%Z (only parsing). Notation fz___libc_start_main__dummy := (4)%Z (only parsing).  (* LOCAL __libc_start_main.c, symbol dummy *)
Notation f___lock := (0x33398)%Z (only parsing). Notation fz___lock := (648)%Z (only parsing).  (* LOCAL __lock.c *)
Notation f___lockfile := (0x2dd5c)%Z (only parsing). Notation fz___lockfile := (252)%Z (only parsing).  (* LOCAL __lockfile.c *)
Notation f___lseek := (0x3371c)%Z (only parsing). Notation fz___lseek := (12)%Z (only parsing).  (* LOCAL lseek.c *)
Notation f___lttf2 := (0x30ea8)%Z (only parsing). Notation fz___lttf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___malloc_alloc_meta := (0x2c754)%Z (only parsing). Notation fz___malloc_alloc_meta := (728)%Z (only parsing).  (* LOCAL malloc.c *)
Notation f___mmap := (0x2d794)%Z (only parsing). Notation fz___mmap := (236)%Z (only parsing).  (* LOCAL mmap.c *)
Notation f___mprotect := (0x2d880)%Z (only parsing). Notation fz___mprotect := (72)%Z (only parsing).  (* LOCAL mprotect.c *)
Notation f___multf3 := (0x30f70)%Z (only parsing). Notation fz___multf3 := (1792)%Z (only parsing).  (* LOCAL multf3.c *)
Notation f___munmap := (0x2d8c8)%Z (only parsing). Notation fz___munmap := (72)%Z (only parsing).  (* LOCAL munmap.c *)
Notation f___netf2 := (0x30ea8)%Z (only parsing). Notation fz___netf2 := (200)%Z (only parsing).  (* LOCAL comparetf2.c *)
Notation f___ofl_lock := (0x2deb8)%Z (only parsing). Notation fz___ofl_lock := (48)%Z (only parsing).  (* LOCAL ofl.c *)
Notation f___set_thread_area := (0x336bc)%Z (only parsing). Notation fz___set_thread_area := (12)%Z (only parsing).  (* LOCAL default_attr.c, derived *)
Notation f___signbitl := (0x30d84)%Z (only parsing). Notation fz___signbitl := (8)%Z (only parsing).  (* GLOBAL *)
Notation f___stack_chk_fail := (0x2c058)%Z (only parsing). Notation fz___stack_chk_fail := (8)%Z (only parsing).  (* GLOBAL *)
Notation f___stack_chk_fail_local := (0x2c058)%Z (only parsing). Notation fz___stack_chk_fail_local := (8)%Z (only parsing).  (* LOCAL __stack_chk_fail.c *)
Notation f___stdio_close := (0x2df4c)%Z (only parsing). Notation fz___stdio_close := (44)%Z (only parsing).  (* LOCAL __stdio_close.c *)
Notation f___stdio_close__dummy := (0x2df48)%Z (only parsing). Notation fz___stdio_close__dummy := (4)%Z (only parsing).  (* LOCAL __stdio_close.c, symbol dummy *)
Notation f___stdio_exit := (0x2dbb8)%Z (only parsing). Notation fz___stdio_exit := (420)%Z (only parsing).  (* LOCAL __stdio_exit.c *)
Notation f___stdio_exit_needed := (0x2dbb8)%Z (only parsing). Notation fz___stdio_exit_needed := (420)%Z (only parsing).  (* LOCAL __stdio_exit.c *)
Notation f___stdio_seek := (0x2e108)%Z (only parsing). Notation fz___stdio_seek := (8)%Z (only parsing).  (* LOCAL __stdio_seek.c *)
Notation f___stdio_write := (0x2df78)%Z (only parsing). Notation fz___stdio_write := (400)%Z (only parsing).  (* LOCAL __stdio_write.c *)
Notation f___stdout_write := (0x2e110)%Z (only parsing). Notation fz___stdout_write := (160)%Z (only parsing).  (* LOCAL __stdout_write.c *)
Notation f___subtf3 := (0x31810)%Z (only parsing). Notation fz___subtf3 := (16)%Z (only parsing).  (* LOCAL subtf3.c *)
Notation f___syscall_cp := (0x336b8)%Z (only parsing). Notation fz___syscall_cp := (4)%Z (only parsing).  (* LOCAL __syscall_cp.c *)
Notation f___syscall_cp_c := (0x33694)%Z (only parsing). Notation fz___syscall_cp_c := (36)%Z (only parsing).  (* LOCAL __syscall_cp.c *)
Notation f___syscall_ret := (0x2c060)%Z (only parsing). Notation fz___syscall_ret := (56)%Z (only parsing).  (* LOCAL syscall_ret.c *)
Notation f___towrite := (0x2db64)%Z (only parsing). Notation fz___towrite := (84)%Z (only parsing).  (* LOCAL __towrite.c *)
Notation f___unlock := (0x33620)%Z (only parsing). Notation fz___unlock := (116)%Z (only parsing).  (* LOCAL __lock.c *)
Notation f___unlockfile := (0x2de58)%Z (only parsing). Notation fz___unlockfile := (96)%Z (only parsing).  (* LOCAL __lockfile.c *)
Notation f___vm_wait := (0x2d790)%Z (only parsing). Notation fz___vm_wait := (4)%Z (only parsing).  (* LOCAL mmap.c *)
Notation f__fini := (0x2be34)%Z (only parsing). Notation fz__fini := (4)%Z (only parsing).  (* WEAK *)
Notation f__init := (0x2b854)%Z (only parsing). Notation fz__init := (4)%Z (only parsing).  (* WEAK *)
Notation f__start := (0x170f8)%Z (only parsing). Notation fz__start := (28)%Z (only parsing).  (* GLOBAL, derived *)
Notation f__start_c := (0x17114)%Z (only parsing). Notation fz__start_c := (44)%Z (only parsing).  (* LOCAL crt1.c *)
Notation f__tr_align := (0x286bc)%Z (only parsing). Notation fz__tr_align := (464)%Z (only parsing).  (* LOCAL trees.c *)
Notation f__tr_flush_bits := (0x285c4)%Z (only parsing). Notation fz__tr_flush_bits := (4)%Z (only parsing).  (* LOCAL trees.c *)
Notation f__tr_flush_block := (0x2888c)%Z (only parsing). Notation fz__tr_flush_block := (2632)%Z (only parsing).  (* LOCAL trees.c *)
Notation f__tr_init := (0x27f6c)%Z (only parsing). Notation fz__tr_init := (108)%Z (only parsing).  (* LOCAL trees.c *)
Notation f__tr_stored_block := (0x28280)%Z (only parsing). Notation fz__tr_stored_block := (608)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_adler32 := (0x1bbd0)%Z (only parsing). Notation fz_adler32 := (12)%Z (only parsing).  (* GLOBAL *)
Notation f_adler32_combine := (0x1bbdc)%Z (only parsing). Notation fz_adler32_combine := (264)%Z (only parsing).  (* GLOBAL *)
Notation f_adler32_z := (0x1b6a0)%Z (only parsing). Notation fz_adler32_z := (1328)%Z (only parsing).  (* GLOBAL *)
Notation f_alloc_slot := (0x2cd9c)%Z (only parsing). Notation fz_alloc_slot := (2212)%Z (only parsing).  (* LOCAL malloc.c *)
Notation f_bi_flush := (0x285c8)%Z (only parsing). Notation fz_bi_flush := (244)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_bi_windup := (0x284e0)%Z (only parsing). Notation fz_bi_windup := (228)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_build_tree := (0x292d4)%Z (only parsing). Notation fz_build_tree := (2960)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_close := (0x336c8)%Z (only parsing). Notation fz_close := (84)%Z (only parsing).  (* GLOBAL *)
Notation f_compress := (0x1be8c)%Z (only parsing). Notation fz_compress := (76)%Z (only parsing).  (* GLOBAL *)
Notation f_compress2 := (0x1be44)%Z (only parsing). Notation fz_compress2 := (72)%Z (only parsing).  (* GLOBAL *)
Notation f_compress2_z := (0x1bce4)%Z (only parsing). Notation fz_compress2_z := (352)%Z (only parsing).  (* GLOBAL *)
Notation f_compressBound := (0x1bed8)%Z (only parsing). Notation fz_compressBound := (44)%Z (only parsing).  (* GLOBAL *)
Notation f_compress_block := (0x29e64)%Z (only parsing). Notation fz_compress_block := (2116)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_crc32 := (0x1c680)%Z (only parsing). Notation fz_crc32 := (12)%Z (only parsing).  (* GLOBAL *)
Notation f_crc32_combine := (0x1c7c0)%Z (only parsing). Notation fz_crc32_combine := (264)%Z (only parsing).  (* GLOBAL *)
Notation f_crc32_combine_gen := (0x1c68c)%Z (only parsing). Notation fz_crc32_combine_gen := (192)%Z (only parsing).  (* GLOBAL *)
Notation f_crc32_combine_op := (0x1c74c)%Z (only parsing). Notation fz_crc32_combine_op := (116)%Z (only parsing).  (* GLOBAL *)
Notation f_crc32_z := (0x1bf04)%Z (only parsing). Notation fz_crc32_z := (1916)%Z (only parsing).  (* GLOBAL *)
Notation f_default_malloc := (0x2c09c)%Z (only parsing). Notation fz_default_malloc := (4)%Z (only parsing).  (* LOCAL lite_malloc.c *)
Notation f_deflate := (0x1def4)%Z (only parsing). Notation fz_deflate := (4648)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateBound := (0x1f49c)%Z (only parsing). Notation fz_deflateBound := (4)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateBound_z := (0x1f284)%Z (only parsing). Notation fz_deflateBound_z := (536)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateCopy := (0x2074c)%Z (only parsing). Notation fz_deflateCopy := (860)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateEnd := (0x1cc34)%Z (only parsing). Notation fz_deflateEnd := (364)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateGetDictionary := (0x1d65c)%Z (only parsing). Notation fz_deflateGetDictionary := (348)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateInit2_ := (0x1c8e4)%Z (only parsing). Notation fz_deflateInit2_ := (848)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateInit_ := (0x1c8c8)%Z (only parsing). Notation fz_deflateInit_ := (28)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateParams := (0x1dc8c)%Z (only parsing). Notation fz_deflateParams := (616)%Z (only parsing).  (* GLOBAL *)
Notation f_deflatePending := (0x1d9d4)%Z (only parsing). Notation fz_deflatePending := (204)%Z (only parsing).  (* GLOBAL *)
Notation f_deflatePrime := (0x1daa0)%Z (only parsing). Notation fz_deflatePrime := (492)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateReset := (0x1cda0)%Z (only parsing). Notation fz_deflateReset := (324)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateResetKeep := (0x1d7b8)%Z (only parsing). Notation fz_deflateResetKeep := (392)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateSetDictionary := (0x1cee4)%Z (only parsing). Notation fz_deflateSetDictionary := (820)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateSetHeader := (0x1d940)%Z (only parsing). Notation fz_deflateSetHeader := (148)%Z (only parsing).  (* GLOBAL *)
Notation f_deflateTune := (0x1f1f0)%Z (only parsing). Notation fz_deflateTune := (148)%Z (only parsing).  (* GLOBAL *)
Notation f_deflate_fast := (0x20b9c)%Z (only parsing). Notation fz_deflate_fast := (1956)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_deflate_huff := (0x1fdac)%Z (only parsing). Notation fz_deflate_huff := (888)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_deflate_rle := (0x20124)%Z (only parsing). Notation fz_deflate_rle := (1576)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_deflate_slow := (0x21340)%Z (only parsing). Notation fz_deflate_slow := (2392)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_deflate_stored := (0x1f5f0)%Z (only parsing). Notation fz_deflate_stored := (1980)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_dsl_cstr := (0x1b1f8)%Z (only parsing). Notation fz_dsl_cstr := (132)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_fetch := (0x1a300)%Z (only parsing). Notation fz_dsl_fetch := (80)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_fill := (0x1b59c)%Z (only parsing). Notation fz_dsl_fill := (96)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_flag := (0x1ac34)%Z (only parsing). Notation fz_dsl_flag := (96)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_fold := (0x1a24c)%Z (only parsing). Notation fz_dsl_fold := (80)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_frame_hdr := (0x1a1b4)%Z (only parsing). Notation fz_dsl_frame_hdr := (152)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_hclear := (0x1a29c)%Z (only parsing). Notation fz_dsl_hclear := (100)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_hget := (0x1b500)%Z (only parsing). Notation fz_dsl_hget := (156)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_hput := (0x1ae18)%Z (only parsing). Notation fz_dsl_hput := (148)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_hset := (0x1b0c4)%Z (only parsing). Notation fz_dsl_hset := (84)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_note := (0x1aa58)%Z (only parsing). Notation fz_dsl_note := (72)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_report := (0x1aaa0)%Z (only parsing). Notation fz_dsl_report := (116)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_ser_bytes := (0x1a81c)%Z (only parsing). Notation fz_dsl_ser_bytes := (160)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_ser_str := (0x1a91c)%Z (only parsing). Notation fz_dsl_ser_str := (144)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_ser_u32 := (0x1a8bc)%Z (only parsing). Notation fz_dsl_ser_u32 := (96)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_serialize := (0x1a45c)%Z (only parsing). Notation fz_dsl_serialize := (776)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_take := (0x1b118)%Z (only parsing). Notation fz_dsl_take := (224)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_u32 := (0x1a3e8)%Z (only parsing). Notation fz_dsl_u32 := (116)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_u8 := (0x1a398)%Z (only parsing). Notation fz_dsl_u8 := (80)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_vnote := (0x1a350)%Z (only parsing). Notation fz_dsl_vnote := (72)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_vnote_v := (0x1a764)%Z (only parsing). Notation fz_dsl_vnote_v := (184)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_dsl_zalloc := (0x1a9ac)%Z (only parsing). Notation fz_dsl_zalloc := (172)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_enframe := (0x2d640)%Z (only parsing). Notation fz_enframe := (336)%Z (only parsing).  (* LOCAL malloc.c *)
Notation f_exit := (0x2be84)%Z (only parsing). Notation fz_exit := (116)%Z (only parsing).  (* GLOBAL *)
Notation f_exit__dummy := (0x2be34)%Z (only parsing). Notation fz_exit__dummy := (4)%Z (only parsing).  (* LOCAL exit.c, symbol dummy *)
Notation f_fa_zalloc_hook := (0x1b5fc)%Z (only parsing). Notation fz_fa_zalloc_hook := (128)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_fa_zfree_hook := (0x1b67c)%Z (only parsing). Notation fz_fa_zfree_hook := (36)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_fill_window := (0x1d218)%Z (only parsing). Notation fz_fill_window := (1092)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_flush_pending := (0x1f4a0)%Z (only parsing). Notation fz_flush_pending := (220)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_fmt_fp := (0x2f398)%Z (only parsing). Notation fz_fmt_fp := (5832)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation f_fprintf := (0x2d910)%Z (only parsing). Notation fz_fprintf := (100)%Z (only parsing).  (* GLOBAL *)
Notation f_free := (0x2c098)%Z (only parsing). Notation fz_free := (4)%Z (only parsing).  (* GLOBAL *)
Notation f_frexpl := (0x30dd0)%Z (only parsing). Notation fz_frexpl := (216)%Z (only parsing).  (* GLOBAL *)
Notation f_fwrite := (0x2daac)%Z (only parsing). Notation fz_fwrite := (184)%Z (only parsing).  (* GLOBAL *)
Notation f_fwrite_unlocked := (0x2daac)%Z (only parsing). Notation fz_fwrite_unlocked := (184)%Z (only parsing).  (* WEAK *)
Notation f_get_meta := (0x2c26c)%Z (only parsing). Notation fz_get_meta := (272)%Z (only parsing).  (* LOCAL free.c *)
Notation f_ib_in := (0x1b408)%Z (only parsing). Notation fz_ib_in := (76)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_ib_out := (0x1b454)%Z (only parsing). Notation fz_ib_out := (172)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_inflate := (0x22654)%Z (only parsing). Notation fz_inflate := (10308)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateBack := (0x25b48)%Z (only parsing). Notation fz_inflateBack := (4676)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateBackEnd := (0x26d8c)%Z (only parsing). Notation fz_inflateBackEnd := (84)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateBackInit_ := (0x25a28)%Z (only parsing). Notation fz_inflateBackInit_ := (288)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateCopy := (0x25720)%Z (only parsing). Notation fz_inflateCopy := (580)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateEnd := (0x2505c)%Z (only parsing). Notation fz_inflateEnd := (172)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateGetDictionary := (0x25108)%Z (only parsing). Notation fz_inflateGetDictionary := (320)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateGetHeader := (0x25384)%Z (only parsing). Notation fz_inflateGetHeader := (128)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateInit2_ := (0x222f0)%Z (only parsing). Notation fz_inflateInit2_ := (308)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateInit_ := (0x22424)%Z (only parsing). Notation fz_inflateInit_ := (356)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateMark := (0x25964)%Z (only parsing). Notation fz_inflateMark := (196)%Z (only parsing).  (* GLOBAL *)
Notation f_inflatePrime := (0x22588)%Z (only parsing). Notation fz_inflatePrime := (204)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateReset := (0x22044)%Z (only parsing). Notation fz_inflateReset := (392)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateReset2 := (0x221cc)%Z (only parsing). Notation fz_inflateReset2 := (292)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateSetDictionary := (0x25248)%Z (only parsing). Notation fz_inflateSetDictionary := (316)%Z (only parsing).  (* GLOBAL *)
Notation f_inflateSync := (0x25404)%Z (only parsing). Notation fz_inflateSync := (796)%Z (only parsing).  (* GLOBAL *)
Notation f_inflate_fast := (0x27718)%Z (only parsing). Notation fz_inflate_fast := (2132)%Z (only parsing).  (* LOCAL inffast.c *)
Notation f_inflate_fixed := (0x276dc)%Z (only parsing). Notation fz_inflate_fixed := (60)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation f_inflate_table := (0x26de0)%Z (only parsing). Notation fz_inflate_table := (2300)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation f_init_block := (0x27fd8)%Z (only parsing). Notation fz_init_block := (680)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_keep := (0x1ac94)%Z (only parsing). Notation fz_keep := (172)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_libc_exit_fini := (0x2be38)%Z (only parsing). Notation fz_libc_exit_fini := (76)%Z (only parsing).  (* LOCAL exit.c *)
Notation f_libc_start_init := (0x2ba84)%Z (only parsing). Notation fz_libc_start_init := (76)%Z (only parsing).  (* LOCAL __libc_start_main.c *)
Notation f_libc_start_main_stage2 := (0x2bb30)%Z (only parsing). Notation fz_libc_start_main_stage2 := (72)%Z (only parsing).  (* LOCAL __libc_start_main.c *)
Notation f_longest_match := (0x21c98)%Z (only parsing). Notation fz_longest_match := (940)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_lseek := (0x3371c)%Z (only parsing). Notation fz_lseek := (12)%Z (only parsing).  (* WEAK *)
Notation f_main := (0x17244)%Z (only parsing). Notation fz_main := (708)%Z (only parsing).  (* GLOBAL *)
Notation f_malloc := (0x2c09c)%Z (only parsing). Notation fz_malloc := (4)%Z (only parsing).  (* WEAK *)
Notation f_memchr := (0x332cc)%Z (only parsing). Notation fz_memchr := (204)%Z (only parsing).  (* GLOBAL *)
Notation f_memcpy := (0x32cfc)%Z (only parsing). Notation fz_memcpy := (1028)%Z (only parsing).  (* GLOBAL *)
Notation f_memset := (0x33100)%Z (only parsing). Notation fz_memset := (248)%Z (only parsing).  (* GLOBAL *)
Notation f_mmap := (0x2d794)%Z (only parsing). Notation fz_mmap := (236)%Z (only parsing).  (* WEAK *)
Notation f_mmap__dummy := (0x2d790)%Z (only parsing). Notation fz_mmap__dummy := (4)%Z (only parsing).  (* LOCAL mmap.c, symbol dummy *)
Notation f_mprotect := (0x2d880)%Z (only parsing). Notation fz_mprotect := (72)%Z (only parsing).  (* WEAK *)
Notation f_munmap := (0x2d8c8)%Z (only parsing). Notation fz_munmap := (72)%Z (only parsing).  (* WEAK *)
Notation f_new_stream := (0x1ad40)%Z (only parsing). Notation fz_new_stream := (92)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_nontrivial_free := (0x2c37c)%Z (only parsing). Notation fz_nontrivial_free := (984)%Z (only parsing).  (* LOCAL free.c *)
Notation f_note_counters := (0x1b27c)%Z (only parsing). Notation fz_note_counters := (40)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_note_msg := (0x1ad9c)%Z (only parsing). Notation fz_note_msg := (124)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_open := (0x2bf14)%Z (only parsing). Notation fz_open := (228)%Z (only parsing).  (* GLOBAL *)
Notation f_pad := (0x2f2c4)%Z (only parsing). Notation fz_pad := (212)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation f_pop_arg := (0x2f190)%Z (only parsing). Notation fz_pop_arg := (308)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation f_pqdownheap := (0x2a6a8)%Z (only parsing). Notation fz_pqdownheap := (616)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_printf_core := (0x2e360)%Z (only parsing). Notation fz_printf_core := (3632)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation f_putShortMSB := (0x1f57c)%Z (only parsing). Notation fz_putShortMSB := (116)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_read := (0x33728)%Z (only parsing). Notation fz_read := (52)%Z (only parsing).  (* GLOBAL *)
Notation f_read_buf := (0x20aa8)%Z (only parsing). Notation fz_read_buf := (244)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_scalbn := (0x31778)%Z (only parsing). Notation fz_scalbn := (152)%Z (only parsing).  (* GLOBAL *)
Notation f_scan_tree := (0x2a910)%Z (only parsing). Notation fz_scan_tree := (512)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_sccp := (0x33694)%Z (only parsing). Notation fz_sccp := (36)%Z (only parsing).  (* LOCAL __syscall_cp.c *)
Notation f_send_tree := (0x2ab10)%Z (only parsing). Notation fz_send_tree := (2436)%Z (only parsing).  (* LOCAL trees.c *)
Notation f_slide_hash := (0x1f11c)%Z (only parsing). Notation fz_slide_hash := (212)%Z (only parsing).  (* LOCAL deflate.c *)
Notation f_sn_write := (0x32c20)%Z (only parsing). Notation fz_sn_write := (220)%Z (only parsing).  (* LOCAL vsnprintf.c *)
Notation f_snprintf := (0x2dee8)%Z (only parsing). Notation fz_snprintf := (96)%Z (only parsing).  (* GLOBAL *)
Notation f_stage_bytes := (0x1ab14)%Z (only parsing). Notation fz_stage_bytes := (288)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_static_init_tls := (0x2bb78)%Z (only parsing). Notation fz_static_init_tls := (688)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation f_strerror := (0x30a60)%Z (only parsing). Notation fz_strerror := (60)%Z (only parsing).  (* GLOBAL *)
Notation f_strlen := (0x331f8)%Z (only parsing). Notation fz_strlen := (144)%Z (only parsing).  (* GLOBAL *)
Notation f_strnlen := (0x33288)%Z (only parsing). Notation fz_strnlen := (68)%Z (only parsing).  (* GLOBAL *)
Notation f_target_alloc_count := (0x1752c)%Z (only parsing). Notation fz_target_alloc_count := (4)%Z (only parsing).  (* GLOBAL *)
Notation f_target_alloc_init := (0x17508)%Z (only parsing). Notation fz_target_alloc_init := (36)%Z (only parsing).  (* GLOBAL *)
Notation f_target_run := (0x17530)%Z (only parsing). Notation fz_target_run := (11396)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_arm := (0x2b720)%Z (only parsing). Notation fz_tramp_alloc_arm := (28)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_count := (0x2b7f8)%Z (only parsing). Notation fz_tramp_alloc_count := (12)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_deny := (0x2b794)%Z (only parsing). Notation fz_tramp_alloc_deny := (100)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_extend := (0x2b73c)%Z (only parsing). Notation fz_tramp_alloc_extend := (88)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_alloc_raw_malloc := (0x2b804)%Z (only parsing). Notation fz_tramp_alloc_raw_malloc := (4)%Z (only parsing).  (* GLOBAL *)
Notation f_tramp_malloc := (0x2b808)%Z (only parsing). Notation fz_tramp_malloc := (76)%Z (only parsing).  (* GLOBAL *)
Notation f_uncompress := (0x2b6a4)%Z (only parsing). Notation fz_uncompress := (80)%Z (only parsing).  (* GLOBAL *)
Notation f_uncompress2 := (0x2b630)%Z (only parsing). Notation fz_uncompress2 := (116)%Z (only parsing).  (* GLOBAL *)
Notation f_uncompress2_z := (0x2b494)%Z (only parsing). Notation fz_uncompress2_z := (412)%Z (only parsing).  (* GLOBAL *)
Notation f_updatewindow := (0x24e98)%Z (only parsing). Notation fz_updatewindow := (452)%Z (only parsing).  (* LOCAL inflate.c *)
Notation f_vfprintf := (0x2e1b0)%Z (only parsing). Notation fz_vfprintf := (432)%Z (only parsing).  (* GLOBAL *)
Notation f_vsnprintf := (0x32b54)%Z (only parsing). Notation fz_vsnprintf := (204)%Z (only parsing).  (* GLOBAL *)
Notation f_want_def := (0x1aeac)%Z (only parsing). Notation fz_want_def := (536)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_want_inf := (0x1b2a4)%Z (only parsing). Notation fz_want_inf := (356)%Z (only parsing).  (* LOCAL dsl.c *)
Notation f_wcrtomb := (0x30ac8)%Z (only parsing). Notation fz_wcrtomb := (300)%Z (only parsing).  (* GLOBAL *)
Notation f_wctomb := (0x30aa4)%Z (only parsing). Notation fz_wctomb := (36)%Z (only parsing).  (* GLOBAL *)
Notation f_zcalloc := (0x2b708)%Z (only parsing). Notation fz_zcalloc := (16)%Z (only parsing).  (* LOCAL zutil.c *)
Notation f_zcfree := (0x2b718)%Z (only parsing). Notation fz_zcfree := (8)%Z (only parsing).  (* LOCAL zutil.c *)
Notation f_zlibCompileFlags := (0x2b700)%Z (only parsing). Notation fz_zlibCompileFlags := (8)%Z (only parsing).  (* GLOBAL *)
Notation f_zlibVersion := (0x2b6f4)%Z (only parsing). Notation fz_zlibVersion := (12)%Z (only parsing).  (* GLOBAL *)

(** * Objects: d_<obj> address, dz_<obj> size in bytes *)
Notation d___EH_FRAME_LIST_END__ := (0x14c00)%Z (only parsing). Notation dz___EH_FRAME_LIST_END__ := (4)%Z (only parsing).  (* LOCAL crtend.c *)
Notation d___EH_FRAME_LIST__ := (0x14c00)%Z (only parsing). Notation dz___EH_FRAME_LIST__ := (0)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d____environ := (0x4ec18)%Z (only parsing). Notation dz____environ := (8)%Z (only parsing).  (* WEAK *)
Notation d___default_stacksize := (0x35b50)%Z (only parsing). Notation dz___default_stacksize := (4)%Z (only parsing).  (* LOCAL default_attr.c *)
Notation d___do_fini____finalized := (0x35ba0)%Z (only parsing). Notation dz___do_fini____finalized := (1)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___do_init____initialized := (0x35b58)%Z (only parsing). Notation dz___do_init____initialized := (1)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___do_init____object := (0x35b60)%Z (only parsing). Notation dz___do_init____object := (64)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___dso_handle := (0x35968)%Z (only parsing). Notation dz___dso_handle := (8)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___environ := (0x4ec18)%Z (only parsing). Notation dz___environ := (8)%Z (only parsing).  (* GLOBAL *)
Notation d___fini := (0x34768)%Z (only parsing). Notation dz___fini := (8)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___hwcap := (0x6edb8)%Z (only parsing). Notation dz___hwcap := (8)%Z (only parsing).  (* LOCAL libc.c *)
Notation d___init := (0x34760)%Z (only parsing). Notation dz___init := (8)%Z (only parsing).  (* LOCAL crtbegin.c *)
Notation d___libc := (0x6ed50)%Z (only parsing). Notation dz___libc := (104)%Z (only parsing).  (* LOCAL libc.c *)
Notation d___malloc_context := (0x6edc8)%Z (only parsing). Notation dz___malloc_context := (928)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d___malloc_lock := (0x6edc0)%Z (only parsing). Notation dz___malloc_lock := (4)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d___malloc_size_classes := (0x13b4c)%Z (only parsing). Notation dz___malloc_size_classes := (96)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d___progname := (0x6ed40)%Z (only parsing). Notation dz___progname := (8)%Z (only parsing).  (* GLOBAL *)
Notation d___progname_full := (0x6ed48)%Z (only parsing). Notation dz___progname_full := (8)%Z (only parsing).  (* GLOBAL *)
Notation d___stack_chk_guard := (0x6ed30)%Z (only parsing). Notation dz___stack_chk_guard := (8)%Z (only parsing).  (* GLOBAL *)
Notation d___stderr_FILE := (0x35970)%Z (only parsing). Notation dz___stderr_FILE := (232)%Z (only parsing).  (* LOCAL stderr.c *)
Notation d___stderr_used := (0x35a58)%Z (only parsing). Notation dz___stderr_used := (8)%Z (only parsing).  (* LOCAL stderr.c *)
Notation d___stdin_used := (0x6f168)%Z (only parsing). Notation dz___stdin_used := (8)%Z (only parsing).  (* LOCAL __stdio_exit.c *)
Notation d___stdout_FILE := (0x35a60)%Z (only parsing). Notation dz___stdout_FILE := (232)%Z (only parsing).  (* LOCAL stdout.c *)
Notation d___stdout_used := (0x35b48)%Z (only parsing). Notation dz___stdout_used := (8)%Z (only parsing).  (* LOCAL stdout.c *)
Notation d___sysinfo := (0x6ed38)%Z (only parsing). Notation dz___sysinfo := (8)%Z (only parsing).  (* LOCAL defsysinfo.c *)
Notation d___thread_list_lock := (0x6ecf0)%Z (only parsing). Notation dz___thread_list_lock := (4)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation d__dist_code := (0x1309e)%Z (only parsing). Notation dz__dist_code := (512)%Z (only parsing).  (* LOCAL trees.c *)
Notation d__environ := (0x4ec18)%Z (only parsing). Notation dz__environ := (8)%Z (only parsing).  (* WEAK *)
Notation d__length_code := (0x1329e)%Z (only parsing). Notation dz__length_code := (256)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_base_dist := (0x13a58)%Z (only parsing). Notation dz_base_dist := (120)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_base_length := (0x139e4)%Z (only parsing). Notation dz_base_length := (116)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_bl_order := (0x139d0)%Z (only parsing). Notation dz_bl_order := (19)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_builtin_tls := (0x4ec20)%Z (only parsing). Notation dz_builtin_tls := (131280)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation d_configuration_table := (0x34770)%Z (only parsing). Notation dz_configuration_table := (160)%Z (only parsing).  (* LOCAL deflate.c *)
Notation d_crc_braid_table := (0x1158c)%Z (only parsing). Notation dz_crc_braid_table := (4096)%Z (only parsing).  (* LOCAL crc32.c *)
Notation d_crc_table := (0x1118c)%Z (only parsing). Notation dz_crc_table := (1024)%Z (only parsing).  (* LOCAL crc32.c *)
Notation d_distfix := (0x1301e)%Z (only parsing). Notation dz_distfix := (128)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_dsl_alloc_armed := (0x4dba8)%Z (only parsing). Notation dz_dsl_alloc_armed := (1)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_dsl_step__flushes := (0x1115c)%Z (only parsing). Notation dz_dsl_step__flushes := (28)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_dsl_step__flushes__62 := (0x11178)%Z (only parsing). Notation dz_dsl_step__flushes__62 := (20)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_dummy_file := (0x6f168)%Z (only parsing). Notation dz_dummy_file := (8)%Z (only parsing).  (* LOCAL __stdio_exit.c *)
Notation d_environ := (0x4ec18)%Z (only parsing). Notation dz_environ := (8)%Z (only parsing).  (* WEAK *)
Notation d_errmsgidx := (0x1469c)%Z (only parsing). Notation dz_errmsgidx := (264)%Z (only parsing).  (* LOCAL strerror.c *)
Notation d_errmsgstr := (0x13ef4)%Z (only parsing). Notation dz_errmsgstr := (1960)%Z (only parsing).  (* LOCAL strerror.c *)
Notation d_exit__exit_lock := (0x6ed28)%Z (only parsing). Notation dz_exit__exit_lock := (4)%Z (only parsing).  (* LOCAL exit.c *)
Notation d_extra_blbits := (0x13984)%Z (only parsing). Notation dz_extra_blbits := (76)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_extra_dbits := (0x1390c)%Z (only parsing). Notation dz_extra_dbits := (120)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_extra_lbits := (0x13898)%Z (only parsing). Notation dz_extra_lbits := (116)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_fa_n := (0x45ba4)%Z (only parsing). Notation dz_fa_n := (4)%Z (only parsing).  (* GLOBAL *)
Notation d_fa_ready := (0x4dbac)%Z (only parsing). Notation dz_fa_ready := (1)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_ihdr := (0x4dbd0)%Z (only parsing). Notation dz_ihdr := (48)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_inflateBack__order := (0x126fc)%Z (only parsing). Notation dz_inflateBack__order := (38)%Z (only parsing).  (* LOCAL infback.c *)
Notation d_inflate__order := (0x12688)%Z (only parsing). Notation dz_inflate__order := (38)%Z (only parsing).  (* LOCAL inflate.c *)
Notation d_inflate_table__dbase := (0x1279e)%Z (only parsing). Notation dz_inflate_table__dbase := (64)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_inflate_table__dext := (0x127de)%Z (only parsing). Notation dz_inflate_table__dext := (64)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_inflate_table__lbase := (0x12722)%Z (only parsing). Notation dz_inflate_table__lbase := (62)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_inflate_table__lext := (0x12760)%Z (only parsing). Notation dz_inflate_table__lext := (62)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_lenfix := (0x1281e)%Z (only parsing). Notation dz_lenfix := (2048)%Z (only parsing).  (* LOCAL inftrees.c *)
Notation d_main_tls := (0x6ecf8)%Z (only parsing). Notation dz_main_tls := (48)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation d_med_cnt_tab := (0x13bc7)%Z (only parsing). Notation dz_med_cnt_tab := (4)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d_ofl_head := (0x6f178)%Z (only parsing). Notation dz_ofl_head := (8)%Z (only parsing).  (* LOCAL ofl.c *)
Notation d_ofl_lock := (0x6f170)%Z (only parsing). Notation dz_ofl_lock := (4)%Z (only parsing).  (* LOCAL ofl.c *)
Notation d_program_invocation_name := (0x6ed48)%Z (only parsing). Notation dz_program_invocation_name := (8)%Z (only parsing).  (* WEAK *)
Notation d_program_invocation_short_name := (0x6ed40)%Z (only parsing). Notation dz_program_invocation_short_name := (8)%Z (only parsing).  (* WEAK *)
Notation d_read_stage := (0x35ba1)%Z (only parsing). Notation dz_read_stage := (65536)%Z (only parsing).  (* LOCAL cli.c *)
Notation d_sc_dict := (0x4dbc0)%Z (only parsing). Notation dz_sc_dict := (8)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_sc_in := (0x4dbb0)%Z (only parsing). Notation dz_sc_in := (8)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_sc_out := (0x4dbb8)%Z (only parsing). Notation dz_sc_out := (8)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_sc_win := (0x4dbc8)%Z (only parsing). Notation dz_sc_win := (8)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_ser_win := (0x45ba8)%Z (only parsing). Notation dz_ser_win := (32768)%Z (only parsing).  (* LOCAL dsl.c *)
Notation d_small_cnt_tab := (0x13bac)%Z (only parsing). Notation dz_small_cnt_tab := (27)%Z (only parsing).  (* LOCAL malloc.c *)
Notation d_states := (0x13d14)%Z (only parsing). Notation dz_states := (464)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation d_static_bl_desc := (0x34850)%Z (only parsing). Notation dz_static_bl_desc := (32)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_static_d_desc := (0x34830)%Z (only parsing). Notation dz_static_d_desc := (32)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_static_dtree := (0x1381e)%Z (only parsing). Notation dz_static_dtree := (120)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_static_init_tls__msg := (0x13ad0)%Z (only parsing). Notation dz_static_init_tls__msg := (92)%Z (only parsing).  (* LOCAL __init_tls.c *)
Notation d_static_l_desc := (0x34810)%Z (only parsing). Notation dz_static_l_desc := (32)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_static_ltree := (0x1339e)%Z (only parsing). Notation dz_static_ltree := (1152)%Z (only parsing).  (* LOCAL trees.c *)
Notation d_stderr := (0x348c0)%Z (only parsing). Notation dz_stderr := (8)%Z (only parsing).  (* GLOBAL *)
Notation d_stderr__buf := (0x6f180)%Z (only parsing). Notation dz_stderr__buf := (8)%Z (only parsing).  (* LOCAL stderr.c, symbol buf *)
Notation d_stdout := (0x348c8)%Z (only parsing). Notation dz_stdout := (8)%Z (only parsing).  (* GLOBAL *)
Notation d_stdout__buf := (0x6f188)%Z (only parsing). Notation dz_stdout__buf := (1032)%Z (only parsing).  (* LOCAL stdout.c, symbol buf *)
Notation d_tramp_armed := (0x4ec00)%Z (only parsing). Notation dz_tramp_armed := (1)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_tramp_bits32 := (0x4ec04)%Z (only parsing). Notation dz_tramp_bits32 := (4)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_tramp_ext := (0x4dc00)%Z (only parsing). Notation dz_tramp_ext := (4096)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_tramp_ext_len := (0x4ec10)%Z (only parsing). Notation dz_tramp_ext_len := (8)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_tramp_n := (0x4ec08)%Z (only parsing). Notation dz_tramp_n := (4)%Z (only parsing).  (* LOCAL tramp_alloc.c *)
Notation d_x2n_table := (0x1258c)%Z (only parsing). Notation dz_x2n_table := (128)%Z (only parsing).  (* LOCAL crc32.c *)
Notation d_xdigits := (0x13ee4)%Z (only parsing). Notation dz_xdigits := (16)%Z (only parsing).  (* LOCAL vfprintf.c *)
Notation d_z_errmsg := (0x34870)%Z (only parsing). Notation dz_z_errmsg := (80)%Z (only parsing).  (* GLOBAL *)

(** * Anonymous data addressed by code: a_<fn>_<k> *)
Notation a___do_fini_1 := (0x34900)%Z (only parsing).  (* .got 8-byte datum 0000000000000000 *)
Notation a___do_fini_2 := (0x34908)%Z (only parsing).  (* .got 8-byte datum 0000000000000000 *)
Notation a___do_init_1 := (0x348f8)%Z (only parsing).  (* .got 8-byte datum 0000000000000000 *)
Notation a___fe_getround_1 := (0x147a4)%Z (only parsing).  (* .rodata bytes 030000000100000002000000011b033b *)
Notation a___init_libc_1 := (0x34928)%Z (only parsing).  (* .got 8-byte datum 18ec040000000000 *)
Notation a___init_libc_2 := (0x1065d)%Z (only parsing).  (* .rodata bytes 006465665f6865616465722077623d25 *)
Notation a___init_libc_3 := (0x34930)%Z (only parsing).  (* .got 8-byte datum 48ed060000000000 *)
Notation a___init_libc_4 := (0x34938)%Z (only parsing).  (* .got 8-byte datum 40ed060000000000 *)
Notation a___init_libc_5 := (0x1102b)%Z (only parsing).  (* .rodata "/dev/null" *)
Notation a___init_ssp_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a___init_tls_1 := (0x348d8)%Z (only parsing).  (* .got 8-byte datum 0000000000000000 *)
Notation a___libc_exit_fini_1 := (0x34958)%Z (only parsing).  (* .got 8-byte datum 7047030000000000 *)
Notation a___libc_exit_fini_2 := (0x34960)%Z (only parsing).  (* .got 8-byte datum 6847030000000000 *)
Notation a___libc_malloc_impl_1 := (0x13b2c)%Z (only parsing).  (* .rodata bytes 00011c021d0e18031e16140f19110408 *)
Notation a___libc_start_init_1 := (0x34940)%Z (only parsing).  (* .got 8-byte datum 6847030000000000 *)
Notation a___libc_start_init_2 := (0x34948)%Z (only parsing).  (* .got 8-byte datum 6047030000000000 *)
Notation a___malloc_alloc_meta_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a___stdio_write_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a___stdout_write_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a__start_c_1 := (0x348e0)%Z (only parsing).  (* .got 8-byte datum 4472010000000000 *)
Notation a__start_c_2 := (0x348e8)%Z (only parsing).  (* .got 8-byte datum 54b8020000000000 *)
Notation a__start_c_3 := (0x348f0)%Z (only parsing).  (* .got 8-byte datum 34be020000000000 *)
Notation a_adler32_combine_1 := (0x11048)%Z (only parsing).  (* .rodata 8-byte datum cdc52f0de1000f00 *)
Notation a_adler32_z_1 := (0x11048)%Z (only parsing).  (* .rodata 8-byte datum cdc52f0de1000f00 *)
Notation a_alloc_slot_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_alloc_slot_2 := (0x13b2c)%Z (only parsing).  (* .rodata bytes 00011c021d0e18031e16140f19110408 *)
Notation a_compress2_z_1 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_deflate_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflate_2 := (0x34920)%Z (only parsing).  (* .got 8-byte datum 7048030000000000 *)
Notation a_deflateBound_z_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateCopy_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateEnd_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateGetDictionary_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateInit2__1 := (0x34920)%Z (only parsing).  (* .got 8-byte datum 7048030000000000 *)
Notation a_deflateParams_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflatePending_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflatePrime_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateResetKeep_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateSetDictionary_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateSetHeader_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_deflateTune_1 := (0x110c0)%Z (only parsing).  (* .rodata 8-byte datum 0110010004400001 *)
Notation a_dsl_report_1 := (0x110b0)%Z (only parsing).  (* .rodata 8-byte datum 83039d73b00f6514 *)
Notation a_dsl_report_2 := (0x108c8)%Z (only parsing).  (* .rodata "%s rc=%d n=%lu h=%016llx." *)
Notation a_dsl_take_1 := (0x1065d)%Z (only parsing).  (* .rodata bytes 006465665f6865616465722077623d25 *)
Notation a_dsl_vnote_v_1 := (0x34918)%Z (only parsing).  (* .got 8-byte datum c848030000000000 *)
Notation a_fmt_fp_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_fmt_fp_2 := (0x105c5)%Z (only parsing).  (* .rodata "-0X+0X 0X-0x+0x 0x" *)
Notation a_fmt_fp_3 := (0x11040)%Z (only parsing).  (* .rodata 8-byte datum 000000000000b041 *)
Notation a_fmt_fp_4 := (0x10909)%Z (only parsing).  (* .rodata "inf" *)
Notation a_fmt_fp_5 := (0x10e13)%Z (only parsing).  (* .rodata "nan" *)
Notation a_fmt_fp_6 := (0x10b0a)%Z (only parsing).  (* .rodata "INF" *)
Notation a_fmt_fp_7 := (0x10dfa)%Z (only parsing).  (* .rodata "NAN" *)
Notation a_fmt_fp_8 := (0x110a8)%Z (only parsing).  (* .rodata 8-byte datum 535a9ba02fb84400 *)
Notation a_fmt_fp_9 := (0x11088)%Z (only parsing).  (* .rodata 8-byte datum 000000000000e03f *)
Notation a_fmt_fp_10 := (0x11070)%Z (only parsing).  (* .rodata 8-byte datum 000000000000f03f *)
Notation a_fmt_fp_11 := (0x110a0)%Z (only parsing).  (* .rodata 8-byte datum 000000000000f83f *)
Notation a_fmt_fp_12 := (0x1069c)%Z (only parsing).  (* .rodata "." *)
Notation a_fprintf_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_frexpl_1 := (0x110c8)%Z (only parsing).  (* .rodata 8-byte datum 0000000000007047 *)
Notation a_inflate_1 := (0x1260c)%Z (only parsing).  (* .rodata jump table (rel), 31 entries into inflate *)
Notation a_inflate_2 := (0x10775)%Z (only parsing).  (* .rodata "unknown header flags set" *)
Notation a_inflate_3 := (0x11012)%Z (only parsing).  (* .rodata "invalid code lengths set" *)
Notation a_inflate_4 := (0x106bb)%Z (only parsing).  (* .rodata "invalid literal/lengths set" *)
Notation a_inflate_5 := (0x105a8)%Z (only parsing).  (* .rodata "invalid stored block lengths" *)
Notation a_inflate_6 := (0x10e57)%Z (only parsing).  (* .rodata "unknown compression method" *)
Notation a_inflate_7 := (0x10967)%Z (only parsing).  (* .rodata "too many length or distance symbols" *)
Notation a_inflate_8 := (0x10b8b)%Z (only parsing).  (* .rodata "invalid block type" *)
Notation a_inflate_9 := (0x10d51)%Z (only parsing).  (* .rodata "invalid code -- missing end-of-block" *)
Notation a_inflate_10 := (0x11068)%Z (only parsing).  (* .rodata 8-byte datum 1142082184104208 *)
Notation a_inflate_11 := (0x10d3a)%Z (only parsing).  (* .rodata "incorrect header check" *)
Notation a_inflate_12 := (0x10de4)%Z (only parsing).  (* .rodata "invalid distances set" *)
Notation a_inflate_13 := (0x10bec)%Z (only parsing).  (* .rodata "incorrect length check" *)
Notation a_inflate_14 := (0x10e72)%Z (only parsing).  (* .rodata "incorrect data check" *)
Notation a_inflate_15 := (0x10fdb)%Z (only parsing).  (* .rodata "header crc mismatch" *)
Notation a_inflate_16 := (0x1042d)%Z (only parsing).  (* .rodata "invalid distance too far back" *)
Notation a_inflate_17 := (0x10633)%Z (only parsing).  (* .rodata "invalid distance code" *)
Notation a_inflate_18 := (0x10ccb)%Z (only parsing).  (* .rodata "invalid literal/length code" *)
Notation a_inflate_19 := (0x10bd8)%Z (only parsing).  (* .rodata "invalid window size" *)
Notation a_inflate_20 := (0x10413)%Z (only parsing).  (* .rodata "invalid bit length repeat" *)
Notation a_inflateBack_1 := (0x126b0)%Z (only parsing).  (* .rodata jump table (rel), 19 entries into inflateBack *)
Notation a_inflateBack_2 := (0x11012)%Z (only parsing).  (* .rodata "invalid code lengths set" *)
Notation a_inflateBack_3 := (0x105a8)%Z (only parsing).  (* .rodata "invalid stored block lengths" *)
Notation a_inflateBack_4 := (0x10967)%Z (only parsing).  (* .rodata "too many length or distance symbols" *)
Notation a_inflateBack_5 := (0x10b8b)%Z (only parsing).  (* .rodata "invalid block type" *)
Notation a_inflateBack_6 := (0x106bb)%Z (only parsing).  (* .rodata "invalid literal/lengths set" *)
Notation a_inflateBack_7 := (0x10d51)%Z (only parsing).  (* .rodata "invalid code -- missing end-of-block" *)
Notation a_inflateBack_8 := (0x10de4)%Z (only parsing).  (* .rodata "invalid distances set" *)
Notation a_inflateBack_9 := (0x10ccb)%Z (only parsing).  (* .rodata "invalid literal/length code" *)
Notation a_inflateBack_10 := (0x1042d)%Z (only parsing).  (* .rodata "invalid distance too far back" *)
Notation a_inflateBack_11 := (0x10633)%Z (only parsing).  (* .rodata "invalid distance code" *)
Notation a_inflateBack_12 := (0x10413)%Z (only parsing).  (* .rodata "invalid bit length repeat" *)
Notation a_inflate_fast_1 := (0x10ccb)%Z (only parsing).  (* .rodata "invalid literal/length code" *)
Notation a_inflate_fast_2 := (0x10633)%Z (only parsing).  (* .rodata "invalid distance code" *)
Notation a_inflate_fast_3 := (0x1042d)%Z (only parsing).  (* .rodata "invalid distance too far back" *)
Notation a_main_1 := (0x34910)%Z (only parsing).  (* .got 8-byte datum c048030000000000 *)
Notation a_main_2 := (0x106d7)%Z (only parsing).  (* .rodata "usage: %s INPUT." *)
Notation a_main_3 := (0x10e87)%Z (only parsing).  (* .rodata "cli: input shorter than header." *)
Notation a_main_4 := (0x106e8)%Z (only parsing).  (* .rodata "cli: config_len overruns input." *)
Notation a_main_5 := (0x10d8b)%Z (only parsing).  (* .rodata "cli: read error on %s." *)
Notation a_main_6 := (0x10b0e)%Z (only parsing).  (* .rodata "cli: input >= %u bytes, refused." *)
Notation a_main_7 := (0x10649)%Z (only parsing).  (* .rodata "cli: out of memory." *)
Notation a_main_8 := (0x10d76)%Z (only parsing).  (* .rodata "cli: cannot open %s." *)
Notation a_memchr_1 := (0x11090)%Z (only parsing).  (* .rodata 8-byte datum 0001010101010101 *)
Notation a_memchr_2 := (0x11078)%Z (only parsing).  (* .rodata 8-byte datum 8080808080808080 *)
Notation a_nontrivial_free_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_note_counters_1 := (0x10fa6)%Z (only parsing).  (* .rodata "  tin=%lu tout=%lu adler=%08lx dtype=%d." *)
Notation a_note_msg_1 := (0x10957)%Z (only parsing).  (* .rodata "  msg" *)
Notation a_note_msg_2 := (0x1090d)%Z (only parsing).  (* .rodata "  msg none." *)
Notation a_open_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_pad_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_pop_arg_1 := (0x13ccc)%Z (only parsing).  (* .rodata jump table (rel), 18 entries into pop_arg@vfprintf.c *)
Notation a_printf_core_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_printf_core_2 := (0x13bcc)%Z (only parsing).  (* .rodata jump table (rel), 61 entries into printf_core@vfprintf.c *)
Notation a_printf_core_3 := (0x102fc)%Z (only parsing).  (* .rodata "-+   0X0x" *)
Notation a_printf_core_4 := (0x11035)%Z (only parsing).  (* .rodata "(null)" *)
Notation a_printf_core_5 := (0x13cac)%Z (only parsing).  (* .rodata jump table (rel), 8 entries into printf_core@vfprintf.c *)
Notation a_scalbn_1 := (0x11098)%Z (only parsing).  (* .rodata 8-byte datum 000000000000e07f *)
Notation a_scalbn_2 := (0x110b8)%Z (only parsing).  (* .rodata 8-byte datum 0000000000006003 *)
Notation a_snprintf_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_strlen_1 := (0x11090)%Z (only parsing).  (* .rodata 8-byte datum 0001010101010101 *)
Notation a_strlen_2 := (0x11078)%Z (only parsing).  (* .rodata 8-byte datum 8080808080808080 *)
Notation a_target_run_1 := (0x11080)%Z (only parsing).  (* .rodata 8-byte datum 157c4a7fb979379e *)
Notation a_target_run_2 := (0x110b0)%Z (only parsing).  (* .rodata 8-byte datum 83039d73b00f6514 *)
Notation a_target_run_3 := (0x34918)%Z (only parsing).  (* .got 8-byte datum c848030000000000 *)
Notation a_target_run_4 := (0x10f46)%Z (only parsing).  (* .rodata "expect short sub=- FAIL." *)
Notation a_target_run_5 := (0x10c03)%Z (only parsing).  (* .rodata "allocs n=%u." *)
Notation a_target_run_6 := (0x10f5f)%Z (only parsing).  (* .rodata "     digest=%016llx steps=%lu ok=%lu ..." *)
Notation a_target_run_7 := (0x110d0)%Z (only parsing).  (* .rodata jump table (rel), 35 entries into target_run *)
Notation a_target_run_8 := (0x10c3c)%Z (only parsing).  (* .rodata "info flags=%08lx cbound=%lu." *)
Notation a_target_run_9 := (0x1095d)%Z (only parsing).  (* .rodata "  version" *)
Notation a_target_run_10 := (0x104ad)%Z (only parsing).  (* .rodata "     slot=%d kind=%d ser=-." *)
Notation a_target_run_11 := (0x10da2)%Z (only parsing).  (* .rodata " trunc" *)
Notation a_target_run_12 := (0x1065d)%Z (only parsing).  (* .rodata bytes 006465665f6865616465722077623d25 *)
Notation a_target_run_13 := (0x10576)%Z (only parsing).  (* .rodata "     slot=%d kind=%d ser=%lu/%016llx%s." *)
Notation a_target_run_14 := (0x11140)%Z (only parsing).  (* .rodata jump table (rel), 7 entries into target_run *)
Notation a_target_run_15 := (0x10ea7)%Z (only parsing).  (* .rodata "expect digest short FAIL." *)
Notation a_target_run_16 := (0x11050)%Z (only parsing).  (* .rodata 8-byte datum 5655555555555555 *)
Notation a_target_run_17 := (0x10da9)%Z (only parsing).  (* .rodata "inf_setdict n=%lu rc=%d." *)
Notation a_target_run_18 := (0x10ac6)%Z (only parsing).  (* .rodata "def_query wb=%d len=%lu bound=%lu cbo..." *)
Notation a_target_run_19 := (0x10a97)%Z (only parsing).  (* .rodata "def_params lvl=%d st=%d rc=%d pend=%u..." *)
Notation a_target_run_20 := (0x1059e)%Z (only parsing).  (* .rodata "  out" *)
Notation a_target_run_21 := (0x104ee)%Z (only parsing).  (* .rodata "def_copy rc=%d." *)
Notation a_target_run_22 := (0x10832)%Z (only parsing).  (* .rodata "def_prime bits=%d val=%d rc=%d pend=%..." *)
Notation a_target_run_23 := (0x10953)%Z (only parsing).  (* .rodata "def" *)
Notation a_target_run_24 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_target_run_25 := (0x105ef)%Z (only parsing).  (* .rodata "inf_back init wb=%d rc=%d." *)
Notation a_target_run_26 := (0x1093b)%Z (only parsing).  (* .rodata "def_getdict rc=%d n=%u." *)
Notation a_target_run_27 := (0x10c59)%Z (only parsing).  (* .rodata "  dict" *)
Notation a_target_run_28 := (0x106a3)%Z (only parsing).  (* .rodata "inf_getdict rc=%d n=%u." *)
Notation a_target_run_29 := (0x10e17)%Z (only parsing).  (* .rodata "inf_push wb=%d flush=%d in=%lu cap=%l..." *)
Notation a_target_run_30 := (0x10e4e)%Z (only parsing).  (* .rodata "inf_push" *)
Notation a_target_run_31 := (0x102c1)%Z (only parsing).  (* .rodata "  %s done=%d text=%d time=%lu xf=%d o..." *)
Notation a_target_run_32 := (0x10cff)%Z (only parsing).  (* .rodata "hdr" *)
Notation a_target_run_33 := (0x10fcf)%Z (only parsing).  (* .rodata "  hdr_extra" *)
Notation a_target_run_34 := (0x107dd)%Z (only parsing).  (* .rodata "  hdr_name" *)
Notation a_target_run_35 := (0x1076a)%Z (only parsing).  (* .rodata "  hdr_comm" *)
Notation a_target_run_36 := (0x1078e)%Z (only parsing).  (* .rodata "def_tune g=%d l=%d n=%d c=%d rc=%d." *)
Notation a_target_run_37 := (0x10eea)%Z (only parsing).  (* .rodata "inf_query mark=%ld." *)
Notation a_target_run_38 := (0x10dc7)%Z (only parsing).  (* .rodata "def_reset rc=%d adler=%08lx." *)
Notation a_target_run_39 := (0x104c9)%Z (only parsing).  (* .rodata "def_setdict n=%lu rc=%d adler=%08lx." *)
Notation a_target_run_40 := (0x11060)%Z (only parsing).  (* .rodata 8-byte datum 0001ff00ff00ff00 *)
Notation a_target_run_41 := (0x10c94)%Z (only parsing).  (* .rodata "def_push wb=%d flush=%d in=%lu cap=%l..." *)
Notation a_target_run_42 := (0x10f3d)%Z (only parsing).  (* .rodata "def_push" *)
Notation a_target_run_43 := (0x1065e)%Z (only parsing).  (* .rodata "def_header wb=%d xlen=%u name=%d comm..." *)
Notation a_target_run_44 := (0x103eb)%Z (only parsing).  (* .rodata "inf_sync in=%lu rc=%d left=%lu tin=%lu." *)
Notation a_target_run_45 := (0x1038d)%Z (only parsing).  (* .rodata "inf_prime bits=%d val=%d rc=%d." *)
Notation a_target_run_46 := (0x1075a)%Z (only parsing).  (* .rodata "inf_copy rc=%d." *)
Notation a_target_run_47 := (0x10d03)%Z (only parsing).  (* .rodata "checksum n=%lu cut=%lu adler=%08lx cr..." *)
Notation a_target_run_48 := (0x10469)%Z (only parsing).  (* .rodata "  adler_z=%08lx a1=%08lx a2=%08lx com..." *)
Notation a_target_run_49 := (0x10efe)%Z (only parsing).  (* .rodata "  crc_z=%08lx c1=%08lx c2=%08lx comb=..." *)
Notation a_target_run_50 := (0x10545)%Z (only parsing).  (* .rodata "expect slot short FAIL." *)
Notation a_target_run_51 := (0x10b9e)%Z (only parsing).  (* .rodata "expect last short FAIL." *)
Notation a_target_run_52 := (0x10ce7)%Z (only parsing).  (* .rodata "expect live short FAIL." *)
Notation a_target_run_53 := (0x103cf)%Z (only parsing).  (* .rodata "expect unknown sub=%u FAIL." *)
Notation a_target_run_54 := (0x107f5)%Z (only parsing).  (* .rodata "expect count short FAIL." *)
Notation a_target_run_55 := (0x105d8)%Z (only parsing).  (* .rodata "expect obj short FAIL." *)
Notation a_target_run_56 := (0x1055d)%Z (only parsing).  (* .rodata "expect alloc short FAIL." *)
Notation a_target_run_57 := (0x109f0)%Z (only parsing).  (* .rodata "expect slot slot=%u range FAIL." *)
Notation a_target_run_58 := (0x103ad)%Z (only parsing).  (* .rodata "expect last want=%u unknown FAIL." *)
Notation a_target_run_59 := (0x1080e)%Z (only parsing).  (* .rodata "expect live kind=%u range FAIL." *)
Notation a_target_run_60 := (0x1069e)%Z (only parsing).  (* .rodata "FAIL" *)
Notation a_target_run_61 := (0x10919)%Z (only parsing).  (* .rodata "expect count sel=%u unknown FAIL." *)
Notation a_target_run_62 := (0x10c10)%Z (only parsing).  (* .rodata "expect obj slot=%u range FAIL." *)
Notation a_target_run_63 := (0x10909)%Z (only parsing).  (* .rodata "inf" *)
Notation a_target_run_64 := (0x104fe)%Z (only parsing).  (* .rodata "end kind=%s dropped=%d." *)
Notation a_target_run_65 := (0x10dc2)%Z (only parsing).  (* .rodata "zbuf" *)
Notation a_target_run_66 := (0x10b5a)%Z (only parsing).  (* .rodata "def_new lvl=%d wb=%d ml=%d st=%d plai..." *)
Notation a_target_run_67 := (0x1036f)%Z (only parsing).  (* .rodata "inf_new wb=%d plain=%d rc=%d." *)
Notation a_target_run_68 := (0x10298)%Z (only parsing).  (* .rodata "uncompress two=%d in=%lu used=%lu rc=%d." *)
Notation a_target_run_69 := (0x10ffa)%Z (only parsing).  (* .rodata "compress lvl=%d in=%lu." *)
Notation a_target_run_70 := (0x10bbb)%Z (only parsing).  (* .rodata "  rc=%d dlen=%lu." *)
Notation a_target_run_71 := (0x11058)%Z (only parsing).  (* .rodata 8-byte datum 027fc01ff007fc01 *)
Notation a_target_run_72 := (0x1072a)%Z (only parsing).  (* .rodata "inf_header wb=%d emax=%u nmax=%u cmax..." *)
Notation a_target_run_73 := (0x10bb6)%Z (only parsing).  (* .rodata "pass" *)
Notation a_target_run_74 := (0x10b2f)%Z (only parsing).  (* .rodata "expect digest want=%016llx got=%016ll..." *)
Notation a_target_run_75 := (0x10a42)%Z (only parsing).  (* .rodata "expect obj slot=%u kind=%u unsupporte..." *)
Notation a_target_run_76 := (0x10708)%Z (only parsing).  (* .rodata "expect alloc want=%lu got=%lu %s." *)
Notation a_target_run_77 := (0x10526)%Z (only parsing).  (* .rodata "expect last want=%u got=%d %s." *)
Notation a_target_run_78 := (0x10306)%Z (only parsing).  (* .rodata "expect live kind=%u want=%u got=%u %s." *)
Notation a_target_run_79 := (0x10ec1)%Z (only parsing).  (* .rodata "expect count sel=%u want=%lu got=%lu %s." *)
Notation a_target_run_80 := (0x108e2)%Z (only parsing).  (* .rodata "expect slot slot=%u want=%u got=%d %s." *)
Notation a_target_run_81 := (0x107b2)%Z (only parsing).  (* .rodata "inf_back wb=%d in=%lu pre=%d rc=%d en..." *)
Notation a_target_run_82 := (0x10863)%Z (only parsing).  (* .rodata "  outn=%lu calls=%lu stopped=%d h=%01..." *)
Notation a_target_run_83 := (0x10c60)%Z (only parsing).  (* .rodata "inf_reset which=%u wb=%d rc=%d." *)
Notation a_target_run_84 := (0x1044b)%Z (only parsing).  (* .rodata "expect obj slot=%u dead FAIL." *)
Notation a_target_run_85 := (0x105a4)%Z (only parsing).  (* .rodata "raw" *)
Notation a_target_run_86 := (0x1088e)%Z (only parsing).  (* .rodata "mutate kind=%s mode=%u src=%lu off=%l..." *)
Notation a_target_run_87 := (0x10a10)%Z (only parsing).  (* .rodata "expect obj slot=%u want kind=%u got k..." *)
Notation a_target_run_88 := (0x1032d)%Z (only parsing).  (* .rodata "expect obj slot=%u kind=%u want=%lu/%..." *)
Notation a_target_run_89 := (0x10a6f)%Z (only parsing).  (* .rodata "expect unreached n=%lu budget=%lu FAIL." *)
Notation a_target_run_90 := (0x1099b)%Z (only parsing).  (* .rodata "%s rep=%u steps=%lu ok=%lu err=%lu sk..." *)
Notation a_target_run_91 := (0x10521)%Z (only parsing).  (* .rodata "zlib" *)
Notation a_uncompress2_z_1 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_vfprintf_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_vsnprintf_1 := (0x34950)%Z (only parsing).  (* .got 8-byte datum 30ed060000000000 *)
Notation a_want_def_1 := (0x11050)%Z (only parsing).  (* .rodata 8-byte datum 5655555555555555 *)
Notation a_want_def_2 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_want_def_3 := (0x1060a)%Z (only parsing).  (* .rodata "want_def lvl=%d wb=%d ml=%d st=%d rc=%d." *)
Notation a_want_inf_1 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)
Notation a_want_inf_2 := (0x10497)%Z (only parsing).  (* .rodata "want_inf wb=%d rc=%d." *)
Notation a_zlibVersion_1 := (0x1082e)%Z (only parsing).  (* .rodata "1.4" *)

(** * AUIPC results: p_<fn>__<off> = the value the auipc at f_<fn> + 0x<off> leaves in its register *)
Notation p___do_fini__10 := (0x361c4)%Z (only parsing).
Notation p___do_fini__2c := (0x361e0)%Z (only parsing).
Notation p___do_fini__3c := (0x341f0)%Z (only parsing).
Notation p___do_fini__4c := (0x35200)%Z (only parsing).
Notation p___do_fini__60 := (0x34214)%Z (only parsing).
Notation p___do_fini__70 := (0x15224)%Z (only parsing).
Notation p___do_init__10 := (0x36150)%Z (only parsing).
Notation p___do_init__2c := (0x3616c)%Z (only parsing).
Notation p___do_init__3c := (0x3417c)%Z (only parsing).
Notation p___do_init__4c := (0x1518c)%Z (only parsing).
Notation p___do_init__54 := (0x36194)%Z (only parsing).
Notation p___fe_getround__14 := (0x14000)%Z (only parsing).
Notation p___init_libc__2c := (0x34884)%Z (only parsing).
Notation p___init_libc__44 := (0x6e89c)%Z (only parsing).
Notation p___init_libc__94 := (0x6e8ec)%Z (only parsing).
Notation p___init_libc__a0 := (0x6e8f8)%Z (only parsing).
Notation p___init_libc__ac := (0x6e904)%Z (only parsing).
Notation p___init_libc__c8 := (0x10920)%Z (only parsing).
Notation p___init_libc__d0 := (0x34928)%Z (only parsing).
Notation p___init_libc__d8 := (0x34930)%Z (only parsing).
Notation p___init_libc__188 := (0x109e0)%Z (only parsing).
Notation p___init_libc__1b8 := (0x10a10)%Z (only parsing).
Notation p___init_libc__1e8 := (0x10a40)%Z (only parsing).
Notation p___init_ssp__10 := (0x35008)%Z (only parsing).
Notation p___init_ssp__24 := (0x3501c)%Z (only parsing).
Notation p___init_ssp__3c := (0x35034)%Z (only parsing).
Notation p___init_tls__24 := (0x6eb9c)%Z (only parsing).
Notation p___init_tls__2c := (0x6eba4)%Z (only parsing).
Notation p___init_tls__40 := (0x35bb8)%Z (only parsing).
Notation p___init_tls__50 := (0x34bc8)%Z (only parsing).
Notation p___init_tls__170 := (0x13ce8)%Z (only parsing).
Notation p___init_tls__1a0 := (0x4ed18)%Z (only parsing).
Notation p___init_tls__248 := (0x6edc0)%Z (only parsing).
Notation p___init_tls__270 := (0x6ede8)%Z (only parsing).
Notation p___libc_exit_fini__10 := (0x34e48)%Z (only parsing).
Notation p___libc_exit_fini__14 := (0x34e4c)%Z (only parsing).
Notation p___libc_free__54 := (0x140f4)%Z (only parsing).
Notation p___libc_free__100 := (0x6f1a0)%Z (only parsing).
Notation p___libc_free__154 := (0x6f1f4)%Z (only parsing).
Notation p___libc_free__17c := (0x6f21c)%Z (only parsing).
Notation p___libc_malloc_impl__68 := (0x6ea94)%Z (only parsing).
Notation p___libc_malloc_impl__a0 := (0x6eacc)%Z (only parsing).
Notation p___libc_malloc_impl__ac := (0x6ead8)%Z (only parsing).
Notation p___libc_malloc_impl__e4 := (0x13b10)%Z (only parsing).
Notation p___libc_malloc_impl__154 := (0x13b80)%Z (only parsing).
Notation p___libc_malloc_impl__1f4 := (0x6ec20)%Z (only parsing).
Notation p___libc_malloc_impl__200 := (0x6ec2c)%Z (only parsing).
Notation p___libc_malloc_impl__24c := (0x6ec78)%Z (only parsing).
Notation p___libc_malloc_impl__360 := (0x6ed8c)%Z (only parsing).
Notation p___libc_start_init__14 := (0x34a98)%Z (only parsing).
Notation p___libc_start_init__18 := (0x34a9c)%Z (only parsing).
Notation p___libc_start_main__34 := (0x2bb04)%Z (only parsing).
Notation p___lock__0 := (0x6f398)%Z (only parsing).
Notation p___malloc_alloc_meta__1c := (0x34770)%Z (only parsing).
Notation p___malloc_alloc_meta__28 := (0x6e77c)%Z (only parsing).
Notation p___malloc_alloc_meta__38 := (0x6e78c)%Z (only parsing).
Notation p___mprotect__8 := (0x6e888)%Z (only parsing).
Notation p___ofl_lock__c := (0x6eec4)%Z (only parsing).
Notation p___stdio_exit__18 := (0x6ebd0)%Z (only parsing).
Notation p___stdio_exit__74 := (0x35c2c)%Z (only parsing).
Notation p___stdio_exit__d0 := (0x35c88)%Z (only parsing).
Notation p___stdio_exit_needed__18 := (0x6ebd0)%Z (only parsing).
Notation p___stdio_exit_needed__74 := (0x35c2c)%Z (only parsing).
Notation p___stdio_exit_needed__d0 := (0x35c88)%Z (only parsing).
Notation p___stdio_write__2c := (0x34fa4)%Z (only parsing).
Notation p___stdout_write__c := (0x3511c)%Z (only parsing).
Notation p___stdout_write__20 := (0x2e130)%Z (only parsing).
Notation p__start__0 := (0x100f8)%Z (only parsing).
Notation p__start__c := (0x104)%Z (only parsing).
Notation p__start_c__4 := (0x34118)%Z (only parsing).
Notation p__start_c__8 := (0x3411c)%Z (only parsing).
Notation p__start_c__c := (0x34120)%Z (only parsing).
Notation p__tr_align__fc := (0x137b8)%Z (only parsing).
Notation p__tr_flush_block__564 := (0x12df0)%Z (only parsing).
Notation p__tr_flush_block__568 := (0x13df4)%Z (only parsing).
Notation p__tr_flush_block__8bc := (0x14148)%Z (only parsing).
Notation p__tr_init__18 := (0x34f84)%Z (only parsing).
Notation p__tr_init__1c := (0x34f88)%Z (only parsing).
Notation p__tr_init__20 := (0x34f8c)%Z (only parsing).
Notation p_adler32_combine__4 := (0x10be0)%Z (only parsing).
Notation p_adler32_z__f0 := (0x11790)%Z (only parsing).
Notation p_adler32_z__190 := (0x11830)%Z (only parsing).
Notation p_adler32_z__4a0 := (0x10b40)%Z (only parsing).
Notation p_alloc_slot__38 := (0x34dd4)%Z (only parsing).
Notation p_alloc_slot__48 := (0x6ede4)%Z (only parsing).
Notation p_alloc_slot__1c8 := (0x13f64)%Z (only parsing).
Notation p_alloc_slot__1e4 := (0x13f80)%Z (only parsing).
Notation p_alloc_slot__208 := (0x6efa4)%Z (only parsing).
Notation p_alloc_slot__220 := (0x13fbc)%Z (only parsing).
Notation p_alloc_slot__250 := (0x13fec)%Z (only parsing).
Notation p_alloc_slot__368 := (0x14104)%Z (only parsing).
Notation p_alloc_slot__4dc := (0x14278)%Z (only parsing).
Notation p_compress2_z__64 := (0x10d48)%Z (only parsing).
Notation p_compress_block__60 := (0x12ec4)%Z (only parsing).
Notation p_compress_block__328 := (0x1318c)%Z (only parsing).
Notation p_compress_block__344 := (0x141a8)%Z (only parsing).
Notation p_compress_block__470 := (0x132d4)%Z (only parsing).
Notation p_compress_block__5b4 := (0x13418)%Z (only parsing).
Notation p_compress_block__5cc := (0x13430)%Z (only parsing).
Notation p_crc32_combine__30 := (0x127f0)%Z (only parsing).
Notation p_crc32_combine_gen__14 := (0x126a0)%Z (only parsing).
Notation p_crc32_z__44 := (0x10f48)%Z (only parsing).
Notation p_crc32_z__110 := (0x11014)%Z (only parsing).
Notation p_deflate__70 := (0x10f64)%Z (only parsing).
Notation p_deflate__b8 := (0x34fac)%Z (only parsing).
Notation p_deflate__128 := (0x3501c)%Z (only parsing).
Notation p_deflate__168 := (0x3505c)%Z (only parsing).
Notation p_deflate__528 := (0x3441c)%Z (only parsing).
Notation p_deflate__ea4 := (0x34d98)%Z (only parsing).
Notation p_deflateBound_z__b0 := (0x11334)%Z (only parsing).
Notation p_deflateCopy__a0 := (0x117ec)%Z (only parsing).
Notation p_deflateEnd__70 := (0x10ca4)%Z (only parsing).
Notation p_deflateGetDictionary__70 := (0x116cc)%Z (only parsing).
Notation p_deflateInit2___98 := (0x2b97c)%Z (only parsing).
Notation p_deflateInit2___b0 := (0x2b994)%Z (only parsing).
Notation p_deflateInit2___2f4 := (0x34bd8)%Z (only parsing).
Notation p_deflateParams__90 := (0x10d1c)%Z (only parsing).
Notation p_deflateParams__d0 := (0x34d5c)%Z (only parsing).
Notation p_deflatePending__50 := (0x10a24)%Z (only parsing).
Notation p_deflatePrime__80 := (0x10b20)%Z (only parsing).
Notation p_deflateReset__d0 := (0x34e70)%Z (only parsing).
Notation p_deflateResetKeep__5c := (0x11814)%Z (only parsing).
Notation p_deflateSetDictionary__a0 := (0x10f84)%Z (only parsing).
Notation p_deflateSetHeader__50 := (0x10990)%Z (only parsing).
Notation p_deflateTune__50 := (0x11240)%Z (only parsing).
Notation p_deflate_fast__22c := (0x12dc8)%Z (only parsing).
Notation p_deflate_fast__26c := (0x12e08)%Z (only parsing).
Notation p_deflate_rle__268 := (0x1338c)%Z (only parsing).
Notation p_deflate_rle__2a4 := (0x133c8)%Z (only parsing).
Notation p_deflate_slow__2e4 := (0x13624)%Z (only parsing).
Notation p_deflate_slow__324 := (0x13664)%Z (only parsing).
Notation p_dsl_report__8 := (0x10aa8)%Z (only parsing).
Notation p_dsl_report__60 := (0x10b00)%Z (only parsing).
Notation p_dsl_serialize__110 := (0x4556c)%Z (only parsing).
Notation p_dsl_serialize__140 := (0x4559c)%Z (only parsing).
Notation p_dsl_serialize__290 := (0x456ec)%Z (only parsing).
Notation p_dsl_serialize__2c0 := (0x4571c)%Z (only parsing).
Notation p_dsl_take__b4 := (0x101cc)%Z (only parsing).
Notation p_dsl_vnote_v__7c := (0x347e0)%Z (only parsing).
Notation p_enframe__28 := (0x13668)%Z (only parsing).
Notation p_exit__18 := (0x6ee9c)%Z (only parsing).
Notation p_fa_zalloc_hook__18 := (0x45614)%Z (only parsing).
Notation p_fmt_fp__5c := (0x343f4)%Z (only parsing).
Notation p_fmt_fp__c4 := (0x1045c)%Z (only parsing).
Notation p_fmt_fp__e0 := (0x10478)%Z (only parsing).
Notation p_fmt_fp__1b0 := (0x11548)%Z (only parsing).
Notation p_fmt_fp__204 := (0x1059c)%Z (only parsing).
Notation p_fmt_fp__208 := (0x115a0)%Z (only parsing).
Notation p_fmt_fp__2c4 := (0x1065c)%Z (only parsing).
Notation p_fmt_fp__2c8 := (0x10660)%Z (only parsing).
Notation p_fmt_fp__51c := (0x108b4)%Z (only parsing).
Notation p_fmt_fp__8c0 := (0x13c58)%Z (only parsing).
Notation p_fmt_fp__b3c := (0x10ed4)%Z (only parsing).
Notation p_fmt_fp__d4c := (0x110e4)%Z (only parsing).
Notation p_fmt_fp__d58 := (0x110f0)%Z (only parsing).
Notation p_fmt_fp__1370 := (0x10708)%Z (only parsing).
Notation p_fmt_fp__1524 := (0x108bc)%Z (only parsing).
Notation p_fprintf__14 := (0x34924)%Z (only parsing).
Notation p_frexpl__44 := (0x10e14)%Z (only parsing).
Notation p_get_meta__90 := (0x6f2fc)%Z (only parsing).
Notation p_get_meta__bc := (0x14328)%Z (only parsing).
Notation p_inflate__14c := (0x127a0)%Z (only parsing).
Notation p_inflate__7d4 := (0x10e28)%Z (only parsing).
Notation p_inflate__848 := (0x11e9c)%Z (only parsing).
Notation p_inflate__9b8 := (0x1100c)%Z (only parsing).
Notation p_inflate__df0 := (0x10444)%Z (only parsing).
Notation p_inflate__e14 := (0x10468)%Z (only parsing).
Notation p_inflate__e20 := (0x11474)%Z (only parsing).
Notation p_inflate__e40 := (0x10494)%Z (only parsing).
Notation p_inflate__e88 := (0x104dc)%Z (only parsing).
Notation p_inflate__101c := (0x10670)%Z (only parsing).
Notation p_inflate__1070 := (0x116c4)%Z (only parsing).
Notation p_inflate__1098 := (0x106ec)%Z (only parsing).
Notation p_inflate__111c := (0x10770)%Z (only parsing).
Notation p_inflate__16a8 := (0x10cfc)%Z (only parsing).
Notation p_inflate__16c8 := (0x10d1c)%Z (only parsing).
Notation p_inflate__1a9c := (0x110f0)%Z (only parsing).
Notation p_inflate__2170 := (0x107c4)%Z (only parsing).
Notation p_inflate__21d4 := (0x10828)%Z (only parsing).
Notation p_inflate__22c8 := (0x1091c)%Z (only parsing).
Notation p_inflate__2304 := (0x10958)%Z (only parsing).
Notation p_inflate__232c := (0x10980)%Z (only parsing).
Notation p_inflate__2354 := (0x109a8)%Z (only parsing).
Notation p_inflate__23d0 := (0x10a24)%Z (only parsing).
Notation p_inflateBack__100 := (0x12c48)%Z (only parsing).
Notation p_inflateBack__294 := (0x12ddc)%Z (only parsing).
Notation p_inflateBack__360 := (0x10ea8)%Z (only parsing).
Notation p_inflateBack__4f8 := (0x10040)%Z (only parsing).
Notation p_inflateBack__504 := (0x1104c)%Z (only parsing).
Notation p_inflateBack__910 := (0x10458)%Z (only parsing).
Notation p_inflateBack__980 := (0x104c8)%Z (only parsing).
Notation p_inflateBack__98c := (0x114d4)%Z (only parsing).
Notation p_inflateBack__9e4 := (0x1152c)%Z (only parsing).
Notation p_inflateBack__e34 := (0x1097c)%Z (only parsing).
Notation p_inflateBack__1034 := (0x10b7c)%Z (only parsing).
Notation p_inflateBack__1138 := (0x10c80)%Z (only parsing).
Notation p_inflateBack__1144 := (0xfc8c)%Z (only parsing).
Notation p_inflateBack__1150 := (0xfc98)%Z (only parsing).
Notation p_inflateBackInit___60 := (0x2ba88)%Z (only parsing).
Notation p_inflateBackInit___80 := (0x2baa8)%Z (only parsing).
Notation p_inflateInit2___d8 := (0x2b3c8)%Z (only parsing).
Notation p_inflateInit2___f4 := (0x2b3e4)%Z (only parsing).
Notation p_inflateInit___ec := (0x2b510)%Z (only parsing).
Notation p_inflateInit___104 := (0x2b528)%Z (only parsing).
Notation p_inflate_fast__738 := (0x10e50)%Z (only parsing).
Notation p_inflate_fast__744 := (0xfe5c)%Z (only parsing).
Notation p_inflate_fast__848 := (0xff60)%Z (only parsing).
Notation p_inflate_fixed__c := (0x126e8)%Z (only parsing).
Notation p_inflate_fixed__14 := (0x136f0)%Z (only parsing).
Notation p_inflate_table__418 := (0x121f8)%Z (only parsing).
Notation p_inflate_table__41c := (0x121fc)%Z (only parsing).
Notation p_inflate_table__434 := (0x12214)%Z (only parsing).
Notation p_inflate_table__440 := (0x12220)%Z (only parsing).
Notation p_libc_exit_fini__10 := (0x34e48)%Z (only parsing).
Notation p_libc_exit_fini__14 := (0x34e4c)%Z (only parsing).
Notation p_libc_start_init__14 := (0x34a98)%Z (only parsing).
Notation p_libc_start_init__18 := (0x34a9c)%Z (only parsing).
Notation p_main__60 := (0x362a4)%Z (only parsing).
Notation p_main__198 := (0x343dc)%Z (only parsing).
Notation p_main__1a8 := (0x103ec)%Z (only parsing).
Notation p_main__1b8 := (0x343fc)%Z (only parsing).
Notation p_main__1c4 := (0x11408)%Z (only parsing).
Notation p_main__1d4 := (0x34418)%Z (only parsing).
Notation p_main__1e0 := (0x10424)%Z (only parsing).
Notation p_main__22c := (0x34470)%Z (only parsing).
Notation p_main__238 := (0x1147c)%Z (only parsing).
Notation p_main__248 := (0x3448c)%Z (only parsing).
Notation p_main__254 := (0x10498)%Z (only parsing).
Notation p_main__268 := (0x344ac)%Z (only parsing).
Notation p_main__274 := (0x104b8)%Z (only parsing).
Notation p_main__290 := (0x344d4)%Z (only parsing).
Notation p_main__29c := (0x114e0)%Z (only parsing).
Notation p_main__2a8 := (0x344ec)%Z (only parsing).
Notation p_main__2b4 := (0x104f8)%Z (only parsing).
Notation p_memchr__58 := (0x11324)%Z (only parsing).
Notation p_memchr__60 := (0x1132c)%Z (only parsing).
Notation p_mprotect__8 := (0x6e888)%Z (only parsing).
Notation p_new_stream__1c := (0x4dd5c)%Z (only parsing).
Notation p_new_stream__20 := (0x1bd60)%Z (only parsing).
Notation p_new_stream__28 := (0x1bd68)%Z (only parsing).
Notation p_nontrivial_free__18 := (0x34394)%Z (only parsing).
Notation p_nontrivial_free__68 := (0x6f3e4)%Z (only parsing).
Notation p_nontrivial_free__7c := (0x133f8)%Z (only parsing).
Notation p_nontrivial_free__174 := (0x6f4f0)%Z (only parsing).
Notation p_note_counters__18 := (0x11294)%Z (only parsing).
Notation p_note_msg__2c := (0x10dc8)%Z (only parsing).
Notation p_note_msg__58 := (0x10df4)%Z (only parsing).
Notation p_open__20 := (0x34f34)%Z (only parsing).
Notation p_pad__1c := (0x342e0)%Z (only parsing).
Notation p_pop_arg__10 := (0x141a0)%Z (only parsing).
Notation p_printf_core__58 := (0x343b8)%Z (only parsing).
Notation p_printf_core__464 := (0x137c4)%Z (only parsing).
Notation p_printf_core__530 := (0x13890)%Z (only parsing).
Notation p_printf_core__5a0 := (0x10900)%Z (only parsing).
Notation p_printf_core__5cc := (0x1092c)%Z (only parsing).
Notation p_printf_core__5e8 := (0x10948)%Z (only parsing).
Notation p_printf_core__62c := (0x1098c)%Z (only parsing).
Notation p_printf_core__670 := (0x109d0)%Z (only parsing).
Notation p_printf_core__6a8 := (0x13a08)%Z (only parsing).
Notation p_printf_core__6d8 := (0x10a38)%Z (only parsing).
Notation p_printf_core__714 := (0x10a74)%Z (only parsing).
Notation p_printf_core__74c := (0x10aac)%Z (only parsing).
Notation p_printf_core__764 := (0x13ac4)%Z (only parsing).
Notation p_printf_core__854 := (0xfbb4)%Z (only parsing).
Notation p_printf_core__87c := (0xfbdc)%Z (only parsing).
Notation p_scalbn__8 := (0x11780)%Z (only parsing).
Notation p_scalbn__40 := (0x117b8)%Z (only parsing).
Notation p_snprintf__10 := (0x34ef8)%Z (only parsing).
Notation p_static_init_tls__24 := (0x6eb9c)%Z (only parsing).
Notation p_static_init_tls__2c := (0x6eba4)%Z (only parsing).
Notation p_static_init_tls__40 := (0x35bb8)%Z (only parsing).
Notation p_static_init_tls__50 := (0x34bc8)%Z (only parsing).
Notation p_static_init_tls__170 := (0x13ce8)%Z (only parsing).
Notation p_static_init_tls__1a0 := (0x4ed18)%Z (only parsing).
Notation p_static_init_tls__248 := (0x6edc0)%Z (only parsing).
Notation p_static_init_tls__270 := (0x6ede8)%Z (only parsing).
Notation p_strerror__10 := (0x14a70)%Z (only parsing).
Notation p_strerror__2c := (0x13a8c)%Z (only parsing).
Notation p_strlen__3c := (0x11234)%Z (only parsing).
Notation p_strlen__40 := (0x11238)%Z (only parsing).
Notation p_target_alloc_init__c := (0x4d514)%Z (only parsing).
Notation p_target_run__40 := (0x11570)%Z (only parsing).
Notation p_target_run__c8 := (0x4d5f8)%Z (only parsing).
Notation p_target_run__11c := (0x1164c)%Z (only parsing).
Notation p_target_run__130 := (0x34660)%Z (only parsing).
Notation p_target_run__144 := (0x11674)%Z (only parsing).
Notation p_target_run__14c := (0x1067c)%Z (only parsing).
Notation p_target_run__150 := (0x11680)%Z (only parsing).
Notation p_target_run__2dc := (0x1180c)%Z (only parsing).
Notation p_target_run__350 := (0x10880)%Z (only parsing).
Notation p_target_run__378 := (0x108a8)%Z (only parsing).
Notation p_target_run__424 := (0x10954)%Z (only parsing).
Notation p_target_run__45c := (0x1098c)%Z (only parsing).
Notation p_target_run__468 := (0x10998)%Z (only parsing).
Notation p_target_run__478 := (0x109a8)%Z (only parsing).
Notation p_target_run__4d8 := (0x10a08)%Z (only parsing).
Notation p_target_run__508 := (0x10a38)%Z (only parsing).
Notation p_target_run__5b0 := (0x10ae0)%Z (only parsing).
Notation p_target_run__64c := (0x10b7c)%Z (only parsing).
Notation p_target_run__754 := (0x10c84)%Z (only parsing).
Notation p_target_run__8d4 := (0x10e04)%Z (only parsing).
Notation p_target_run__900 := (0xfe30)%Z (only parsing).
Notation p_target_run__974 := (0xfea4)%Z (only parsing).
Notation p_target_run__a98 := (0x10fc8)%Z (only parsing).
Notation p_target_run__b10 := (0x11040)%Z (only parsing).
Notation p_target_run__b7c := (0x1b0ac)%Z (only parsing).
Notation p_target_run__b80 := (0x1b0b0)%Z (only parsing).
Notation p_target_run__ba8 := (0x100d8)%Z (only parsing).
Notation p_target_run__bcc := (0x100fc)%Z (only parsing).
Notation p_target_run__d94 := (0x102c4)%Z (only parsing).
Notation p_target_run__dbc := (0x112ec)%Z (only parsing).
Notation p_target_run__e5c := (0x1038c)%Z (only parsing).
Notation p_target_run__e84 := (0x113b4)%Z (only parsing).
Notation p_target_run__f68 := (0x11498)%Z (only parsing).
Notation p_target_run__fd8 := (0x11508)%Z (only parsing).
Notation p_target_run__ffc := (0x1152c)%Z (only parsing).
Notation p_target_run__1068 := (0x10598)%Z (only parsing).
Notation p_target_run__106c := (0x1059c)%Z (only parsing).
Notation p_target_run__1094 := (0x115c4)%Z (only parsing).
Notation p_target_run__10b4 := (0x105e4)%Z (only parsing).
Notation p_target_run__10d4 := (0x10604)%Z (only parsing).
Notation p_target_run__1228 := (0x10758)%Z (only parsing).
Notation p_target_run__1270 := (0x107a0)%Z (only parsing).
Notation p_target_run__12ec := (0x1081c)%Z (only parsing).
Notation p_target_run__1364 := (0x10894)%Z (only parsing).
Notation p_target_run__13dc := (0x1090c)%Z (only parsing).
Notation p_target_run__1528 := (0x10a58)%Z (only parsing).
Notation p_target_run__15b4 := (0x10ae4)%Z (only parsing).
Notation p_target_run__15d8 := (0x10b08)%Z (only parsing).
Notation p_target_run__17e8 := (0x10d18)%Z (only parsing).
Notation p_target_run__1878 := (0xfda8)%Z (only parsing).
Notation p_target_run__1934 := (0xfe64)%Z (only parsing).
Notation p_target_run__199c := (0x10ecc)%Z (only parsing).
Notation p_target_run__1bdc := (0x1110c)%Z (only parsing).
Notation p_target_run__1bf4 := (0x10124)%Z (only parsing).
Notation p_target_run__1c14 := (0x11144)%Z (only parsing).
Notation p_target_run__1c58 := (0x10188)%Z (only parsing).
Notation p_target_run__1c70 := (0x111a0)%Z (only parsing).
Notation p_target_run__1c8c := (0x111bc)%Z (only parsing).
Notation p_target_run__1c98 := (0x101c8)%Z (only parsing).
Notation p_target_run__1cbc := (0x101ec)%Z (only parsing).
Notation p_target_run__1cdc := (0x1020c)%Z (only parsing).
Notation p_target_run__1d00 := (0x10230)%Z (only parsing).
Notation p_target_run__1d20 := (0x10250)%Z (only parsing).
Notation p_target_run__1de8 := (0x10318)%Z (only parsing).
Notation p_target_run__1e80 := (0x103b0)%Z (only parsing).
Notation p_target_run__1ea0 := (0x103d0)%Z (only parsing).
Notation p_target_run__1ecc := (0x103fc)%Z (only parsing).
Notation p_target_run__1efc := (0x1042c)%Z (only parsing).
Notation p_target_run__1f28 := (0x10458)%Z (only parsing).
Notation p_target_run__1f8c := (0x104bc)%Z (only parsing).
Notation p_target_run__1fb8 := (0x104e8)%Z (only parsing).
Notation p_target_run__1fc4 := (0x104f4)%Z (only parsing).
Notation p_target_run__1fcc := (0x104fc)%Z (only parsing).
Notation p_target_run__2084 := (0x115b4)%Z (only parsing).
Notation p_target_run__2090 := (0x105c0)%Z (only parsing).
Notation p_target_run__2098 := (0x105c8)%Z (only parsing).
Notation p_target_run__20b0 := (0x105e0)%Z (only parsing).
Notation p_target_run__20dc := (0x1060c)%Z (only parsing).
Notation p_target_run__2158 := (0x10688)%Z (only parsing).
Notation p_target_run__2180 := (0x106b0)%Z (only parsing).
Notation p_target_run__219c := (0x106cc)%Z (only parsing).
Notation p_target_run__223c := (0x1076c)%Z (only parsing).
Notation p_target_run__226c := (0x1079c)%Z (only parsing).
Notation p_target_run__2368 := (0x10898)%Z (only parsing).
Notation p_target_run__2394 := (0x108c4)%Z (only parsing).
Notation p_target_run__23c0 := (0x108f0)%Z (only parsing).
Notation p_target_run__2400 := (0x10930)%Z (only parsing).
Notation p_target_run__24e4 := (0x10a14)%Z (only parsing).
Notation p_target_run__25a8 := (0x10ad8)%Z (only parsing).
Notation p_target_run__25bc := (0x10aec)%Z (only parsing).
Notation p_target_run__25fc := (0x10b2c)%Z (only parsing).
Notation p_target_run__2608 := (0x10b38)%Z (only parsing).
Notation p_target_run__2610 := (0x10b40)%Z (only parsing).
Notation p_target_run__2644 := (0x10b74)%Z (only parsing).
Notation p_target_run__26a0 := (0x10bd0)%Z (only parsing).
Notation p_target_run__26bc := (0x10bec)%Z (only parsing).
Notation p_target_run__26c4 := (0x10bf4)%Z (only parsing).
Notation p_target_run__26e4 := (0x10c14)%Z (only parsing).
Notation p_target_run__26ec := (0x10c1c)%Z (only parsing).
Notation p_target_run__270c := (0x10c3c)%Z (only parsing).
Notation p_target_run__2714 := (0xfc44)%Z (only parsing).
Notation p_target_run__2720 := (0x10c50)%Z (only parsing).
Notation p_target_run__2728 := (0x10c58)%Z (only parsing).
Notation p_target_run__274c := (0x10c7c)%Z (only parsing).
Notation p_target_run__275c := (0x10c8c)%Z (only parsing).
Notation p_target_run__2790 := (0x1acc0)%Z (only parsing).
Notation p_target_run__2794 := (0x1acc4)%Z (only parsing).
Notation p_target_run__27c0 := (0x10cf0)%Z (only parsing).
Notation p_target_run__27f0 := (0x10d20)%Z (only parsing).
Notation p_target_run__284c := (0x10d7c)%Z (only parsing).
Notation p_target_run__2870 := (0xfda0)%Z (only parsing).
Notation p_target_run__28bc := (0xfdec)%Z (only parsing).
Notation p_target_run__28d8 := (0x10e08)%Z (only parsing).
Notation p_target_run__28f4 := (0xfe24)%Z (only parsing).
Notation p_target_run__29b8 := (0x10ee8)%Z (only parsing).
Notation p_target_run__29f4 := (0x10f24)%Z (only parsing).
Notation p_target_run__2a00 := (0xff30)%Z (only parsing).
Notation p_target_run__2a24 := (0x10f54)%Z (only parsing).
Notation p_target_run__2a30 := (0xff60)%Z (only parsing).
Notation p_target_run__2a3c := (0xff6c)%Z (only parsing).
Notation p_target_run__2ae8 := (0x11018)%Z (only parsing).
Notation p_target_run__2bbc := (0x110ec)%Z (only parsing).
Notation p_target_run__2bc0 := (0x100f0)%Z (only parsing).
Notation p_tramp_alloc_arm__0 := (0x4e720)%Z (only parsing).
Notation p_tramp_alloc_count__0 := (0x4e7f8)%Z (only parsing).
Notation p_tramp_alloc_deny__0 := (0x4e794)%Z (only parsing).
Notation p_tramp_alloc_deny__3c := (0x4d7d0)%Z (only parsing).
Notation p_tramp_alloc_extend__2c := (0x4d768)%Z (only parsing).
Notation p_tramp_alloc_extend__40 := (0x4e77c)%Z (only parsing).
Notation p_uncompress2_z__78 := (0x1050c)%Z (only parsing).
Notation p_vfprintf__28 := (0x341d8)%Z (only parsing).
Notation p_vsnprintf__20 := (0x34b74)%Z (only parsing).
Notation p_vsnprintf__64 := (0x32bb8)%Z (only parsing).
Notation p_want_def__c0 := (0x10f6c)%Z (only parsing).
Notation p_want_def__168 := (0x11014)%Z (only parsing).
Notation p_want_def__194 := (0x10040)%Z (only parsing).
Notation p_want_inf__dc := (0x10380)%Z (only parsing).
Notation p_want_inf__f8 := (0x1039c)%Z (only parsing).
Notation p_zlibVersion__0 := (0x106f4)%Z (only parsing).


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
