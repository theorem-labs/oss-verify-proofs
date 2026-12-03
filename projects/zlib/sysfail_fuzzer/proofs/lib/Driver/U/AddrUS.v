(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

 
Notation entry_pc := (0x18af4)%Z (only parsing).
Notation phdr_addr := (0x10040)%Z (only parsing).
Notation gp_val := (0x10800)%Z (only parsing).   
Notation tp_val := (0x179b80)%Z (only parsing).   
Notation seg0_lo := (0x10000)%Z (only parsing).   
Notation seg0_hi := (0x18000)%Z (only parsing).
Notation seg1_lo := (0x18000)%Z (only parsing).   
Notation seg1_hi := (0x3b000)%Z (only parsing).
Notation seg2_lo := (0x3b000)%Z (only parsing).   
Notation seg2_hi := (0x3c000)%Z (only parsing).
Notation seg3_lo := (0x3c000)%Z (only parsing).   
Notation seg3_hi := (0x19b000)%Z (only parsing).
Notation img_lo := (0x10000)%Z (only parsing).
Notation img_hi := (0x19b000)%Z (only parsing).   
Notation sec_note__gnu__build_id_lo := (0x10270)%Z (only parsing).   
Notation sec_note__gnu__build_id_hi := (0x10294)%Z (only parsing).
Notation sec_rodata_lo := (0x10298)%Z (only parsing).   
Notation sec_rodata_hi := (0x15388)%Z (only parsing).
Notation sec_eh_frame_hdr_lo := (0x15388)%Z (only parsing).   
Notation sec_eh_frame_hdr_hi := (0x15a14)%Z (only parsing).
Notation sec_eh_frame_lo := (0x15a18)%Z (only parsing).   
Notation sec_eh_frame_hi := (0x17af4)%Z (only parsing).
Notation sec_text_lo := (0x18af4)%Z (only parsing).   
Notation sec_text_hi := (0x3ad54)%Z (only parsing).
Notation sec_init_array_lo := (0x3bd58)%Z (only parsing).   
Notation sec_init_array_hi := (0x3bd60)%Z (only parsing).
Notation sec_fini_array_lo := (0x3bd60)%Z (only parsing).   
Notation sec_fini_array_hi := (0x3bd68)%Z (only parsing).
Notation sec_data__rel__ro_lo := (0x3bd68)%Z (only parsing).   
Notation sec_data__rel__ro_hi := (0x3bec8)%Z (only parsing).
Notation sec_got_lo := (0x3bec8)%Z (only parsing).   
Notation sec_got_hi := (0x3bf60)%Z (only parsing).
Notation sec_relro_padding_lo := (0x3bf60)%Z (only parsing).   
Notation sec_relro_padding_hi := (0x3c000)%Z (only parsing).
Notation sec_data_lo := (0x3cf60)%Z (only parsing).   
Notation sec_data_hi := (0x3d14c)%Z (only parsing).
Notation sec_bss_lo := (0x3d150)%Z (only parsing).   
Notation sec_bss_hi := (0x19a428)%Z (only parsing).

 
Notation l___fini_array_end := (0x3bd68)%Z (only parsing).
Notation l___fini_array_start := (0x3bd60)%Z (only parsing).
Notation l___global_pointer_ := (0x10800)%Z (only parsing).
Notation l___init_array_end := (0x3bd60)%Z (only parsing).
Notation l___init_array_start := (0x3bd58)%Z (only parsing).

 
Notation f__Exit := (0x333b0)%Z (only parsing). Notation fz__Exit := (28)%Z (only parsing).   
Notation f____errno_location := (0x332a4)%Z (only parsing). Notation fz____errno_location := (12)%Z (only parsing).   
Notation f___addtf3 := (0x38c9c)%Z (only parsing). Notation fz___addtf3 := (1996)%Z (only parsing).   
Notation f___aio_close := (0x35408)%Z (only parsing). Notation fz___aio_close := (4)%Z (only parsing).   
Notation f___cmptf2 := (0x38324)%Z (only parsing). Notation fz___cmptf2 := (200)%Z (only parsing).   
Notation f___divtf3 := (0x396cc)%Z (only parsing). Notation fz___divtf3 := (2308)%Z (only parsing).   
Notation f___do_fini := (0x18bb0)%Z (only parsing). Notation fz___do_fini := (144)%Z (only parsing).   
Notation f___do_init := (0x18b3c)%Z (only parsing). Notation fz___do_init := (116)%Z (only parsing).   
Notation f___eqtf2 := (0x38324)%Z (only parsing). Notation fz___eqtf2 := (200)%Z (only parsing).   
Notation f___errno_location := (0x332a4)%Z (only parsing). Notation fz___errno_location := (12)%Z (only parsing).   
Notation f___extenddftf2 := (0x38070)%Z (only parsing). Notation fz___extenddftf2 := (400)%Z (only parsing).   
Notation f___fe_getround := (0x39468)%Z (only parsing). Notation fz___fe_getround := (48)%Z (only parsing).   
Notation f___fe_raise_inexact := (0x39498)%Z (only parsing). Notation fz___fe_raise_inexact := (12)%Z (only parsing).   
Notation f___fixtfsi := (0x39624)%Z (only parsing). Notation fz___fixtfsi := (168)%Z (only parsing).   
Notation f___fixunstfsi := (0x394a4)%Z (only parsing). Notation fz___fixunstfsi := (148)%Z (only parsing).   
Notation f___floatsitf := (0x38aec)%Z (only parsing). Notation fz___floatsitf := (264)%Z (only parsing).   
Notation f___floatunsitf := (0x39538)%Z (only parsing). Notation fz___floatunsitf := (236)%Z (only parsing).   
Notation f___fpclassifyl := (0x38208)%Z (only parsing). Notation fz___fpclassifyl := (68)%Z (only parsing).   
Notation f___funcs_on_exit := (0x332ec)%Z (only parsing). Notation fz___funcs_on_exit := (4)%Z (only parsing).   
Notation f___fwritex := (0x34e34)%Z (only parsing). Notation fz___fwritex := (312)%Z (only parsing).   
Notation f___init_libc := (0x32cd4)%Z (only parsing). Notation fz___init_libc := (556)%Z (only parsing).   
Notation f___init_ssp := (0x334b0)%Z (only parsing). Notation fz___init_ssp := (96)%Z (only parsing).   
Notation f___init_tls := (0x32ff4)%Z (only parsing). Notation fz___init_tls := (688)%Z (only parsing).   
Notation f___lctrans := (0x33554)%Z (only parsing). Notation fz___lctrans := (4)%Z (only parsing).   
Notation f___lctrans__dummy := (0x33550)%Z (only parsing). Notation fz___lctrans__dummy := (4)%Z (only parsing).   
Notation f___lctrans_impl := (0x33550)%Z (only parsing). Notation fz___lctrans_impl := (4)%Z (only parsing).   
Notation f___letf2 := (0x38324)%Z (only parsing). Notation fz___letf2 := (200)%Z (only parsing).   
Notation f___libc_exit_fini := (0x332f0)%Z (only parsing). Notation fz___libc_exit_fini := (76)%Z (only parsing).   
Notation f___libc_free := (0x33560)%Z (only parsing). Notation fz___libc_free := (460)%Z (only parsing).   
Notation f___libc_malloc_impl := (0x33eec)%Z (only parsing). Notation fz___libc_malloc_impl := (880)%Z (only parsing).   
Notation f___libc_start_init := (0x32f00)%Z (only parsing). Notation fz___libc_start_init := (76)%Z (only parsing).   
Notation f___libc_start_main := (0x32f4c)%Z (only parsing). Notation fz___libc_start_main := (96)%Z (only parsing).   
Notation f___libc_start_main__dummy := (0x32cd0)%Z (only parsing). Notation fz___libc_start_main__dummy := (4)%Z (only parsing).   
Notation f___lock := (0x3a990)%Z (only parsing). Notation fz___lock := (648)%Z (only parsing).   
Notation f___lockfile := (0x3521c)%Z (only parsing). Notation fz___lockfile := (252)%Z (only parsing).   
Notation f___lseek := (0x3ad14)%Z (only parsing). Notation fz___lseek := (12)%Z (only parsing).   
Notation f___lttf2 := (0x38324)%Z (only parsing). Notation fz___lttf2 := (200)%Z (only parsing).   
Notation f___malloc_alloc_meta := (0x33c14)%Z (only parsing). Notation fz___malloc_alloc_meta := (728)%Z (only parsing).   
Notation f___mmap := (0x34c54)%Z (only parsing). Notation fz___mmap := (236)%Z (only parsing).   
Notation f___mprotect := (0x34d40)%Z (only parsing). Notation fz___mprotect := (72)%Z (only parsing).   
Notation f___multf3 := (0x383ec)%Z (only parsing). Notation fz___multf3 := (1792)%Z (only parsing).   
Notation f___munmap := (0x34d88)%Z (only parsing). Notation fz___munmap := (72)%Z (only parsing).   
Notation f___netf2 := (0x38324)%Z (only parsing). Notation fz___netf2 := (200)%Z (only parsing).   
Notation f___ofl_lock := (0x35378)%Z (only parsing). Notation fz___ofl_lock := (48)%Z (only parsing).   
Notation f___set_thread_area := (0x3acb4)%Z (only parsing). Notation fz___set_thread_area := (12)%Z (only parsing).   
Notation f___signbitl := (0x38200)%Z (only parsing). Notation fz___signbitl := (8)%Z (only parsing).   
Notation f___stack_chk_fail := (0x33510)%Z (only parsing). Notation fz___stack_chk_fail := (8)%Z (only parsing).   
Notation f___stack_chk_fail_local := (0x33510)%Z (only parsing). Notation fz___stack_chk_fail_local := (8)%Z (only parsing).   
Notation f___stdio_close := (0x3540c)%Z (only parsing). Notation fz___stdio_close := (44)%Z (only parsing).   
Notation f___stdio_close__dummy := (0x35408)%Z (only parsing). Notation fz___stdio_close__dummy := (4)%Z (only parsing).   
Notation f___stdio_exit := (0x35078)%Z (only parsing). Notation fz___stdio_exit := (420)%Z (only parsing).   
Notation f___stdio_exit_needed := (0x35078)%Z (only parsing). Notation fz___stdio_exit_needed := (420)%Z (only parsing).   
Notation f___stdio_seek := (0x355c8)%Z (only parsing). Notation fz___stdio_seek := (8)%Z (only parsing).   
Notation f___stdio_write := (0x35438)%Z (only parsing). Notation fz___stdio_write := (400)%Z (only parsing).   
Notation f___stdout_write := (0x355d0)%Z (only parsing). Notation fz___stdout_write := (160)%Z (only parsing).   
Notation f___subtf3 := (0x38c8c)%Z (only parsing). Notation fz___subtf3 := (16)%Z (only parsing).   
Notation f___syscall_cp := (0x3acb0)%Z (only parsing). Notation fz___syscall_cp := (4)%Z (only parsing).   
Notation f___syscall_cp_c := (0x3ac8c)%Z (only parsing). Notation fz___syscall_cp_c := (36)%Z (only parsing).   
Notation f___syscall_ret := (0x33518)%Z (only parsing). Notation fz___syscall_ret := (56)%Z (only parsing).   
Notation f___towrite := (0x35024)%Z (only parsing). Notation fz___towrite := (84)%Z (only parsing).   
Notation f___unlock := (0x3ac18)%Z (only parsing). Notation fz___unlock := (116)%Z (only parsing).   
Notation f___unlockfile := (0x35318)%Z (only parsing). Notation fz___unlockfile := (96)%Z (only parsing).   
Notation f___vm_wait := (0x34c50)%Z (only parsing). Notation fz___vm_wait := (4)%Z (only parsing).   
Notation f__fini := (0x332ec)%Z (only parsing). Notation fz__fini := (4)%Z (only parsing).   
Notation f__init := (0x32cd0)%Z (only parsing). Notation fz__init := (4)%Z (only parsing).   
Notation f__start := (0x18af4)%Z (only parsing). Notation fz__start := (28)%Z (only parsing).   
Notation f__start_c := (0x18b10)%Z (only parsing). Notation fz__start_c := (44)%Z (only parsing).   
Notation f__tr_align := (0x2ea48)%Z (only parsing). Notation fz__tr_align := (464)%Z (only parsing).   
Notation f__tr_flush_bits := (0x2e950)%Z (only parsing). Notation fz__tr_flush_bits := (4)%Z (only parsing).   
Notation f__tr_flush_block := (0x2ec18)%Z (only parsing). Notation fz__tr_flush_block := (2632)%Z (only parsing).   
Notation f__tr_init := (0x2e2f8)%Z (only parsing). Notation fz__tr_init := (108)%Z (only parsing).   
Notation f__tr_stored_block := (0x2e60c)%Z (only parsing). Notation fz__tr_stored_block := (608)%Z (only parsing).   
Notation f_adler32 := (0x1eccc)%Z (only parsing). Notation fz_adler32 := (12)%Z (only parsing).   
Notation f_adler32_combine := (0x1ecd8)%Z (only parsing). Notation fz_adler32_combine := (264)%Z (only parsing).   
Notation f_adler32_z := (0x1e79c)%Z (only parsing). Notation fz_adler32_z := (1328)%Z (only parsing).   
Notation f_alloc_slot := (0x3425c)%Z (only parsing). Notation fz_alloc_slot := (2212)%Z (only parsing).   
Notation f_bi_flush := (0x2e954)%Z (only parsing). Notation fz_bi_flush := (244)%Z (only parsing).   
Notation f_bi_windup := (0x2e86c)%Z (only parsing). Notation fz_bi_windup := (228)%Z (only parsing).   
Notation f_build_mode := (0x1e514)%Z (only parsing). Notation fz_build_mode := (484)%Z (only parsing).   
Notation f_build_tree := (0x2f660)%Z (only parsing). Notation fz_build_tree := (2960)%Z (only parsing).   
Notation f_close := (0x3acc0)%Z (only parsing). Notation fz_close := (84)%Z (only parsing).   
Notation f_compress := (0x1ef88)%Z (only parsing). Notation fz_compress := (76)%Z (only parsing).   
Notation f_compress2 := (0x1ef40)%Z (only parsing). Notation fz_compress2 := (72)%Z (only parsing).   
Notation f_compress2_z := (0x1ede0)%Z (only parsing). Notation fz_compress2_z := (352)%Z (only parsing).   
Notation f_compressBound := (0x1efd4)%Z (only parsing). Notation fz_compressBound := (44)%Z (only parsing).   
Notation f_compress_block := (0x301f0)%Z (only parsing). Notation fz_compress_block := (2116)%Z (only parsing).   
Notation f_crc32 := (0x1f77c)%Z (only parsing). Notation fz_crc32 := (12)%Z (only parsing).   
Notation f_crc32_combine := (0x1f8bc)%Z (only parsing). Notation fz_crc32_combine := (264)%Z (only parsing).   
Notation f_crc32_combine_gen := (0x1f788)%Z (only parsing). Notation fz_crc32_combine_gen := (192)%Z (only parsing).   
Notation f_crc32_combine_op := (0x1f848)%Z (only parsing). Notation fz_crc32_combine_op := (116)%Z (only parsing).   
Notation f_crc32_z := (0x1f000)%Z (only parsing). Notation fz_crc32_z := (1916)%Z (only parsing).   
Notation f_default_malloc := (0x3355c)%Z (only parsing). Notation fz_default_malloc := (4)%Z (only parsing).   
Notation f_deflate := (0x20ff0)%Z (only parsing). Notation fz_deflate := (4648)%Z (only parsing).   
Notation f_deflateBound := (0x22598)%Z (only parsing). Notation fz_deflateBound := (4)%Z (only parsing).   
Notation f_deflateBound_z := (0x22380)%Z (only parsing). Notation fz_deflateBound_z := (536)%Z (only parsing).   
Notation f_deflateCopy := (0x23848)%Z (only parsing). Notation fz_deflateCopy := (860)%Z (only parsing).   
Notation f_deflateEnd := (0x1fd30)%Z (only parsing). Notation fz_deflateEnd := (364)%Z (only parsing).   
Notation f_deflateGetDictionary := (0x20758)%Z (only parsing). Notation fz_deflateGetDictionary := (348)%Z (only parsing).   
Notation f_deflateInit2_ := (0x1f9e0)%Z (only parsing). Notation fz_deflateInit2_ := (848)%Z (only parsing).   
Notation f_deflateInit_ := (0x1f9c4)%Z (only parsing). Notation fz_deflateInit_ := (28)%Z (only parsing).   
Notation f_deflateParams := (0x20d88)%Z (only parsing). Notation fz_deflateParams := (616)%Z (only parsing).   
Notation f_deflatePending := (0x20ad0)%Z (only parsing). Notation fz_deflatePending := (204)%Z (only parsing).   
Notation f_deflatePrime := (0x20b9c)%Z (only parsing). Notation fz_deflatePrime := (492)%Z (only parsing).   
Notation f_deflateReset := (0x1fe9c)%Z (only parsing). Notation fz_deflateReset := (324)%Z (only parsing).   
Notation f_deflateResetKeep := (0x208b4)%Z (only parsing). Notation fz_deflateResetKeep := (392)%Z (only parsing).   
Notation f_deflateSetDictionary := (0x1ffe0)%Z (only parsing). Notation fz_deflateSetDictionary := (820)%Z (only parsing).   
Notation f_deflateSetHeader := (0x20a3c)%Z (only parsing). Notation fz_deflateSetHeader := (148)%Z (only parsing).   
Notation f_deflateTune := (0x222ec)%Z (only parsing). Notation fz_deflateTune := (148)%Z (only parsing).   
Notation f_deflate_fast := (0x23c98)%Z (only parsing). Notation fz_deflate_fast := (1956)%Z (only parsing).   
Notation f_deflate_huff := (0x22ea8)%Z (only parsing). Notation fz_deflate_huff := (888)%Z (only parsing).   
Notation f_deflate_rle := (0x23220)%Z (only parsing). Notation fz_deflate_rle := (1576)%Z (only parsing).   
Notation f_deflate_slow := (0x2443c)%Z (only parsing). Notation fz_deflate_slow := (2392)%Z (only parsing).   
Notation f_deflate_stored := (0x226ec)%Z (only parsing). Notation fz_deflate_stored := (1980)%Z (only parsing).   
Notation f_dsl_bounded := (0x1d8d0)%Z (only parsing). Notation fz_dsl_bounded := (96)%Z (only parsing).   
Notation f_dsl_cstr := (0x1de84)%Z (only parsing). Notation fz_dsl_cstr := (128)%Z (only parsing).   
Notation f_dsl_fetch := (0x1cd60)%Z (only parsing). Notation fz_dsl_fetch := (80)%Z (only parsing).   
Notation f_dsl_fill := (0x1e3a0)%Z (only parsing). Notation fz_dsl_fill := (120)%Z (only parsing).   
Notation f_dsl_flag := (0x1d870)%Z (only parsing). Notation fz_dsl_flag := (96)%Z (only parsing).   
Notation f_dsl_fold := (0x1cca0)%Z (only parsing). Notation fz_dsl_fold := (80)%Z (only parsing).   
Notation f_dsl_frame_hdr := (0x19af4)%Z (only parsing). Notation fz_dsl_frame_hdr := (152)%Z (only parsing).   
Notation f_dsl_hclear := (0x1ccf0)%Z (only parsing). Notation fz_dsl_hclear := (112)%Z (only parsing).   
Notation f_dsl_hdrop := (0x1e278)%Z (only parsing). Notation fz_dsl_hdrop := (136)%Z (only parsing).   
Notation f_dsl_hget := (0x1e300)%Z (only parsing). Notation fz_dsl_hget := (160)%Z (only parsing).   
Notation f_dsl_hput := (0x1dab4)%Z (only parsing). Notation fz_dsl_hput := (148)%Z (only parsing).   
Notation f_dsl_hset := (0x1dd60)%Z (only parsing). Notation fz_dsl_hset := (84)%Z (only parsing).   
Notation f_dsl_note := (0x1d65c)%Z (only parsing). Notation fz_dsl_note := (72)%Z (only parsing).   
Notation f_dsl_op_name := (0x1d6a4)%Z (only parsing). Notation fz_dsl_op_name := (56)%Z (only parsing).   
Notation f_dsl_report := (0x1d6dc)%Z (only parsing). Notation fz_dsl_report := (116)%Z (only parsing).   
Notation f_dsl_ser_bytes := (0x1d420)%Z (only parsing). Notation fz_dsl_ser_bytes := (160)%Z (only parsing).   
Notation f_dsl_ser_str := (0x1d520)%Z (only parsing). Notation fz_dsl_ser_str := (144)%Z (only parsing).   
Notation f_dsl_ser_u32 := (0x1d4c0)%Z (only parsing). Notation fz_dsl_ser_u32 := (96)%Z (only parsing).   
Notation f_dsl_serialize := (0x1cebc)%Z (only parsing). Notation fz_dsl_serialize := (1132)%Z (only parsing).   
Notation f_dsl_step := (0x19b8c)%Z (only parsing). Notation fz_dsl_step := (12564)%Z (only parsing).   
Notation f_dsl_take := (0x1ddb4)%Z (only parsing). Notation fz_dsl_take := (208)%Z (only parsing).   
Notation f_dsl_u16 := (0x1d3e0)%Z (only parsing). Notation fz_dsl_u16 := (64)%Z (only parsing).   
Notation f_dsl_u32 := (0x1ce48)%Z (only parsing). Notation fz_dsl_u32 := (116)%Z (only parsing).   
Notation f_dsl_u8 := (0x1cdf8)%Z (only parsing). Notation fz_dsl_u8 := (80)%Z (only parsing).   
Notation f_dsl_vnote := (0x1cdb0)%Z (only parsing). Notation fz_dsl_vnote := (72)%Z (only parsing).   
Notation f_dsl_vnote_v := (0x1d328)%Z (only parsing). Notation fz_dsl_vnote_v := (184)%Z (only parsing).   
Notation f_dsl_zalloc := (0x1d5b0)%Z (only parsing). Notation fz_dsl_zalloc := (172)%Z (only parsing).   
Notation f_enframe := (0x34b00)%Z (only parsing). Notation fz_enframe := (336)%Z (only parsing).   
Notation f_exit := (0x3333c)%Z (only parsing). Notation fz_exit := (116)%Z (only parsing).   
Notation f_exit__dummy := (0x332ec)%Z (only parsing). Notation fz_exit__dummy := (4)%Z (only parsing).   
Notation f_fa_zalloc_hook := (0x1e6f8)%Z (only parsing). Notation fz_fa_zalloc_hook := (128)%Z (only parsing).   
Notation f_fa_zfree_hook := (0x1e778)%Z (only parsing). Notation fz_fa_zfree_hook := (36)%Z (only parsing).   
Notation f_fill_window := (0x20314)%Z (only parsing). Notation fz_fill_window := (1092)%Z (only parsing).   
Notation f_flush_pending := (0x2259c)%Z (only parsing). Notation fz_flush_pending := (220)%Z (only parsing).   
Notation f_fmt_fp := (0x36858)%Z (only parsing). Notation fz_fmt_fp := (5832)%Z (only parsing).   
Notation f_fprintf := (0x34dd0)%Z (only parsing). Notation fz_fprintf := (100)%Z (only parsing).   
Notation f_free := (0x33558)%Z (only parsing). Notation fz_free := (4)%Z (only parsing).   
Notation f_frexpl := (0x3824c)%Z (only parsing). Notation fz_frexpl := (216)%Z (only parsing).   
Notation f_fwrite := (0x34f6c)%Z (only parsing). Notation fz_fwrite := (184)%Z (only parsing).   
Notation f_fwrite_unlocked := (0x34f6c)%Z (only parsing). Notation fz_fwrite_unlocked := (184)%Z (only parsing).   
Notation f_get_meta := (0x3372c)%Z (only parsing). Notation fz_get_meta := (272)%Z (only parsing).   
Notation f_gz_avail := (0x26fec)%Z (only parsing). Notation fz_gz_avail := (276)%Z (only parsing).   
Notation f_gz_comp := (0x27e44)%Z (only parsing). Notation fz_gz_comp := (812)%Z (only parsing).   
Notation f_gz_decomp := (0x26e1c)%Z (only parsing). Notation fz_gz_decomp := (464)%Z (only parsing).   
Notation f_gz_error := (0x259c8)%Z (only parsing). Notation fz_gz_error := (268)%Z (only parsing).   
Notation f_gz_fetch := (0x26a10)%Z (only parsing). Notation fz_gz_fetch := (320)%Z (only parsing).   
Notation f_gz_init := (0x27b64)%Z (only parsing). Notation fz_gz_init := (296)%Z (only parsing).   
Notation f_gz_load := (0x26cf0)%Z (only parsing). Notation fz_gz_load := (300)%Z (only parsing).   
Notation f_gz_look := (0x26438)%Z (only parsing). Notation fz_gz_look := (640)%Z (only parsing).   
Notation f_gz_open := (0x2517c)%Z (only parsing). Notation fz_gz_open := (1056)%Z (only parsing).   
Notation f_gz_read := (0x25e2c)%Z (only parsing). Notation fz_gz_read := (556)%Z (only parsing).   
Notation f_gz_skip := (0x266b8)%Z (only parsing). Notation fz_gz_skip := (332)%Z (only parsing).   
Notation f_gz_vacate := (0x27c8c)%Z (only parsing). Notation fz_gz_vacate := (204)%Z (only parsing).   
Notation f_gz_write := (0x271a8)%Z (only parsing). Notation fz_gz_write := (588)%Z (only parsing).   
Notation f_gz_zero := (0x27628)%Z (only parsing). Notation fz_gz_zero := (392)%Z (only parsing).   
Notation f_gzbuffer := (0x25634)%Z (only parsing). Notation fz_gzbuffer := (88)%Z (only parsing).   
Notation f_gzclearerr := (0x25c78)%Z (only parsing). Notation fz_gzclearerr := (120)%Z (only parsing).   
Notation f_gzclose := (0x25140)%Z (only parsing). Notation fz_gzclose := (48)%Z (only parsing).   
Notation f_gzclose_r := (0x26c24)%Z (only parsing). Notation fz_gzclose_r := (204)%Z (only parsing).   
Notation f_gzclose_w := (0x282d4)%Z (only parsing). Notation fz_gzclose_w := (252)%Z (only parsing).   
Notation f_gzdirect := (0x26b50)%Z (only parsing). Notation fz_gzdirect := (212)%Z (only parsing).   
Notation f_gzdopen := (0x2559c)%Z (only parsing). Notation fz_gzdopen := (152)%Z (only parsing).   
Notation f_gzeof := (0x25bd4)%Z (only parsing). Notation fz_gzeof := (48)%Z (only parsing).   
Notation f_gzerror := (0x25c04)%Z (only parsing). Notation fz_gzerror := (116)%Z (only parsing).   
Notation f_gzflush := (0x27d90)%Z (only parsing). Notation fz_gzflush := (180)%Z (only parsing).   
Notation f_gzfread := (0x26058)%Z (only parsing). Notation fz_gzfread := (264)%Z (only parsing).   
Notation f_gzfwrite := (0x273f4)%Z (only parsing). Notation fz_gzfwrite := (200)%Z (only parsing).   
Notation f_gzgetc := (0x26160)%Z (only parsing). Notation fz_gzgetc := (228)%Z (only parsing).   
Notation f_gzgets := (0x26804)%Z (only parsing). Notation fz_gzgets := (524)%Z (only parsing).   
Notation f_gzoffset := (0x25b40)%Z (only parsing). Notation fz_gzoffset := (148)%Z (only parsing).   
Notation f_gzopen := (0x25170)%Z (only parsing). Notation fz_gzopen := (12)%Z (only parsing).   
Notation f_gzprintf := (0x27d58)%Z (only parsing). Notation fz_gzprintf := (56)%Z (only parsing).   
Notation f_gzputc := (0x274bc)%Z (only parsing). Notation fz_gzputc := (364)%Z (only parsing).   
Notation f_gzputs := (0x277b0)%Z (only parsing). Notation fz_gzputs := (212)%Z (only parsing).   
Notation f_gzread := (0x25cf0)%Z (only parsing). Notation fz_gzread := (316)%Z (only parsing).   
Notation f_gzrewind := (0x2568c)%Z (only parsing). Notation fz_gzrewind := (248)%Z (only parsing).   
Notation f_gzseek := (0x25ad4)%Z (only parsing). Notation fz_gzseek := (4)%Z (only parsing).   
Notation f_gzseek64 := (0x25784)%Z (only parsing). Notation fz_gzseek64 := (580)%Z (only parsing).   
Notation f_gzsetparams := (0x28170)%Z (only parsing). Notation fz_gzsetparams := (356)%Z (only parsing).   
Notation f_gztell := (0x25ad8)%Z (only parsing). Notation fz_gztell := (104)%Z (only parsing).   
Notation f_gzungetc := (0x26244)%Z (only parsing). Notation fz_gzungetc := (500)%Z (only parsing).   
Notation f_gzvprintf := (0x27884)%Z (only parsing). Notation fz_gzvprintf := (736)%Z (only parsing).   
Notation f_gzwrite := (0x27100)%Z (only parsing). Notation fz_gzwrite := (168)%Z (only parsing).   
Notation f_ib_in := (0x1e180)%Z (only parsing). Notation fz_ib_in := (76)%Z (only parsing).   
Notation f_ib_out := (0x1e1cc)%Z (only parsing). Notation fz_ib_out := (172)%Z (only parsing).   
Notation f_inflate := (0x289e0)%Z (only parsing). Notation fz_inflate := (10308)%Z (only parsing).   
Notation f_inflateBack := (0x2bed4)%Z (only parsing). Notation fz_inflateBack := (4676)%Z (only parsing).   
Notation f_inflateBackEnd := (0x2d118)%Z (only parsing). Notation fz_inflateBackEnd := (84)%Z (only parsing).   
Notation f_inflateBackInit_ := (0x2bdb4)%Z (only parsing). Notation fz_inflateBackInit_ := (288)%Z (only parsing).   
Notation f_inflateCopy := (0x2baac)%Z (only parsing). Notation fz_inflateCopy := (580)%Z (only parsing).   
Notation f_inflateEnd := (0x2b3e8)%Z (only parsing). Notation fz_inflateEnd := (172)%Z (only parsing).   
Notation f_inflateGetDictionary := (0x2b494)%Z (only parsing). Notation fz_inflateGetDictionary := (320)%Z (only parsing).   
Notation f_inflateGetHeader := (0x2b710)%Z (only parsing). Notation fz_inflateGetHeader := (128)%Z (only parsing).   
Notation f_inflateInit2_ := (0x2867c)%Z (only parsing). Notation fz_inflateInit2_ := (308)%Z (only parsing).   
Notation f_inflateInit_ := (0x287b0)%Z (only parsing). Notation fz_inflateInit_ := (356)%Z (only parsing).   
Notation f_inflateMark := (0x2bcf0)%Z (only parsing). Notation fz_inflateMark := (196)%Z (only parsing).   
Notation f_inflatePrime := (0x28914)%Z (only parsing). Notation fz_inflatePrime := (204)%Z (only parsing).   
Notation f_inflateReset := (0x283d0)%Z (only parsing). Notation fz_inflateReset := (392)%Z (only parsing).   
Notation f_inflateReset2 := (0x28558)%Z (only parsing). Notation fz_inflateReset2 := (292)%Z (only parsing).   
Notation f_inflateSetDictionary := (0x2b5d4)%Z (only parsing). Notation fz_inflateSetDictionary := (316)%Z (only parsing).   
Notation f_inflateSync := (0x2b790)%Z (only parsing). Notation fz_inflateSync := (796)%Z (only parsing).   
Notation f_inflate_fast := (0x2daa4)%Z (only parsing). Notation fz_inflate_fast := (2132)%Z (only parsing).   
Notation f_inflate_fixed := (0x2da68)%Z (only parsing). Notation fz_inflate_fixed := (60)%Z (only parsing).   
Notation f_inflate_table := (0x2d16c)%Z (only parsing). Notation fz_inflate_table := (2300)%Z (only parsing).   
Notation f_init_block := (0x2e364)%Z (only parsing). Notation fz_init_block := (680)%Z (only parsing).   
Notation f_keep := (0x1d930)%Z (only parsing). Notation fz_keep := (172)%Z (only parsing).   
Notation f_keep_cap := (0x1e418)%Z (only parsing). Notation fz_keep_cap := (164)%Z (only parsing).   
Notation f_libc_exit_fini := (0x332f0)%Z (only parsing). Notation fz_libc_exit_fini := (76)%Z (only parsing).   
Notation f_libc_start_init := (0x32f00)%Z (only parsing). Notation fz_libc_start_init := (76)%Z (only parsing).   
Notation f_libc_start_main_stage2 := (0x32fac)%Z (only parsing). Notation fz_libc_start_main_stage2 := (72)%Z (only parsing).   
Notation f_longest_match := (0x24d94)%Z (only parsing). Notation fz_longest_match := (940)%Z (only parsing).   
Notation f_lseek := (0x3ad14)%Z (only parsing). Notation fz_lseek := (12)%Z (only parsing).   
Notation f_main := (0x18c40)%Z (only parsing). Notation fz_main := (708)%Z (only parsing).   
Notation f_malloc := (0x3355c)%Z (only parsing). Notation fz_malloc := (4)%Z (only parsing).   
Notation f_memchr := (0x3a178)%Z (only parsing). Notation fz_memchr := (204)%Z (only parsing).   
Notation f_memcpy := (0x3a244)%Z (only parsing). Notation fz_memcpy := (1028)%Z (only parsing).   
Notation f_memmove := (0x3a648)%Z (only parsing). Notation fz_memmove := (380)%Z (only parsing).   
Notation f_memset := (0x3a7c4)%Z (only parsing). Notation fz_memset := (248)%Z (only parsing).   
Notation f_mmap := (0x34c54)%Z (only parsing). Notation fz_mmap := (236)%Z (only parsing).   
Notation f_mmap__dummy := (0x34c50)%Z (only parsing). Notation fz_mmap__dummy := (4)%Z (only parsing).   
Notation f_mprotect := (0x34d40)%Z (only parsing). Notation fz_mprotect := (72)%Z (only parsing).   
Notation f_munmap := (0x34d88)%Z (only parsing). Notation fz_munmap := (72)%Z (only parsing).   
Notation f_new_stream := (0x1d9dc)%Z (only parsing). Notation fz_new_stream := (92)%Z (only parsing).   
Notation f_nontrivial_free := (0x3383c)%Z (only parsing). Notation fz_nontrivial_free := (984)%Z (only parsing).   
Notation f_note_counters := (0x1df04)%Z (only parsing). Notation fz_note_counters := (40)%Z (only parsing).   
Notation f_note_msg := (0x1da38)%Z (only parsing). Notation fz_note_msg := (124)%Z (only parsing).   
Notation f_open := (0x333cc)%Z (only parsing). Notation fz_open := (228)%Z (only parsing).   
Notation f_open_check := (0x31d28)%Z (only parsing). Notation fz_open_check := (152)%Z (only parsing).   
Notation f_open_commit := (0x31dc0)%Z (only parsing). Notation fz_open_commit := (212)%Z (only parsing).   
Notation f_pad := (0x36784)%Z (only parsing). Notation fz_pad := (212)%Z (only parsing).   
Notation f_pop_arg := (0x36650)%Z (only parsing). Notation fz_pop_arg := (308)%Z (only parsing).   
Notation f_pqdownheap := (0x30a34)%Z (only parsing). Notation fz_pqdownheap := (616)%Z (only parsing).   
Notation f_printf_core := (0x35820)%Z (only parsing). Notation fz_printf_core := (3632)%Z (only parsing).   
Notation f_putShortMSB := (0x22678)%Z (only parsing). Notation fz_putShortMSB := (116)%Z (only parsing).   
Notation f_read := (0x3ad20)%Z (only parsing). Notation fz_read := (52)%Z (only parsing).   
Notation f_read_buf := (0x23ba4)%Z (only parsing). Notation fz_read_buf := (244)%Z (only parsing).   
Notation f_report_ihdr := (0x1e090)%Z (only parsing). Notation fz_report_ihdr := (240)%Z (only parsing).   
Notation f_scalbn := (0x38bf4)%Z (only parsing). Notation fz_scalbn := (152)%Z (only parsing).   
Notation f_scan_tree := (0x30c9c)%Z (only parsing). Notation fz_scan_tree := (512)%Z (only parsing).   
Notation f_sccp := (0x3ac8c)%Z (only parsing). Notation fz_sccp := (36)%Z (only parsing).   
Notation f_send_tree := (0x30e9c)%Z (only parsing). Notation fz_send_tree := (2436)%Z (only parsing).   
Notation f_slide_hash := (0x22218)%Z (only parsing). Notation fz_slide_hash := (212)%Z (only parsing).   
Notation f_slot_forget := (0x1e4bc)%Z (only parsing). Notation fz_slot_forget := (88)%Z (only parsing).   
Notation f_sn_write := (0x3a09c)%Z (only parsing). Notation fz_sn_write := (220)%Z (only parsing).   
Notation f_snprintf := (0x353a8)%Z (only parsing). Notation fz_snprintf := (96)%Z (only parsing).   
Notation f_stage_bytes := (0x1d750)%Z (only parsing). Notation fz_stage_bytes := (288)%Z (only parsing).   
Notation f_static_init_tls := (0x32ff4)%Z (only parsing). Notation fz_static_init_tls := (688)%Z (only parsing).   
Notation f_strerror := (0x332b0)%Z (only parsing). Notation fz_strerror := (60)%Z (only parsing).   
Notation f_strlen := (0x3a8bc)%Z (only parsing). Notation fz_strlen := (144)%Z (only parsing).   
Notation f_strnlen := (0x3a94c)%Z (only parsing). Notation fz_strnlen := (68)%Z (only parsing).   
Notation f_target_alloc_count := (0x18f28)%Z (only parsing). Notation fz_target_alloc_count := (4)%Z (only parsing).   
Notation f_target_alloc_init := (0x18f04)%Z (only parsing). Notation fz_target_alloc_init := (36)%Z (only parsing).   
Notation f_target_run := (0x18f2c)%Z (only parsing). Notation fz_target_run := (3016)%Z (only parsing).   
Notation f_tramp_alloc_arm := (0x31aac)%Z (only parsing). Notation fz_tramp_alloc_arm := (28)%Z (only parsing).   
Notation f_tramp_alloc_count := (0x31b84)%Z (only parsing). Notation fz_tramp_alloc_count := (12)%Z (only parsing).   
Notation f_tramp_alloc_deny := (0x31b20)%Z (only parsing). Notation fz_tramp_alloc_deny := (100)%Z (only parsing).   
Notation f_tramp_alloc_extend := (0x31ac8)%Z (only parsing). Notation fz_tramp_alloc_extend := (88)%Z (only parsing).   
Notation f_tramp_alloc_raw_malloc := (0x31b90)%Z (only parsing). Notation fz_tramp_alloc_raw_malloc := (4)%Z (only parsing).   
Notation f_tramp_malloc := (0x31b94)%Z (only parsing). Notation fz_tramp_malloc := (76)%Z (only parsing).   
Notation f_tramp_sys_close := (0x325b0)%Z (only parsing). Notation fz_tramp_sys_close := (208)%Z (only parsing).   
Notation f_tramp_sys_fcntl := (0x32680)%Z (only parsing). Notation fz_tramp_sys_fcntl := (300)%Z (only parsing).   
Notation f_tramp_sys_lseek := (0x324a0)%Z (only parsing). Notation fz_tramp_sys_lseek := (272)%Z (only parsing).   
Notation f_tramp_sys_open := (0x31be0)%Z (only parsing). Notation fz_tramp_sys_open := (328)%Z (only parsing).   
Notation f_tramp_sys_read := (0x31e94)%Z (only parsing). Notation fz_tramp_sys_read := (684)%Z (only parsing).   
Notation f_tramp_sys_write := (0x32140)%Z (only parsing). Notation fz_tramp_sys_write := (864)%Z (only parsing).   
Notation f_tramp_sysm_calls := (0x328d4)%Z (only parsing). Notation fz_tramp_sysm_calls := (40)%Z (only parsing).   
Notation f_tramp_sysm_close := (0x32bd0)%Z (only parsing). Notation fz_tramp_sysm_close := (96)%Z (only parsing).   
Notation f_tramp_sysm_fd_info := (0x32c5c)%Z (only parsing). Notation fz_tramp_sysm_fd_info := (116)%Z (only parsing).   
Notation f_tramp_sysm_file_digest := (0x32a88)%Z (only parsing). Notation fz_tramp_sysm_file_digest := (104)%Z (only parsing).   
Notation f_tramp_sysm_file_get := (0x32998)%Z (only parsing). Notation fz_tramp_sysm_file_get := (192)%Z (only parsing).   
Notation f_tramp_sysm_file_present := (0x32a74)%Z (only parsing). Notation fz_tramp_sysm_file_present := (20)%Z (only parsing).   
Notation f_tramp_sysm_file_set := (0x328fc)%Z (only parsing). Notation fz_tramp_sysm_file_set := (156)%Z (only parsing).   
Notation f_tramp_sysm_file_size := (0x32a58)%Z (only parsing). Notation fz_tramp_sysm_file_size := (28)%Z (only parsing).   
Notation f_tramp_sysm_nfds := (0x32c30)%Z (only parsing). Notation fz_tramp_sysm_nfds := (44)%Z (only parsing).   
Notation f_tramp_sysm_open := (0x32b74)%Z (only parsing). Notation fz_tramp_sysm_open := (92)%Z (only parsing).   
Notation f_tramp_sysm_plan := (0x32830)%Z (only parsing). Notation fz_tramp_sysm_plan := (164)%Z (only parsing).   
Notation f_tramp_sysm_reset := (0x327ac)%Z (only parsing). Notation fz_tramp_sysm_reset := (132)%Z (only parsing).   
Notation f_tramp_sysm_unlink := (0x32af0)%Z (only parsing). Notation fz_tramp_sysm_unlink := (132)%Z (only parsing).   
Notation f_uncompress := (0x31a30)%Z (only parsing). Notation fz_uncompress := (80)%Z (only parsing).   
Notation f_uncompress2 := (0x319bc)%Z (only parsing). Notation fz_uncompress2 := (116)%Z (only parsing).   
Notation f_uncompress2_z := (0x31820)%Z (only parsing). Notation fz_uncompress2_z := (412)%Z (only parsing).   
Notation f_updatewindow := (0x2b224)%Z (only parsing). Notation fz_updatewindow := (452)%Z (only parsing).   
Notation f_vfprintf := (0x35670)%Z (only parsing). Notation fz_vfprintf := (432)%Z (only parsing).   
Notation f_vsnprintf := (0x39fd0)%Z (only parsing). Notation fz_vsnprintf := (204)%Z (only parsing).   
Notation f_want_def := (0x1db48)%Z (only parsing). Notation fz_want_def := (536)%Z (only parsing).   
Notation f_want_inf := (0x1df2c)%Z (only parsing). Notation fz_want_inf := (356)%Z (only parsing).   
Notation f_wcrtomb := (0x37f44)%Z (only parsing). Notation fz_wcrtomb := (300)%Z (only parsing).   
Notation f_wctomb := (0x37f20)%Z (only parsing). Notation fz_wctomb := (36)%Z (only parsing).   
Notation f_zcalloc := (0x31a94)%Z (only parsing). Notation fz_zcalloc := (16)%Z (only parsing).   
Notation f_zcfree := (0x31aa4)%Z (only parsing). Notation fz_zcfree := (8)%Z (only parsing).   
Notation f_zlibCompileFlags := (0x31a8c)%Z (only parsing). Notation fz_zlibCompileFlags := (8)%Z (only parsing).   
Notation f_zlibVersion := (0x31a80)%Z (only parsing). Notation fz_zlibVersion := (12)%Z (only parsing).   

 
Notation d___EH_FRAME_LIST_END__ := (0x15a18)%Z (only parsing). Notation dz___EH_FRAME_LIST_END__ := (4)%Z (only parsing).   
Notation d___EH_FRAME_LIST__ := (0x15a18)%Z (only parsing). Notation dz___EH_FRAME_LIST__ := (0)%Z (only parsing).   
Notation d____environ := (0x179ab0)%Z (only parsing). Notation dz____environ := (8)%Z (only parsing).   
Notation d___default_stacksize := (0x3d148)%Z (only parsing). Notation dz___default_stacksize := (4)%Z (only parsing).   
Notation d___do_fini____finalized := (0x3d198)%Z (only parsing). Notation dz___do_fini____finalized := (1)%Z (only parsing).   
Notation d___do_init____initialized := (0x3d150)%Z (only parsing). Notation dz___do_init____initialized := (1)%Z (only parsing).   
Notation d___do_init____object := (0x3d158)%Z (only parsing). Notation dz___do_init____object := (64)%Z (only parsing).   
Notation d___dso_handle := (0x3cf60)%Z (only parsing). Notation dz___dso_handle := (8)%Z (only parsing).   
Notation d___environ := (0x179ab0)%Z (only parsing). Notation dz___environ := (8)%Z (only parsing).   
Notation d___fini := (0x3bd60)%Z (only parsing). Notation dz___fini := (8)%Z (only parsing).   
Notation d___hwcap := (0x199c50)%Z (only parsing). Notation dz___hwcap := (8)%Z (only parsing).   
Notation d___init := (0x3bd58)%Z (only parsing). Notation dz___init := (8)%Z (only parsing).   
Notation d___libc := (0x199be8)%Z (only parsing). Notation dz___libc := (104)%Z (only parsing).   
Notation d___malloc_context := (0x199c60)%Z (only parsing). Notation dz___malloc_context := (928)%Z (only parsing).   
Notation d___malloc_lock := (0x199c58)%Z (only parsing). Notation dz___malloc_lock := (4)%Z (only parsing).   
Notation d___malloc_size_classes := (0x14fd4)%Z (only parsing). Notation dz___malloc_size_classes := (96)%Z (only parsing).   
Notation d___progname := (0x199bd8)%Z (only parsing). Notation dz___progname := (8)%Z (only parsing).   
Notation d___progname_full := (0x199be0)%Z (only parsing). Notation dz___progname_full := (8)%Z (only parsing).   
Notation d___stack_chk_guard := (0x199bc8)%Z (only parsing). Notation dz___stack_chk_guard := (8)%Z (only parsing).   
Notation d___stderr_FILE := (0x3cf68)%Z (only parsing). Notation dz___stderr_FILE := (232)%Z (only parsing).   
Notation d___stderr_used := (0x3d050)%Z (only parsing). Notation dz___stderr_used := (8)%Z (only parsing).   
Notation d___stdin_used := (0x19a000)%Z (only parsing). Notation dz___stdin_used := (8)%Z (only parsing).   
Notation d___stdout_FILE := (0x3d058)%Z (only parsing). Notation dz___stdout_FILE := (232)%Z (only parsing).   
Notation d___stdout_used := (0x3d140)%Z (only parsing). Notation dz___stdout_used := (8)%Z (only parsing).   
Notation d___sysinfo := (0x199bd0)%Z (only parsing). Notation dz___sysinfo := (8)%Z (only parsing).   
Notation d___thread_list_lock := (0x199b88)%Z (only parsing). Notation dz___thread_list_lock := (4)%Z (only parsing).   
Notation d__dist_code := (0x13b8a)%Z (only parsing). Notation dz__dist_code := (512)%Z (only parsing).   
Notation d__environ := (0x179ab0)%Z (only parsing). Notation dz__environ := (8)%Z (only parsing).   
Notation d__length_code := (0x13d8a)%Z (only parsing). Notation dz__length_code := (256)%Z (only parsing).   
Notation d_base_dist := (0x14544)%Z (only parsing). Notation dz_base_dist := (120)%Z (only parsing).   
Notation d_base_length := (0x144d0)%Z (only parsing). Notation dz_base_length := (116)%Z (only parsing).   
Notation d_bl_order := (0x144bc)%Z (only parsing). Notation dz_bl_order := (19)%Z (only parsing).   
Notation d_build_mode__base := (0x11a60)%Z (only parsing). Notation dz_build_mode__base := (5)%Z (only parsing).   
Notation d_build_mode__extra := (0x11a65)%Z (only parsing). Notation dz_build_mode__extra := (22)%Z (only parsing).   
Notation d_builtin_tls := (0x179ab8)%Z (only parsing). Notation dz_builtin_tls := (131280)%Z (only parsing).   
Notation d_call_total := (0x179498)%Z (only parsing). Notation dz_call_total := (24)%Z (only parsing).   
Notation d_configuration_table := (0x3bd68)%Z (only parsing). Notation dz_configuration_table := (160)%Z (only parsing).   
Notation d_crc_braid_table := (0x11f40)%Z (only parsing). Notation dz_crc_braid_table := (4096)%Z (only parsing).   
Notation d_crc_table := (0x11b40)%Z (only parsing). Notation dz_crc_table := (1024)%Z (only parsing).   
Notation d_distfix := (0x13b0a)%Z (only parsing). Notation dz_distfix := (128)%Z (only parsing).   
Notation d_dsl_alloc_armed := (0x76de8)%Z (only parsing). Notation dz_dsl_alloc_armed := (1)%Z (only parsing).   
Notation d_dsl_step__flushes := (0x119dc)%Z (only parsing). Notation dz_dsl_step__flushes := (28)%Z (only parsing).   
Notation d_dsl_step__flushes__63 := (0x119f8)%Z (only parsing). Notation dz_dsl_step__flushes__63 := (20)%Z (only parsing).   
Notation d_dsl_step__sizes := (0x11a0c)%Z (only parsing). Notation dz_dsl_step__sizes := (84)%Z (only parsing).   
Notation d_dummy_file := (0x19a000)%Z (only parsing). Notation dz_dummy_file := (8)%Z (only parsing).   
Notation d_environ := (0x179ab0)%Z (only parsing). Notation dz_environ := (8)%Z (only parsing).   
Notation d_errmsgidx := (0x14eac)%Z (only parsing). Notation dz_errmsgidx := (264)%Z (only parsing).   
Notation d_errmsgstr := (0x14704)%Z (only parsing). Notation dz_errmsgstr := (1960)%Z (only parsing).   
Notation d_exit__exit_lock := (0x199bc0)%Z (only parsing). Notation dz_exit__exit_lock := (4)%Z (only parsing).   
Notation d_extra_blbits := (0x14470)%Z (only parsing). Notation dz_extra_blbits := (76)%Z (only parsing).   
Notation d_extra_dbits := (0x143f8)%Z (only parsing). Notation dz_extra_dbits := (120)%Z (only parsing).   
Notation d_extra_lbits := (0x14384)%Z (only parsing). Notation dz_extra_lbits := (116)%Z (only parsing).   
Notation d_fa_n := (0x4d19c)%Z (only parsing). Notation dz_fa_n := (4)%Z (only parsing).   
Notation d_fa_ready := (0x76dec)%Z (only parsing). Notation dz_fa_ready := (1)%Z (only parsing).   
Notation d_fabsent := (0x179458)%Z (only parsing). Notation dz_fabsent := (1)%Z (only parsing).   
Notation d_fbytes := (0x78458)%Z (only parsing). Notation dz_fbytes := (1048576)%Z (only parsing).   
Notation d_fds := (0x1794b0)%Z (only parsing). Notation dz_fds := (1536)%Z (only parsing).   
Notation d_fsize := (0x179460)%Z (only parsing). Notation dz_fsize := (8)%Z (only parsing).   
Notation d_ihdr := (0x76e10)%Z (only parsing). Notation dz_ihdr := (48)%Z (only parsing).   
Notation d_inflateBack__order := (0x131e8)%Z (only parsing). Notation dz_inflateBack__order := (38)%Z (only parsing).   
Notation d_inflate__order := (0x13174)%Z (only parsing). Notation dz_inflate__order := (38)%Z (only parsing).   
Notation d_inflate_table__dbase := (0x1328a)%Z (only parsing). Notation dz_inflate_table__dbase := (64)%Z (only parsing).   
Notation d_inflate_table__dext := (0x132ca)%Z (only parsing). Notation dz_inflate_table__dext := (64)%Z (only parsing).   
Notation d_inflate_table__lbase := (0x1320e)%Z (only parsing). Notation dz_inflate_table__lbase := (62)%Z (only parsing).   
Notation d_inflate_table__lext := (0x1324c)%Z (only parsing). Notation dz_inflate_table__lext := (62)%Z (only parsing).   
Notation d_lenfix := (0x1330a)%Z (only parsing). Notation dz_lenfix := (2048)%Z (only parsing).   
Notation d_main_tls := (0x199b90)%Z (only parsing). Notation dz_main_tls := (48)%Z (only parsing).   
Notation d_med_cnt_tab := (0x1504f)%Z (only parsing). Notation dz_med_cnt_tab := (4)%Z (only parsing).   
Notation d_ofl_head := (0x19a010)%Z (only parsing). Notation dz_ofl_head := (8)%Z (only parsing).   
Notation d_ofl_lock := (0x19a008)%Z (only parsing). Notation dz_ofl_lock := (4)%Z (only parsing).   
Notation d_plan_len := (0x179468)%Z (only parsing). Notation dz_plan_len := (24)%Z (only parsing).   
Notation d_plan_pos := (0x179480)%Z (only parsing). Notation dz_plan_pos := (24)%Z (only parsing).   
Notation d_plan_tab := (0x77e58)%Z (only parsing). Notation dz_plan_tab := (1536)%Z (only parsing).   
Notation d_program_invocation_name := (0x199be0)%Z (only parsing). Notation dz_program_invocation_name := (8)%Z (only parsing).   
Notation d_program_invocation_short_name := (0x199bd8)%Z (only parsing). Notation dz_program_invocation_short_name := (8)%Z (only parsing).   
Notation d_read_stage := (0x3d199)%Z (only parsing). Notation dz_read_stage := (65536)%Z (only parsing).   
Notation d_sc_astr := (0x6d1a1)%Z (only parsing). Notation dz_sc_astr := (40001)%Z (only parsing).   
Notation d_sc_dict := (0x76e00)%Z (only parsing). Notation dz_sc_dict := (8)%Z (only parsing).   
Notation d_sc_file := (0x551a0)%Z (only parsing). Notation dz_sc_file := (65536)%Z (only parsing).   
Notation d_sc_in := (0x76df0)%Z (only parsing). Notation dz_sc_in := (8)%Z (only parsing).   
Notation d_sc_io := (0x651a0)%Z (only parsing). Notation dz_sc_io := (32769)%Z (only parsing).   
Notation d_sc_out := (0x76df8)%Z (only parsing). Notation dz_sc_out := (8)%Z (only parsing).   
Notation d_sc_win := (0x76e08)%Z (only parsing). Notation dz_sc_win := (8)%Z (only parsing).   
Notation d_ser_win := (0x4d1a0)%Z (only parsing). Notation dz_ser_win := (32768)%Z (only parsing).   
Notation d_short_tab := (0x145e8)%Z (only parsing). Notation dz_short_tab := (192)%Z (only parsing).   
Notation d_sink := (0x178458)%Z (only parsing). Notation dz_sink := (4096)%Z (only parsing).   
Notation d_small_cnt_tab := (0x15034)%Z (only parsing). Notation dz_small_cnt_tab := (27)%Z (only parsing).   
Notation d_states := (0x1519c)%Z (only parsing). Notation dz_states := (464)%Z (only parsing).   
Notation d_static_bl_desc := (0x3be48)%Z (only parsing). Notation dz_static_bl_desc := (32)%Z (only parsing).   
Notation d_static_d_desc := (0x3be28)%Z (only parsing). Notation dz_static_d_desc := (32)%Z (only parsing).   
Notation d_static_dtree := (0x1430a)%Z (only parsing). Notation dz_static_dtree := (120)%Z (only parsing).   
Notation d_static_init_tls__msg := (0x146a8)%Z (only parsing). Notation dz_static_init_tls__msg := (92)%Z (only parsing).   
Notation d_static_l_desc := (0x3be08)%Z (only parsing). Notation dz_static_l_desc := (32)%Z (only parsing).   
Notation d_static_ltree := (0x13e8a)%Z (only parsing). Notation dz_static_ltree := (1152)%Z (only parsing).   
Notation d_stderr := (0x3beb8)%Z (only parsing). Notation dz_stderr := (8)%Z (only parsing).   
Notation d_stderr__buf := (0x19a018)%Z (only parsing). Notation dz_stderr__buf := (8)%Z (only parsing).   
Notation d_stdout := (0x3bec0)%Z (only parsing). Notation dz_stdout := (8)%Z (only parsing).   
Notation d_stdout__buf := (0x19a020)%Z (only parsing). Notation dz_stdout__buf := (1032)%Z (only parsing).   
Notation d_tramp_armed := (0x77e40)%Z (only parsing). Notation dz_tramp_armed := (1)%Z (only parsing).   
Notation d_tramp_bits32 := (0x77e44)%Z (only parsing). Notation dz_tramp_bits32 := (4)%Z (only parsing).   
Notation d_tramp_ext := (0x76e40)%Z (only parsing). Notation dz_tramp_ext := (4096)%Z (only parsing).   
Notation d_tramp_ext_len := (0x77e50)%Z (only parsing). Notation dz_tramp_ext_len := (8)%Z (only parsing).   
Notation d_tramp_n := (0x77e48)%Z (only parsing). Notation dz_tramp_n := (4)%Z (only parsing).   
Notation d_x2n_table := (0x12f40)%Z (only parsing). Notation dz_x2n_table := (128)%Z (only parsing).   
Notation d_xdigits := (0x1536c)%Z (only parsing). Notation dz_xdigits := (16)%Z (only parsing).   
Notation d_z_errmsg := (0x3be68)%Z (only parsing). Notation dz_z_errmsg := (80)%Z (only parsing).   

 
Notation a___do_fini_1 := (0x3bef8)%Z (only parsing).   
Notation a___do_fini_2 := (0x3bf00)%Z (only parsing).   
Notation a___do_init_1 := (0x3bef0)%Z (only parsing).   
Notation a___fe_getround_1 := (0x1537c)%Z (only parsing).   
Notation a___init_libc_1 := (0x3bf20)%Z (only parsing).   
Notation a___init_libc_2 := (0x107ba)%Z (only parsing).   
Notation a___init_libc_3 := (0x3bf28)%Z (only parsing).   
Notation a___init_libc_4 := (0x3bf30)%Z (only parsing).   
Notation a___init_libc_5 := (0x117d1)%Z (only parsing).   
Notation a___init_ssp_1 := (0x3bf48)%Z (only parsing).   
Notation a___init_tls_1 := (0x3bed0)%Z (only parsing).   
Notation a___libc_exit_fini_1 := (0x3bf50)%Z (only parsing).   
Notation a___libc_exit_fini_2 := (0x3bf58)%Z (only parsing).   
Notation a___libc_malloc_impl_1 := (0x14fb4)%Z (only parsing).   
Notation a___libc_start_init_1 := (0x3bf38)%Z (only parsing).   
Notation a___libc_start_init_2 := (0x3bf40)%Z (only parsing).   
Notation a___malloc_alloc_meta_1 := (0x3bf48)%Z (only parsing).   
Notation a___stdio_write_1 := (0x3bf48)%Z (only parsing).   
Notation a___stdout_write_1 := (0x3bf48)%Z (only parsing).   
Notation a__start_c_1 := (0x3bed8)%Z (only parsing).   
Notation a__start_c_2 := (0x3bee0)%Z (only parsing).   
Notation a__start_c_3 := (0x3bee8)%Z (only parsing).   
Notation a_adler32_combine_1 := (0x117f8)%Z (only parsing).   
Notation a_adler32_z_1 := (0x117f8)%Z (only parsing).   
Notation a_alloc_slot_1 := (0x3bf48)%Z (only parsing).   
Notation a_alloc_slot_2 := (0x14fb4)%Z (only parsing).   
Notation a_build_mode_1 := (0x117f0)%Z (only parsing).   
Notation a_build_mode_2 := (0x11850)%Z (only parsing).   
Notation a_compress2_z_1 := (0x10b3d)%Z (only parsing).   
Notation a_deflate_1 := (0x11878)%Z (only parsing).   
Notation a_deflate_2 := (0x3bf18)%Z (only parsing).   
Notation a_deflateBound_z_1 := (0x11878)%Z (only parsing).   
Notation a_deflateCopy_1 := (0x11878)%Z (only parsing).   
Notation a_deflateEnd_1 := (0x11878)%Z (only parsing).   
Notation a_deflateGetDictionary_1 := (0x11878)%Z (only parsing).   
Notation a_deflateInit2__1 := (0x3bf18)%Z (only parsing).   
Notation a_deflateParams_1 := (0x11878)%Z (only parsing).   
Notation a_deflatePending_1 := (0x11878)%Z (only parsing).   
Notation a_deflatePrime_1 := (0x11878)%Z (only parsing).   
Notation a_deflateResetKeep_1 := (0x11878)%Z (only parsing).   
Notation a_deflateSetDictionary_1 := (0x11878)%Z (only parsing).   
Notation a_deflateSetHeader_1 := (0x11878)%Z (only parsing).   
Notation a_deflateTune_1 := (0x11878)%Z (only parsing).   
Notation a_dsl_op_name_1 := (0x11a7c)%Z (only parsing).   
Notation a_dsl_op_name_2 := (0x10586)%Z (only parsing).   
Notation a_dsl_report_1 := (0x11868)%Z (only parsing).   
Notation a_dsl_report_2 := (0x10bef)%Z (only parsing).   
Notation a_dsl_serialize_1 := (0x119c4)%Z (only parsing).   
Notation a_dsl_step_1 := (0x11298)%Z (only parsing).   
Notation a_dsl_step_2 := (0x118a4)%Z (only parsing).   
Notation a_dsl_step_3 := (0x1121e)%Z (only parsing).   
Notation a_dsl_step_4 := (0x10d6c)%Z (only parsing).   
Notation a_dsl_step_5 := (0x11840)%Z (only parsing).   
Notation a_dsl_step_6 := (0x11990)%Z (only parsing).   
Notation a_dsl_step_7 := (0x103e7)%Z (only parsing).   
Notation a_dsl_step_8 := (0x10bd7)%Z (only parsing).   
Notation a_dsl_step_9 := (0x10a9d)%Z (only parsing).   
Notation a_dsl_step_10 := (0x111ee)%Z (only parsing).   
Notation a_dsl_step_11 := (0x1171a)%Z (only parsing).   
Notation a_dsl_step_12 := (0x1041a)%Z (only parsing).   
Notation a_dsl_step_13 := (0x10f7a)%Z (only parsing).   
Notation a_dsl_step_14 := (0x11800)%Z (only parsing).   
Notation a_dsl_step_15 := (0x11432)%Z (only parsing).   
Notation a_dsl_step_16 := (0x111c6)%Z (only parsing).   
Notation a_dsl_step_17 := (0x10a75)%Z (only parsing).   
Notation a_dsl_step_18 := (0x119a4)%Z (only parsing).   
Notation a_dsl_step_19 := (0x111eb)%Z (only parsing).   
Notation a_dsl_step_20 := (0x10f36)%Z (only parsing).   
Notation a_dsl_step_21 := (0x10c68)%Z (only parsing).   
Notation a_dsl_step_22 := (0x10f07)%Z (only parsing).   
Notation a_dsl_step_23 := (0x10693)%Z (only parsing).   
Notation a_dsl_step_24 := (0x105df)%Z (only parsing).   
Notation a_dsl_step_25 := (0x10b41)%Z (only parsing).   
Notation a_dsl_step_26 := (0x10cf9)%Z (only parsing).   
Notation a_dsl_step_27 := (0x10b3d)%Z (only parsing).   
Notation a_dsl_step_28 := (0x1072a)%Z (only parsing).   
Notation a_dsl_step_29 := (0x10ce1)%Z (only parsing).   
Notation a_dsl_step_30 := (0x1123b)%Z (only parsing).   
Notation a_dsl_step_31 := (0x11450)%Z (only parsing).   
Notation a_dsl_step_32 := (0x10862)%Z (only parsing).   
Notation a_dsl_step_33 := (0x1157a)%Z (only parsing).   
Notation a_dsl_step_34 := (0x115b1)%Z (only parsing).   
Notation a_dsl_step_35 := (0x109d9)%Z (only parsing).   
Notation a_dsl_step_36 := (0x1165e)%Z (only parsing).   
Notation a_dsl_step_37 := (0x1149f)%Z (only parsing).   
Notation a_dsl_step_38 := (0x105ba)%Z (only parsing).   
Notation a_dsl_step_39 := (0x112e6)%Z (only parsing).   
Notation a_dsl_step_40 := (0x116b1)%Z (only parsing).   
Notation a_dsl_step_41 := (0x107bb)%Z (only parsing).   
Notation a_dsl_step_42 := (0x1069d)%Z (only parsing).   
Notation a_dsl_step_43 := (0x10802)%Z (only parsing).   
Notation a_dsl_step_44 := (0x10a28)%Z (only parsing).   
Notation a_dsl_step_45 := (0x11808)%Z (only parsing).   
Notation a_dsl_step_46 := (0x10484)%Z (only parsing).   
Notation a_dsl_step_47 := (0x1087a)%Z (only parsing).   
Notation a_dsl_step_48 := (0x1131d)%Z (only parsing).   
Notation a_dsl_step_49 := (0x103a3)%Z (only parsing).   
Notation a_dsl_step_50 := (0x10bde)%Z (only parsing).   
Notation a_dsl_step_51 := (0x10d2b)%Z (only parsing).   
Notation a_dsl_step_52 := (0x106bb)%Z (only parsing).   
Notation a_dsl_step_53 := (0x1096b)%Z (only parsing).   
Notation a_dsl_step_54 := (0x107f9)%Z (only parsing).   
Notation a_dsl_step_55 := (0x10e8e)%Z (only parsing).   
Notation a_dsl_step_56 := (0x1135f)%Z (only parsing).   
Notation a_dsl_step_57 := (0x10539)%Z (only parsing).   
Notation a_dsl_step_58 := (0x11672)%Z (only parsing).   
Notation a_dsl_step_59 := (0x1152f)%Z (only parsing).   
Notation a_dsl_step_60 := (0x11262)%Z (only parsing).   
Notation a_dsl_step_61 := (0x1151e)%Z (only parsing).   
Notation a_dsl_step_62 := (0x10abd)%Z (only parsing).   
Notation a_dsl_step_63 := (0x104ac)%Z (only parsing).   
Notation a_dsl_step_64 := (0x10c30)%Z (only parsing).   
Notation a_dsl_step_65 := (0x105ef)%Z (only parsing).   
Notation a_dsl_step_66 := (0x111a5)%Z (only parsing).   
Notation a_dsl_step_67 := (0x11077)%Z (only parsing).   
Notation a_dsl_step_68 := (0x11046)%Z (only parsing).   
Notation a_dsl_step_69 := (0x1089e)%Z (only parsing).   
Notation a_dsl_step_70 := (0x11131)%Z (only parsing).   
Notation a_dsl_step_71 := (0x10385)%Z (only parsing).   
Notation a_dsl_step_72 := (0x11868)%Z (only parsing).   
Notation a_dsl_step_73 := (0x10298)%Z (only parsing).   
Notation a_dsl_step_74 := (0x117a0)%Z (only parsing).   
Notation a_dsl_step_75 := (0x110d5)%Z (only parsing).   
Notation a_dsl_step_76 := (0x1093b)%Z (only parsing).   
Notation a_dsl_step_77 := (0x103c3)%Z (only parsing).   
Notation a_dsl_step_78 := (0x10d00)%Z (only parsing).   
Notation a_dsl_step_79 := (0x110ea)%Z (only parsing).   
Notation a_dsl_step_80 := (0x10c34)%Z (only parsing).   
Notation a_dsl_step_81 := (0x109fd)%Z (only parsing).   
Notation a_dsl_step_82 := (0x10b72)%Z (only parsing).   
Notation a_dsl_step_83 := (0x11242)%Z (only parsing).   
Notation a_dsl_step_84 := (0x110e7)%Z (only parsing).   
Notation a_dsl_step_85 := (0x106d8)%Z (only parsing).   
Notation a_dsl_step_86 := (0x10cfd)%Z (only parsing).   
Notation a_dsl_step_87 := (0x10567)%Z (only parsing).   
Notation a_dsl_step_88 := (0x11324)%Z (only parsing).   
Notation a_dsl_step_89 := (0x1040d)%Z (only parsing).   
Notation a_dsl_step_90 := (0x10eb6)%Z (only parsing).   
Notation a_dsl_step_91 := (0x10745)%Z (only parsing).   
Notation a_dsl_step_92 := (0x10ebb)%Z (only parsing).   
Notation a_dsl_step_93 := (0x1144b)%Z (only parsing).   
Notation a_dsl_step_94 := (0x10699)%Z (only parsing).   
Notation a_dsl_step_95 := (0x10b9d)%Z (only parsing).   
Notation a_dsl_take_1 := (0x107ba)%Z (only parsing).   
Notation a_dsl_vnote_v_1 := (0x3bf10)%Z (only parsing).   
Notation a_fmt_fp_1 := (0x3bf48)%Z (only parsing).   
Notation a_fmt_fp_2 := (0x10700)%Z (only parsing).   
Notation a_fmt_fp_3 := (0x117e8)%Z (only parsing).   
Notation a_fmt_fp_4 := (0x10c30)%Z (only parsing).   
Notation a_fmt_fp_5 := (0x11576)%Z (only parsing).   
Notation a_fmt_fp_6 := (0x10ff6)%Z (only parsing).   
Notation a_fmt_fp_7 := (0x1151a)%Z (only parsing).   
Notation a_fmt_fp_8 := (0x11860)%Z (only parsing).   
Notation a_fmt_fp_9 := (0x11830)%Z (only parsing).   
Notation a_fmt_fp_10 := (0x11818)%Z (only parsing).   
Notation a_fmt_fp_11 := (0x11858)%Z (only parsing).   
Notation a_fmt_fp_12 := (0x1085b)%Z (only parsing).   
Notation a_fprintf_1 := (0x3bf48)%Z (only parsing).   
Notation a_frexpl_1 := (0x11880)%Z (only parsing).   
Notation a_gz_comp_1 := (0x10d45)%Z (only parsing).   
Notation a_gz_decomp_1 := (0x10812)%Z (only parsing).   
Notation a_gz_decomp_2 := (0x115ba)%Z (only parsing).   
Notation a_gz_decomp_3 := (0x11110)%Z (only parsing).   
Notation a_gz_decomp_4 := (0x104cc)%Z (only parsing).   
Notation a_gz_error_1 := (0x11498)%Z (only parsing).   
Notation a_gz_error_2 := (0x115c8)%Z (only parsing).   
Notation a_gz_fetch_1 := (0x10304)%Z (only parsing).   
Notation a_gz_init_1 := (0x115ba)%Z (only parsing).   
Notation a_gz_init_2 := (0x10b3d)%Z (only parsing).   
Notation a_gz_look_1 := (0x10b3d)%Z (only parsing).   
Notation a_gz_look_2 := (0x115ba)%Z (only parsing).   
Notation a_gz_open_1 := (0x12fc0)%Z (only parsing).   
Notation a_gz_open_2 := (0x10cfd)%Z (only parsing).   
Notation a_gz_read_1 := (0x104cc)%Z (only parsing).   
Notation a_gz_skip_1 := (0x104cc)%Z (only parsing).   
Notation a_gzdopen_1 := (0x10788)%Z (only parsing).   
Notation a_gzerror_1 := (0x115ba)%Z (only parsing).   
Notation a_gzerror_2 := (0x107ba)%Z (only parsing).   
Notation a_gzfread_1 := (0x10fb6)%Z (only parsing).   
Notation a_gzfwrite_1 := (0x10fb6)%Z (only parsing).   
Notation a_gzputs_1 := (0x10839)%Z (only parsing).   
Notation a_gzread_1 := (0x114e5)%Z (only parsing).   
Notation a_gzungetc_1 := (0x10fd7)%Z (only parsing).   
Notation a_gzvprintf_1 := (0x11547)%Z (only parsing).   
Notation a_gzwrite_1 := (0x1099b)%Z (only parsing).   
Notation a_inflate_1 := (0x130f8)%Z (only parsing).   
Notation a_inflate_2 := (0x109c0)%Z (only parsing).   
Notation a_inflate_3 := (0x117b8)%Z (only parsing).   
Notation a_inflate_4 := (0x108cc)%Z (only parsing).   
Notation a_inflate_5 := (0x106e3)%Z (only parsing).   
Notation a_inflate_6 := (0x115cb)%Z (only parsing).   
Notation a_inflate_7 := (0x10d86)%Z (only parsing).   
Notation a_inflate_8 := (0x1109c)%Z (only parsing).   
Notation a_inflate_9 := (0x113da)%Z (only parsing).   
Notation a_inflate_10 := (0x11810)%Z (only parsing).   
Notation a_inflate_11 := (0x113c3)%Z (only parsing).   
Notation a_inflate_12 := (0x11504)%Z (only parsing).   
Notation a_inflate_13 := (0x11162)%Z (only parsing).   
Notation a_inflate_14 := (0x115e6)%Z (only parsing).   
Notation a_inflate_15 := (0x11774)%Z (only parsing).   
Notation a_inflate_16 := (0x104fd)%Z (only parsing).   
Notation a_inflate_17 := (0x10790)%Z (only parsing).   
Notation a_inflate_18 := (0x11327)%Z (only parsing).   
Notation a_inflate_19 := (0x1114e)%Z (only parsing).   
Notation a_inflate_20 := (0x104e3)%Z (only parsing).   
Notation a_inflateBack_1 := (0x1319c)%Z (only parsing).   
Notation a_inflateBack_2 := (0x117b8)%Z (only parsing).   
Notation a_inflateBack_3 := (0x106e3)%Z (only parsing).   
Notation a_inflateBack_4 := (0x10d86)%Z (only parsing).   
Notation a_inflateBack_5 := (0x1109c)%Z (only parsing).   
Notation a_inflateBack_6 := (0x108cc)%Z (only parsing).   
Notation a_inflateBack_7 := (0x113da)%Z (only parsing).   
Notation a_inflateBack_8 := (0x11504)%Z (only parsing).   
Notation a_inflateBack_9 := (0x11327)%Z (only parsing).   
Notation a_inflateBack_10 := (0x104fd)%Z (only parsing).   
Notation a_inflateBack_11 := (0x10790)%Z (only parsing).   
Notation a_inflateBack_12 := (0x104e3)%Z (only parsing).   
Notation a_inflate_fast_1 := (0x11327)%Z (only parsing).   
Notation a_inflate_fast_2 := (0x10790)%Z (only parsing).   
Notation a_inflate_fast_3 := (0x104fd)%Z (only parsing).   
Notation a_main_1 := (0x3bf08)%Z (only parsing).   
Notation a_main_2 := (0x108e8)%Z (only parsing).   
Notation a_main_3 := (0x115fb)%Z (only parsing).   
Notation a_main_4 := (0x108f9)%Z (only parsing).   
Notation a_main_5 := (0x11414)%Z (only parsing).   
Notation a_main_6 := (0x10ffa)%Z (only parsing).   
Notation a_main_7 := (0x107a6)%Z (only parsing).   
Notation a_main_8 := (0x113ff)%Z (only parsing).   
Notation a_memchr_1 := (0x11838)%Z (only parsing).   
Notation a_memchr_2 := (0x11820)%Z (only parsing).   
Notation a_nontrivial_free_1 := (0x3bf48)%Z (only parsing).   
Notation a_note_counters_1 := (0x1173f)%Z (only parsing).   
Notation a_note_msg_1 := (0x10d2b)%Z (only parsing).   
Notation a_note_msg_2 := (0x10cb3)%Z (only parsing).   
Notation a_open_1 := (0x3bf48)%Z (only parsing).   
Notation a_pad_1 := (0x3bf48)%Z (only parsing).   
Notation a_pop_arg_1 := (0x15154)%Z (only parsing).   
Notation a_printf_core_1 := (0x3bf48)%Z (only parsing).   
Notation a_printf_core_2 := (0x15054)%Z (only parsing).   
Notation a_printf_core_3 := (0x10312)%Z (only parsing).   
Notation a_printf_core_4 := (0x117db)%Z (only parsing).   
Notation a_printf_core_5 := (0x15134)%Z (only parsing).   
Notation a_report_ihdr_1 := (0x102c9)%Z (only parsing).   
Notation a_report_ihdr_2 := (0x1135b)%Z (only parsing).   
Notation a_report_ihdr_3 := (0x11768)%Z (only parsing).   
Notation a_report_ihdr_4 := (0x10aec)%Z (only parsing).   
Notation a_report_ihdr_5 := (0x10990)%Z (only parsing).   
Notation a_scalbn_1 := (0x11848)%Z (only parsing).   
Notation a_scalbn_2 := (0x11870)%Z (only parsing).   
Notation a_snprintf_1 := (0x3bf48)%Z (only parsing).   
Notation a_strlen_1 := (0x11838)%Z (only parsing).   
Notation a_strlen_2 := (0x11820)%Z (only parsing).   
Notation a_target_run_1 := (0x11828)%Z (only parsing).   
Notation a_target_run_2 := (0x11868)%Z (only parsing).   
Notation a_target_run_3 := (0x3bf10)%Z (only parsing).   
Notation a_target_run_4 := (0x116ba)%Z (only parsing).   
Notation a_target_run_5 := (0x11179)%Z (only parsing).   
Notation a_target_run_6 := (0x116d3)%Z (only parsing).   
Notation a_target_run_7 := (0x1059e)%Z (only parsing).   
Notation a_target_run_8 := (0x1142b)%Z (only parsing).   
Notation a_target_run_9 := (0x107ba)%Z (only parsing).   
Notation a_target_run_10 := (0x1066b)%Z (only parsing).   
Notation a_target_run_11 := (0x11888)%Z (only parsing).   
Notation a_target_run_12 := (0x1161b)%Z (only parsing).   
Notation a_target_run_13 := (0x1063a)%Z (only parsing).   
Notation a_target_run_14 := (0x110af)%Z (only parsing).   
Notation a_target_run_15 := (0x11343)%Z (only parsing).   
Notation a_target_run_16 := (0x10468)%Z (only parsing).   
Notation a_target_run_17 := (0x10b04)%Z (only parsing).   
Notation a_target_run_18 := (0x10713)%Z (only parsing).   
Notation a_target_run_19 := (0x10652)%Z (only parsing).   
Notation a_target_run_20 := (0x10e0f)%Z (only parsing).   
Notation a_target_run_21 := (0x10446)%Z (only parsing).   
Notation a_target_run_22 := (0x10b1d)%Z (only parsing).   
Notation a_target_run_23 := (0x1085d)%Z (only parsing).   
Notation a_target_run_24 := (0x10cbf)%Z (only parsing).   
Notation a_target_run_25 := (0x11186)%Z (only parsing).   
Notation a_target_run_26 := (0x110d0)%Z (only parsing).   
Notation a_target_run_27 := (0x1101b)%Z (only parsing).   
Notation a_target_run_28 := (0x10e61)%Z (only parsing).   
Notation a_target_run_29 := (0x10919)%Z (only parsing).   
Notation a_target_run_30 := (0x1061b)%Z (only parsing).   
Notation a_target_run_31 := (0x1031c)%Z (only parsing).   
Notation a_target_run_32 := (0x11635)%Z (only parsing).   
Notation a_target_run_33 := (0x10c09)%Z (only parsing).   
Notation a_target_run_34 := (0x1051b)%Z (only parsing).   
Notation a_target_run_35 := (0x10e2f)%Z (only parsing).   
Notation a_target_run_36 := (0x10343)%Z (only parsing).   
Notation a_target_run_37 := (0x10edf)%Z (only parsing).   
Notation a_target_run_38 := (0x10dba)%Z (only parsing).   
Notation a_target_run_39 := (0x11793)%Z (only parsing).   
Notation a_tramp_sys_close_1 := (0x11800)%Z (only parsing).   
Notation a_tramp_sys_read_1 := (0x145bc)%Z (only parsing).   
Notation a_tramp_sys_write_1 := (0x145d0)%Z (only parsing).   
Notation a_tramp_sysm_file_digest_1 := (0x11868)%Z (only parsing).   
Notation a_uncompress2_z_1 := (0x10b3d)%Z (only parsing).   
Notation a_vfprintf_1 := (0x3bf48)%Z (only parsing).   
Notation a_vsnprintf_1 := (0x3bf48)%Z (only parsing).   
Notation a_want_def_1 := (0x11800)%Z (only parsing).   
Notation a_want_def_2 := (0x10b3d)%Z (only parsing).   
Notation a_want_def_3 := (0x1075f)%Z (only parsing).   
Notation a_want_inf_1 := (0x10b3d)%Z (only parsing).   
Notation a_want_inf_2 := (0x10588)%Z (only parsing).   
Notation a_zlibVersion_1 := (0x10b3d)%Z (only parsing).   

 
Notation p___do_fini__10 := (0x3cbc0)%Z (only parsing).
Notation p___do_fini__2c := (0x3cbdc)%Z (only parsing).
Notation p___do_fini__3c := (0x3bbec)%Z (only parsing).
Notation p___do_fini__4c := (0x3cbfc)%Z (only parsing).
Notation p___do_fini__60 := (0x3bc10)%Z (only parsing).
Notation p___do_fini__70 := (0x15c20)%Z (only parsing).
Notation p___do_init__10 := (0x3cb4c)%Z (only parsing).
Notation p___do_init__2c := (0x3cb68)%Z (only parsing).
Notation p___do_init__3c := (0x3bb78)%Z (only parsing).
Notation p___do_init__4c := (0x15b88)%Z (only parsing).
Notation p___do_init__54 := (0x3cb90)%Z (only parsing).
Notation p___fe_getround__14 := (0x1547c)%Z (only parsing).
Notation p___init_libc__2c := (0x3bd00)%Z (only parsing).
Notation p___init_libc__44 := (0x199d18)%Z (only parsing).
Notation p___init_libc__94 := (0x199d68)%Z (only parsing).
Notation p___init_libc__a0 := (0x199d74)%Z (only parsing).
Notation p___init_libc__ac := (0x199d80)%Z (only parsing).
Notation p___init_libc__c8 := (0x10d9c)%Z (only parsing).
Notation p___init_libc__d0 := (0x3bda4)%Z (only parsing).
Notation p___init_libc__d8 := (0x3bdac)%Z (only parsing).
Notation p___init_libc__188 := (0x11e5c)%Z (only parsing).
Notation p___init_libc__1b8 := (0x11e8c)%Z (only parsing).
Notation p___init_libc__1e8 := (0x11ebc)%Z (only parsing).
Notation p___init_ssp__10 := (0x3c4c0)%Z (only parsing).
Notation p___init_ssp__24 := (0x3c4d4)%Z (only parsing).
Notation p___init_ssp__3c := (0x3c4ec)%Z (only parsing).
Notation p___init_tls__24 := (0x19a018)%Z (only parsing).
Notation p___init_tls__2c := (0x19a020)%Z (only parsing).
Notation p___init_tls__40 := (0x3d034)%Z (only parsing).
Notation p___init_tls__50 := (0x3c044)%Z (only parsing).
Notation p___init_tls__170 := (0x14164)%Z (only parsing).
Notation p___init_tls__1a0 := (0x17a194)%Z (only parsing).
Notation p___init_tls__248 := (0x19a23c)%Z (only parsing).
Notation p___init_tls__270 := (0x19a264)%Z (only parsing).
Notation p___libc_exit_fini__10 := (0x3c300)%Z (only parsing).
Notation p___libc_exit_fini__14 := (0x3c304)%Z (only parsing).
Notation p___libc_free__54 := (0x155b4)%Z (only parsing).
Notation p___libc_free__100 := (0x199660)%Z (only parsing).
Notation p___libc_free__154 := (0x1996b4)%Z (only parsing).
Notation p___libc_free__17c := (0x1996dc)%Z (only parsing).
Notation p___libc_malloc_impl__68 := (0x199f54)%Z (only parsing).
Notation p___libc_malloc_impl__a0 := (0x199f8c)%Z (only parsing).
Notation p___libc_malloc_impl__ac := (0x199f98)%Z (only parsing).
Notation p___libc_malloc_impl__e4 := (0x14fd0)%Z (only parsing).
Notation p___libc_malloc_impl__154 := (0x15040)%Z (only parsing).
Notation p___libc_malloc_impl__1f4 := (0x19a0e0)%Z (only parsing).
Notation p___libc_malloc_impl__200 := (0x19a0ec)%Z (only parsing).
Notation p___libc_malloc_impl__24c := (0x19a138)%Z (only parsing).
Notation p___libc_malloc_impl__360 := (0x19a24c)%Z (only parsing).
Notation p___libc_start_init__14 := (0x3bf14)%Z (only parsing).
Notation p___libc_start_init__18 := (0x3bf18)%Z (only parsing).
Notation p___libc_start_main__34 := (0x32f80)%Z (only parsing).
Notation p___lock__0 := (0x199990)%Z (only parsing).
Notation p___malloc_alloc_meta__1c := (0x3bc30)%Z (only parsing).
Notation p___malloc_alloc_meta__28 := (0x199c3c)%Z (only parsing).
Notation p___malloc_alloc_meta__38 := (0x199c4c)%Z (only parsing).
Notation p___mprotect__8 := (0x199d48)%Z (only parsing).
Notation p___ofl_lock__c := (0x19a384)%Z (only parsing).
Notation p___stdio_exit__18 := (0x19a090)%Z (only parsing).
Notation p___stdio_exit__74 := (0x3d0ec)%Z (only parsing).
Notation p___stdio_exit__d0 := (0x3d148)%Z (only parsing).
Notation p___stdio_exit_needed__18 := (0x19a090)%Z (only parsing).
Notation p___stdio_exit_needed__74 := (0x3d0ec)%Z (only parsing).
Notation p___stdio_exit_needed__d0 := (0x3d148)%Z (only parsing).
Notation p___stdio_write__2c := (0x3c464)%Z (only parsing).
Notation p___stdout_write__c := (0x3c5dc)%Z (only parsing).
Notation p___stdout_write__20 := (0x355f0)%Z (only parsing).
Notation p__start__0 := (0x10af4)%Z (only parsing).
Notation p__start__c := (0xfffffffffffffb00)%Z (only parsing).
Notation p__start_c__4 := (0x3bb14)%Z (only parsing).
Notation p__start_c__8 := (0x3bb18)%Z (only parsing).
Notation p__start_c__c := (0x3bb1c)%Z (only parsing).
Notation p__tr_align__fc := (0x13b44)%Z (only parsing).
Notation p__tr_flush_block__564 := (0x1417c)%Z (only parsing).
Notation p__tr_flush_block__568 := (0x14180)%Z (only parsing).
Notation p__tr_flush_block__8bc := (0x144d4)%Z (only parsing).
Notation p__tr_init__18 := (0x3c310)%Z (only parsing).
Notation p__tr_init__1c := (0x3c314)%Z (only parsing).
Notation p__tr_init__20 := (0x3c318)%Z (only parsing).
Notation p_adler32_combine__4 := (0x11cdc)%Z (only parsing).
Notation p_adler32_z__f0 := (0x1188c)%Z (only parsing).
Notation p_adler32_z__190 := (0x1192c)%Z (only parsing).
Notation p_adler32_z__4a0 := (0x11c3c)%Z (only parsing).
Notation p_alloc_slot__38 := (0x3c294)%Z (only parsing).
Notation p_alloc_slot__48 := (0x19a2a4)%Z (only parsing).
Notation p_alloc_slot__1c8 := (0x15424)%Z (only parsing).
Notation p_alloc_slot__1e4 := (0x15440)%Z (only parsing).
Notation p_alloc_slot__208 := (0x199464)%Z (only parsing).
Notation p_alloc_slot__220 := (0x1547c)%Z (only parsing).
Notation p_alloc_slot__250 := (0x154ac)%Z (only parsing).
Notation p_alloc_slot__368 := (0x155c4)%Z (only parsing).
Notation p_alloc_slot__4dc := (0x15738)%Z (only parsing).
Notation p_build_mode__44 := (0x11558)%Z (only parsing).
Notation p_build_mode__68 := (0x1157c)%Z (only parsing).
Notation p_build_mode__98 := (0x115ac)%Z (only parsing).
Notation p_build_mode__cc := (0x115e0)%Z (only parsing).
Notation p_compress2_z__64 := (0x10e44)%Z (only parsing).
Notation p_compress_block__60 := (0x14250)%Z (only parsing).
Notation p_compress_block__328 := (0x14518)%Z (only parsing).
Notation p_compress_block__344 := (0x14534)%Z (only parsing).
Notation p_compress_block__470 := (0x13660)%Z (only parsing).
Notation p_compress_block__5b4 := (0x147a4)%Z (only parsing).
Notation p_compress_block__5cc := (0x147bc)%Z (only parsing).
Notation p_crc32_combine__30 := (0x128ec)%Z (only parsing).
Notation p_crc32_combine_gen__14 := (0x1279c)%Z (only parsing).
Notation p_crc32_z__44 := (0x12044)%Z (only parsing).
Notation p_crc32_z__110 := (0x12110)%Z (only parsing).
Notation p_deflate__70 := (0x12060)%Z (only parsing).
Notation p_deflate__b8 := (0x3c0a8)%Z (only parsing).
Notation p_deflate__128 := (0x3c118)%Z (only parsing).
Notation p_deflate__168 := (0x3c158)%Z (only parsing).
Notation p_deflate__528 := (0x3c518)%Z (only parsing).
Notation p_deflate__ea4 := (0x3be94)%Z (only parsing).
Notation p_deflateBound_z__b0 := (0x11430)%Z (only parsing).
Notation p_deflateCopy__a0 := (0x118e8)%Z (only parsing).
Notation p_deflateEnd__70 := (0x11da0)%Z (only parsing).
Notation p_deflateGetDictionary__70 := (0x117c8)%Z (only parsing).
Notation p_deflateInit2___98 := (0x31a78)%Z (only parsing).
Notation p_deflateInit2___b0 := (0x31a90)%Z (only parsing).
Notation p_deflateInit2___2f4 := (0x3bcd4)%Z (only parsing).
Notation p_deflateParams__90 := (0x11e18)%Z (only parsing).
Notation p_deflateParams__d0 := (0x3be58)%Z (only parsing).
Notation p_deflatePending__50 := (0x11b20)%Z (only parsing).
Notation p_deflatePrime__80 := (0x11c1c)%Z (only parsing).
Notation p_deflateReset__d0 := (0x3bf6c)%Z (only parsing).
Notation p_deflateResetKeep__5c := (0x11910)%Z (only parsing).
Notation p_deflateSetDictionary__a0 := (0x11080)%Z (only parsing).
Notation p_deflateSetHeader__50 := (0x11a8c)%Z (only parsing).
Notation p_deflateTune__50 := (0x1133c)%Z (only parsing).
Notation p_deflate_fast__22c := (0x13ec4)%Z (only parsing).
Notation p_deflate_fast__26c := (0x13f04)%Z (only parsing).
Notation p_deflate_rle__268 := (0x14488)%Z (only parsing).
Notation p_deflate_rle__2a4 := (0x134c4)%Z (only parsing).
Notation p_deflate_slow__2e4 := (0x13720)%Z (only parsing).
Notation p_deflate_slow__324 := (0x13760)%Z (only parsing).
Notation p_dsl_op_name__14 := (0x116b8)%Z (only parsing).
Notation p_dsl_op_name__2c := (0x106d0)%Z (only parsing).
Notation p_dsl_report__8 := (0x116e4)%Z (only parsing).
Notation p_dsl_report__60 := (0x1073c)%Z (only parsing).
Notation p_dsl_serialize__34 := (0x11ef0)%Z (only parsing).
Notation p_dsl_serialize__130 := (0x4cfec)%Z (only parsing).
Notation p_dsl_serialize__160 := (0x4d01c)%Z (only parsing).
Notation p_dsl_serialize__2a0 := (0x4d15c)%Z (only parsing).
Notation p_dsl_serialize__2d0 := (0x4d18c)%Z (only parsing).
Notation p_dsl_step__6c := (0x10bf8)%Z (only parsing).
Notation p_dsl_step__a4 := (0x11c30)%Z (only parsing).
Notation p_dsl_step__e4 := (0x10c70)%Z (only parsing).
Notation p_dsl_step__10c := (0x10c98)%Z (only parsing).
Notation p_dsl_step__158 := (0x11ce4)%Z (only parsing).
Notation p_dsl_step__1b4 := (0x11d40)%Z (only parsing).
Notation p_dsl_step__204 := (0x64d90)%Z (only parsing).
Notation p_dsl_step__240 := (0xfdcc)%Z (only parsing).
Notation p_dsl_step__270 := (0x10dfc)%Z (only parsing).
Notation p_dsl_step__2d8 := (0x11e64)%Z (only parsing).
Notation p_dsl_step__328 := (0x10eb4)%Z (only parsing).
Notation p_dsl_step__36c := (0x10ef8)%Z (only parsing).
Notation p_dsl_step__3e8 := (0x10f74)%Z (only parsing).
Notation p_dsl_step__43c := (0xffc8)%Z (only parsing).
Notation p_dsl_step__494 := (0x11020)%Z (only parsing).
Notation p_dsl_step__594 := (0x11120)%Z (only parsing).
Notation p_dsl_step__648 := (0x771d4)%Z (only parsing).
Notation p_dsl_step__684 := (0x11210)%Z (only parsing).
Notation p_dsl_step__6c0 := (0x6524c)%Z (only parsing).
Notation p_dsl_step__704 := (0x65290)%Z (only parsing).
Notation p_dsl_step__72c := (0x112b8)%Z (only parsing).
Notation p_dsl_step__850 := (0x103dc)%Z (only parsing).
Notation p_dsl_step__8f4 := (0x6d480)%Z (only parsing).
Notation p_dsl_step__964 := (0x114f0)%Z (only parsing).
Notation p_dsl_step__980 := (0x1150c)%Z (only parsing).
Notation p_dsl_step__9b0 := (0x1153c)%Z (only parsing).
Notation p_dsl_step__a68 := (0x115f4)%Z (only parsing).
Notation p_dsl_step__af8 := (0x10684)%Z (only parsing).
Notation p_dsl_step__b44 := (0x766d0)%Z (only parsing).
Notation p_dsl_step__c28 := (0x107b4)%Z (only parsing).
Notation p_dsl_step__c54 := (0x107e0)%Z (only parsing).
Notation p_dsl_step__d28 := (0x108b4)%Z (only parsing).
Notation p_dsl_step__e34 := (0x109c0)%Z (only parsing).
Notation p_dsl_step__e7c := (0x10a08)%Z (only parsing).
Notation p_dsl_step__ea0 := (0x76a2c)%Z (only parsing).
Notation p_dsl_step__ef0 := (0x1ea7c)%Z (only parsing).
Notation p_dsl_step__ef4 := (0x1ea80)%Z (only parsing).
Notation p_dsl_step__f1c := (0x10aa8)%Z (only parsing).
Notation p_dsl_step__f40 := (0x10acc)%Z (only parsing).
Notation p_dsl_step__f58 := (0x76ae4)%Z (only parsing).
Notation p_dsl_step__10b8 := (0x76c44)%Z (only parsing).
Notation p_dsl_step__10d8 := (0x10c64)%Z (only parsing).
Notation p_dsl_step__1100 := (0x10c8c)%Z (only parsing).
Notation p_dsl_step__111c := (0x76ca8)%Z (only parsing).
Notation p_dsl_step__1194 := (0x10d20)%Z (only parsing).
Notation p_dsl_step__11cc := (0x76d58)%Z (only parsing).
Notation p_dsl_step__11ec := (0x10d78)%Z (only parsing).
Notation p_dsl_step__1214 := (0x10da0)%Z (only parsing).
Notation p_dsl_step__12e4 := (0x76e70)%Z (only parsing).
Notation p_dsl_step__135c := (0x11ee8)%Z (only parsing).
Notation p_dsl_step__13c4 := (0x10f50)%Z (only parsing).
Notation p_dsl_step__13e8 := (0x10f74)%Z (only parsing).
Notation p_dsl_step__14c0 := (0x1104c)%Z (only parsing).
Notation p_dsl_step__1504 := (0x11090)%Z (only parsing).
Notation p_dsl_step__1580 := (0x1110c)%Z (only parsing).
Notation p_dsl_step__15ac := (0x77138)%Z (only parsing).
Notation p_dsl_step__15f8 := (0x10184)%Z (only parsing).
Notation p_dsl_step__16b4 := (0x77240)%Z (only parsing).
Notation p_dsl_step__174c := (0x112d8)%Z (only parsing).
Notation p_dsl_step__17c4 := (0x11350)%Z (only parsing).
Notation p_dsl_step__17e8 := (0x11374)%Z (only parsing).
Notation p_dsl_step__19e0 := (0x1056c)%Z (only parsing).
Notation p_dsl_step__1a10 := (0x5559c)%Z (only parsing).
Notation p_dsl_step__1a38 := (0x105c4)%Z (only parsing).
Notation p_dsl_step__1a4c := (0x105d8)%Z (only parsing).
Notation p_dsl_step__1ae0 := (0x1066c)%Z (only parsing).
Notation p_dsl_step__1b2c := (0x656b8)%Z (only parsing).
Notation p_dsl_step__1b50 := (0x116dc)%Z (only parsing).
Notation p_dsl_step__1b8c := (0x65718)%Z (only parsing).
Notation p_dsl_step__1bb8 := (0x76744)%Z (only parsing).
Notation p_dsl_step__1c0c := (0x10798)%Z (only parsing).
Notation p_dsl_step__1c74 := (0x65800)%Z (only parsing).
Notation p_dsl_step__1cac := (0x10838)%Z (only parsing).
Notation p_dsl_step__1ccc := (0x11858)%Z (only parsing).
Notation p_dsl_step__1cd0 := (0x6585c)%Z (only parsing).
Notation p_dsl_step__1cf0 := (0x6587c)%Z (only parsing).
Notation p_dsl_step__1d74 := (0x10900)%Z (only parsing).
Notation p_dsl_step__1dc0 := (0x1094c)%Z (only parsing).
Notation p_dsl_step__1de8 := (0x10974)%Z (only parsing).
Notation p_dsl_step__1e44 := (0x109d0)%Z (only parsing).
Notation p_dsl_step__1ea4 := (0x10a30)%Z (only parsing).
Notation p_dsl_step__1f38 := (0x10ac4)%Z (only parsing).
Notation p_dsl_step__2030 := (0x10bbc)%Z (only parsing).
Notation p_dsl_step__2050 := (0x76bdc)%Z (only parsing).
Notation p_dsl_step__224c := (0x10dd8)%Z (only parsing).
Notation p_dsl_step__2264 := (0xfdf0)%Z (only parsing).
Notation p_dsl_step__2284 := (0x11e10)%Z (only parsing).
Notation p_dsl_step__22cc := (0x10e58)%Z (only parsing).
Notation p_dsl_step__2314 := (0x10ea0)%Z (only parsing).
Notation p_dsl_step__2348 := (0x10ed4)%Z (only parsing).
Notation p_dsl_step__23ac := (0x10f38)%Z (only parsing).
Notation p_dsl_step__23fc := (0xff88)%Z (only parsing).
Notation p_dsl_step__2440 := (0x10fcc)%Z (only parsing).
Notation p_dsl_step__2448 := (0xffd4)%Z (only parsing).
Notation p_dsl_step__2494 := (0x11020)%Z (only parsing).
Notation p_dsl_step__24bc := (0x11048)%Z (only parsing).
Notation p_dsl_step__2578 := (0x11104)%Z (only parsing).
Notation p_dsl_step__25b4 := (0x55140)%Z (only parsing).
Notation p_dsl_step__26ac := (0x11238)%Z (only parsing).
Notation p_dsl_step__279c := (0x11328)%Z (only parsing).
Notation p_dsl_step__27e0 := (0x1036c)%Z (only parsing).
Notation p_dsl_step__280c := (0x11398)%Z (only parsing).
Notation p_dsl_step__2860 := (0x653ec)%Z (only parsing).
Notation p_dsl_step__2894 := (0x10420)%Z (only parsing).
Notation p_dsl_step__28e8 := (0x11474)%Z (only parsing).
Notation p_dsl_step__2924 := (0x104b0)%Z (only parsing).
Notation p_dsl_step__2944 := (0x104d0)%Z (only parsing).
Notation p_dsl_step__2960 := (0x104ec)%Z (only parsing).
Notation p_dsl_step__29c0 := (0x1154c)%Z (only parsing).
Notation p_dsl_step__2a0c := (0x10598)%Z (only parsing).
Notation p_dsl_step__2a3c := (0x105c8)%Z (only parsing).
Notation p_dsl_step__2b00 := (0x1168c)%Z (only parsing).
Notation p_dsl_step__2b2c := (0x106b8)%Z (only parsing).
Notation p_dsl_step__2b58 := (0x116e4)%Z (only parsing).
Notation p_dsl_step__2c34 := (0x107c0)%Z (only parsing).
Notation p_dsl_step__2c60 := (0x767ec)%Z (only parsing).
Notation p_dsl_step__2c90 := (0x5581c)%Z (only parsing).
Notation p_dsl_step__2cb8 := (0x10844)%Z (only parsing).
Notation p_dsl_step__2d2c := (0x108b8)%Z (only parsing).
Notation p_dsl_step__2d70 := (0x108fc)%Z (only parsing).
Notation p_dsl_step__2dd8 := (0x65964)%Z (only parsing).
Notation p_dsl_step__2e14 := (0x109a0)%Z (only parsing).
Notation p_dsl_step__2e44 := (0x119d0)%Z (only parsing).
Notation p_dsl_step__2e48 := (0x649d4)%Z (only parsing).
Notation p_dsl_step__2e80 := (0x1da0c)%Z (only parsing).
Notation p_dsl_step__2e84 := (0x1da10)%Z (only parsing).
Notation p_dsl_step__2eb0 := (0x10a3c)%Z (only parsing).
Notation p_dsl_step__2ee0 := (0x10a6c)%Z (only parsing).
Notation p_dsl_step__2f3c := (0x10ac8)%Z (only parsing).
Notation p_dsl_step__2f64 := (0x10af0)%Z (only parsing).
Notation p_dsl_step__2f74 := (0x10b00)%Z (only parsing).
Notation p_dsl_step__2f80 := (0x10b0c)%Z (only parsing).
Notation p_dsl_step__2f94 := (0x10b20)%Z (only parsing).
Notation p_dsl_step__2fb0 := (0x10b3c)%Z (only parsing).
Notation p_dsl_step__2fd4 := (0x10b60)%Z (only parsing).
Notation p_dsl_step__2fe8 := (0x10b74)%Z (only parsing).
Notation p_dsl_step__2fec := (0x6cb78)%Z (only parsing).
Notation p_dsl_step__3008 := (0x10b94)%Z (only parsing).
Notation p_dsl_step__3034 := (0x10bc0)%Z (only parsing).
Notation p_dsl_step__3080 := (0x11c0c)%Z (only parsing).
Notation p_dsl_step__308c := (0x10c18)%Z (only parsing).
Notation p_dsl_step__30a8 := (0x10c34)%Z (only parsing).
Notation p_dsl_step__30c4 := (0x10c50)%Z (only parsing).
Notation p_dsl_take__a4 := (0x10e58)%Z (only parsing).
Notation p_dsl_vnote_v__7c := (0x3c3a4)%Z (only parsing).
Notation p_enframe__28 := (0x14b28)%Z (only parsing).
Notation p_exit__18 := (0x19a354)%Z (only parsing).
Notation p_fa_zalloc_hook__18 := (0x4d710)%Z (only parsing).
Notation p_fmt_fp__5c := (0x3b8b4)%Z (only parsing).
Notation p_fmt_fp__c4 := (0x1091c)%Z (only parsing).
Notation p_fmt_fp__e0 := (0x10938)%Z (only parsing).
Notation p_fmt_fp__1b0 := (0x11a08)%Z (only parsing).
Notation p_fmt_fp__204 := (0x10a5c)%Z (only parsing).
Notation p_fmt_fp__208 := (0x11a60)%Z (only parsing).
Notation p_fmt_fp__2c4 := (0x10b1c)%Z (only parsing).
Notation p_fmt_fp__2c8 := (0x11b20)%Z (only parsing).
Notation p_fmt_fp__51c := (0x11d74)%Z (only parsing).
Notation p_fmt_fp__8c0 := (0x15118)%Z (only parsing).
Notation p_fmt_fp__b3c := (0x11394)%Z (only parsing).
Notation p_fmt_fp__d4c := (0x115a4)%Z (only parsing).
Notation p_fmt_fp__d58 := (0x115b0)%Z (only parsing).
Notation p_fmt_fp__1370 := (0x10bc8)%Z (only parsing).
Notation p_fmt_fp__1524 := (0x10d7c)%Z (only parsing).
Notation p_fprintf__14 := (0x3bde4)%Z (only parsing).
Notation p_frexpl__44 := (0x11290)%Z (only parsing).
Notation p_get_meta__90 := (0x1997bc)%Z (only parsing).
Notation p_get_meta__bc := (0x147e8)%Z (only parsing).
Notation p_gz_comp__30c := (0x11150)%Z (only parsing).
Notation p_gz_decomp__bc := (0x10ed8)%Z (only parsing).
Notation p_gz_decomp__ec := (0x10f08)%Z (only parsing).
Notation p_gz_decomp__108 := (0x10f24)%Z (only parsing).
Notation p_gz_decomp__12c := (0xff48)%Z (only parsing).
Notation p_gz_error__a8 := (0x11a70)%Z (only parsing).
Notation p_gz_error__ac := (0x11a74)%Z (only parsing).
Notation p_gz_fetch__110 := (0xfb20)%Z (only parsing).
Notation p_gz_init__60 := (0x11bc4)%Z (only parsing).
Notation p_gz_init__b0 := (0x10c14)%Z (only parsing).
Notation p_gz_init__e0 := (0x11c44)%Z (only parsing).
Notation p_gz_init__118 := (0x11c7c)%Z (only parsing).
Notation p_gz_look__110 := (0x10548)%Z (only parsing).
Notation p_gz_look__140 := (0x11578)%Z (only parsing).
Notation p_gz_look__158 := (0x11590)%Z (only parsing).
Notation p_gz_open__a4 := (0x13220)%Z (only parsing).
Notation p_gz_open__208 := (0x11384)%Z (only parsing).
Notation p_gz_read__210 := (0x1003c)%Z (only parsing).
Notation p_gz_skip__110 := (0x107c8)%Z (only parsing).
Notation p_gzdopen__2c := (0x105c8)%Z (only parsing).
Notation p_gzerror__48 := (0x11c4c)%Z (only parsing).
Notation p_gzerror__64 := (0x10c68)%Z (only parsing).
Notation p_gzfread__a4 := (0x110fc)%Z (only parsing).
Notation p_gzfwrite__6c := (0x11460)%Z (only parsing).
Notation p_gzputs__9c := (0x1084c)%Z (only parsing).
Notation p_gzread__f8 := (0x10de8)%Z (only parsing).
Notation p_gzungetc__d8 := (0x1131c)%Z (only parsing).
Notation p_gzvprintf__128 := (0x119ac)%Z (only parsing).
Notation p_gzvprintf__28c := (0x11b10)%Z (only parsing).
Notation p_gzwrite__70 := (0x11170)%Z (only parsing).
Notation p_inflate__14c := (0x12b2c)%Z (only parsing).
Notation p_inflate__7d4 := (0x111b4)%Z (only parsing).
Notation p_inflate__848 := (0x13228)%Z (only parsing).
Notation p_inflate__9b8 := (0x11398)%Z (only parsing).
Notation p_inflate__df0 := (0x107d0)%Z (only parsing).
Notation p_inflate__e14 := (0x107f4)%Z (only parsing).
Notation p_inflate__e20 := (0x11800)%Z (only parsing).
Notation p_inflate__e40 := (0x10820)%Z (only parsing).
Notation p_inflate__e88 := (0x11868)%Z (only parsing).
Notation p_inflate__101c := (0x119fc)%Z (only parsing).
Notation p_inflate__1070 := (0x11a50)%Z (only parsing).
Notation p_inflate__1098 := (0x11a78)%Z (only parsing).
Notation p_inflate__111c := (0x11afc)%Z (only parsing).
Notation p_inflate__16a8 := (0x11088)%Z (only parsing).
Notation p_inflate__16c8 := (0x110a8)%Z (only parsing).
Notation p_inflate__1a9c := (0x1147c)%Z (only parsing).
Notation p_inflate__2170 := (0x10b50)%Z (only parsing).
Notation p_inflate__21d4 := (0x10bb4)%Z (only parsing).
Notation p_inflate__22c8 := (0x10ca8)%Z (only parsing).
Notation p_inflate__2304 := (0x10ce4)%Z (only parsing).
Notation p_inflate__232c := (0x11d0c)%Z (only parsing).
Notation p_inflate__2354 := (0xfd34)%Z (only parsing).
Notation p_inflate__23d0 := (0xfdb0)%Z (only parsing).
Notation p_inflateBack__100 := (0x12fd4)%Z (only parsing).
Notation p_inflateBack__294 := (0x13168)%Z (only parsing).
Notation p_inflateBack__360 := (0x11234)%Z (only parsing).
Notation p_inflateBack__4f8 := (0x103cc)%Z (only parsing).
Notation p_inflateBack__504 := (0x113d8)%Z (only parsing).
Notation p_inflateBack__910 := (0x117e4)%Z (only parsing).
Notation p_inflateBack__980 := (0x10854)%Z (only parsing).
Notation p_inflateBack__98c := (0x11860)%Z (only parsing).
Notation p_inflateBack__9e4 := (0x118b8)%Z (only parsing).
Notation p_inflateBack__e34 := (0x10d08)%Z (only parsing).
Notation p_inflateBack__1034 := (0xff08)%Z (only parsing).
Notation p_inflateBack__1138 := (0x1000c)%Z (only parsing).
Notation p_inflateBack__1144 := (0x10018)%Z (only parsing).
Notation p_inflateBack__1150 := (0x10024)%Z (only parsing).
Notation p_inflateBackInit___60 := (0x31e14)%Z (only parsing).
Notation p_inflateBackInit___80 := (0x31e34)%Z (only parsing).
Notation p_inflateInit2___d8 := (0x31754)%Z (only parsing).
Notation p_inflateInit2___f4 := (0x31770)%Z (only parsing).
Notation p_inflateInit___ec := (0x3189c)%Z (only parsing).
Notation p_inflateInit___104 := (0x318b4)%Z (only parsing).
Notation p_inflate_fast__738 := (0x111dc)%Z (only parsing).
Notation p_inflate_fast__744 := (0x101e8)%Z (only parsing).
Notation p_inflate_fast__848 := (0x102ec)%Z (only parsing).
Notation p_inflate_fixed__c := (0x13a74)%Z (only parsing).
Notation p_inflate_fixed__14 := (0x13a7c)%Z (only parsing).
Notation p_inflate_table__418 := (0x13584)%Z (only parsing).
Notation p_inflate_table__41c := (0x13588)%Z (only parsing).
Notation p_inflate_table__434 := (0x135a0)%Z (only parsing).
Notation p_inflate_table__440 := (0x135ac)%Z (only parsing).
Notation p_keep_cap__48 := (0x55460)%Z (only parsing).
Notation p_libc_exit_fini__10 := (0x3c300)%Z (only parsing).
Notation p_libc_exit_fini__14 := (0x3c304)%Z (only parsing).
Notation p_libc_start_init__14 := (0x3bf14)%Z (only parsing).
Notation p_libc_start_init__18 := (0x3bf18)%Z (only parsing).
Notation p_main__60 := (0x3cca0)%Z (only parsing).
Notation p_main__198 := (0x3bdd8)%Z (only parsing).
Notation p_main__1a8 := (0x10de8)%Z (only parsing).
Notation p_main__1b8 := (0x3bdf8)%Z (only parsing).
Notation p_main__1c4 := (0x10e04)%Z (only parsing).
Notation p_main__1d4 := (0x3be14)%Z (only parsing).
Notation p_main__1e0 := (0x10e20)%Z (only parsing).
Notation p_main__22c := (0x3be6c)%Z (only parsing).
Notation p_main__238 := (0x10e78)%Z (only parsing).
Notation p_main__248 := (0x3be88)%Z (only parsing).
Notation p_main__254 := (0x10e94)%Z (only parsing).
Notation p_main__268 := (0x3bea8)%Z (only parsing).
Notation p_main__274 := (0x10eb4)%Z (only parsing).
Notation p_main__290 := (0x3bed0)%Z (only parsing).
Notation p_main__29c := (0x10edc)%Z (only parsing).
Notation p_main__2a8 := (0x3bee8)%Z (only parsing).
Notation p_main__2b4 := (0x10ef4)%Z (only parsing).
Notation p_memchr__58 := (0x111d0)%Z (only parsing).
Notation p_memchr__60 := (0x111d8)%Z (only parsing).
Notation p_mprotect__8 := (0x199d48)%Z (only parsing).
Notation p_new_stream__1c := (0x769f8)%Z (only parsing).
Notation p_new_stream__20 := (0x1e9fc)%Z (only parsing).
Notation p_new_stream__28 := (0x1ea04)%Z (only parsing).
Notation p_nontrivial_free__18 := (0x3b854)%Z (only parsing).
Notation p_nontrivial_free__68 := (0x1998a4)%Z (only parsing).
Notation p_nontrivial_free__7c := (0x148b8)%Z (only parsing).
Notation p_nontrivial_free__174 := (0x1999b0)%Z (only parsing).
Notation p_note_counters__18 := (0x11f1c)%Z (only parsing).
Notation p_note_msg__2c := (0x10a64)%Z (only parsing).
Notation p_note_msg__58 := (0x10a90)%Z (only parsing).
Notation p_open__20 := (0x3c3ec)%Z (only parsing).
Notation p_open_check__24 := (0x178d4c)%Z (only parsing).
Notation p_open_commit__10 := (0x178dd0)%Z (only parsing).
Notation p_open_commit__50 := (0x77e10)%Z (only parsing).
Notation p_pad__1c := (0x3b7a0)%Z (only parsing).
Notation p_pop_arg__10 := (0x15660)%Z (only parsing).
Notation p_printf_core__58 := (0x3b878)%Z (only parsing).
Notation p_printf_core__464 := (0x14c84)%Z (only parsing).
Notation p_printf_core__530 := (0x14d50)%Z (only parsing).
Notation p_printf_core__5a0 := (0xfdc0)%Z (only parsing).
Notation p_printf_core__5cc := (0xfdec)%Z (only parsing).
Notation p_printf_core__5e8 := (0x11e08)%Z (only parsing).
Notation p_printf_core__62c := (0xfe4c)%Z (only parsing).
Notation p_printf_core__670 := (0xfe90)%Z (only parsing).
Notation p_printf_core__6a8 := (0x14ec8)%Z (only parsing).
Notation p_printf_core__6d8 := (0xfef8)%Z (only parsing).
Notation p_printf_core__714 := (0xff34)%Z (only parsing).
Notation p_printf_core__74c := (0xff6c)%Z (only parsing).
Notation p_printf_core__764 := (0x14f84)%Z (only parsing).
Notation p_printf_core__854 := (0x10074)%Z (only parsing).
Notation p_printf_core__87c := (0x1009c)%Z (only parsing).
Notation p_report_ihdr__10 := (0x770a0)%Z (only parsing).
Notation p_report_ihdr__48 := (0x100d8)%Z (only parsing).
Notation p_report_ihdr__4c := (0x110dc)%Z (only parsing).
Notation p_report_ihdr__74 := (0x11104)%Z (only parsing).
Notation p_report_ihdr__94 := (0x11124)%Z (only parsing).
Notation p_report_ihdr__b4 := (0x11144)%Z (only parsing).
Notation p_scalbn__8 := (0x11bfc)%Z (only parsing).
Notation p_scalbn__40 := (0x11c34)%Z (only parsing).
Notation p_snprintf__10 := (0x3c3b8)%Z (only parsing).
Notation p_static_init_tls__24 := (0x19a018)%Z (only parsing).
Notation p_static_init_tls__2c := (0x19a020)%Z (only parsing).
Notation p_static_init_tls__40 := (0x3d034)%Z (only parsing).
Notation p_static_init_tls__50 := (0x3c044)%Z (only parsing).
Notation p_static_init_tls__170 := (0x14164)%Z (only parsing).
Notation p_static_init_tls__1a0 := (0x17a194)%Z (only parsing).
Notation p_static_init_tls__248 := (0x19a23c)%Z (only parsing).
Notation p_static_init_tls__270 := (0x19a264)%Z (only parsing).
Notation p_strerror__10 := (0x152c0)%Z (only parsing).
Notation p_strerror__2c := (0x142dc)%Z (only parsing).
Notation p_strlen__3c := (0x118f8)%Z (only parsing).
Notation p_strlen__40 := (0x118fc)%Z (only parsing).
Notation p_target_alloc_init__c := (0x76f10)%Z (only parsing).
Notation p_target_run__40 := (0x11f6c)%Z (only parsing).
Notation p_target_run__b8 := (0x76fe4)%Z (only parsing).
Notation p_target_run__10c := (0x12038)%Z (only parsing).
Notation p_target_run__118 := (0x3c044)%Z (only parsing).
Notation p_target_run__12c := (0x11058)%Z (only parsing).
Notation p_target_run__130 := (0x1105c)%Z (only parsing).
Notation p_target_run__134 := (0x11060)%Z (only parsing).
Notation p_target_run__39c := (0x102c8)%Z (only parsing).
Notation p_target_run__3d0 := (0x112fc)%Z (only parsing).
Notation p_target_run__3dc := (0x10308)%Z (only parsing).
Notation p_target_run__3ec := (0x10318)%Z (only parsing).
Notation p_target_run__46c := (0x11398)%Z (only parsing).
Notation p_target_run__498 := (0x113c4)%Z (only parsing).
Notation p_target_run__4b4 := (0x103e0)%Z (only parsing).
Notation p_target_run__4cc := (0x113f8)%Z (only parsing).
Notation p_target_run__4e8 := (0x11414)%Z (only parsing).
Notation p_target_run__4f4 := (0x10420)%Z (only parsing).
Notation p_target_run__518 := (0x10444)%Z (only parsing).
Notation p_target_run__538 := (0x10464)%Z (only parsing).
Notation p_target_run__55c := (0x10488)%Z (only parsing).
Notation p_target_run__588 := (0x114b4)%Z (only parsing).
Notation p_target_run__5a8 := (0x104d4)%Z (only parsing).
Notation p_target_run__5d4 := (0x10500)%Z (only parsing).
Notation p_target_run__604 := (0x10530)%Z (only parsing).
Notation p_target_run__630 := (0x1055c)%Z (only parsing).
Notation p_target_run__680 := (0x115ac)%Z (only parsing).
Notation p_target_run__6ac := (0x105d8)%Z (only parsing).
Notation p_target_run__6e8 := (0x10614)%Z (only parsing).
Notation p_target_run__6fc := (0x10628)%Z (only parsing).
Notation p_target_run__73c := (0x10668)%Z (only parsing).
Notation p_target_run__748 := (0x11674)%Z (only parsing).
Notation p_target_run__750 := (0x1167c)%Z (only parsing).
Notation p_target_run__784 := (0x106b0)%Z (only parsing).
Notation p_target_run__7dc := (0x10708)%Z (only parsing).
Notation p_target_run__7f8 := (0x11724)%Z (only parsing).
Notation p_target_run__800 := (0x1072c)%Z (only parsing).
Notation p_target_run__820 := (0x1174c)%Z (only parsing).
Notation p_target_run__828 := (0x10754)%Z (only parsing).
Notation p_target_run__848 := (0x11774)%Z (only parsing).
Notation p_target_run__850 := (0x1077c)%Z (only parsing).
Notation p_target_run__86c := (0x11798)%Z (only parsing).
Notation p_target_run__874 := (0x117a0)%Z (only parsing).
Notation p_target_run__898 := (0x117c4)%Z (only parsing).
Notation p_target_run__8a0 := (0x107cc)%Z (only parsing).
Notation p_target_run__8c4 := (0x107f0)%Z (only parsing).
Notation p_target_run__8fc := (0x10828)%Z (only parsing).
Notation p_target_run__934 := (0x11860)%Z (only parsing).
Notation p_target_run__940 := (0x1086c)%Z (only parsing).
Notation p_target_run__970 := (0x1189c)%Z (only parsing).
Notation p_target_run__97c := (0x108a8)%Z (only parsing).
Notation p_target_run__984 := (0x108b0)%Z (only parsing).
Notation p_target_run__a2c := (0x10958)%Z (only parsing).
Notation p_target_run__b04 := (0x10a30)%Z (only parsing).
Notation p_target_run__b08 := (0x11a34)%Z (only parsing).
Notation p_tramp_alloc_arm__0 := (0x77aac)%Z (only parsing).
Notation p_tramp_alloc_count__0 := (0x77b84)%Z (only parsing).
Notation p_tramp_alloc_deny__0 := (0x77b20)%Z (only parsing).
Notation p_tramp_alloc_deny__3c := (0x76b5c)%Z (only parsing).
Notation p_tramp_alloc_extend__2c := (0x76af4)%Z (only parsing).
Notation p_tramp_alloc_extend__40 := (0x77b08)%Z (only parsing).
Notation p_tramp_sys_close__0 := (0x1795b0)%Z (only parsing).
Notation p_tramp_sys_close__2c := (0x785dc)%Z (only parsing).
Notation p_tramp_sys_close__8c := (0x1163c)%Z (only parsing).
Notation p_tramp_sys_fcntl__20 := (0x1796a0)%Z (only parsing).
Notation p_tramp_sys_lseek__0 := (0x1794a0)%Z (only parsing).
Notation p_tramp_sys_lseek__2c := (0x784cc)%Z (only parsing).
Notation p_tramp_sys_open__34 := (0x179c14)%Z (only parsing).
Notation p_tramp_sys_open__70 := (0x77c50)%Z (only parsing).
Notation p_tramp_sys_read__20 := (0x178eb4)%Z (only parsing).
Notation p_tramp_sys_read__4c := (0x77ee0)%Z (only parsing).
Notation p_tramp_sys_read__170 := (0x14004)%Z (only parsing).
Notation p_tramp_sys_read__1f0 := (0x78084)%Z (only parsing).
Notation p_tramp_sys_read__288 := (0x1411c)%Z (only parsing).
Notation p_tramp_sys_write__2c := (0x17916c)%Z (only parsing).
Notation p_tramp_sys_write__58 := (0x78198)%Z (only parsing).
Notation p_tramp_sys_write__1e4 := (0x14324)%Z (only parsing).
Notation p_tramp_sys_write__2bc := (0x143fc)%Z (only parsing).
Notation p_tramp_sys_write__2f4 := (0x78434)%Z (only parsing).
Notation p_tramp_sys_write__318 := (0x178458)%Z (only parsing).
Notation p_tramp_sysm_calls__c := (0x1798e0)%Z (only parsing).
Notation p_tramp_sysm_close__1c := (0x179bec)%Z (only parsing).
Notation p_tramp_sysm_fd_info__24 := (0x178c80)%Z (only parsing).
Notation p_tramp_sysm_file_digest__0 := (0x179a88)%Z (only parsing).
Notation p_tramp_sysm_file_digest__20 := (0x11aa8)%Z (only parsing).
Notation p_tramp_sysm_file_digest__38 := (0x78ac0)%Z (only parsing).
Notation p_tramp_sysm_file_get__18 := (0x1799b0)%Z (only parsing).
Notation p_tramp_sysm_file_get__54 := (0x789ec)%Z (only parsing).
Notation p_tramp_sysm_file_present__0 := (0x179a74)%Z (only parsing).
Notation p_tramp_sysm_file_set__30 := (0x17992c)%Z (only parsing).
Notation p_tramp_sysm_file_set__50 := (0x7894c)%Z (only parsing).
Notation p_tramp_sysm_file_set__68 := (0x78964)%Z (only parsing).
Notation p_tramp_sysm_file_size__0 := (0x179a58)%Z (only parsing).
Notation p_tramp_sysm_nfds__4 := (0x179c34)%Z (only parsing).
Notation p_tramp_sysm_plan__8 := (0x179838)%Z (only parsing).
Notation p_tramp_sysm_plan__64 := (0x77894)%Z (only parsing).
Notation p_tramp_sysm_plan__7c := (0x1798ac)%Z (only parsing).
Notation p_tramp_sysm_reset__c := (0x1797b8)%Z (only parsing).
Notation p_tramp_sysm_reset__28 := (0x787d4)%Z (only parsing).
Notation p_tramp_sysm_unlink__c := (0x179afc)%Z (only parsing).
Notation p_tramp_sysm_unlink__54 := (0x78b44)%Z (only parsing).
Notation p_uncompress2_z__78 := (0x10898)%Z (only parsing).
Notation p_vfprintf__28 := (0x3c698)%Z (only parsing).
Notation p_vsnprintf__20 := (0x3bff0)%Z (only parsing).
Notation p_vsnprintf__64 := (0x3a034)%Z (only parsing).
Notation p_want_def__c0 := (0x11c08)%Z (only parsing).
Notation p_want_def__168 := (0x10cb0)%Z (only parsing).
Notation p_want_def__194 := (0x10cdc)%Z (only parsing).
Notation p_want_inf__dc := (0x11008)%Z (only parsing).
Notation p_want_inf__f8 := (0x10024)%Z (only parsing).
Notation p_zlibVersion__0 := (0x10a80)%Z (only parsing).




 
 
Notation d_lit_zerr_need_dictionary := (0x10daa)%Z (only parsing). Notation dz_lit_zerr_need_dictionary := (16)%Z (only parsing).   
Notation d_lit_zerr_stream_end := (0x11788)%Z (only parsing). Notation dz_lit_zerr_stream_end := (11)%Z (only parsing).   
Notation d_lit_zerr_file_error := (0x11126)%Z (only parsing). Notation dz_lit_zerr_file_error := (11)%Z (only parsing).   
Notation d_lit_zerr_stream_error := (0x10af7)%Z (only parsing). Notation dz_lit_zerr_stream_error := (13)%Z (only parsing).   
Notation d_lit_zerr_data_error := (0x10610)%Z (only parsing). Notation dz_lit_zerr_data_error := (11)%Z (only parsing).   
Notation d_lit_zerr_insufficient_memory := (0x11284)%Z (only parsing). Notation dz_lit_zerr_insufficient_memory := (20)%Z (only parsing).   
Notation d_lit_zerr_buffer_error := (0x11211)%Z (only parsing). Notation dz_lit_zerr_buffer_error := (13)%Z (only parsing).   
Notation d_lit_zerr_incompatible_version := (0x11561)%Z (only parsing). Notation dz_lit_zerr_incompatible_version := (21)%Z (only parsing).   
Notation d_lit_imsg_incorrect_header_check := (0x113c3)%Z (only parsing). Notation dz_lit_imsg_incorrect_header_check := (23)%Z (only parsing).   
Notation d_lit_imsg_unknown_compression_method := (0x115cb)%Z (only parsing). Notation dz_lit_imsg_unknown_compression_method := (27)%Z (only parsing).   
Notation d_lit_imsg_invalid_window_size := (0x1114e)%Z (only parsing). Notation dz_lit_imsg_invalid_window_size := (20)%Z (only parsing).   
Notation d_lit_imsg_unknown_header_flags_set := (0x109c0)%Z (only parsing). Notation dz_lit_imsg_unknown_header_flags_set := (25)%Z (only parsing).   
Notation d_lit_imsg_header_crc_mismatch := (0x11774)%Z (only parsing). Notation dz_lit_imsg_header_crc_mismatch := (20)%Z (only parsing).   
Notation d_lit_imsg_invalid_block_type := (0x1109c)%Z (only parsing). Notation dz_lit_imsg_invalid_block_type := (19)%Z (only parsing).   
Notation d_lit_imsg_invalid_stored_block_lengths := (0x106e3)%Z (only parsing). Notation dz_lit_imsg_invalid_stored_block_lengths := (29)%Z (only parsing).   
Notation d_lit_imsg_too_many_length_or_distance_symbols := (0x10d86)%Z (only parsing). Notation dz_lit_imsg_too_many_length_or_distance_symbols := (36)%Z (only parsing).   
Notation d_lit_imsg_invalid_code_lengths_set := (0x117b8)%Z (only parsing). Notation dz_lit_imsg_invalid_code_lengths_set := (25)%Z (only parsing).   
Notation d_lit_imsg_invalid_bit_length_repeat := (0x104e3)%Z (only parsing). Notation dz_lit_imsg_invalid_bit_length_repeat := (26)%Z (only parsing).   
Notation d_lit_imsg_invalid_code_missing_end_of_block := (0x113da)%Z (only parsing). Notation dz_lit_imsg_invalid_code_missing_end_of_block := (37)%Z (only parsing).   
Notation d_lit_imsg_invalid_literal_lengths_set := (0x108cc)%Z (only parsing). Notation dz_lit_imsg_invalid_literal_lengths_set := (28)%Z (only parsing).   
Notation d_lit_imsg_invalid_distances_set := (0x11504)%Z (only parsing). Notation dz_lit_imsg_invalid_distances_set := (22)%Z (only parsing).   
Notation d_lit_imsg_invalid_literal_length_code := (0x11327)%Z (only parsing). Notation dz_lit_imsg_invalid_literal_length_code := (28)%Z (only parsing).   
Notation d_lit_imsg_invalid_distance_code := (0x10790)%Z (only parsing). Notation dz_lit_imsg_invalid_distance_code := (22)%Z (only parsing).   
Notation d_lit_imsg_invalid_distance_too_far_back := (0x104fd)%Z (only parsing). Notation dz_lit_imsg_invalid_distance_too_far_back := (30)%Z (only parsing).   
Notation d_lit_imsg_incorrect_data_check := (0x115e6)%Z (only parsing). Notation dz_lit_imsg_incorrect_data_check := (21)%Z (only parsing).   
Notation d_lit_imsg_incorrect_length_check := (0x11162)%Z (only parsing). Notation dz_lit_imsg_incorrect_length_check := (23)%Z (only parsing).   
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


Notation d_lit_zlib_version := (0x10b3d)%Z (only parsing). Notation dz_lit_zlib_version := (4)%Z (only parsing).   


Notation d_inflate__fixedtables__lenfix := d_lenfix (only parsing). Notation dz_inflate__fixedtables__lenfix := dz_lenfix (only parsing).
Notation d_inflate__fixedtables__distfix := d_distfix (only parsing). Notation dz_inflate__fixedtables__distfix := dz_distfix (only parsing).
Notation d_infback__fixedtables__lenfix := d_lenfix (only parsing). Notation dz_infback__fixedtables__lenfix := dz_lenfix (only parsing).
Notation d_infback__fixedtables__distfix := d_distfix (only parsing). Notation dz_infback__fixedtables__distfix := dz_distfix (only parsing).

 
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
