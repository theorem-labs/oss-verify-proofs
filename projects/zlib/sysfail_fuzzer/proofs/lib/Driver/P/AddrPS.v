(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

 
Notation entry_pc := (0x186c8)%Z (only parsing).
Notation phdr_addr := (0x10040)%Z (only parsing).
Notation gp_val := (0x10800)%Z (only parsing).   
Notation tp_val := (0x176650)%Z (only parsing).   
Notation seg0_lo := (0x10000)%Z (only parsing).   
Notation seg0_hi := (0x18000)%Z (only parsing).
Notation seg1_lo := (0x18000)%Z (only parsing).   
Notation seg1_hi := (0x38000)%Z (only parsing).
Notation seg2_lo := (0x38000)%Z (only parsing).   
Notation seg2_hi := (0x39000)%Z (only parsing).
Notation seg3_lo := (0x39000)%Z (only parsing).   
Notation seg3_hi := (0x197000)%Z (only parsing).
Notation img_lo := (0x10000)%Z (only parsing).
Notation img_hi := (0x197000)%Z (only parsing).   
Notation sec_note__gnu__build_id_lo := (0x10270)%Z (only parsing).   
Notation sec_note__gnu__build_id_hi := (0x10294)%Z (only parsing).
Notation sec_rodata_lo := (0x10298)%Z (only parsing).   
Notation sec_rodata_hi := (0x153a0)%Z (only parsing).
Notation sec_eh_frame_hdr_lo := (0x153a0)%Z (only parsing).   
Notation sec_eh_frame_hdr_hi := (0x159ac)%Z (only parsing).
Notation sec_eh_frame_lo := (0x159b0)%Z (only parsing).   
Notation sec_eh_frame_hi := (0x176c8)%Z (only parsing).
Notation sec_text_lo := (0x186c8)%Z (only parsing).   
Notation sec_text_hi := (0x37824)%Z (only parsing).
Notation sec_init_array_lo := (0x38828)%Z (only parsing).   
Notation sec_init_array_hi := (0x38830)%Z (only parsing).
Notation sec_fini_array_lo := (0x38830)%Z (only parsing).   
Notation sec_fini_array_hi := (0x38838)%Z (only parsing).
Notation sec_data__rel__ro_lo := (0x38838)%Z (only parsing).   
Notation sec_data__rel__ro_hi := (0x38998)%Z (only parsing).
Notation sec_got_lo := (0x38998)%Z (only parsing).   
Notation sec_got_hi := (0x38a30)%Z (only parsing).
Notation sec_relro_padding_lo := (0x38a30)%Z (only parsing).   
Notation sec_relro_padding_hi := (0x39000)%Z (only parsing).
Notation sec_data_lo := (0x39a30)%Z (only parsing).   
Notation sec_data_hi := (0x39c1c)%Z (only parsing).
Notation sec_bss_lo := (0x39c20)%Z (only parsing).   
Notation sec_bss_hi := (0x196ef8)%Z (only parsing).

 
Notation l___fini_array_end := (0x38838)%Z (only parsing).
Notation l___fini_array_start := (0x38830)%Z (only parsing).
Notation l___global_pointer_ := (0x10800)%Z (only parsing).
Notation l___init_array_end := (0x38830)%Z (only parsing).
Notation l___init_array_start := (0x38828)%Z (only parsing).

 
Notation f__Exit := (0x2fe80)%Z (only parsing). Notation fz__Exit := (28)%Z (only parsing).   
Notation f____errno_location := (0x2fd74)%Z (only parsing). Notation fz____errno_location := (12)%Z (only parsing).   
Notation f___addtf3 := (0x3576c)%Z (only parsing). Notation fz___addtf3 := (1996)%Z (only parsing).   
Notation f___aio_close := (0x31ed8)%Z (only parsing). Notation fz___aio_close := (4)%Z (only parsing).   
Notation f___cmptf2 := (0x34df4)%Z (only parsing). Notation fz___cmptf2 := (200)%Z (only parsing).   
Notation f___divtf3 := (0x3619c)%Z (only parsing). Notation fz___divtf3 := (2308)%Z (only parsing).   
Notation f___do_fini := (0x18784)%Z (only parsing). Notation fz___do_fini := (144)%Z (only parsing).   
Notation f___do_init := (0x18710)%Z (only parsing). Notation fz___do_init := (116)%Z (only parsing).   
Notation f___eqtf2 := (0x34df4)%Z (only parsing). Notation fz___eqtf2 := (200)%Z (only parsing).   
Notation f___errno_location := (0x2fd74)%Z (only parsing). Notation fz___errno_location := (12)%Z (only parsing).   
Notation f___extenddftf2 := (0x34b40)%Z (only parsing). Notation fz___extenddftf2 := (400)%Z (only parsing).   
Notation f___fe_getround := (0x35f38)%Z (only parsing). Notation fz___fe_getround := (48)%Z (only parsing).   
Notation f___fe_raise_inexact := (0x35f68)%Z (only parsing). Notation fz___fe_raise_inexact := (12)%Z (only parsing).   
Notation f___fixtfsi := (0x360f4)%Z (only parsing). Notation fz___fixtfsi := (168)%Z (only parsing).   
Notation f___fixunstfsi := (0x35f74)%Z (only parsing). Notation fz___fixunstfsi := (148)%Z (only parsing).   
Notation f___floatsitf := (0x355bc)%Z (only parsing). Notation fz___floatsitf := (264)%Z (only parsing).   
Notation f___floatunsitf := (0x36008)%Z (only parsing). Notation fz___floatunsitf := (236)%Z (only parsing).   
Notation f___fpclassifyl := (0x34cd8)%Z (only parsing). Notation fz___fpclassifyl := (68)%Z (only parsing).   
Notation f___funcs_on_exit := (0x2fdbc)%Z (only parsing). Notation fz___funcs_on_exit := (4)%Z (only parsing).   
Notation f___fwritex := (0x31904)%Z (only parsing). Notation fz___fwritex := (312)%Z (only parsing).   
Notation f___init_libc := (0x2f7a4)%Z (only parsing). Notation fz___init_libc := (556)%Z (only parsing).   
Notation f___init_ssp := (0x2ff80)%Z (only parsing). Notation fz___init_ssp := (96)%Z (only parsing).   
Notation f___init_tls := (0x2fac4)%Z (only parsing). Notation fz___init_tls := (688)%Z (only parsing).   
Notation f___lctrans := (0x30024)%Z (only parsing). Notation fz___lctrans := (4)%Z (only parsing).   
Notation f___lctrans__dummy := (0x30020)%Z (only parsing). Notation fz___lctrans__dummy := (4)%Z (only parsing).   
Notation f___lctrans_impl := (0x30020)%Z (only parsing). Notation fz___lctrans_impl := (4)%Z (only parsing).   
Notation f___letf2 := (0x34df4)%Z (only parsing). Notation fz___letf2 := (200)%Z (only parsing).   
Notation f___libc_exit_fini := (0x2fdc0)%Z (only parsing). Notation fz___libc_exit_fini := (76)%Z (only parsing).   
Notation f___libc_free := (0x30030)%Z (only parsing). Notation fz___libc_free := (460)%Z (only parsing).   
Notation f___libc_malloc_impl := (0x309bc)%Z (only parsing). Notation fz___libc_malloc_impl := (880)%Z (only parsing).   
Notation f___libc_start_init := (0x2f9d0)%Z (only parsing). Notation fz___libc_start_init := (76)%Z (only parsing).   
Notation f___libc_start_main := (0x2fa1c)%Z (only parsing). Notation fz___libc_start_main := (96)%Z (only parsing).   
Notation f___libc_start_main__dummy := (0x2f7a0)%Z (only parsing). Notation fz___libc_start_main__dummy := (4)%Z (only parsing).   
Notation f___lock := (0x37460)%Z (only parsing). Notation fz___lock := (648)%Z (only parsing).   
Notation f___lockfile := (0x31cec)%Z (only parsing). Notation fz___lockfile := (252)%Z (only parsing).   
Notation f___lseek := (0x377e4)%Z (only parsing). Notation fz___lseek := (12)%Z (only parsing).   
Notation f___lttf2 := (0x34df4)%Z (only parsing). Notation fz___lttf2 := (200)%Z (only parsing).   
Notation f___malloc_alloc_meta := (0x306e4)%Z (only parsing). Notation fz___malloc_alloc_meta := (728)%Z (only parsing).   
Notation f___mmap := (0x31724)%Z (only parsing). Notation fz___mmap := (236)%Z (only parsing).   
Notation f___mprotect := (0x31810)%Z (only parsing). Notation fz___mprotect := (72)%Z (only parsing).   
Notation f___multf3 := (0x34ebc)%Z (only parsing). Notation fz___multf3 := (1792)%Z (only parsing).   
Notation f___munmap := (0x31858)%Z (only parsing). Notation fz___munmap := (72)%Z (only parsing).   
Notation f___netf2 := (0x34df4)%Z (only parsing). Notation fz___netf2 := (200)%Z (only parsing).   
Notation f___ofl_lock := (0x31e48)%Z (only parsing). Notation fz___ofl_lock := (48)%Z (only parsing).   
Notation f___set_thread_area := (0x37784)%Z (only parsing). Notation fz___set_thread_area := (12)%Z (only parsing).   
Notation f___signbitl := (0x34cd0)%Z (only parsing). Notation fz___signbitl := (8)%Z (only parsing).   
Notation f___stack_chk_fail := (0x2ffe0)%Z (only parsing). Notation fz___stack_chk_fail := (8)%Z (only parsing).   
Notation f___stack_chk_fail_local := (0x2ffe0)%Z (only parsing). Notation fz___stack_chk_fail_local := (8)%Z (only parsing).   
Notation f___stdio_close := (0x31edc)%Z (only parsing). Notation fz___stdio_close := (44)%Z (only parsing).   
Notation f___stdio_close__dummy := (0x31ed8)%Z (only parsing). Notation fz___stdio_close__dummy := (4)%Z (only parsing).   
Notation f___stdio_exit := (0x31b48)%Z (only parsing). Notation fz___stdio_exit := (420)%Z (only parsing).   
Notation f___stdio_exit_needed := (0x31b48)%Z (only parsing). Notation fz___stdio_exit_needed := (420)%Z (only parsing).   
Notation f___stdio_seek := (0x32098)%Z (only parsing). Notation fz___stdio_seek := (8)%Z (only parsing).   
Notation f___stdio_write := (0x31f08)%Z (only parsing). Notation fz___stdio_write := (400)%Z (only parsing).   
Notation f___stdout_write := (0x320a0)%Z (only parsing). Notation fz___stdout_write := (160)%Z (only parsing).   
Notation f___subtf3 := (0x3575c)%Z (only parsing). Notation fz___subtf3 := (16)%Z (only parsing).   
Notation f___syscall_cp := (0x37780)%Z (only parsing). Notation fz___syscall_cp := (4)%Z (only parsing).   
Notation f___syscall_cp_c := (0x3775c)%Z (only parsing). Notation fz___syscall_cp_c := (36)%Z (only parsing).   
Notation f___syscall_ret := (0x2ffe8)%Z (only parsing). Notation fz___syscall_ret := (56)%Z (only parsing).   
Notation f___towrite := (0x31af4)%Z (only parsing). Notation fz___towrite := (84)%Z (only parsing).   
Notation f___unlock := (0x376e8)%Z (only parsing). Notation fz___unlock := (116)%Z (only parsing).   
Notation f___unlockfile := (0x31de8)%Z (only parsing). Notation fz___unlockfile := (96)%Z (only parsing).   
Notation f___vm_wait := (0x31720)%Z (only parsing). Notation fz___vm_wait := (4)%Z (only parsing).   
Notation f__fini := (0x2fdbc)%Z (only parsing). Notation fz__fini := (4)%Z (only parsing).   
Notation f__init := (0x2f7a0)%Z (only parsing). Notation fz__init := (4)%Z (only parsing).   
Notation f__start := (0x186c8)%Z (only parsing). Notation fz__start := (28)%Z (only parsing).   
Notation f__start_c := (0x186e4)%Z (only parsing). Notation fz__start_c := (44)%Z (only parsing).   
Notation f__tr_align := (0x2c4f0)%Z (only parsing). Notation fz__tr_align := (364)%Z (only parsing).   
Notation f__tr_flush_bits := (0x2c458)%Z (only parsing). Notation fz__tr_flush_bits := (152)%Z (only parsing).   
Notation f__tr_flush_block := (0x2c65c)%Z (only parsing). Notation fz__tr_flush_block := (2484)%Z (only parsing).   
Notation f__tr_init := (0x2c114)%Z (only parsing). Notation fz__tr_init := (92)%Z (only parsing).   
Notation f__tr_stored_block := (0x2c280)%Z (only parsing). Notation fz__tr_stored_block := (472)%Z (only parsing).   
Notation f_adler32 := (0x1f080)%Z (only parsing). Notation fz_adler32 := (12)%Z (only parsing).   
Notation f_adler32_combine := (0x1f08c)%Z (only parsing). Notation fz_adler32_combine := (264)%Z (only parsing).   
Notation f_adler32_z := (0x1ecbc)%Z (only parsing). Notation fz_adler32_z := (964)%Z (only parsing).   
Notation f_alloc_slot := (0x30d2c)%Z (only parsing). Notation fz_alloc_slot := (2212)%Z (only parsing).   
Notation f_build_mode := (0x1ea90)%Z (only parsing). Notation fz_build_mode := (432)%Z (only parsing).   
Notation f_build_tree := (0x2d010)%Z (only parsing). Notation fz_build_tree := (2396)%Z (only parsing).   
Notation f_close := (0x37790)%Z (only parsing). Notation fz_close := (84)%Z (only parsing).   
Notation f_compress := (0x1f320)%Z (only parsing). Notation fz_compress := (60)%Z (only parsing).   
Notation f_compress2 := (0x1f2e8)%Z (only parsing). Notation fz_compress2 := (56)%Z (only parsing).   
Notation f_compress2_z := (0x1f194)%Z (only parsing). Notation fz_compress2_z := (340)%Z (only parsing).   
Notation f_compressBound := (0x1f35c)%Z (only parsing). Notation fz_compressBound := (44)%Z (only parsing).   
Notation f_compress_block := (0x2d96c)%Z (only parsing). Notation fz_compress_block := (1108)%Z (only parsing).   
Notation f_crc32 := (0x1f9ec)%Z (only parsing). Notation fz_crc32 := (12)%Z (only parsing).   
Notation f_crc32_combine := (0x1fb20)%Z (only parsing). Notation fz_crc32_combine := (252)%Z (only parsing).   
Notation f_crc32_combine_gen := (0x1f9f8)%Z (only parsing). Notation fz_crc32_combine_gen := (180)%Z (only parsing).   
Notation f_crc32_combine_op := (0x1faac)%Z (only parsing). Notation fz_crc32_combine_op := (116)%Z (only parsing).   
Notation f_crc32_z := (0x1f388)%Z (only parsing). Notation fz_crc32_z := (1636)%Z (only parsing).   
Notation f_default_malloc := (0x3002c)%Z (only parsing). Notation fz_default_malloc := (4)%Z (only parsing).   
Notation f_deflate := (0x20ed8)%Z (only parsing). Notation fz_deflate := (4096)%Z (only parsing).   
Notation f_deflateBound := (0x221e0)%Z (only parsing). Notation fz_deflateBound := (4)%Z (only parsing).   
Notation f_deflateBound_z := (0x22004)%Z (only parsing). Notation fz_deflateBound_z := (476)%Z (only parsing).   
Notation f_deflateCopy := (0x23434)%Z (only parsing). Notation fz_deflateCopy := (744)%Z (only parsing).   
Notation f_deflateEnd := (0x1ff70)%Z (only parsing). Notation fz_deflateEnd := (304)%Z (only parsing).   
Notation f_deflateGetDictionary := (0x207fc)%Z (only parsing). Notation fz_deflateGetDictionary := (228)%Z (only parsing).   
Notation f_deflateInit2_ := (0x1fc38)%Z (only parsing). Notation fz_deflateInit2_ := (824)%Z (only parsing).   
Notation f_deflateInit_ := (0x1fc1c)%Z (only parsing). Notation fz_deflateInit_ := (28)%Z (only parsing).   
Notation f_deflateParams := (0x20ce8)%Z (only parsing). Notation fz_deflateParams := (496)%Z (only parsing).   
Notation f_deflatePending := (0x20ac4)%Z (only parsing). Notation fz_deflatePending := (168)%Z (only parsing).   
Notation f_deflatePrime := (0x20b6c)%Z (only parsing). Notation fz_deflatePrime := (380)%Z (only parsing).   
Notation f_deflateReset := (0x200a0)%Z (only parsing). Notation fz_deflateReset := (244)%Z (only parsing).   
Notation f_deflateResetKeep := (0x208e0)%Z (only parsing). Notation fz_deflateResetKeep := (356)%Z (only parsing).   
Notation f_deflateSetDictionary := (0x20194)%Z (only parsing). Notation fz_deflateSetDictionary := (692)%Z (only parsing).   
Notation f_deflateSetHeader := (0x20a44)%Z (only parsing). Notation fz_deflateSetHeader := (128)%Z (only parsing).   
Notation f_deflateTune := (0x21f84)%Z (only parsing). Notation fz_deflateTune := (128)%Z (only parsing).   
Notation f_deflate_fast := (0x2371c)%Z (only parsing). Notation fz_deflate_fast := (1672)%Z (only parsing).   
Notation f_deflate_huff := (0x22a7c)%Z (only parsing). Notation fz_deflate_huff := (944)%Z (only parsing).   
Notation f_deflate_rle := (0x22e2c)%Z (only parsing). Notation fz_deflate_rle := (1544)%Z (only parsing).   
Notation f_deflate_slow := (0x23da4)%Z (only parsing). Notation fz_deflate_slow := (2120)%Z (only parsing).   
Notation f_deflate_stored := (0x2228c)%Z (only parsing). Notation fz_deflate_stored := (2032)%Z (only parsing).   
Notation f_dsl_cstr := (0x1e538)%Z (only parsing). Notation fz_dsl_cstr := (132)%Z (only parsing).   
Notation f_dsl_flag := (0x1df98)%Z (only parsing). Notation fz_dsl_flag := (88)%Z (only parsing).   
Notation f_dsl_frame_hdr := (0x199cc)%Z (only parsing). Notation fz_dsl_frame_hdr := (180)%Z (only parsing).   
Notation f_dsl_hclear := (0x1d2a0)%Z (only parsing). Notation fz_dsl_hclear := (80)%Z (only parsing).   
Notation f_dsl_hdrop := (0x1e8f8)%Z (only parsing). Notation fz_dsl_hdrop := (128)%Z (only parsing).   
Notation f_dsl_hget := (0x1e978)%Z (only parsing). Notation fz_dsl_hget := (116)%Z (only parsing).   
Notation f_dsl_hput := (0x1e15c)%Z (only parsing). Notation fz_dsl_hput := (160)%Z (only parsing).   
Notation f_dsl_note := (0x1dd7c)%Z (only parsing). Notation fz_dsl_note := (72)%Z (only parsing).   
Notation f_dsl_op_name := (0x1ddc4)%Z (only parsing). Notation fz_dsl_op_name := (56)%Z (only parsing).   
Notation f_dsl_report := (0x1ddfc)%Z (only parsing). Notation fz_dsl_report := (80)%Z (only parsing).   
Notation f_dsl_ser_str := (0x1dbf0)%Z (only parsing). Notation fz_dsl_ser_str := (260)%Z (only parsing).   
Notation f_dsl_ser_u32 := (0x1db58)%Z (only parsing). Notation fz_dsl_ser_u32 := (152)%Z (only parsing).   
Notation f_dsl_serialize := (0x1d3f4)%Z (only parsing). Notation fz_dsl_serialize := (1612)%Z (only parsing).   
Notation f_dsl_step := (0x19a80)%Z (only parsing). Notation fz_dsl_step := (14368)%Z (only parsing).   
Notation f_dsl_take := (0x1e4b8)%Z (only parsing). Notation fz_dsl_take := (128)%Z (only parsing).   
Notation f_dsl_u16 := (0x1db04)%Z (only parsing). Notation fz_dsl_u16 := (84)%Z (only parsing).   
Notation f_dsl_u32 := (0x1d3ac)%Z (only parsing). Notation fz_dsl_u32 := (72)%Z (only parsing).   
Notation f_dsl_vnote := (0x1d2f0)%Z (only parsing). Notation fz_dsl_vnote := (72)%Z (only parsing).   
Notation f_dsl_vnote_v := (0x1da40)%Z (only parsing). Notation fz_dsl_vnote_v := (196)%Z (only parsing).   
Notation f_dsl_vop_u64 := (0x1d338)%Z (only parsing). Notation fz_dsl_vop_u64 := (116)%Z (only parsing).   
Notation f_dsl_zalloc := (0x1dcf4)%Z (only parsing). Notation fz_dsl_zalloc := (136)%Z (only parsing).   
Notation f_enframe := (0x315d0)%Z (only parsing). Notation fz_enframe := (336)%Z (only parsing).   
Notation f_exit := (0x2fe0c)%Z (only parsing). Notation fz_exit := (116)%Z (only parsing).   
Notation f_exit__dummy := (0x2fdbc)%Z (only parsing). Notation fz_exit__dummy := (4)%Z (only parsing).   
Notation f_fa_zalloc_hook := (0x1ec40)%Z (only parsing). Notation fz_fa_zalloc_hook := (108)%Z (only parsing).   
Notation f_fa_zfree_hook := (0x1ecac)%Z (only parsing). Notation fz_fa_zfree_hook := (16)%Z (only parsing).   
Notation f_fill_window := (0x20448)%Z (only parsing). Notation fz_fill_window := (948)%Z (only parsing).   
Notation f_flush_pending := (0x221e4)%Z (only parsing). Notation fz_flush_pending := (168)%Z (only parsing).   
Notation f_fmt_fp := (0x33328)%Z (only parsing). Notation fz_fmt_fp := (5832)%Z (only parsing).   
Notation f_fprintf := (0x318a0)%Z (only parsing). Notation fz_fprintf := (100)%Z (only parsing).   
Notation f_free := (0x30028)%Z (only parsing). Notation fz_free := (4)%Z (only parsing).   
Notation f_frexpl := (0x34d1c)%Z (only parsing). Notation fz_frexpl := (216)%Z (only parsing).   
Notation f_fwrite := (0x31a3c)%Z (only parsing). Notation fz_fwrite := (184)%Z (only parsing).   
Notation f_fwrite_unlocked := (0x31a3c)%Z (only parsing). Notation fz_fwrite_unlocked := (184)%Z (only parsing).   
Notation f_get_meta := (0x301fc)%Z (only parsing). Notation fz_get_meta := (272)%Z (only parsing).   
Notation f_gz_avail := (0x26480)%Z (only parsing). Notation fz_gz_avail := (368)%Z (only parsing).   
Notation f_gz_comp := (0x27150)%Z (only parsing). Notation fz_gz_comp := (736)%Z (only parsing).   
Notation f_gz_decomp := (0x262d4)%Z (only parsing). Notation fz_gz_decomp := (428)%Z (only parsing).   
Notation f_gz_error := (0x25000)%Z (only parsing). Notation fz_gz_error := (252)%Z (only parsing).   
Notation f_gz_fetch := (0x25fd4)%Z (only parsing). Notation fz_gz_fetch := (420)%Z (only parsing).   
Notation f_gz_init := (0x26ea4)%Z (only parsing). Notation fz_gz_init := (296)%Z (only parsing).   
Notation f_gz_look := (0x25b04)%Z (only parsing). Notation fz_gz_look := (592)%Z (only parsing).   
Notation f_gz_open := (0x24874)%Z (only parsing). Notation fz_gz_open := (1012)%Z (only parsing).   
Notation f_gz_read := (0x253d0)%Z (only parsing). Notation fz_gz_read := (812)%Z (only parsing).   
Notation f_gz_vacate := (0x26fcc)%Z (only parsing). Notation fz_gz_vacate := (164)%Z (only parsing).   
Notation f_gz_write := (0x26698)%Z (only parsing). Notation fz_gz_write := (476)%Z (only parsing).   
Notation f_gz_zero := (0x26a68)%Z (only parsing). Notation fz_gz_zero := (332)%Z (only parsing).   
Notation f_gzbuffer := (0x24d00)%Z (only parsing). Notation fz_gzbuffer := (76)%Z (only parsing).   
Notation f_gzclearerr := (0x25244)%Z (only parsing). Notation fz_gzclearerr := (108)%Z (only parsing).   
Notation f_gzclose := (0x24844)%Z (only parsing). Notation fz_gzclose := (36)%Z (only parsing).   
Notation f_gzclose_r := (0x26214)%Z (only parsing). Notation fz_gzclose_r := (192)%Z (only parsing).   
Notation f_gzclose_w := (0x27588)%Z (only parsing). Notation fz_gzclose_w := (240)%Z (only parsing).   
Notation f_gzdirect := (0x26178)%Z (only parsing). Notation fz_gzdirect := (156)%Z (only parsing).   
Notation f_gzdopen := (0x24c68)%Z (only parsing). Notation fz_gzdopen := (152)%Z (only parsing).   
Notation f_gzeof := (0x251c4)%Z (only parsing). Notation fz_gzeof := (36)%Z (only parsing).   
Notation f_gzerror := (0x251e8)%Z (only parsing). Notation fz_gzerror := (92)%Z (only parsing).   
Notation f_gzflush := (0x270a8)%Z (only parsing). Notation fz_gzflush := (168)%Z (only parsing).   
Notation f_gzfread := (0x256fc)%Z (only parsing). Notation fz_gzfread := (264)%Z (only parsing).   
Notation f_gzfwrite := (0x26874)%Z (only parsing). Notation fz_gzfwrite := (212)%Z (only parsing).   
Notation f_gzgetc := (0x25804)%Z (only parsing). Notation fz_gzgetc := (192)%Z (only parsing).   
Notation f_gzgets := (0x25d54)%Z (only parsing). Notation fz_gzgets := (640)%Z (only parsing).   
Notation f_gzoffset := (0x25148)%Z (only parsing). Notation fz_gzoffset := (124)%Z (only parsing).   
Notation f_gzopen := (0x24868)%Z (only parsing). Notation fz_gzopen := (12)%Z (only parsing).   
Notation f_gzprintf := (0x27070)%Z (only parsing). Notation fz_gzprintf := (56)%Z (only parsing).   
Notation f_gzputc := (0x26948)%Z (only parsing). Notation fz_gzputc := (288)%Z (only parsing).   
Notation f_gzputs := (0x26bb4)%Z (only parsing). Notation fz_gzputs := (200)%Z (only parsing).   
Notation f_gzread := (0x252b0)%Z (only parsing). Notation fz_gzread := (288)%Z (only parsing).   
Notation f_gzrewind := (0x24d4c)%Z (only parsing). Notation fz_gzrewind := (236)%Z (only parsing).   
Notation f_gzseek := (0x250fc)%Z (only parsing). Notation fz_gzseek := (4)%Z (only parsing).   
Notation f_gzseek64 := (0x24e38)%Z (only parsing). Notation fz_gzseek64 := (456)%Z (only parsing).   
Notation f_gzsetparams := (0x27430)%Z (only parsing). Notation fz_gzsetparams := (344)%Z (only parsing).   
Notation f_gztell := (0x25100)%Z (only parsing). Notation fz_gztell := (72)%Z (only parsing).   
Notation f_gzungetc := (0x258c4)%Z (only parsing). Notation fz_gzungetc := (576)%Z (only parsing).   
Notation f_gzvprintf := (0x26c7c)%Z (only parsing). Notation fz_gzvprintf := (552)%Z (only parsing).   
Notation f_gzwrite := (0x265f0)%Z (only parsing). Notation fz_gzwrite := (168)%Z (only parsing).   
Notation f_ib_in := (0x1e854)%Z (only parsing). Notation fz_ib_in := (48)%Z (only parsing).   
Notation f_ib_out := (0x1e884)%Z (only parsing). Notation fz_ib_out := (116)%Z (only parsing).   
Notation f_inflate := (0x27ca0)%Z (only parsing). Notation fz_inflate := (7612)%Z (only parsing).   
Notation f_inflateBack := (0x2a4b8)%Z (only parsing). Notation fz_inflateBack := (3968)%Z (only parsing).   
Notation f_inflateBackEnd := (0x2b438)%Z (only parsing). Notation fz_inflateBackEnd := (72)%Z (only parsing).   
Notation f_inflateBackInit_ := (0x2a3b0)%Z (only parsing). Notation fz_inflateBackInit_ := (264)%Z (only parsing).   
Notation f_inflateCopy := (0x2a130)%Z (only parsing). Notation fz_inflateCopy := (464)%Z (only parsing).   
Notation f_inflateEnd := (0x29bb8)%Z (only parsing). Notation fz_inflateEnd := (156)%Z (only parsing).   
Notation f_inflateGetDictionary := (0x29c54)%Z (only parsing). Notation fz_inflateGetDictionary := (216)%Z (only parsing).   
Notation f_inflateGetHeader := (0x29e40)%Z (only parsing). Notation fz_inflateGetHeader := (100)%Z (only parsing).   
Notation f_inflateInit2_ := (0x2790c)%Z (only parsing). Notation fz_inflateInit2_ := (396)%Z (only parsing).   
Notation f_inflateInit_ := (0x27a98)%Z (only parsing). Notation fz_inflateInit_ := (344)%Z (only parsing).   
Notation f_inflateMark := (0x2a300)%Z (only parsing). Notation fz_inflateMark := (176)%Z (only parsing).   
Notation f_inflatePrime := (0x27bf0)%Z (only parsing). Notation fz_inflatePrime := (176)%Z (only parsing).   
Notation f_inflateReset := (0x27678)%Z (only parsing). Notation fz_inflateReset := (388)%Z (only parsing).   
Notation f_inflateReset2 := (0x277fc)%Z (only parsing). Notation fz_inflateReset2 := (272)%Z (only parsing).   
Notation f_inflateSetDictionary := (0x29d2c)%Z (only parsing). Notation fz_inflateSetDictionary := (276)%Z (only parsing).   
Notation f_inflateSync := (0x29ea4)%Z (only parsing). Notation fz_inflateSync := (652)%Z (only parsing).   
Notation f_inflate_fast := (0x2bbb8)%Z (only parsing). Notation fz_inflate_fast := (1372)%Z (only parsing).   
Notation f_inflate_fixed := (0x2bb8c)%Z (only parsing). Notation fz_inflate_fixed := (44)%Z (only parsing).   
Notation f_inflate_table := (0x2b480)%Z (only parsing). Notation fz_inflate_table := (1804)%Z (only parsing).   
Notation f_init_block := (0x2c170)%Z (only parsing). Notation fz_init_block := (272)%Z (only parsing).   
Notation f_keep := (0x1dff0)%Z (only parsing). Notation fz_keep := (172)%Z (only parsing).   
Notation f_keep_cap := (0x1e9ec)%Z (only parsing). Notation fz_keep_cap := (164)%Z (only parsing).   
Notation f_libc_exit_fini := (0x2fdc0)%Z (only parsing). Notation fz_libc_exit_fini := (76)%Z (only parsing).   
Notation f_libc_start_init := (0x2f9d0)%Z (only parsing). Notation fz_libc_start_init := (76)%Z (only parsing).   
Notation f_libc_start_main_stage2 := (0x2fa7c)%Z (only parsing). Notation fz_libc_start_main_stage2 := (72)%Z (only parsing).   
Notation f_longest_match := (0x245ec)%Z (only parsing). Notation fz_longest_match := (600)%Z (only parsing).   
Notation f_lseek := (0x377e4)%Z (only parsing). Notation fz_lseek := (12)%Z (only parsing).   
Notation f_main := (0x18814)%Z (only parsing). Notation fz_main := (708)%Z (only parsing).   
Notation f_malloc := (0x3002c)%Z (only parsing). Notation fz_malloc := (4)%Z (only parsing).   
Notation f_memchr := (0x36c48)%Z (only parsing). Notation fz_memchr := (204)%Z (only parsing).   
Notation f_memcpy := (0x36d14)%Z (only parsing). Notation fz_memcpy := (1028)%Z (only parsing).   
Notation f_memmove := (0x37118)%Z (only parsing). Notation fz_memmove := (380)%Z (only parsing).   
Notation f_memset := (0x37294)%Z (only parsing). Notation fz_memset := (248)%Z (only parsing).   
Notation f_mmap := (0x31724)%Z (only parsing). Notation fz_mmap := (236)%Z (only parsing).   
Notation f_mmap__dummy := (0x31720)%Z (only parsing). Notation fz_mmap__dummy := (4)%Z (only parsing).   
Notation f_mprotect := (0x31810)%Z (only parsing). Notation fz_mprotect := (72)%Z (only parsing).   
Notation f_munmap := (0x31858)%Z (only parsing). Notation fz_munmap := (72)%Z (only parsing).   
Notation f_new_stream := (0x1e09c)%Z (only parsing). Notation fz_new_stream := (80)%Z (only parsing).   
Notation f_nontrivial_free := (0x3030c)%Z (only parsing). Notation fz_nontrivial_free := (984)%Z (only parsing).   
Notation f_note_msg := (0x1e0ec)%Z (only parsing). Notation fz_note_msg := (112)%Z (only parsing).   
Notation f_open := (0x2fe9c)%Z (only parsing). Notation fz_open := (228)%Z (only parsing).   
Notation f_open_check := (0x2e7f8)%Z (only parsing). Notation fz_open_check := (152)%Z (only parsing).   
Notation f_open_commit := (0x2e890)%Z (only parsing). Notation fz_open_commit := (212)%Z (only parsing).   
Notation f_pad := (0x33254)%Z (only parsing). Notation fz_pad := (212)%Z (only parsing).   
Notation f_pop_arg := (0x33120)%Z (only parsing). Notation fz_pop_arg := (308)%Z (only parsing).   
Notation f_printf_core := (0x322f0)%Z (only parsing). Notation fz_printf_core := (3632)%Z (only parsing).   
Notation f_read := (0x377f0)%Z (only parsing). Notation fz_read := (52)%Z (only parsing).   
Notation f_report_ihdr := (0x1e770)%Z (only parsing). Notation fz_report_ihdr := (228)%Z (only parsing).   
Notation f_scalbn := (0x356c4)%Z (only parsing). Notation fz_scalbn := (152)%Z (only parsing).   
Notation f_sccp := (0x3775c)%Z (only parsing). Notation fz_sccp := (36)%Z (only parsing).   
Notation f_send_tree := (0x2ddc0)%Z (only parsing). Notation fz_send_tree := (1392)%Z (only parsing).   
Notation f_slide_hash := (0x21ed8)%Z (only parsing). Notation fz_slide_hash := (172)%Z (only parsing).   
Notation f_sn_write := (0x36b6c)%Z (only parsing). Notation fz_sn_write := (220)%Z (only parsing).   
Notation f_snprintf := (0x31e78)%Z (only parsing). Notation fz_snprintf := (96)%Z (only parsing).   
Notation f_stage_bytes := (0x1de4c)%Z (only parsing). Notation fz_stage_bytes := (332)%Z (only parsing).   
Notation f_static_init_tls := (0x2fac4)%Z (only parsing). Notation fz_static_init_tls := (688)%Z (only parsing).   
Notation f_strerror := (0x2fd80)%Z (only parsing). Notation fz_strerror := (60)%Z (only parsing).   
Notation f_strlen := (0x3738c)%Z (only parsing). Notation fz_strlen := (144)%Z (only parsing).   
Notation f_strnlen := (0x3741c)%Z (only parsing). Notation fz_strnlen := (68)%Z (only parsing).   
Notation f_target_alloc_count := (0x18afc)%Z (only parsing). Notation fz_target_alloc_count := (4)%Z (only parsing).   
Notation f_target_alloc_init := (0x18ad8)%Z (only parsing). Notation fz_target_alloc_init := (36)%Z (only parsing).   
Notation f_target_run := (0x18b00)%Z (only parsing). Notation fz_target_run := (3788)%Z (only parsing).   
Notation f_tramp_alloc_arm := (0x2e57c)%Z (only parsing). Notation fz_tramp_alloc_arm := (28)%Z (only parsing).   
Notation f_tramp_alloc_count := (0x2e654)%Z (only parsing). Notation fz_tramp_alloc_count := (12)%Z (only parsing).   
Notation f_tramp_alloc_deny := (0x2e5f0)%Z (only parsing). Notation fz_tramp_alloc_deny := (100)%Z (only parsing).   
Notation f_tramp_alloc_extend := (0x2e598)%Z (only parsing). Notation fz_tramp_alloc_extend := (88)%Z (only parsing).   
Notation f_tramp_alloc_raw_malloc := (0x2e660)%Z (only parsing). Notation fz_tramp_alloc_raw_malloc := (4)%Z (only parsing).   
Notation f_tramp_malloc := (0x2e664)%Z (only parsing). Notation fz_tramp_malloc := (76)%Z (only parsing).   
Notation f_tramp_sys_close := (0x2f080)%Z (only parsing). Notation fz_tramp_sys_close := (208)%Z (only parsing).   
Notation f_tramp_sys_fcntl := (0x2f150)%Z (only parsing). Notation fz_tramp_sys_fcntl := (300)%Z (only parsing).   
Notation f_tramp_sys_lseek := (0x2ef70)%Z (only parsing). Notation fz_tramp_sys_lseek := (272)%Z (only parsing).   
Notation f_tramp_sys_open := (0x2e6b0)%Z (only parsing). Notation fz_tramp_sys_open := (328)%Z (only parsing).   
Notation f_tramp_sys_read := (0x2e964)%Z (only parsing). Notation fz_tramp_sys_read := (684)%Z (only parsing).   
Notation f_tramp_sys_write := (0x2ec10)%Z (only parsing). Notation fz_tramp_sys_write := (864)%Z (only parsing).   
Notation f_tramp_sysm_calls := (0x2f3a4)%Z (only parsing). Notation fz_tramp_sysm_calls := (40)%Z (only parsing).   
Notation f_tramp_sysm_close := (0x2f6a0)%Z (only parsing). Notation fz_tramp_sysm_close := (96)%Z (only parsing).   
Notation f_tramp_sysm_fd_info := (0x2f72c)%Z (only parsing). Notation fz_tramp_sysm_fd_info := (116)%Z (only parsing).   
Notation f_tramp_sysm_file_digest := (0x2f558)%Z (only parsing). Notation fz_tramp_sysm_file_digest := (104)%Z (only parsing).   
Notation f_tramp_sysm_file_get := (0x2f468)%Z (only parsing). Notation fz_tramp_sysm_file_get := (192)%Z (only parsing).   
Notation f_tramp_sysm_file_present := (0x2f544)%Z (only parsing). Notation fz_tramp_sysm_file_present := (20)%Z (only parsing).   
Notation f_tramp_sysm_file_set := (0x2f3cc)%Z (only parsing). Notation fz_tramp_sysm_file_set := (156)%Z (only parsing).   
Notation f_tramp_sysm_file_size := (0x2f528)%Z (only parsing). Notation fz_tramp_sysm_file_size := (28)%Z (only parsing).   
Notation f_tramp_sysm_nfds := (0x2f700)%Z (only parsing). Notation fz_tramp_sysm_nfds := (44)%Z (only parsing).   
Notation f_tramp_sysm_open := (0x2f644)%Z (only parsing). Notation fz_tramp_sysm_open := (92)%Z (only parsing).   
Notation f_tramp_sysm_plan := (0x2f300)%Z (only parsing). Notation fz_tramp_sysm_plan := (164)%Z (only parsing).   
Notation f_tramp_sysm_reset := (0x2f27c)%Z (only parsing). Notation fz_tramp_sysm_reset := (132)%Z (only parsing).   
Notation f_tramp_sysm_unlink := (0x2f5c0)%Z (only parsing). Notation fz_tramp_sysm_unlink := (132)%Z (only parsing).   
Notation f_uncompress := (0x2e510)%Z (only parsing). Notation fz_uncompress := (64)%Z (only parsing).   
Notation f_uncompress2 := (0x2e4b8)%Z (only parsing). Notation fz_uncompress2 := (88)%Z (only parsing).   
Notation f_uncompress2_z := (0x2e330)%Z (only parsing). Notation fz_uncompress2_z := (392)%Z (only parsing).   
Notation f_updatewindow := (0x29a5c)%Z (only parsing). Notation fz_updatewindow := (348)%Z (only parsing).   
Notation f_vfprintf := (0x32140)%Z (only parsing). Notation fz_vfprintf := (432)%Z (only parsing).   
Notation f_vsnprintf := (0x36aa0)%Z (only parsing). Notation fz_vsnprintf := (204)%Z (only parsing).   
Notation f_want_def := (0x1e1fc)%Z (only parsing). Notation fz_want_def := (700)%Z (only parsing).   
Notation f_want_inf := (0x1e5bc)%Z (only parsing). Notation fz_want_inf := (436)%Z (only parsing).   
Notation f_wcrtomb := (0x34a14)%Z (only parsing). Notation fz_wcrtomb := (300)%Z (only parsing).   
Notation f_wctomb := (0x349f0)%Z (only parsing). Notation fz_wctomb := (36)%Z (only parsing).   
Notation f_zcalloc := (0x2e564)%Z (only parsing). Notation fz_zcalloc := (16)%Z (only parsing).   
Notation f_zcfree := (0x2e574)%Z (only parsing). Notation fz_zcfree := (8)%Z (only parsing).   
Notation f_zlibCompileFlags := (0x2e55c)%Z (only parsing). Notation fz_zlibCompileFlags := (8)%Z (only parsing).   
Notation f_zlibVersion := (0x2e550)%Z (only parsing). Notation fz_zlibVersion := (12)%Z (only parsing).   

 
Notation d___EH_FRAME_LIST_END__ := (0x159b0)%Z (only parsing). Notation dz___EH_FRAME_LIST_END__ := (4)%Z (only parsing).   
Notation d___EH_FRAME_LIST__ := (0x159b0)%Z (only parsing). Notation dz___EH_FRAME_LIST__ := (0)%Z (only parsing).   
Notation d____environ := (0x176580)%Z (only parsing). Notation dz____environ := (8)%Z (only parsing).   
Notation d___default_stacksize := (0x39c18)%Z (only parsing). Notation dz___default_stacksize := (4)%Z (only parsing).   
Notation d___do_fini____finalized := (0x39c68)%Z (only parsing). Notation dz___do_fini____finalized := (1)%Z (only parsing).   
Notation d___do_init____initialized := (0x39c20)%Z (only parsing). Notation dz___do_init____initialized := (1)%Z (only parsing).   
Notation d___do_init____object := (0x39c28)%Z (only parsing). Notation dz___do_init____object := (64)%Z (only parsing).   
Notation d___dso_handle := (0x39a30)%Z (only parsing). Notation dz___dso_handle := (8)%Z (only parsing).   
Notation d___environ := (0x176580)%Z (only parsing). Notation dz___environ := (8)%Z (only parsing).   
Notation d___fini := (0x38830)%Z (only parsing). Notation dz___fini := (8)%Z (only parsing).   
Notation d___hwcap := (0x196720)%Z (only parsing). Notation dz___hwcap := (8)%Z (only parsing).   
Notation d___init := (0x38828)%Z (only parsing). Notation dz___init := (8)%Z (only parsing).   
Notation d___libc := (0x1966b8)%Z (only parsing). Notation dz___libc := (104)%Z (only parsing).   
Notation d___malloc_context := (0x196730)%Z (only parsing). Notation dz___malloc_context := (928)%Z (only parsing).   
Notation d___malloc_lock := (0x196728)%Z (only parsing). Notation dz___malloc_lock := (4)%Z (only parsing).   
Notation d___malloc_size_classes := (0x14fec)%Z (only parsing). Notation dz___malloc_size_classes := (96)%Z (only parsing).   
Notation d___progname := (0x1966a8)%Z (only parsing). Notation dz___progname := (8)%Z (only parsing).   
Notation d___progname_full := (0x1966b0)%Z (only parsing). Notation dz___progname_full := (8)%Z (only parsing).   
Notation d___stack_chk_guard := (0x196698)%Z (only parsing). Notation dz___stack_chk_guard := (8)%Z (only parsing).   
Notation d___stderr_FILE := (0x39a38)%Z (only parsing). Notation dz___stderr_FILE := (232)%Z (only parsing).   
Notation d___stderr_used := (0x39b20)%Z (only parsing). Notation dz___stderr_used := (8)%Z (only parsing).   
Notation d___stdin_used := (0x196ad0)%Z (only parsing). Notation dz___stdin_used := (8)%Z (only parsing).   
Notation d___stdout_FILE := (0x39b28)%Z (only parsing). Notation dz___stdout_FILE := (232)%Z (only parsing).   
Notation d___stdout_used := (0x39c10)%Z (only parsing). Notation dz___stdout_used := (8)%Z (only parsing).   
Notation d___sysinfo := (0x1966a0)%Z (only parsing). Notation dz___sysinfo := (8)%Z (only parsing).   
Notation d___thread_list_lock := (0x196658)%Z (only parsing). Notation dz___thread_list_lock := (4)%Z (only parsing).   
Notation d__dist_code := (0x13ba2)%Z (only parsing). Notation dz__dist_code := (512)%Z (only parsing).   
Notation d__environ := (0x176580)%Z (only parsing). Notation dz__environ := (8)%Z (only parsing).   
Notation d__length_code := (0x13da2)%Z (only parsing). Notation dz__length_code := (256)%Z (only parsing).   
Notation d_base_dist := (0x1455c)%Z (only parsing). Notation dz_base_dist := (120)%Z (only parsing).   
Notation d_base_length := (0x144e8)%Z (only parsing). Notation dz_base_length := (116)%Z (only parsing).   
Notation d_bl_order := (0x144d4)%Z (only parsing). Notation dz_bl_order := (19)%Z (only parsing).   
Notation d_build_mode__base := (0x11a70)%Z (only parsing). Notation dz_build_mode__base := (5)%Z (only parsing).   
Notation d_build_mode__extra := (0x11498)%Z (only parsing). Notation dz_build_mode__extra := (22)%Z (only parsing).   
Notation d_builtin_tls := (0x176588)%Z (only parsing). Notation dz_builtin_tls := (131280)%Z (only parsing).   
Notation d_call_total := (0x175f68)%Z (only parsing). Notation dz_call_total := (24)%Z (only parsing).   
Notation d_configuration_table := (0x38838)%Z (only parsing). Notation dz_configuration_table := (160)%Z (only parsing).   
Notation d_crc_braid_table := (0x11f58)%Z (only parsing). Notation dz_crc_braid_table := (4096)%Z (only parsing).   
Notation d_crc_table := (0x11b58)%Z (only parsing). Notation dz_crc_table := (1024)%Z (only parsing).   
Notation d_distfix := (0x13b22)%Z (only parsing). Notation dz_distfix := (128)%Z (only parsing).   
Notation d_dsl_alloc_armed := (0x738b8)%Z (only parsing). Notation dz_dsl_alloc_armed := (1)%Z (only parsing).   
Notation d_dsl_step__flushes := (0x119ec)%Z (only parsing). Notation dz_dsl_step__flushes := (28)%Z (only parsing).   
Notation d_dsl_step__flushes__62 := (0x11a08)%Z (only parsing). Notation dz_dsl_step__flushes__62 := (20)%Z (only parsing).   
Notation d_dsl_step__sizes := (0x11a1c)%Z (only parsing). Notation dz_dsl_step__sizes := (84)%Z (only parsing).   
Notation d_dummy_file := (0x196ad0)%Z (only parsing). Notation dz_dummy_file := (8)%Z (only parsing).   
Notation d_environ := (0x176580)%Z (only parsing). Notation dz_environ := (8)%Z (only parsing).   
Notation d_errmsgidx := (0x14ec4)%Z (only parsing). Notation dz_errmsgidx := (264)%Z (only parsing).   
Notation d_errmsgstr := (0x1471c)%Z (only parsing). Notation dz_errmsgstr := (1960)%Z (only parsing).   
Notation d_exit__exit_lock := (0x196690)%Z (only parsing). Notation dz_exit__exit_lock := (4)%Z (only parsing).   
Notation d_extra_blbits := (0x14488)%Z (only parsing). Notation dz_extra_blbits := (76)%Z (only parsing).   
Notation d_extra_dbits := (0x14410)%Z (only parsing). Notation dz_extra_dbits := (120)%Z (only parsing).   
Notation d_extra_lbits := (0x1439c)%Z (only parsing). Notation dz_extra_lbits := (116)%Z (only parsing).   
Notation d_fa_n := (0x49c6c)%Z (only parsing). Notation dz_fa_n := (4)%Z (only parsing).   
Notation d_fa_ready := (0x738bc)%Z (only parsing). Notation dz_fa_ready := (1)%Z (only parsing).   
Notation d_fabsent := (0x175f28)%Z (only parsing). Notation dz_fabsent := (1)%Z (only parsing).   
Notation d_fbytes := (0x74f28)%Z (only parsing). Notation dz_fbytes := (1048576)%Z (only parsing).   
Notation d_fds := (0x175f80)%Z (only parsing). Notation dz_fds := (1536)%Z (only parsing).   
Notation d_fsize := (0x175f30)%Z (only parsing). Notation dz_fsize := (8)%Z (only parsing).   
Notation d_ihdr := (0x738e0)%Z (only parsing). Notation dz_ihdr := (48)%Z (only parsing).   
Notation d_inflateBack__order := (0x13200)%Z (only parsing). Notation dz_inflateBack__order := (38)%Z (only parsing).   
Notation d_inflate__order := (0x1318c)%Z (only parsing). Notation dz_inflate__order := (38)%Z (only parsing).   
Notation d_inflate_table__dbase := (0x132a2)%Z (only parsing). Notation dz_inflate_table__dbase := (64)%Z (only parsing).   
Notation d_inflate_table__dext := (0x132e2)%Z (only parsing). Notation dz_inflate_table__dext := (64)%Z (only parsing).   
Notation d_inflate_table__lbase := (0x13226)%Z (only parsing). Notation dz_inflate_table__lbase := (62)%Z (only parsing).   
Notation d_inflate_table__lext := (0x13264)%Z (only parsing). Notation dz_inflate_table__lext := (62)%Z (only parsing).   
Notation d_lenfix := (0x13322)%Z (only parsing). Notation dz_lenfix := (2048)%Z (only parsing).   
Notation d_main_tls := (0x196660)%Z (only parsing). Notation dz_main_tls := (48)%Z (only parsing).   
Notation d_med_cnt_tab := (0x15067)%Z (only parsing). Notation dz_med_cnt_tab := (4)%Z (only parsing).   
Notation d_ofl_head := (0x196ae0)%Z (only parsing). Notation dz_ofl_head := (8)%Z (only parsing).   
Notation d_ofl_lock := (0x196ad8)%Z (only parsing). Notation dz_ofl_lock := (4)%Z (only parsing).   
Notation d_plan_len := (0x175f38)%Z (only parsing). Notation dz_plan_len := (24)%Z (only parsing).   
Notation d_plan_pos := (0x175f50)%Z (only parsing). Notation dz_plan_pos := (24)%Z (only parsing).   
Notation d_plan_tab := (0x74928)%Z (only parsing). Notation dz_plan_tab := (1536)%Z (only parsing).   
Notation d_program_invocation_name := (0x1966b0)%Z (only parsing). Notation dz_program_invocation_name := (8)%Z (only parsing).   
Notation d_program_invocation_short_name := (0x1966a8)%Z (only parsing). Notation dz_program_invocation_short_name := (8)%Z (only parsing).   
Notation d_read_stage := (0x39c69)%Z (only parsing). Notation dz_read_stage := (65536)%Z (only parsing).   
Notation d_sc_astr := (0x69c71)%Z (only parsing). Notation dz_sc_astr := (40001)%Z (only parsing).   
Notation d_sc_dict := (0x738d0)%Z (only parsing). Notation dz_sc_dict := (8)%Z (only parsing).   
Notation d_sc_file := (0x51c70)%Z (only parsing). Notation dz_sc_file := (65536)%Z (only parsing).   
Notation d_sc_in := (0x738c0)%Z (only parsing). Notation dz_sc_in := (8)%Z (only parsing).   
Notation d_sc_io := (0x61c70)%Z (only parsing). Notation dz_sc_io := (32769)%Z (only parsing).   
Notation d_sc_out := (0x738c8)%Z (only parsing). Notation dz_sc_out := (8)%Z (only parsing).   
Notation d_sc_win := (0x738d8)%Z (only parsing). Notation dz_sc_win := (8)%Z (only parsing).   
Notation d_ser_win := (0x49c70)%Z (only parsing). Notation dz_ser_win := (32768)%Z (only parsing).   
Notation d_short_tab := (0x14600)%Z (only parsing). Notation dz_short_tab := (192)%Z (only parsing).   
Notation d_sink := (0x174f28)%Z (only parsing). Notation dz_sink := (4096)%Z (only parsing).   
Notation d_small_cnt_tab := (0x1504c)%Z (only parsing). Notation dz_small_cnt_tab := (27)%Z (only parsing).   
Notation d_states := (0x151b4)%Z (only parsing). Notation dz_states := (464)%Z (only parsing).   
Notation d_static_bl_desc := (0x38918)%Z (only parsing). Notation dz_static_bl_desc := (32)%Z (only parsing).   
Notation d_static_d_desc := (0x388f8)%Z (only parsing). Notation dz_static_d_desc := (32)%Z (only parsing).   
Notation d_static_dtree := (0x14322)%Z (only parsing). Notation dz_static_dtree := (120)%Z (only parsing).   
Notation d_static_init_tls__msg := (0x146c0)%Z (only parsing). Notation dz_static_init_tls__msg := (92)%Z (only parsing).   
Notation d_static_l_desc := (0x388d8)%Z (only parsing). Notation dz_static_l_desc := (32)%Z (only parsing).   
Notation d_static_ltree := (0x13ea2)%Z (only parsing). Notation dz_static_ltree := (1152)%Z (only parsing).   
Notation d_stderr := (0x38988)%Z (only parsing). Notation dz_stderr := (8)%Z (only parsing).   
Notation d_stderr__buf := (0x196ae8)%Z (only parsing). Notation dz_stderr__buf := (8)%Z (only parsing).   
Notation d_stdout := (0x38990)%Z (only parsing). Notation dz_stdout := (8)%Z (only parsing).   
Notation d_stdout__buf := (0x196af0)%Z (only parsing). Notation dz_stdout__buf := (1032)%Z (only parsing).   
Notation d_tramp_armed := (0x74910)%Z (only parsing). Notation dz_tramp_armed := (1)%Z (only parsing).   
Notation d_tramp_bits32 := (0x74914)%Z (only parsing). Notation dz_tramp_bits32 := (4)%Z (only parsing).   
Notation d_tramp_ext := (0x73910)%Z (only parsing). Notation dz_tramp_ext := (4096)%Z (only parsing).   
Notation d_tramp_ext_len := (0x74920)%Z (only parsing). Notation dz_tramp_ext_len := (8)%Z (only parsing).   
Notation d_tramp_n := (0x74918)%Z (only parsing). Notation dz_tramp_n := (4)%Z (only parsing).   
Notation d_x2n_table := (0x12f58)%Z (only parsing). Notation dz_x2n_table := (128)%Z (only parsing).   
Notation d_xdigits := (0x15384)%Z (only parsing). Notation dz_xdigits := (16)%Z (only parsing).   
Notation d_z_errmsg := (0x38938)%Z (only parsing). Notation dz_z_errmsg := (80)%Z (only parsing).   

 
Notation a___do_fini_1 := (0x389c8)%Z (only parsing).   
Notation a___do_fini_2 := (0x389d0)%Z (only parsing).   
Notation a___do_init_1 := (0x389c0)%Z (only parsing).   
Notation a___fe_getround_1 := (0x15394)%Z (only parsing).   
Notation a___init_libc_1 := (0x389f0)%Z (only parsing).   
Notation a___init_libc_2 := (0x107ba)%Z (only parsing).   
Notation a___init_libc_3 := (0x389f8)%Z (only parsing).   
Notation a___init_libc_4 := (0x38a00)%Z (only parsing).   
Notation a___init_libc_5 := (0x117e7)%Z (only parsing).   
Notation a___init_ssp_1 := (0x38a18)%Z (only parsing).   
Notation a___init_tls_1 := (0x389a0)%Z (only parsing).   
Notation a___libc_exit_fini_1 := (0x38a20)%Z (only parsing).   
Notation a___libc_exit_fini_2 := (0x38a28)%Z (only parsing).   
Notation a___libc_malloc_impl_1 := (0x14fcc)%Z (only parsing).   
Notation a___libc_start_init_1 := (0x38a08)%Z (only parsing).   
Notation a___libc_start_init_2 := (0x38a10)%Z (only parsing).   
Notation a___malloc_alloc_meta_1 := (0x38a18)%Z (only parsing).   
Notation a___stdio_write_1 := (0x38a18)%Z (only parsing).   
Notation a___stdout_write_1 := (0x38a18)%Z (only parsing).   
Notation a__start_c_1 := (0x389a8)%Z (only parsing).   
Notation a__start_c_2 := (0x389b0)%Z (only parsing).   
Notation a__start_c_3 := (0x389b8)%Z (only parsing).   
Notation a_adler32_combine_1 := (0x11808)%Z (only parsing).   
Notation a_adler32_z_1 := (0x11808)%Z (only parsing).   
Notation a_alloc_slot_1 := (0x38a18)%Z (only parsing).   
Notation a_alloc_slot_2 := (0x14fcc)%Z (only parsing).   
Notation a_compress2_z_1 := (0x10b3d)%Z (only parsing).   
Notation a_deflate_1 := (0x11888)%Z (only parsing).   
Notation a_deflate_2 := (0x389e8)%Z (only parsing).   
Notation a_deflateBound_z_1 := (0x11888)%Z (only parsing).   
Notation a_deflateCopy_1 := (0x11888)%Z (only parsing).   
Notation a_deflateEnd_1 := (0x11888)%Z (only parsing).   
Notation a_deflateGetDictionary_1 := (0x11888)%Z (only parsing).   
Notation a_deflateInit2__1 := (0x389e8)%Z (only parsing).   
Notation a_deflateParams_1 := (0x11888)%Z (only parsing).   
Notation a_deflatePending_1 := (0x11888)%Z (only parsing).   
Notation a_deflatePrime_1 := (0x11888)%Z (only parsing).   
Notation a_deflateResetKeep_1 := (0x11888)%Z (only parsing).   
Notation a_deflateSetDictionary_1 := (0x11888)%Z (only parsing).   
Notation a_deflateSetHeader_1 := (0x11888)%Z (only parsing).   
Notation a_deflateTune_1 := (0x11888)%Z (only parsing).   
Notation a_dsl_op_name_1 := (0x11a94)%Z (only parsing).   
Notation a_dsl_op_name_2 := (0x10586)%Z (only parsing).   
Notation a_dsl_report_1 := (0x11878)%Z (only parsing).   
Notation a_dsl_report_2 := (0x10bef)%Z (only parsing).   
Notation a_dsl_serialize_1 := (0x119d4)%Z (only parsing).   
Notation a_dsl_step_1 := (0x11298)%Z (only parsing).   
Notation a_dsl_step_2 := (0x118b4)%Z (only parsing).   
Notation a_dsl_step_3 := (0x1121e)%Z (only parsing).   
Notation a_dsl_step_4 := (0x10d6c)%Z (only parsing).   
Notation a_dsl_step_5 := (0x103e7)%Z (only parsing).   
Notation a_dsl_step_6 := (0x10bd7)%Z (only parsing).   
Notation a_dsl_step_7 := (0x10a9d)%Z (only parsing).   
Notation a_dsl_step_8 := (0x111ee)%Z (only parsing).   
Notation a_dsl_step_9 := (0x11730)%Z (only parsing).   
Notation a_dsl_step_10 := (0x1041a)%Z (only parsing).   
Notation a_dsl_step_11 := (0x10f7a)%Z (only parsing).   
Notation a_dsl_step_12 := (0x11432)%Z (only parsing).   
Notation a_dsl_step_13 := (0x111c6)%Z (only parsing).   
Notation a_dsl_step_14 := (0x119b4)%Z (only parsing).   
Notation a_dsl_step_15 := (0x111eb)%Z (only parsing).   
Notation a_dsl_step_16 := (0x11810)%Z (only parsing).   
Notation a_dsl_step_17 := (0x10f36)%Z (only parsing).   
Notation a_dsl_step_18 := (0x105df)%Z (only parsing).   
Notation a_dsl_step_19 := (0x10b41)%Z (only parsing).   
Notation a_dsl_step_20 := (0x10cf9)%Z (only parsing).   
Notation a_dsl_step_21 := (0x10ce1)%Z (only parsing).   
Notation a_dsl_step_22 := (0x1123b)%Z (only parsing).   
Notation a_dsl_step_23 := (0x11450)%Z (only parsing).   
Notation a_dsl_step_24 := (0x10862)%Z (only parsing).   
Notation a_dsl_step_25 := (0x109d9)%Z (only parsing).   
Notation a_dsl_step_26 := (0x11674)%Z (only parsing).   
Notation a_dsl_step_27 := (0x105ba)%Z (only parsing).   
Notation a_dsl_step_28 := (0x11828)%Z (only parsing).   
Notation a_dsl_step_29 := (0x11820)%Z (only parsing).   
Notation a_dsl_step_30 := (0x10a28)%Z (only parsing).   
Notation a_dsl_step_31 := (0x11818)%Z (only parsing).   
Notation a_dsl_step_32 := (0x10484)%Z (only parsing).   
Notation a_dsl_step_33 := (0x1087a)%Z (only parsing).   
Notation a_dsl_step_34 := (0x1131d)%Z (only parsing).   
Notation a_dsl_step_35 := (0x10bde)%Z (only parsing).   
Notation a_dsl_step_36 := (0x10d2b)%Z (only parsing).   
Notation a_dsl_step_37 := (0x106bb)%Z (only parsing).   
Notation a_dsl_step_38 := (0x1096b)%Z (only parsing).   
Notation a_dsl_step_39 := (0x103c3)%Z (only parsing).   
Notation a_dsl_step_40 := (0x1135f)%Z (only parsing).   
Notation a_dsl_step_41 := (0x10539)%Z (only parsing).   
Notation a_dsl_step_42 := (0x11688)%Z (only parsing).   
Notation a_dsl_step_43 := (0x11545)%Z (only parsing).   
Notation a_dsl_step_44 := (0x11262)%Z (only parsing).   
Notation a_dsl_step_45 := (0x11534)%Z (only parsing).   
Notation a_dsl_step_46 := (0x10abd)%Z (only parsing).   
Notation a_dsl_step_47 := (0x104ac)%Z (only parsing).   
Notation a_dsl_step_48 := (0x119a0)%Z (only parsing).   
Notation a_dsl_step_49 := (0x10b3d)%Z (only parsing).   
Notation a_dsl_step_50 := (0x10a75)%Z (only parsing).   
Notation a_dsl_step_51 := (0x10c68)%Z (only parsing).   
Notation a_dsl_step_52 := (0x10c30)%Z (only parsing).   
Notation a_dsl_step_53 := (0x105ef)%Z (only parsing).   
Notation a_dsl_step_54 := (0x1072a)%Z (only parsing).   
Notation a_dsl_step_55 := (0x11242)%Z (only parsing).   
Notation a_dsl_step_56 := (0x1069d)%Z (only parsing).   
Notation a_dsl_step_57 := (0x10802)%Z (only parsing).   
Notation a_dsl_step_58 := (0x103a3)%Z (only parsing).   
Notation a_dsl_step_59 := (0x107f9)%Z (only parsing).   
Notation a_dsl_step_60 := (0x10e8e)%Z (only parsing).   
Notation a_dsl_step_61 := (0x11590)%Z (only parsing).   
Notation a_dsl_step_62 := (0x115c7)%Z (only parsing).   
Notation a_dsl_step_63 := (0x11755)%Z (only parsing).   
Notation a_dsl_step_64 := (0x10385)%Z (only parsing).   
Notation a_dsl_step_65 := (0x11046)%Z (only parsing).   
Notation a_dsl_step_66 := (0x11131)%Z (only parsing).   
Notation a_dsl_step_67 := (0x11878)%Z (only parsing).   
Notation a_dsl_step_68 := (0x10298)%Z (only parsing).   
Notation a_dsl_step_69 := (0x10693)%Z (only parsing).   
Notation a_dsl_step_70 := (0x117b6)%Z (only parsing).   
Notation a_dsl_step_71 := (0x110d5)%Z (only parsing).   
Notation a_dsl_step_72 := (0x1089e)%Z (only parsing).   
Notation a_dsl_step_73 := (0x110ea)%Z (only parsing).   
Notation a_dsl_step_74 := (0x111a5)%Z (only parsing).   
Notation a_dsl_step_75 := (0x10f07)%Z (only parsing).   
Notation a_dsl_step_76 := (0x112e6)%Z (only parsing).   
Notation a_dsl_step_77 := (0x116c7)%Z (only parsing).   
Notation a_dsl_step_78 := (0x11a78)%Z (only parsing).   
Notation a_dsl_step_79 := (0x1093b)%Z (only parsing).   
Notation a_dsl_step_80 := (0x10d00)%Z (only parsing).   
Notation a_dsl_step_81 := (0x10c34)%Z (only parsing).   
Notation a_dsl_step_82 := (0x114b5)%Z (only parsing).   
Notation a_dsl_step_83 := (0x11800)%Z (only parsing).   
Notation a_dsl_step_84 := (0x109fd)%Z (only parsing).   
Notation a_dsl_step_85 := (0x10b72)%Z (only parsing).   
Notation a_dsl_step_86 := (0x11077)%Z (only parsing).   
Notation a_dsl_step_87 := (0x110e7)%Z (only parsing).   
Notation a_dsl_step_88 := (0x106d8)%Z (only parsing).   
Notation a_dsl_step_89 := (0x10cfd)%Z (only parsing).   
Notation a_dsl_step_90 := (0x10567)%Z (only parsing).   
Notation a_dsl_step_91 := (0x11324)%Z (only parsing).   
Notation a_dsl_step_92 := (0x1040d)%Z (only parsing).   
Notation a_dsl_step_93 := (0x10eb6)%Z (only parsing).   
Notation a_dsl_step_94 := (0x10745)%Z (only parsing).   
Notation a_dsl_step_95 := (0x10ebb)%Z (only parsing).   
Notation a_dsl_step_96 := (0x1144b)%Z (only parsing).   
Notation a_dsl_step_97 := (0x10699)%Z (only parsing).   
Notation a_dsl_step_98 := (0x10b9d)%Z (only parsing).   
Notation a_dsl_step_99 := (0x107bb)%Z (only parsing).   
Notation a_dsl_take_1 := (0x107ba)%Z (only parsing).   
Notation a_dsl_vnote_v_1 := (0x389e0)%Z (only parsing).   
Notation a_fmt_fp_1 := (0x38a18)%Z (only parsing).   
Notation a_fmt_fp_2 := (0x10700)%Z (only parsing).   
Notation a_fmt_fp_3 := (0x117f8)%Z (only parsing).   
Notation a_fmt_fp_4 := (0x10c30)%Z (only parsing).   
Notation a_fmt_fp_5 := (0x1158c)%Z (only parsing).   
Notation a_fmt_fp_6 := (0x10ff6)%Z (only parsing).   
Notation a_fmt_fp_7 := (0x11530)%Z (only parsing).   
Notation a_fmt_fp_8 := (0x11870)%Z (only parsing).   
Notation a_fmt_fp_9 := (0x11850)%Z (only parsing).   
Notation a_fmt_fp_10 := (0x11838)%Z (only parsing).   
Notation a_fmt_fp_11 := (0x11868)%Z (only parsing).   
Notation a_fmt_fp_12 := (0x1085b)%Z (only parsing).   
Notation a_fprintf_1 := (0x38a18)%Z (only parsing).   
Notation a_frexpl_1 := (0x11890)%Z (only parsing).   
Notation a_gz_comp_1 := (0x10d45)%Z (only parsing).   
Notation a_gz_decomp_1 := (0x10812)%Z (only parsing).   
Notation a_gz_decomp_2 := (0x115d0)%Z (only parsing).   
Notation a_gz_decomp_3 := (0x11110)%Z (only parsing).   
Notation a_gz_decomp_4 := (0x104cc)%Z (only parsing).   
Notation a_gz_error_1 := (0x114ae)%Z (only parsing).   
Notation a_gz_error_2 := (0x115de)%Z (only parsing).   
Notation a_gz_fetch_1 := (0x10304)%Z (only parsing).   
Notation a_gz_init_1 := (0x115d0)%Z (only parsing).   
Notation a_gz_init_2 := (0x10b3d)%Z (only parsing).   
Notation a_gz_look_1 := (0x10b3d)%Z (only parsing).   
Notation a_gz_look_2 := (0x115d0)%Z (only parsing).   
Notation a_gz_open_1 := (0x12fd8)%Z (only parsing).   
Notation a_gz_open_2 := (0x10cfd)%Z (only parsing).   
Notation a_gz_read_1 := (0x104cc)%Z (only parsing).   
Notation a_gzdopen_1 := (0x10788)%Z (only parsing).   
Notation a_gzerror_1 := (0x115d0)%Z (only parsing).   
Notation a_gzerror_2 := (0x107ba)%Z (only parsing).   
Notation a_gzfread_1 := (0x10fb6)%Z (only parsing).   
Notation a_gzfwrite_1 := (0x10fb6)%Z (only parsing).   
Notation a_gzgets_1 := (0x104cc)%Z (only parsing).   
Notation a_gzputs_1 := (0x10839)%Z (only parsing).   
Notation a_gzread_1 := (0x114fb)%Z (only parsing).   
Notation a_gzungetc_1 := (0x10fd7)%Z (only parsing).   
Notation a_gzungetc_2 := (0x104cc)%Z (only parsing).   
Notation a_gzvprintf_1 := (0x1155d)%Z (only parsing).   
Notation a_gzwrite_1 := (0x1099b)%Z (only parsing).   
Notation a_inflate_1 := (0x13110)%Z (only parsing).   
Notation a_inflate_2 := (0x109c0)%Z (only parsing).   
Notation a_inflate_3 := (0x117ce)%Z (only parsing).   
Notation a_inflate_4 := (0x108cc)%Z (only parsing).   
Notation a_inflate_5 := (0x106e3)%Z (only parsing).   
Notation a_inflate_6 := (0x10d86)%Z (only parsing).   
Notation a_inflate_7 := (0x115e1)%Z (only parsing).   
Notation a_inflate_8 := (0x1109c)%Z (only parsing).   
Notation a_inflate_9 := (0x113da)%Z (only parsing).   
Notation a_inflate_10 := (0x11830)%Z (only parsing).   
Notation a_inflate_11 := (0x113c3)%Z (only parsing).   
Notation a_inflate_12 := (0x1151a)%Z (only parsing).   
Notation a_inflate_13 := (0x11162)%Z (only parsing).   
Notation a_inflate_14 := (0x115fc)%Z (only parsing).   
Notation a_inflate_15 := (0x1178a)%Z (only parsing).   
Notation a_inflate_16 := (0x10790)%Z (only parsing).   
Notation a_inflate_17 := (0x104fd)%Z (only parsing).   
Notation a_inflate_18 := (0x11327)%Z (only parsing).   
Notation a_inflate_19 := (0x1114e)%Z (only parsing).   
Notation a_inflate_20 := (0x104e3)%Z (only parsing).   
Notation a_inflateBack_1 := (0x131b4)%Z (only parsing).   
Notation a_inflateBack_2 := (0x10d86)%Z (only parsing).   
Notation a_inflateBack_3 := (0x106e3)%Z (only parsing).   
Notation a_inflateBack_4 := (0x117ce)%Z (only parsing).   
Notation a_inflateBack_5 := (0x1109c)%Z (only parsing).   
Notation a_inflateBack_6 := (0x108cc)%Z (only parsing).   
Notation a_inflateBack_7 := (0x113da)%Z (only parsing).   
Notation a_inflateBack_8 := (0x1151a)%Z (only parsing).   
Notation a_inflateBack_9 := (0x104e3)%Z (only parsing).   
Notation a_inflateBack_10 := (0x11327)%Z (only parsing).   
Notation a_inflateBack_11 := (0x10790)%Z (only parsing).   
Notation a_inflateBack_12 := (0x104fd)%Z (only parsing).   
Notation a_inflate_fast_1 := (0x11327)%Z (only parsing).   
Notation a_inflate_fast_2 := (0x10790)%Z (only parsing).   
Notation a_inflate_fast_3 := (0x104fd)%Z (only parsing).   
Notation a_main_1 := (0x389d8)%Z (only parsing).   
Notation a_main_2 := (0x108e8)%Z (only parsing).   
Notation a_main_3 := (0x11611)%Z (only parsing).   
Notation a_main_4 := (0x108f9)%Z (only parsing).   
Notation a_main_5 := (0x11414)%Z (only parsing).   
Notation a_main_6 := (0x10ffa)%Z (only parsing).   
Notation a_main_7 := (0x107a6)%Z (only parsing).   
Notation a_main_8 := (0x113ff)%Z (only parsing).   
Notation a_memchr_1 := (0x11858)%Z (only parsing).   
Notation a_memchr_2 := (0x11840)%Z (only parsing).   
Notation a_nontrivial_free_1 := (0x38a18)%Z (only parsing).   
Notation a_note_msg_1 := (0x10d2b)%Z (only parsing).   
Notation a_note_msg_2 := (0x10cb3)%Z (only parsing).   
Notation a_open_1 := (0x38a18)%Z (only parsing).   
Notation a_pad_1 := (0x38a18)%Z (only parsing).   
Notation a_pop_arg_1 := (0x1516c)%Z (only parsing).   
Notation a_printf_core_1 := (0x38a18)%Z (only parsing).   
Notation a_printf_core_2 := (0x1506c)%Z (only parsing).   
Notation a_printf_core_3 := (0x10312)%Z (only parsing).   
Notation a_printf_core_4 := (0x117f1)%Z (only parsing).   
Notation a_printf_core_5 := (0x1514c)%Z (only parsing).   
Notation a_report_ihdr_1 := (0x102c9)%Z (only parsing).   
Notation a_report_ihdr_2 := (0x1135b)%Z (only parsing).   
Notation a_report_ihdr_3 := (0x1177e)%Z (only parsing).   
Notation a_report_ihdr_4 := (0x10aec)%Z (only parsing).   
Notation a_report_ihdr_5 := (0x10990)%Z (only parsing).   
Notation a_scalbn_1 := (0x11860)%Z (only parsing).   
Notation a_scalbn_2 := (0x11880)%Z (only parsing).   
Notation a_snprintf_1 := (0x38a18)%Z (only parsing).   
Notation a_strlen_1 := (0x11858)%Z (only parsing).   
Notation a_strlen_2 := (0x11840)%Z (only parsing).   
Notation a_target_run_1 := (0x11848)%Z (only parsing).   
Notation a_target_run_2 := (0x11878)%Z (only parsing).   
Notation a_target_run_3 := (0x389e0)%Z (only parsing).   
Notation a_target_run_4 := (0x116d0)%Z (only parsing).   
Notation a_target_run_5 := (0x1142b)%Z (only parsing).   
Notation a_target_run_6 := (0x107ba)%Z (only parsing).   
Notation a_target_run_7 := (0x116e9)%Z (only parsing).   
Notation a_target_run_8 := (0x1059e)%Z (only parsing).   
Notation a_target_run_9 := (0x1066b)%Z (only parsing).   
Notation a_target_run_10 := (0x11179)%Z (only parsing).   
Notation a_target_run_11 := (0x11898)%Z (only parsing).   
Notation a_target_run_12 := (0x11631)%Z (only parsing).   
Notation a_target_run_13 := (0x1063a)%Z (only parsing).   
Notation a_target_run_14 := (0x110af)%Z (only parsing).   
Notation a_target_run_15 := (0x11343)%Z (only parsing).   
Notation a_target_run_16 := (0x10468)%Z (only parsing).   
Notation a_target_run_17 := (0x10b04)%Z (only parsing).   
Notation a_target_run_18 := (0x10713)%Z (only parsing).   
Notation a_target_run_19 := (0x10652)%Z (only parsing).   
Notation a_target_run_20 := (0x1085d)%Z (only parsing).   
Notation a_target_run_21 := (0x10446)%Z (only parsing).   
Notation a_target_run_22 := (0x10e0f)%Z (only parsing).   
Notation a_target_run_23 := (0x10b1d)%Z (only parsing).   
Notation a_target_run_24 := (0x110d0)%Z (only parsing).   
Notation a_target_run_25 := (0x1101b)%Z (only parsing).   
Notation a_target_run_26 := (0x11186)%Z (only parsing).   
Notation a_target_run_27 := (0x10e61)%Z (only parsing).   
Notation a_target_run_28 := (0x10919)%Z (only parsing).   
Notation a_target_run_29 := (0x1061b)%Z (only parsing).   
Notation a_target_run_30 := (0x1164b)%Z (only parsing).   
Notation a_target_run_31 := (0x10c09)%Z (only parsing).   
Notation a_target_run_32 := (0x1031c)%Z (only parsing).   
Notation a_target_run_33 := (0x10cbf)%Z (only parsing).   
Notation a_target_run_34 := (0x1051b)%Z (only parsing).   
Notation a_target_run_35 := (0x10e2f)%Z (only parsing).   
Notation a_target_run_36 := (0x10343)%Z (only parsing).   
Notation a_target_run_37 := (0x10edf)%Z (only parsing).   
Notation a_target_run_38 := (0x10dba)%Z (only parsing).   
Notation a_target_run_39 := (0x117a9)%Z (only parsing).   
Notation a_tramp_sys_close_1 := (0x11810)%Z (only parsing).   
Notation a_tramp_sys_read_1 := (0x145d4)%Z (only parsing).   
Notation a_tramp_sys_write_1 := (0x145e8)%Z (only parsing).   
Notation a_tramp_sysm_file_digest_1 := (0x11878)%Z (only parsing).   
Notation a_uncompress2_z_1 := (0x10b3d)%Z (only parsing).   
Notation a_vfprintf_1 := (0x38a18)%Z (only parsing).   
Notation a_vsnprintf_1 := (0x38a18)%Z (only parsing).   
Notation a_want_def_1 := (0x10b3d)%Z (only parsing).   
Notation a_want_def_2 := (0x1075f)%Z (only parsing).   
Notation a_want_inf_1 := (0x11800)%Z (only parsing).   
Notation a_want_inf_2 := (0x10b3d)%Z (only parsing).   
Notation a_want_inf_3 := (0x10588)%Z (only parsing).   
Notation a_zlibVersion_1 := (0x10b3d)%Z (only parsing).   

 
Notation p___do_fini__10 := (0x39794)%Z (only parsing).
Notation p___do_fini__2c := (0x397b0)%Z (only parsing).
Notation p___do_fini__3c := (0x387c0)%Z (only parsing).
Notation p___do_fini__4c := (0x397d0)%Z (only parsing).
Notation p___do_fini__60 := (0x387e4)%Z (only parsing).
Notation p___do_fini__70 := (0x157f4)%Z (only parsing).
Notation p___do_init__10 := (0x39720)%Z (only parsing).
Notation p___do_init__2c := (0x3973c)%Z (only parsing).
Notation p___do_init__3c := (0x3874c)%Z (only parsing).
Notation p___do_init__4c := (0x1575c)%Z (only parsing).
Notation p___do_init__54 := (0x39764)%Z (only parsing).
Notation p___fe_getround__14 := (0x14f4c)%Z (only parsing).
Notation p___init_libc__2c := (0x387d0)%Z (only parsing).
Notation p___init_libc__44 := (0x1967e8)%Z (only parsing).
Notation p___init_libc__94 := (0x196838)%Z (only parsing).
Notation p___init_libc__a0 := (0x196844)%Z (only parsing).
Notation p___init_libc__ac := (0x196850)%Z (only parsing).
Notation p___init_libc__c8 := (0x1086c)%Z (only parsing).
Notation p___init_libc__d0 := (0x38874)%Z (only parsing).
Notation p___init_libc__d8 := (0x3887c)%Z (only parsing).
Notation p___init_libc__188 := (0x1192c)%Z (only parsing).
Notation p___init_libc__1b8 := (0x1195c)%Z (only parsing).
Notation p___init_libc__1e8 := (0x1198c)%Z (only parsing).
Notation p___init_ssp__10 := (0x38f90)%Z (only parsing).
Notation p___init_ssp__24 := (0x38fa4)%Z (only parsing).
Notation p___init_ssp__3c := (0x38fbc)%Z (only parsing).
Notation p___init_tls__24 := (0x196ae8)%Z (only parsing).
Notation p___init_tls__2c := (0x196af0)%Z (only parsing).
Notation p___init_tls__40 := (0x39b04)%Z (only parsing).
Notation p___init_tls__50 := (0x38b14)%Z (only parsing).
Notation p___init_tls__170 := (0x14c34)%Z (only parsing).
Notation p___init_tls__1a0 := (0x176c64)%Z (only parsing).
Notation p___init_tls__248 := (0x196d0c)%Z (only parsing).
Notation p___init_tls__270 := (0x196d34)%Z (only parsing).
Notation p___libc_exit_fini__10 := (0x38dd0)%Z (only parsing).
Notation p___libc_exit_fini__14 := (0x38dd4)%Z (only parsing).
Notation p___libc_free__54 := (0x15084)%Z (only parsing).
Notation p___libc_free__100 := (0x196130)%Z (only parsing).
Notation p___libc_free__154 := (0x196184)%Z (only parsing).
Notation p___libc_free__17c := (0x1961ac)%Z (only parsing).
Notation p___libc_malloc_impl__68 := (0x196a24)%Z (only parsing).
Notation p___libc_malloc_impl__a0 := (0x196a5c)%Z (only parsing).
Notation p___libc_malloc_impl__ac := (0x196a68)%Z (only parsing).
Notation p___libc_malloc_impl__e4 := (0x14aa0)%Z (only parsing).
Notation p___libc_malloc_impl__154 := (0x14b10)%Z (only parsing).
Notation p___libc_malloc_impl__1f4 := (0x196bb0)%Z (only parsing).
Notation p___libc_malloc_impl__200 := (0x196bbc)%Z (only parsing).
Notation p___libc_malloc_impl__24c := (0x196c08)%Z (only parsing).
Notation p___libc_malloc_impl__360 := (0x196d1c)%Z (only parsing).
Notation p___libc_start_init__14 := (0x389e4)%Z (only parsing).
Notation p___libc_start_init__18 := (0x389e8)%Z (only parsing).
Notation p___libc_start_main__34 := (0x2fa50)%Z (only parsing).
Notation p___lock__0 := (0x196460)%Z (only parsing).
Notation p___malloc_alloc_meta__1c := (0x38700)%Z (only parsing).
Notation p___malloc_alloc_meta__28 := (0x19670c)%Z (only parsing).
Notation p___malloc_alloc_meta__38 := (0x19671c)%Z (only parsing).
Notation p___mprotect__8 := (0x196818)%Z (only parsing).
Notation p___ofl_lock__c := (0x196e54)%Z (only parsing).
Notation p___stdio_exit__18 := (0x196b60)%Z (only parsing).
Notation p___stdio_exit__74 := (0x39bbc)%Z (only parsing).
Notation p___stdio_exit__d0 := (0x39c18)%Z (only parsing).
Notation p___stdio_exit_needed__18 := (0x196b60)%Z (only parsing).
Notation p___stdio_exit_needed__74 := (0x39bbc)%Z (only parsing).
Notation p___stdio_exit_needed__d0 := (0x39c18)%Z (only parsing).
Notation p___stdio_write__2c := (0x38f34)%Z (only parsing).
Notation p___stdout_write__c := (0x390ac)%Z (only parsing).
Notation p___stdout_write__20 := (0x320c0)%Z (only parsing).
Notation p__start__0 := (0x106c8)%Z (only parsing).
Notation p__start__c := (0x6d4)%Z (only parsing).
Notation p__start_c__4 := (0x386e8)%Z (only parsing).
Notation p__start_c__8 := (0x386ec)%Z (only parsing).
Notation p__start_c__c := (0x386f0)%Z (only parsing).
Notation p__tr_flush_block__628 := (0x13c84)%Z (only parsing).
Notation p__tr_flush_block__62c := (0x13c88)%Z (only parsing).
Notation p__tr_flush_block__7fc := (0x13e58)%Z (only parsing).
Notation p__tr_init__c := (0x38120)%Z (only parsing).
Notation p__tr_init__10 := (0x38124)%Z (only parsing).
Notation p__tr_init__14 := (0x38128)%Z (only parsing).
Notation p_adler32_combine__4 := (0x11090)%Z (only parsing).
Notation p_adler32_z__a8 := (0x11d64)%Z (only parsing).
Notation p_adler32_z__10c := (0x11dc8)%Z (only parsing).
Notation p_alloc_slot__38 := (0x38d64)%Z (only parsing).
Notation p_alloc_slot__48 := (0x196d74)%Z (only parsing).
Notation p_alloc_slot__1c8 := (0x14ef4)%Z (only parsing).
Notation p_alloc_slot__1e4 := (0x14f10)%Z (only parsing).
Notation p_alloc_slot__208 := (0x195f34)%Z (only parsing).
Notation p_alloc_slot__220 := (0x14f4c)%Z (only parsing).
Notation p_alloc_slot__250 := (0x14f7c)%Z (only parsing).
Notation p_alloc_slot__368 := (0x15094)%Z (only parsing).
Notation p_alloc_slot__4dc := (0x15208)%Z (only parsing).
Notation p_build_mode__b4 := (0x11b44)%Z (only parsing).
Notation p_build_mode__12c := (0x11bbc)%Z (only parsing).
Notation p_compress2_z__5c := (0x111f0)%Z (only parsing).
Notation p_compress_block__3c := (0x139a8)%Z (only parsing).
Notation p_compress_block__1d0 := (0x14b3c)%Z (only parsing).
Notation p_compress_block__1d4 := (0x14b40)%Z (only parsing).
Notation p_compress_block__280 := (0x13bec)%Z (only parsing).
Notation p_compress_block__318 := (0x13c84)%Z (only parsing).
Notation p_compress_block__31c := (0x14c88)%Z (only parsing).
Notation p_crc32_combine__30 := (0x12b50)%Z (only parsing).
Notation p_crc32_combine_gen__14 := (0x12a0c)%Z (only parsing).
Notation p_crc32_z__34 := (0x113bc)%Z (only parsing).
Notation p_crc32_z__d0 := (0x12458)%Z (only parsing).
Notation p_deflate__5c := (0x11f34)%Z (only parsing).
Notation p_deflate__a0 := (0x38f78)%Z (only parsing).
Notation p_deflate__180 := (0x39058)%Z (only parsing).
Notation p_deflate__1b8 := (0x39090)%Z (only parsing).
Notation p_deflate__4f0 := (0x383c8)%Z (only parsing).
Notation p_deflate__d2c := (0x38c04)%Z (only parsing).
Notation p_deflateBound_z__a0 := (0x110a4)%Z (only parsing).
Notation p_deflateCopy__98 := (0x114cc)%Z (only parsing).
Notation p_deflateEnd__48 := (0x11fb8)%Z (only parsing).
Notation p_deflateGetDictionary__4c := (0x11848)%Z (only parsing).
Notation p_deflateInit2___94 := (0x2eccc)%Z (only parsing).
Notation p_deflateInit2___ac := (0x2ece4)%Z (only parsing).
Notation p_deflateInit2___2e4 := (0x38f1c)%Z (only parsing).
Notation p_deflateParams__70 := (0x11d58)%Z (only parsing).
Notation p_deflateParams__ac := (0x38d94)%Z (only parsing).
Notation p_deflateParams__1b4 := (0x38e9c)%Z (only parsing).
Notation p_deflatePending__40 := (0x11b04)%Z (only parsing).
Notation p_deflatePrime__68 := (0x11bd4)%Z (only parsing).
Notation p_deflateReset__90 := (0x38130)%Z (only parsing).
Notation p_deflateResetKeep__4c := (0x1192c)%Z (only parsing).
Notation p_deflateSetDictionary__88 := (0x1121c)%Z (only parsing).
Notation p_deflateSetHeader__40 := (0x11a84)%Z (only parsing).
Notation p_deflateTune__40 := (0x11fc4)%Z (only parsing).
Notation p_deflate_fast__5c := (0x13778)%Z (only parsing).
Notation p_deflate_fast__60 := (0x1377c)%Z (only parsing).
Notation p_deflate_rle__5c := (0x13e88)%Z (only parsing).
Notation p_deflate_rle__7c := (0x13ea8)%Z (only parsing).
Notation p_deflate_slow__234 := (0x13fd8)%Z (only parsing).
Notation p_deflate_slow__288 := (0x1402c)%Z (only parsing).
Notation p_dsl_op_name__14 := (0x11dd8)%Z (only parsing).
Notation p_dsl_op_name__2c := (0xfdf0)%Z (only parsing).
Notation p_dsl_report__8 := (0x11e04)%Z (only parsing).
Notation p_dsl_report__40 := (0x10e3c)%Z (only parsing).
Notation p_dsl_serialize__34 := (0x11428)%Z (only parsing).
Notation p_dsl_serialize__250 := (0x49644)%Z (only parsing).
Notation p_dsl_serialize__410 := (0x49804)%Z (only parsing).
Notation p_dsl_step__6c := (0x10aec)%Z (only parsing).
Notation p_dsl_step__a4 := (0x11b24)%Z (only parsing).
Notation p_dsl_step__e4 := (0x10b64)%Z (only parsing).
Notation p_dsl_step__10c := (0x10b8c)%Z (only parsing).
Notation p_dsl_step__1a0 := (0x61c20)%Z (only parsing).
Notation p_dsl_step__1dc := (0xfc5c)%Z (only parsing).
Notation p_dsl_step__20c := (0x10c8c)%Z (only parsing).
Notation p_dsl_step__298 := (0x11d18)%Z (only parsing).
Notation p_dsl_step__2cc := (0x10d4c)%Z (only parsing).
Notation p_dsl_step__320 := (0x10da0)%Z (only parsing).
Notation p_dsl_step__39c := (0x11e1c)%Z (only parsing).
Notation p_dsl_step__3f0 := (0xfe70)%Z (only parsing).
Notation p_dsl_step__448 := (0x10ec8)%Z (only parsing).
Notation p_dsl_step__594 := (0x74014)%Z (only parsing).
Notation p_dsl_step__5d0 := (0x11050)%Z (only parsing).
Notation p_dsl_step__60c := (0x6208c)%Z (only parsing).
Notation p_dsl_step__650 := (0x620d0)%Z (only parsing).
Notation p_dsl_step__678 := (0x110f8)%Z (only parsing).
Notation p_dsl_step__7b0 := (0x6a230)%Z (only parsing).
Notation p_dsl_step__7f0 := (0x11270)%Z (only parsing).
Notation p_dsl_step__80c := (0x1128c)%Z (only parsing).
Notation p_dsl_step__854 := (0x112d4)%Z (only parsing).
Notation p_dsl_step__914 := (0x11394)%Z (only parsing).
Notation p_dsl_step__adc := (0x1055c)%Z (only parsing).
Notation p_dsl_step__bd8 := (0x10658)%Z (only parsing).
Notation p_dsl_step__c20 := (0x106a0)%Z (only parsing).
Notation p_dsl_step__c5c := (0x736dc)%Z (only parsing).
Notation p_dsl_step__de8 := (0x73868)%Z (only parsing).
Notation p_dsl_step__e08 := (0x10888)%Z (only parsing).
Notation p_dsl_step__e38 := (0x118b8)%Z (only parsing).
Notation p_dsl_step__e54 := (0x738d4)%Z (only parsing).
Notation p_dsl_step__ecc := (0x1194c)%Z (only parsing).
Notation p_dsl_step__f04 := (0x73984)%Z (only parsing).
Notation p_dsl_step__f24 := (0x109a4)%Z (only parsing).
Notation p_dsl_step__f54 := (0x119d4)%Z (only parsing).
Notation p_dsl_step__1000 := (0x73a80)%Z (only parsing).
Notation p_dsl_step__119c := (0x10c1c)%Z (only parsing).
Notation p_dsl_step__11e0 := (0x11c60)%Z (only parsing).
Notation p_dsl_step__127c := (0x73cfc)%Z (only parsing).
Notation p_dsl_step__12bc := (0x10d3c)%Z (only parsing).
Notation p_dsl_step__1318 := (0x11d98)%Z (only parsing).
Notation p_dsl_step__1344 := (0x11dc4)%Z (only parsing).
Notation p_dsl_step__13b4 := (0x73e34)%Z (only parsing).
Notation p_dsl_step__1594 := (0x11014)%Z (only parsing).
Notation p_dsl_step__15e0 := (0x62060)%Z (only parsing).
Notation p_dsl_step__1618 := (0x11098)%Z (only parsing).
Notation p_dsl_step__166c := (0x730ec)%Z (only parsing).
Notation p_dsl_step__16b4 := (0x10134)%Z (only parsing).
Notation p_dsl_step__173c := (0x621bc)%Z (only parsing).
Notation p_dsl_step__1774 := (0x101f4)%Z (only parsing).
Notation p_dsl_step__1798 := (0x11218)%Z (only parsing).
Notation p_dsl_step__179c := (0x6221c)%Z (only parsing).
Notation p_dsl_step__17c0 := (0x62240)%Z (only parsing).
Notation p_dsl_step__185c := (0x112dc)%Z (only parsing).
Notation p_dsl_step__1884 := (0x11304)%Z (only parsing).
Notation p_dsl_step__1910 := (0x10390)%Z (only parsing).
Notation p_dsl_step__1974 := (0x103f4)%Z (only parsing).
Notation p_dsl_step__1a60 := (0x104e0)%Z (only parsing).
Notation p_dsl_step__1ae0 := (0x73560)%Z (only parsing).
Notation p_dsl_step__1cbc := (0x1173c)%Z (only parsing).
Notation p_dsl_step__1cd8 := (0x10758)%Z (only parsing).
Notation p_dsl_step__1cf8 := (0x11778)%Z (only parsing).
Notation p_dsl_step__1d44 := (0x117c4)%Z (only parsing).
Notation p_dsl_step__1d90 := (0x11810)%Z (only parsing).
Notation p_dsl_step__1dc8 := (0x11848)%Z (only parsing).
Notation p_dsl_step__1e30 := (0x108b0)%Z (only parsing).
Notation p_dsl_step__1e84 := (0x10904)%Z (only parsing).
Notation p_dsl_step__1f28 := (0x119a8)%Z (only parsing).
Notation p_dsl_step__206c := (0x10aec)%Z (only parsing).
Notation p_dsl_step__20f4 := (0x10b74)%Z (only parsing).
Notation p_dsl_step__219c := (0x10c1c)%Z (only parsing).
Notation p_dsl_step__2204 := (0x73c84)%Z (only parsing).
Notation p_dsl_step__2248 := (0x10cc8)%Z (only parsing).
Notation p_dsl_step__2250 := (0x10cd0)%Z (only parsing).
Notation p_dsl_step__2280 := (0x73d00)%Z (only parsing).
Notation p_dsl_step__22c8 := (0x1ed48)%Z (only parsing).
Notation p_dsl_step__22cc := (0x1ed4c)%Z (only parsing).
Notation p_dsl_step__22f4 := (0x10d74)%Z (only parsing).
Notation p_dsl_step__2314 := (0x10d94)%Z (only parsing).
Notation p_dsl_step__234c := (0x10dcc)%Z (only parsing).
Notation p_dsl_step__2438 := (0x11eb8)%Z (only parsing).
Notation p_dsl_step__2494 := (0x10f14)%Z (only parsing).
Notation p_dsl_step__24f4 := (0x51f74)%Z (only parsing).
Notation p_dsl_step__251c := (0xff9c)%Z (only parsing).
Notation p_dsl_step__2530 := (0x10fb0)%Z (only parsing).
Notation p_dsl_step__25a4 := (0x10024)%Z (only parsing).
Notation p_dsl_step__25ec := (0x1006c)%Z (only parsing).
Notation p_dsl_step__2674 := (0x110f4)%Z (only parsing).
Notation p_dsl_step__2698 := (0x11118)%Z (only parsing).
Notation p_dsl_step__2748 := (0x121c8)%Z (only parsing).
Notation p_dsl_step__2788 := (0x11208)%Z (only parsing).
Notation p_dsl_step__27ac := (0x1122c)%Z (only parsing).
Notation p_dsl_step__27d4 := (0x11254)%Z (only parsing).
Notation p_dsl_step__2844 := (0x112c4)%Z (only parsing).
Notation p_dsl_step__28cc := (0x1034c)%Z (only parsing).
Notation p_dsl_step__28e8 := (0x10368)%Z (only parsing).
Notation p_dsl_step__2978 := (0x103f8)%Z (only parsing).
Notation p_dsl_step__29a4 := (0x11424)%Z (only parsing).
Notation p_dsl_step__2a08 := (0x11488)%Z (only parsing).
Notation p_dsl_step__2a24 := (0x114a4)%Z (only parsing).
Notation p_dsl_step__2a70 := (0x104f0)%Z (only parsing).
Notation p_dsl_step__2aa0 := (0x10520)%Z (only parsing).
Notation p_dsl_step__2b9c := (0x1161c)%Z (only parsing).
Notation p_dsl_step__2bc8 := (0x10648)%Z (only parsing).
Notation p_dsl_step__2bf4 := (0x11674)%Z (only parsing).
Notation p_dsl_step__2c1c := (0x6169c)%Z (only parsing).
Notation p_dsl_step__2c34 := (0x616b4)%Z (only parsing).
Notation p_dsl_step__2c68 := (0x106e8)%Z (only parsing).
Notation p_dsl_step__2cb8 := (0x11738)%Z (only parsing).
Notation p_dsl_step__2d0c := (0x1178c)%Z (only parsing).
Notation p_dsl_step__2da4 := (0x10824)%Z (only parsing).
Notation p_dsl_step__2dd0 := (0x10850)%Z (only parsing).
Notation p_dsl_step__2e1c := (0x1189c)%Z (only parsing).
Notation p_dsl_step__2e40 := (0x118c0)%Z (only parsing).
Notation p_dsl_step__2e68 := (0x118e8)%Z (only parsing).
Notation p_dsl_step__2eb8 := (0x11938)%Z (only parsing).
Notation p_dsl_step__2ee0 := (0x51960)%Z (only parsing).
Notation p_dsl_step__3000 := (0x10a80)%Z (only parsing).
Notation p_dsl_step__3024 := (0x73aa4)%Z (only parsing).
Notation p_dsl_step__3168 := (0x10be8)%Z (only parsing).
Notation p_dsl_step__31b8 := (0x61c38)%Z (only parsing).
Notation p_dsl_step__31f4 := (0x10c74)%Z (only parsing).
Notation p_dsl_step__3224 := (0x10ca4)%Z (only parsing).
Notation p_dsl_step__3228 := (0x61ca8)%Z (only parsing).
Notation p_dsl_step__3260 := (0x10ce0)%Z (only parsing).
Notation p_dsl_step__3288 := (0x11d08)%Z (only parsing).
Notation p_dsl_step__32ec := (0x1ed6c)%Z (only parsing).
Notation p_dsl_step__32f0 := (0x1ed70)%Z (only parsing).
Notation p_dsl_step__331c := (0x10d9c)%Z (only parsing).
Notation p_dsl_step__334c := (0x10dcc)%Z (only parsing).
Notation p_dsl_step__3398 := (0x10e18)%Z (only parsing).
Notation p_dsl_step__33e0 := (0x51e60)%Z (only parsing).
Notation p_dsl_step__3424 := (0x10ea4)%Z (only parsing).
Notation p_dsl_step__3434 := (0x10eb4)%Z (only parsing).
Notation p_dsl_step__3440 := (0x10ec0)%Z (only parsing).
Notation p_dsl_step__3454 := (0xfed4)%Z (only parsing).
Notation p_dsl_step__3470 := (0x10ef0)%Z (only parsing).
Notation p_dsl_step__3494 := (0xff14)%Z (only parsing).
Notation p_dsl_step__34a8 := (0x10f28)%Z (only parsing).
Notation p_dsl_step__34ac := (0x69f2c)%Z (only parsing).
Notation p_dsl_step__34c8 := (0xff48)%Z (only parsing).
Notation p_dsl_step__34f4 := (0x10f74)%Z (only parsing).
Notation p_dsl_step__3574 := (0x10ff4)%Z (only parsing).
Notation p_dsl_step__3580 := (0x10000)%Z (only parsing).
Notation p_dsl_step__359c := (0x1101c)%Z (only parsing).
Notation p_dsl_step__35b8 := (0x10038)%Z (only parsing).
Notation p_dsl_step__3788 := (0x10208)%Z (only parsing).
Notation p_dsl_take__5c := (0x10514)%Z (only parsing).
Notation p_dsl_vnote_v__94 := (0x38ad4)%Z (only parsing).
Notation p_enframe__28 := (0x155f8)%Z (only parsing).
Notation p_exit__18 := (0x196e24)%Z (only parsing).
Notation p_fa_zalloc_hook__18 := (0x49c58)%Z (only parsing).
Notation p_fmt_fp__5c := (0x38384)%Z (only parsing).
Notation p_fmt_fp__c4 := (0x103ec)%Z (only parsing).
Notation p_fmt_fp__e0 := (0x10408)%Z (only parsing).
Notation p_fmt_fp__1b0 := (0x114d8)%Z (only parsing).
Notation p_fmt_fp__204 := (0x1052c)%Z (only parsing).
Notation p_fmt_fp__208 := (0x11530)%Z (only parsing).
Notation p_fmt_fp__2c4 := (0x115ec)%Z (only parsing).
Notation p_fmt_fp__2c8 := (0x115f0)%Z (only parsing).
Notation p_fmt_fp__51c := (0x11844)%Z (only parsing).
Notation p_fmt_fp__8c0 := (0x14be8)%Z (only parsing).
Notation p_fmt_fp__b3c := (0x11e64)%Z (only parsing).
Notation p_fmt_fp__d4c := (0x11074)%Z (only parsing).
Notation p_fmt_fp__d58 := (0x11080)%Z (only parsing).
Notation p_fmt_fp__1370 := (0x10698)%Z (only parsing).
Notation p_fmt_fp__1524 := (0x1084c)%Z (only parsing).
Notation p_fprintf__14 := (0x388b4)%Z (only parsing).
Notation p_frexpl__44 := (0x11d60)%Z (only parsing).
Notation p_get_meta__90 := (0x19628c)%Z (only parsing).
Notation p_get_meta__bc := (0x152b8)%Z (only parsing).
Notation p_gz_comp__2c4 := (0x11414)%Z (only parsing).
Notation p_gz_decomp__b4 := (0x10388)%Z (only parsing).
Notation p_gz_decomp__e4 := (0x113b8)%Z (only parsing).
Notation p_gz_decomp__100 := (0x113d4)%Z (only parsing).
Notation p_gz_decomp__124 := (0x103f8)%Z (only parsing).
Notation p_gz_error__9c := (0x1109c)%Z (only parsing).
Notation p_gz_error__a0 := (0x110a0)%Z (only parsing).
Notation p_gz_fetch__11c := (0x100f0)%Z (only parsing).
Notation p_gz_init__50 := (0x10ef4)%Z (only parsing).
Notation p_gz_init__a0 := (0x10f44)%Z (only parsing).
Notation p_gz_init__d0 := (0x10f74)%Z (only parsing).
Notation p_gz_init__e4 := (0x10f88)%Z (only parsing).
Notation p_gz_look__c0 := (0x10bc4)%Z (only parsing).
Notation p_gz_look__f0 := (0x11bf4)%Z (only parsing).
Notation p_gz_look__14c := (0x11c50)%Z (only parsing).
Notation p_gz_open__a0 := (0x12914)%Z (only parsing).
Notation p_gz_open__1e4 := (0x10a58)%Z (only parsing).
Notation p_gz_read__f0 := (0x104c0)%Z (only parsing).
Notation p_gz_read__2c4 := (0x10694)%Z (only parsing).
Notation p_gzdopen__2c := (0x10c94)%Z (only parsing).
Notation p_gzerror__34 := (0x1121c)%Z (only parsing).
Notation p_gzerror__48 := (0x10230)%Z (only parsing).
Notation p_gzfread__a4 := (0x117a0)%Z (only parsing).
Notation p_gzfwrite__74 := (0x108e8)%Z (only parsing).
Notation p_gzgets__200 := (0xff54)%Z (only parsing).
Notation p_gzputs__94 := (0x10c48)%Z (only parsing).
Notation p_gzread__e4 := (0x11394)%Z (only parsing).
Notation p_gzungetc__134 := (0x109f8)%Z (only parsing).
Notation p_gzungetc__1a0 := (0x10a64)%Z (only parsing).
Notation p_gzvprintf__174 := (0x10df0)%Z (only parsing).
Notation p_gzvprintf__204 := (0x10e80)%Z (only parsing).
Notation p_gzwrite__74 := (0x10664)%Z (only parsing).
Notation p_inflate__124 := (0x12dc4)%Z (only parsing).
Notation p_inflate__3a0 := (0x11040)%Z (only parsing).
Notation p_inflate__684 := (0x13324)%Z (only parsing).
Notation p_inflate__71c := (0x133bc)%Z (only parsing).
Notation p_inflate__794 := (0x11434)%Z (only parsing).
Notation p_inflate__a5c := (0x106fc)%Z (only parsing).
Notation p_inflate__a70 := (0x10710)%Z (only parsing).
Notation p_inflate__a7c := (0x1071c)%Z (only parsing).
Notation p_inflate__a88 := (0x11728)%Z (only parsing).
Notation p_inflate__b14 := (0x117b4)%Z (only parsing).
Notation p_inflate__c04 := (0x118a4)%Z (only parsing).
Notation p_inflate__c34 := (0x118d4)%Z (only parsing).
Notation p_inflate__c58 := (0x118f8)%Z (only parsing).
Notation p_inflate__ca0 := (0x11940)%Z (only parsing).
Notation p_inflate__10b0 := (0x10d50)%Z (only parsing).
Notation p_inflate__10bc := (0x11d5c)%Z (only parsing).
Notation p_inflate__1418 := (0x110b8)%Z (only parsing).
Notation p_inflate__1878 := (0x10518)%Z (only parsing).
Notation p_inflate__1910 := (0x105b0)%Z (only parsing).
Notation p_inflate__19e8 := (0x11688)%Z (only parsing).
Notation p_inflate__1a28 := (0x116c8)%Z (only parsing).
Notation p_inflate__1a48 := (0x116e8)%Z (only parsing).
Notation p_inflate__1a64 := (0x10704)%Z (only parsing).
Notation p_inflate__1ab8 := (0x10758)%Z (only parsing).
Notation p_inflateBack__e0 := (0x13598)%Z (only parsing).
Notation p_inflateBack__10c := (0x105c4)%Z (only parsing).
Notation p_inflateBack__2d0 := (0x13788)%Z (only parsing).
Notation p_inflateBack__3e8 := (0x108a0)%Z (only parsing).
Notation p_inflateBack__4d4 := (0x1198c)%Z (only parsing).
Notation p_inflateBack__528 := (0x109e0)%Z (only parsing).
Notation p_inflateBack__830 := (0x10ce8)%Z (only parsing).
Notation p_inflateBack__83c := (0x10cf4)%Z (only parsing).
Notation p_inflateBack__880 := (0x10d38)%Z (only parsing).
Notation p_inflateBack__88c := (0xfd44)%Z (only parsing).
Notation p_inflateBack__b48 := (0x11000)%Z (only parsing).
Notation p_inflateBack__d58 := (0x10210)%Z (only parsing).
Notation p_inflateBack__da4 := (0x1025c)%Z (only parsing).
Notation p_inflateBack__e88 := (0x10340)%Z (only parsing).
Notation p_inflateBackInit___44 := (0x2e3f4)%Z (only parsing).
Notation p_inflateBackInit___80 := (0x2e430)%Z (only parsing).
Notation p_inflateInit2___2c := (0x2e938)%Z (only parsing).
Notation p_inflateInit2___5c := (0x2e968)%Z (only parsing).
Notation p_inflateInit___e4 := (0x2eb7c)%Z (only parsing).
Notation p_inflateInit___fc := (0x2eb94)%Z (only parsing).
Notation p_inflate_fast__4a0 := (0x11058)%Z (only parsing).
Notation p_inflate_fast__4b8 := (0x10070)%Z (only parsing).
Notation p_inflate_fast__550 := (0x10108)%Z (only parsing).
Notation p_inflate_fixed__0 := (0x12b8c)%Z (only parsing).
Notation p_inflate_fixed__8 := (0x13b94)%Z (only parsing).
Notation p_inflate_table__3dc := (0x1385c)%Z (only parsing).
Notation p_inflate_table__3e0 := (0x13860)%Z (only parsing).
Notation p_inflate_table__40c := (0x1388c)%Z (only parsing).
Notation p_inflate_table__410 := (0x13890)%Z (only parsing).
Notation p_keep_cap__48 := (0x51a34)%Z (only parsing).
Notation p_libc_exit_fini__10 := (0x38dd0)%Z (only parsing).
Notation p_libc_exit_fini__14 := (0x38dd4)%Z (only parsing).
Notation p_libc_start_init__14 := (0x389e4)%Z (only parsing).
Notation p_libc_start_init__18 := (0x389e8)%Z (only parsing).
Notation p_main__60 := (0x39874)%Z (only parsing).
Notation p_main__198 := (0x389ac)%Z (only parsing).
Notation p_main__1a8 := (0x109bc)%Z (only parsing).
Notation p_main__1b8 := (0x389cc)%Z (only parsing).
Notation p_main__1c4 := (0x119d8)%Z (only parsing).
Notation p_main__1d4 := (0x389e8)%Z (only parsing).
Notation p_main__1e0 := (0x109f4)%Z (only parsing).
Notation p_main__22c := (0x38a40)%Z (only parsing).
Notation p_main__238 := (0x11a4c)%Z (only parsing).
Notation p_main__248 := (0x38a5c)%Z (only parsing).
Notation p_main__254 := (0x10a68)%Z (only parsing).
Notation p_main__268 := (0x38a7c)%Z (only parsing).
Notation p_main__274 := (0x10a88)%Z (only parsing).
Notation p_main__290 := (0x38aa4)%Z (only parsing).
Notation p_main__29c := (0x11ab0)%Z (only parsing).
Notation p_main__2a8 := (0x38abc)%Z (only parsing).
Notation p_main__2b4 := (0x10ac8)%Z (only parsing).
Notation p_memchr__58 := (0x11ca0)%Z (only parsing).
Notation p_memchr__60 := (0x11ca8)%Z (only parsing).
Notation p_mprotect__8 := (0x196818)%Z (only parsing).
Notation p_new_stream__14 := (0x740b0)%Z (only parsing).
Notation p_new_stream__18 := (0x1f0b4)%Z (only parsing).
Notation p_new_stream__20 := (0x1f0bc)%Z (only parsing).
Notation p_nontrivial_free__18 := (0x38324)%Z (only parsing).
Notation p_nontrivial_free__68 := (0x196374)%Z (only parsing).
Notation p_nontrivial_free__7c := (0x15388)%Z (only parsing).
Notation p_nontrivial_free__174 := (0x196480)%Z (only parsing).
Notation p_note_msg__24 := (0x11110)%Z (only parsing).
Notation p_note_msg__50 := (0x1113c)%Z (only parsing).
Notation p_open__20 := (0x38ebc)%Z (only parsing).
Notation p_open_check__24 := (0x17581c)%Z (only parsing).
Notation p_open_commit__10 := (0x1758a0)%Z (only parsing).
Notation p_open_commit__50 := (0x748e0)%Z (only parsing).
Notation p_pad__1c := (0x38270)%Z (only parsing).
Notation p_pop_arg__10 := (0x15130)%Z (only parsing).
Notation p_printf_core__58 := (0x38348)%Z (only parsing).
Notation p_printf_core__464 := (0x15754)%Z (only parsing).
Notation p_printf_core__530 := (0x15820)%Z (only parsing).
Notation p_printf_core__5a0 := (0x10890)%Z (only parsing).
Notation p_printf_core__5cc := (0x108bc)%Z (only parsing).
Notation p_printf_core__5e8 := (0x118d8)%Z (only parsing).
Notation p_printf_core__62c := (0x1091c)%Z (only parsing).
Notation p_printf_core__670 := (0x10960)%Z (only parsing).
Notation p_printf_core__6a8 := (0x14998)%Z (only parsing).
Notation p_printf_core__6d8 := (0x109c8)%Z (only parsing).
Notation p_printf_core__714 := (0x10a04)%Z (only parsing).
Notation p_printf_core__74c := (0x10a3c)%Z (only parsing).
Notation p_printf_core__764 := (0x15a54)%Z (only parsing).
Notation p_printf_core__854 := (0xfb44)%Z (only parsing).
Notation p_printf_core__87c := (0xfb6c)%Z (only parsing).
Notation p_report_ihdr__10 := (0x73780)%Z (only parsing).
Notation p_report_ihdr__40 := (0x107b0)%Z (only parsing).
Notation p_report_ihdr__44 := (0x117b4)%Z (only parsing).
Notation p_report_ihdr__6c := (0x117dc)%Z (only parsing).
Notation p_report_ihdr__8c := (0x107fc)%Z (only parsing).
Notation p_report_ihdr__ac := (0x1081c)%Z (only parsing).
Notation p_scalbn__8 := (0x116cc)%Z (only parsing).
Notation p_scalbn__40 := (0x11704)%Z (only parsing).
Notation p_snprintf__10 := (0x38e88)%Z (only parsing).
Notation p_static_init_tls__24 := (0x196ae8)%Z (only parsing).
Notation p_static_init_tls__2c := (0x196af0)%Z (only parsing).
Notation p_static_init_tls__40 := (0x39b04)%Z (only parsing).
Notation p_static_init_tls__50 := (0x38b14)%Z (only parsing).
Notation p_static_init_tls__170 := (0x14c34)%Z (only parsing).
Notation p_static_init_tls__1a0 := (0x176c64)%Z (only parsing).
Notation p_static_init_tls__248 := (0x196d0c)%Z (only parsing).
Notation p_static_init_tls__270 := (0x196d34)%Z (only parsing).
Notation p_strerror__10 := (0x14d90)%Z (only parsing).
Notation p_strerror__2c := (0x14dac)%Z (only parsing).
Notation p_strlen__3c := (0x113c8)%Z (only parsing).
Notation p_strlen__40 := (0x113cc)%Z (only parsing).
Notation p_target_alloc_init__c := (0x73ae4)%Z (only parsing).
Notation p_target_run__44 := (0x11b44)%Z (only parsing).
Notation p_target_run__a0 := (0x73ba0)%Z (only parsing).
Notation p_target_run__f4 := (0x11bf4)%Z (only parsing).
Notation p_target_run__10c := (0x38c0c)%Z (only parsing).
Notation p_target_run__12c := (0x11c2c)%Z (only parsing).
Notation p_target_run__488 := (0x10f88)%Z (only parsing).
Notation p_target_run__48c := (0x10f8c)%Z (only parsing).
Notation p_target_run__4c8 := (0x10fc8)%Z (only parsing).
Notation p_target_run__510 := (0x10010)%Z (only parsing).
Notation p_target_run__554 := (0x10054)%Z (only parsing).
Notation p_target_run__5a8 := (0x110a8)%Z (only parsing).
Notation p_target_run__5d8 := (0x110d8)%Z (only parsing).
Notation p_target_run__5fc := (0x110fc)%Z (only parsing).
Notation p_target_run__610 := (0x10110)%Z (only parsing).
Notation p_target_run__620 := (0x11120)%Z (only parsing).
Notation p_target_run__634 := (0x11134)%Z (only parsing).
Notation p_target_run__640 := (0x10140)%Z (only parsing).
Notation p_target_run__658 := (0x11158)%Z (only parsing).
Notation p_target_run__670 := (0x10170)%Z (only parsing).
Notation p_target_run__694 := (0x10194)%Z (only parsing).
Notation p_target_run__6e4 := (0x101e4)%Z (only parsing).
Notation p_target_run__70c := (0x1020c)%Z (only parsing).
Notation p_target_run__750 := (0x10250)%Z (only parsing).
Notation p_target_run__838 := (0x11338)%Z (only parsing).
Notation p_target_run__850 := (0x10350)%Z (only parsing).
Notation p_target_run__87c := (0x1037c)%Z (only parsing).
Notation p_target_run__8bc := (0x103bc)%Z (only parsing).
Notation p_target_run__8c8 := (0x113c8)%Z (only parsing).
Notation p_target_run__8d0 := (0x113d0)%Z (only parsing).
Notation p_target_run__8f0 := (0x103f0)%Z (only parsing).
Notation p_target_run__984 := (0x11484)%Z (only parsing).
Notation p_target_run__9d4 := (0x114d4)%Z (only parsing).
Notation p_target_run__a68 := (0x10568)%Z (only parsing).
Notation p_target_run__a74 := (0x11574)%Z (only parsing).
Notation p_target_run__a7c := (0x1057c)%Z (only parsing).
Notation p_target_run__a9c := (0x1159c)%Z (only parsing).
Notation p_target_run__aa4 := (0x105a4)%Z (only parsing).
Notation p_target_run__ac4 := (0x115c4)%Z (only parsing).
Notation p_target_run__acc := (0x115cc)%Z (only parsing).
Notation p_target_run__ad8 := (0x115d8)%Z (only parsing).
Notation p_target_run__ae0 := (0x105e0)%Z (only parsing).
Notation p_target_run__b00 := (0x11600)%Z (only parsing).
Notation p_target_run__b08 := (0x10608)%Z (only parsing).
Notation p_target_run__b78 := (0x10678)%Z (only parsing).
Notation p_target_run__bb4 := (0x106b4)%Z (only parsing).
Notation p_target_run__bf0 := (0x106f0)%Z (only parsing).
Notation p_target_run__c40 := (0x11740)%Z (only parsing).
Notation p_target_run__c4c := (0x1074c)%Z (only parsing).
Notation p_target_run__c84 := (0x11784)%Z (only parsing).
Notation p_target_run__c90 := (0x10790)%Z (only parsing).
Notation p_target_run__c98 := (0x10798)%Z (only parsing).
Notation p_target_run__d30 := (0x10830)%Z (only parsing).
Notation p_target_run__e04 := (0x10904)%Z (only parsing).
Notation p_target_run__e08 := (0x11908)%Z (only parsing).
Notation p_tramp_alloc_arm__0 := (0x7457c)%Z (only parsing).
Notation p_tramp_alloc_count__0 := (0x74654)%Z (only parsing).
Notation p_tramp_alloc_deny__0 := (0x745f0)%Z (only parsing).
Notation p_tramp_alloc_deny__3c := (0x7362c)%Z (only parsing).
Notation p_tramp_alloc_extend__2c := (0x735c4)%Z (only parsing).
Notation p_tramp_alloc_extend__40 := (0x745d8)%Z (only parsing).
Notation p_tramp_sys_close__0 := (0x176080)%Z (only parsing).
Notation p_tramp_sys_close__2c := (0x750ac)%Z (only parsing).
Notation p_tramp_sys_close__8c := (0x1110c)%Z (only parsing).
Notation p_tramp_sys_fcntl__20 := (0x176170)%Z (only parsing).
Notation p_tramp_sys_lseek__0 := (0x175f70)%Z (only parsing).
Notation p_tramp_sys_lseek__2c := (0x74f9c)%Z (only parsing).
Notation p_tramp_sys_open__34 := (0x1766e4)%Z (only parsing).
Notation p_tramp_sys_open__70 := (0x74720)%Z (only parsing).
Notation p_tramp_sys_read__20 := (0x175984)%Z (only parsing).
Notation p_tramp_sys_read__4c := (0x749b0)%Z (only parsing).
Notation p_tramp_sys_read__170 := (0x14ad4)%Z (only parsing).
Notation p_tramp_sys_read__1f0 := (0x74b54)%Z (only parsing).
Notation p_tramp_sys_read__288 := (0x14bec)%Z (only parsing).
Notation p_tramp_sys_write__2c := (0x175c3c)%Z (only parsing).
Notation p_tramp_sys_write__58 := (0x74c68)%Z (only parsing).
Notation p_tramp_sys_write__1e4 := (0x13df4)%Z (only parsing).
Notation p_tramp_sys_write__2bc := (0x13ecc)%Z (only parsing).
Notation p_tramp_sys_write__2f4 := (0x74f04)%Z (only parsing).
Notation p_tramp_sys_write__318 := (0x174f28)%Z (only parsing).
Notation p_tramp_sysm_calls__c := (0x1763b0)%Z (only parsing).
Notation p_tramp_sysm_close__1c := (0x1766bc)%Z (only parsing).
Notation p_tramp_sysm_fd_info__24 := (0x175750)%Z (only parsing).
Notation p_tramp_sysm_file_digest__0 := (0x176558)%Z (only parsing).
Notation p_tramp_sysm_file_digest__20 := (0x11578)%Z (only parsing).
Notation p_tramp_sysm_file_digest__38 := (0x75590)%Z (only parsing).
Notation p_tramp_sysm_file_get__18 := (0x176480)%Z (only parsing).
Notation p_tramp_sysm_file_get__54 := (0x754bc)%Z (only parsing).
Notation p_tramp_sysm_file_present__0 := (0x176544)%Z (only parsing).
Notation p_tramp_sysm_file_set__30 := (0x1763fc)%Z (only parsing).
Notation p_tramp_sysm_file_set__50 := (0x7541c)%Z (only parsing).
Notation p_tramp_sysm_file_set__68 := (0x75434)%Z (only parsing).
Notation p_tramp_sysm_file_size__0 := (0x176528)%Z (only parsing).
Notation p_tramp_sysm_nfds__4 := (0x176704)%Z (only parsing).
Notation p_tramp_sysm_plan__8 := (0x176308)%Z (only parsing).
Notation p_tramp_sysm_plan__64 := (0x74364)%Z (only parsing).
Notation p_tramp_sysm_plan__7c := (0x17637c)%Z (only parsing).
Notation p_tramp_sysm_reset__c := (0x176288)%Z (only parsing).
Notation p_tramp_sysm_reset__28 := (0x752a4)%Z (only parsing).
Notation p_tramp_sysm_unlink__c := (0x1765cc)%Z (only parsing).
Notation p_tramp_sysm_unlink__54 := (0x75614)%Z (only parsing).
Notation p_uncompress2_z__68 := (0x10398)%Z (only parsing).
Notation p_vfprintf__28 := (0x39168)%Z (only parsing).
Notation p_vsnprintf__20 := (0x38ac0)%Z (only parsing).
Notation p_vsnprintf__64 := (0x36b04)%Z (only parsing).
Notation p_want_def__6c := (0x73268)%Z (only parsing).
Notation p_want_def__70 := (0x1f26c)%Z (only parsing).
Notation p_want_def__74 := (0x1f270)%Z (only parsing).
Notation p_want_def__214 := (0x10410)%Z (only parsing).
Notation p_want_def__240 := (0x1043c)%Z (only parsing).
Notation p_want_inf__60 := (0x7361c)%Z (only parsing).
Notation p_want_inf__64 := (0x1e620)%Z (only parsing).
Notation p_want_inf__68 := (0x1e624)%Z (only parsing).
Notation p_want_inf__d0 := (0x1168c)%Z (only parsing).
Notation p_want_inf__108 := (0x106c4)%Z (only parsing).
Notation p_want_inf__124 := (0x106e0)%Z (only parsing).
Notation p_zlibVersion__0 := (0x10550)%Z (only parsing).




 
 
Notation d_lit_zerr_need_dictionary := (0x10daa)%Z (only parsing). Notation dz_lit_zerr_need_dictionary := (16)%Z (only parsing).   
Notation d_lit_zerr_stream_end := (0x1179e)%Z (only parsing). Notation dz_lit_zerr_stream_end := (11)%Z (only parsing).   
Notation d_lit_zerr_file_error := (0x11126)%Z (only parsing). Notation dz_lit_zerr_file_error := (11)%Z (only parsing).   
Notation d_lit_zerr_stream_error := (0x10af7)%Z (only parsing). Notation dz_lit_zerr_stream_error := (13)%Z (only parsing).   
Notation d_lit_zerr_data_error := (0x10610)%Z (only parsing). Notation dz_lit_zerr_data_error := (11)%Z (only parsing).   
Notation d_lit_zerr_insufficient_memory := (0x11284)%Z (only parsing). Notation dz_lit_zerr_insufficient_memory := (20)%Z (only parsing).   
Notation d_lit_zerr_buffer_error := (0x11211)%Z (only parsing). Notation dz_lit_zerr_buffer_error := (13)%Z (only parsing).   
Notation d_lit_zerr_incompatible_version := (0x11577)%Z (only parsing). Notation dz_lit_zerr_incompatible_version := (21)%Z (only parsing).   
Notation d_lit_imsg_incorrect_header_check := (0x113c3)%Z (only parsing). Notation dz_lit_imsg_incorrect_header_check := (23)%Z (only parsing).   
Notation d_lit_imsg_unknown_compression_method := (0x115e1)%Z (only parsing). Notation dz_lit_imsg_unknown_compression_method := (27)%Z (only parsing).   
Notation d_lit_imsg_invalid_window_size := (0x1114e)%Z (only parsing). Notation dz_lit_imsg_invalid_window_size := (20)%Z (only parsing).   
Notation d_lit_imsg_unknown_header_flags_set := (0x109c0)%Z (only parsing). Notation dz_lit_imsg_unknown_header_flags_set := (25)%Z (only parsing).   
Notation d_lit_imsg_header_crc_mismatch := (0x1178a)%Z (only parsing). Notation dz_lit_imsg_header_crc_mismatch := (20)%Z (only parsing).   
Notation d_lit_imsg_invalid_block_type := (0x1109c)%Z (only parsing). Notation dz_lit_imsg_invalid_block_type := (19)%Z (only parsing).   
Notation d_lit_imsg_invalid_stored_block_lengths := (0x106e3)%Z (only parsing). Notation dz_lit_imsg_invalid_stored_block_lengths := (29)%Z (only parsing).   
Notation d_lit_imsg_too_many_length_or_distance_symbols := (0x10d86)%Z (only parsing). Notation dz_lit_imsg_too_many_length_or_distance_symbols := (36)%Z (only parsing).   
Notation d_lit_imsg_invalid_code_lengths_set := (0x117ce)%Z (only parsing). Notation dz_lit_imsg_invalid_code_lengths_set := (25)%Z (only parsing).   
Notation d_lit_imsg_invalid_bit_length_repeat := (0x104e3)%Z (only parsing). Notation dz_lit_imsg_invalid_bit_length_repeat := (26)%Z (only parsing).   
Notation d_lit_imsg_invalid_code_missing_end_of_block := (0x113da)%Z (only parsing). Notation dz_lit_imsg_invalid_code_missing_end_of_block := (37)%Z (only parsing).   
Notation d_lit_imsg_invalid_literal_lengths_set := (0x108cc)%Z (only parsing). Notation dz_lit_imsg_invalid_literal_lengths_set := (28)%Z (only parsing).   
Notation d_lit_imsg_invalid_distances_set := (0x1151a)%Z (only parsing). Notation dz_lit_imsg_invalid_distances_set := (22)%Z (only parsing).   
Notation d_lit_imsg_invalid_literal_length_code := (0x11327)%Z (only parsing). Notation dz_lit_imsg_invalid_literal_length_code := (28)%Z (only parsing).   
Notation d_lit_imsg_invalid_distance_code := (0x10790)%Z (only parsing). Notation dz_lit_imsg_invalid_distance_code := (22)%Z (only parsing).   
Notation d_lit_imsg_invalid_distance_too_far_back := (0x104fd)%Z (only parsing). Notation dz_lit_imsg_invalid_distance_too_far_back := (30)%Z (only parsing).   
Notation d_lit_imsg_incorrect_data_check := (0x115fc)%Z (only parsing). Notation dz_lit_imsg_incorrect_data_check := (21)%Z (only parsing).   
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
