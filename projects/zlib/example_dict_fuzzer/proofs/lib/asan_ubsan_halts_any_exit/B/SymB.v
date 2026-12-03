(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.

Definition s_main : Z := 0x849f4.
Definition s_interceptor_trampoline_strlen : Z := 0x46374.
Definition s_interceptor_wcrtomb : Z := 0x49f64.
Definition s_TryAsanInitFromRtl : Z := 0x5dedc.
Definition s_printf_common : Z := 0x48cfc.
Definition s__Exit : Z := 0xaea24.
Definition s___libc_exit_fini : Z := 0xaec08.
Definition s_exit : Z := 0xaec54.
Definition s_vfprintf : Z := 0xb4ca8.
Definition s_vprintf : Z := 0xb7db8.
Definition s_printf_core : Z := 0xb4e58.
Definition s_pop_arg : Z := 0xb5c88.
Definition s_pad : Z := 0xb5dbc.
Definition s_fmt_fp : Z := 0xb5e90.
Definition s___do_fini : Z := 0x34bc8.
Definition s___asan_unregister_globals : Z := 0x43ce4.
Definition s___asan_unregister_elf_globals : Z := 0x4431c.
Definition s_asan_module_dtor : Z := 0x85a2c.
Definition s___cxa_finalize : Z := 0xaeb38.
Definition s__fini : Z := 0xaec04.
Definition s_memset : Z := 0xb8870.

Definition s___sanitizer_cov_dump : Z := 0x74454.
Definition s___funcs_on_exit : Z := 0xaea70.
Definition s_call : Z := 0xaec00.
Definition s_fcntl : Z := 0xaecc8.
Definition s___stdio_exit : Z := 0xb4744.
Definition s_test_dict_deflate : Z := 0x84e94.
Definition s_test_dict_inflate : Z := 0x85460.
Definition s_LLVMFuzzerTestOneInput : Z := 0x85954.
Definition s_deflateEnd : Z := 0x86340.
Definition s_deflate : Z := 0x8883c.
Definition s_flush_pending : Z := 0x8c698.
Definition s_deflate_rle : Z := 0x8e7a4.
Definition s_adler32_z : Z := 0x93784.
Definition s_inflateEnd : Z := 0xa5958.
Definition s_data : Z := 0x5faac0.
Definition s_dictionaryLen : Z := 0x5faae0.
Definition s_dataLen : Z := 0x5fab00.
Definition s_dictId : Z := 0x5fab20.
Module Size.
  Definition s_main : Z := 0x2c4.
  Definition s_interceptor_trampoline_strlen : Z := 0x4.
  Definition s_interceptor_wcrtomb : Z := 0x570.
  Definition s_TryAsanInitFromRtl : Z := 0xa0.
  Definition s_printf_common : Z := 0xac8.
  Definition s__Exit : Z := 0x1c.
  Definition s___libc_exit_fini : Z := 0x4c.
  Definition s_exit : Z := 0x74.
  Definition s_vfprintf : Z := 0x1b0.
  Definition s_vprintf : Z := 0x1c.
  Definition s_printf_core : Z := 0xe30.
  Definition s_pop_arg : Z := 0x134.
  Definition s_pad : Z := 0xd4.
  Definition s_fmt_fp : Z := 0x16c8.
  Definition s___do_fini : Z := 0x90.
  Definition s___asan_unregister_globals : Z := 0x5cc.
  Definition s___asan_unregister_elf_globals : Z := 0x68.
  Definition s_asan_module_dtor : Z := 0x30.
  Definition s___cxa_finalize : Z := 0x4.
  Definition s__fini : Z := 0x4.
  Definition s_memset : Z := 0xf8.
  Definition s___sanitizer_cov_dump : Z := 0x30.
  Definition s___funcs_on_exit : Z := 0xc8.
  Definition s_call : Z := 0x4.
  Definition s_fcntl : Z := 0x200.
  Definition s___stdio_exit : Z := 0x1a4.
  Definition s_test_dict_deflate : Z := 0x5cc.
  Definition s_test_dict_inflate : Z := 0x4f4.
  Definition s_LLVMFuzzerTestOneInput : Z := 0xa0.
  Definition s_deflateEnd : Z := 0x3d4.
  Definition s_deflate : Z := 0x3994.
  Definition s_flush_pending : Z := 0x260.
  Definition s_deflate_rle : Z := 0x1030.
  Definition s_adler32_z : Z := 0xb04.
  Definition s_inflateEnd : Z := 0x218.
  Definition s_data : Z := 0x20.
  Definition s_dictionaryLen : Z := 0x20.
  Definition s_dataLen : Z := 0x20.
  Definition s_dictId : Z := 0x20.
End Size.

Module Sec.
  Definition s_rodata : Z := 0x102e0.
  Definition s_init_array : Z := 0xbeba8.
  Definition s_got : Z := 0xbf2f0.
  Definition s_data : Z := 0xc1050.
  Definition s_asan_globals : Z := 0xc3c10.
  Definition s_bss : Z := 0xc4d80.
  Module Size.
    Definition s_rodata : Z := 0x163c4.
    Definition s_init_array : Z := 0x30.
    Definition s_got : Z := 0xd60.
    Definition s_data : Z := 0x2bb8.
    Definition s_asan_globals : Z := 0x1140.
    Definition s_bss : Z := 0x557fb8.
  End Size.
End Sec.
