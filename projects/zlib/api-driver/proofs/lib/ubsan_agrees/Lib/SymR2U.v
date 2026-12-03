(* SPDX-License-Identifier: MIT *)
(* The r2 (        ) api-driver UBSan symbols the ported texts name, each the start address of the
   symbol in the pinned ELF (                    , from the unstripped twin). Use through
   SymAddrR2.symaddr. *)
From Stdlib Require Import ZArith.

Notation s___libc_start_main := (0x2bad0)%Z (only parsing).
Notation s__tr_flush_block := (0x2888c)%Z (only parsing).
Notation s_adler32 := (0x1bbd0)%Z (only parsing).
Notation s_adler32_combine := (0x1bbdc)%Z (only parsing).
Notation s_adler32_z := (0x1b6a0)%Z (only parsing).
Notation s_compress2_z := (0x1bce4)%Z (only parsing).
Notation s_compress_block := (0x29e64)%Z (only parsing).
Notation s_crc32 := (0x1c680)%Z (only parsing).
Notation s_crc32_combine := (0x1c7c0)%Z (only parsing).
Notation s_crc32_combine_gen := (0x1c68c)%Z (only parsing).
Notation s_crc32_combine_op := (0x1c74c)%Z (only parsing).
Notation s_crc32_z := (0x1bf04)%Z (only parsing).
Notation s_crc_braid_table := (0x1158c)%Z (only parsing).
Notation s_deflate := (0x1def4)%Z (only parsing).
Notation s_deflateCopy := (0x2074c)%Z (only parsing).
Notation s_deflateEnd := (0x1cc34)%Z (only parsing).
Notation s_deflateReset := (0x1cda0)%Z (only parsing).
Notation s_deflateResetKeep := (0x1d7b8)%Z (only parsing).
Notation s_deflateSetDictionary := (0x1cee4)%Z (only parsing).
Notation s_deflate_fast := (0x20b9c)%Z (only parsing).
Notation s_deflate_rle := (0x20124)%Z (only parsing).
Notation s_deflate_slow := (0x21340)%Z (only parsing).
Notation s_deflate_stored := (0x1f5f0)%Z (only parsing).
Notation s_errmsgidx := (0x1469c)%Z (only parsing).
Notation s_errmsgstr := (0x13ef4)%Z (only parsing).
Notation s_fa_zalloc_hook := (0x1b5fc)%Z (only parsing).
Notation s_fa_zfree_hook := (0x1b67c)%Z (only parsing).
Notation s_fill_window := (0x1d218)%Z (only parsing).
Notation s_flush_pending := (0x1f4a0)%Z (only parsing).
Notation s_inflate := (0x22654)%Z (only parsing).
Notation s_inflateBack_order := (0x126fc)%Z (only parsing).
Notation s_inflateEnd := (0x2505c)%Z (only parsing).
Notation s_inflateGetDictionary := (0x25108)%Z (only parsing).
Notation s_inflateInit2_ := (0x222f0)%Z (only parsing).
Notation s_inflateInit_ := (0x22424)%Z (only parsing).
Notation s_inflateReset2 := (0x221cc)%Z (only parsing).
Notation s_inflate_fast := (0x27718)%Z (only parsing).
Notation s_inflate_table := (0x26de0)%Z (only parsing).
Notation s_lenfix := (0x1281e)%Z (only parsing).
Notation s_memcpy := (0x32cfc)%Z (only parsing).
Notation s_ser_win := (0x45ba8)%Z (only parsing).
Notation s_states := (0x13d14)%Z (only parsing).
Notation s_tramp_alloc_extend := (0x2b73c)%Z (only parsing).
Notation s_updatewindow := (0x24e98)%Z (only parsing).
Notation s_zcalloc := (0x2b708)%Z (only parsing).
Notation s_zcfree := (0x2b718)%Z (only parsing).
