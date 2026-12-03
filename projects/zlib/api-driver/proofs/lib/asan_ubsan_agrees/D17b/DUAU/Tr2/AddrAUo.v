(*                        (            ;            's GAP-1              ): D17b/DUAU/Tr2/AddrAUo.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo: the STRUCT-OFFSET rows (o_<struct>__<field>, byte offsets of zlib
   struct fields) of the r2 ASan+UBSan build, which      's D17b/DUAU/AddrAU (generated, md5 kept) does not carry. Exactly
   the 121 o_ rows of                        (md5                                 ), copied verbatim in order by                    
   Check (              ): r2 D17b/DP/AddrP.v, D17b/DU/AddrU.v, D17b/DUA/AddrA.v and the 11-15 Both D17b/Both/DUA/AddrA.v
   each hold the same 121 names with the same values (0 differing): the struct layouts do not depend on the sanitizer.
   These are field offsets, not program addresses (             addr-audit /     do not apply). AU texts that the 11-15
   Both layer wrote with AddrA.o_<x> write AddrAUo.o_<x>. *)
From Stdlib Require Import ZArith.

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

(* r2 (                             ): the four STRUCT-SIZE rows osz_<struct> of r2 D17b/DUA/AddrA.v (l.14556 / 14616 /
   14630 / 14666), verbatim; the same values in r2 D17b/DU/AddrU.v and the 11-15 Both AddrA.v. Needed by the AU zlib
   statement ports (Zi/A_ibiStmt: osz_inflate_state). Sizes, not addresses. AU texts write AddrAUo.osz_<x>. *)
Notation osz_deflate_state := (5968)%Z (only parsing).
Notation osz_gz_header := (80)%Z (only parsing).
Notation osz_inflate_state := (7176)%Z (only parsing).
Notation osz_z_stream := (112)%Z (only parsing).
