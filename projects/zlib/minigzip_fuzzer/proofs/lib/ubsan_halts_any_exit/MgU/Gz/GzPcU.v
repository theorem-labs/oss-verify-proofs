(*         H-ubsan U3: GzContracts' two pc tables at the UBSan image MU, for the MgU copies (the plain
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
   GzContracts keeps its types, its statements, which take the table as a parameter, and MP's tables).  Generated
   by                    from the in-place relocation of GzContracts: present functions at their MU entries,
   absent ones keep their stale values. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
Local Open Scope Z_scope.

Definition gzio_pc_u (f : gz_fn) : Z :=
  match f with
  | FGzopen => (symaddr Symbols.Ubsan.s_gzopen) | FGz_open => (symaddr Symbols.Ubsan.s_gz_open) | FGzbuffer => (symaddr (Symbols.Ubsan.s_gz_zero + 0xc)%Z) | FGzrewind => (symaddr (Symbols.Ubsan.s_gz_write + 0x1b0)%Z)
  | FGzseek64 => (symaddr (Symbols.Ubsan.s_gz_zero + 0x34)%Z) | FGz_error => (symaddr Symbols.Ubsan.s_gz_error) | FGzseek => (symaddr (Symbols.Ubsan.s_gz_comp + 0x78)%Z) | FGztell => (symaddr (Symbols.Ubsan.s_gz_comp + 0x7c)%Z)
  | FGzoffset => (symaddr (Symbols.Ubsan.s_gz_comp + 0x204)%Z) | FGzeof => (symaddr (Symbols.Ubsan.s_gz_comp + 0x2a4)%Z) | FGzerror => (symaddr Symbols.Ubsan.s_gzerror) | FGzclearerr => (symaddr (Symbols.Ubsan.s_gzclose_w + 0x58)%Z)
  | FGzclose => (symaddr Symbols.Ubsan.s_gzclose)
  | FGz_write => (symaddr Symbols.Ubsan.s_gz_write) | FGzfwrite => (symaddr (Symbols.Ubsan.s_gzopen + 0x8)%Z) | FGzputc => (symaddr (Symbols.Ubsan.s_gz_open + 0xa0)%Z) | FGz_zero => (symaddr Symbols.Ubsan.s_gz_zero)
  | FGzputs => (symaddr (Symbols.Ubsan.s_gz_error + 0xe0)%Z) | FGz_init => (symaddr Symbols.Ubsan.s_gz_init) | FGz_comp => (symaddr Symbols.Ubsan.s_gz_comp) | FGzflush => (symaddr (Symbols.Ubsan.s_deflateEnd + 0x64)%Z)
  | FGzsetparams => (symaddr (Symbols.Ubsan.s_fill_window + 0x70)%Z) | FGzclose_w => (symaddr Symbols.Ubsan.s_gzclose_w)
  | FGzvprintf => (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x8)%Z) | FGzprintf => (symaddr (Symbols.Ubsan.s_deflateEnd + 0x2c)%Z)
  | FGzread => (symaddr Symbols.Ubsan.s_gzread) | FGz_read => (symaddr Symbols.Ubsan.s_gz_read) | FGzfread => (symaddr (Symbols.Ubsan.s_compress_block + 0x6dc)%Z) | FGzgetc => (symaddr (Symbols.Ubsan.s_compress_block + 0x778)%Z)
  | FGzgetc_ => (symaddr (Symbols.Ubsan.s_compress_block + 0x804)%Z) | FGzungetc => (symaddr (Symbols.Ubsan.s_pqdownheap + 0x4c)%Z) | FGz_look => (symaddr Symbols.Ubsan.s_gz_look) | FGzgets => (symaddr (Symbols.Ubsan.s_scan_tree + 0x1cc)%Z)
  | FGz_fetch => (symaddr Symbols.Ubsan.s_gz_fetch) | FGzdirect => (symaddr (Symbols.Ubsan.s_send_tree + 0x304)%Z) | FGzclose_r => (symaddr Symbols.Ubsan.s_gzclose_r) | FGz_decomp => (symaddr Symbols.Ubsan.s_gz_decomp)
  | FGz_avail => (symaddr Symbols.Ubsan.s_gz_avail)
  end.

Definition gzio_callee_pc_u (c : gz_callee) : Z :=
  match c with
  | CDeflateInit2_ => (symaddr Symbols.Ubsan.s_deflateInit2_) | CDeflate => (symaddr Symbols.Ubsan.s_deflate) | CDeflateReset => (symaddr Symbols.Ubsan.s_deflateReset)
  | CDeflateParams => (symaddr (Symbols.Ubsan.s_deflate + 0x6f0)%Z) | CDeflateEnd => (symaddr Symbols.Ubsan.s_deflateEnd)
  | CInflateEnd => (symaddr Symbols.Ubsan.s_inflateEnd)
  | COpen => (symaddr Symbols.Ubsan.s_open) | CClose => (symaddr Symbols.Ubsan.s_close) | CLseek => (symaddr Symbols.Ubsan.s___lseek) | CWrite => (symaddr Symbols.Ubsan.s_write)
  | CMalloc => (symaddr Symbols.Ubsan.s_default_malloc) | CFree => (symaddr Symbols.Ubsan.s_free) | CSnprintf => (symaddr Symbols.Ubsan.s_snprintf) | CStrlen => (symaddr Symbols.Ubsan.s_strlen)
  | CMemcpy => (symaddr Symbols.Ubsan.s_memcpy) | CMemset => (symaddr Symbols.Ubsan.s_memset) | CStrerror => (symaddr Symbols.Ubsan.s_strerror) | CErrno_location => (symaddr Symbols.Ubsan.s____errno_location)
  end.

Definition gzio_xcallee_pc_u (x : gz_xcallee) : Z :=
  match x with
  | XRead => (symaddr Symbols.Ubsan.s_read)
  | XInflateInit2_ => (symaddr Symbols.Ubsan.s_inflateInit2_)
  | XInflate => (symaddr Symbols.Ubsan.s_inflate)
  | XInflateReset => (symaddr Symbols.Ubsan.s_inflateReset)
  | XVsnprintf => (symaddr Symbols.Ubsan.s_vsnprintf)
  | XMemmove => (symaddr (Symbols.Ubsan.s_fmt_fp + 0x13b0)%Z)
  | XMemchr => (symaddr Symbols.Ubsan.s_memchr)
  (*        (zlib 1.4): gz_open calls fcntl; fcntl in minigzip's issued 1.4 UBSan link (the record's 0x27b10
     through                             ; its first instructions read in both images) *)
  | XFcntl => (symaddr Symbols.Ubsan.s_fcntl)
  end.

Definition GZ_LOAD_PC_U : Z := (symaddr Symbols.Ubsan.s_gz_load).

Definition GZ_SKIP_PC_U : Z := (symaddr Symbols.Ubsan.s_gz_skip).
