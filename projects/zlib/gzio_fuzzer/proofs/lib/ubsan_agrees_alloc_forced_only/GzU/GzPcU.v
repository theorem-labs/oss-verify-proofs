(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
Local Open Scope Z_scope.

Definition gzio_pc_u (f : gz_fn) : Z :=
  match f with
  | FGzopen => 0x174ec
  | FGz_open => 0x174f8
  | FGzbuffer => 0x17900
  | FGzrewind => 0x17958
  | FGzseek64 => 0x17a48
  | FGz_error => 0x17c8c
  | FGzseek => 0x17d98
  | FGztell => 0x17d9c
  | FGzoffset => 0x17e04
  | FGzeof => 0x17e98
  | FGzerror => 0x17ec8
  | FGzclearerr => 0x17f3c
  | FGzclose => 0x1e13c
  | FGz_write => 0x1e16c
  | FGzfwrite => 0x1e3b8
  | FGzputc => 0x1e480
  | FGz_zero => 0x1e5ec
  | FGzputs => 0x1e774
  | FGz_init => 0x1eb28
  | FGz_comp => 0x1ee08
  | FGzflush => 0x1ed54
  | FGzsetparams => 0x1f0cc
  | FGzclose_w => 0x1f230
  | FGzvprintf => 0x1e848
  | FGzprintf => 0x1ed1c
  | FGzread => 0x18748
  | FGz_read => 0x18884
  | FGzfread => 0x18ab0
  | FGzgetc => 0x18bb8
  | FGzgetc_ => 0x18c9c
  | FGzungetc => 0x18ca0
  | FGz_look => 0x18e94
  | FGzgets => 0x19260
  | FGz_fetch => 0x1946c
  | FGzdirect => 0x195b8
  | FGzclose_r => 0x1968c
  | FGz_decomp => 0x19884
  | FGz_avail => 0x19a54
  end.

Definition gzio_callee_pc_u (c : gz_callee) : Z :=
  match c with
  | CDeflateInit2_ => 0x1f32c
  | CDeflate => 0x20160
  | CDeflateReset => 0x1f7e8
  | CDeflateParams => 0x1fef8
  | CDeflateEnd => 0x1f67c
  | CInflateEnd => 0x1c950
  | COpen => 0x27d94
  | CClose => 0x2fb34
  | CLseek => 0x2fb88
  | CWrite => 0x2fbc8
  | CMalloc => 0x27ff8
  | CFree => 0x27eb8
  | CSnprintf => 0x2a188
  | CStrlen => 0x2f6b8
  | CMemcpy => 0x2f040
  | CMemset => 0x2f5c0
  | CStrerror => 0x2787c
  | CErrno_location => 0x27870
  end.

Definition gzio_xcallee_pc_u (x : gz_xcallee) : Z :=
  match x with
  | XRead => 0x2fb94
  | XInflateInit2_ => 0x19e14
  | XInflate => 0x19f48
  | XInflateReset => 0x19b68
  | XVsnprintf => 0x2edcc
  | XMemmove => 0x2f444
  | XMemchr => 0x2ef74
  (* gz_open calls fcntl (O_CLOEXEC probe), added to the UBSan image at 1.4 *)
  | XFcntl => 0x27b2c
  end.

Definition GZ_LOAD_PC_U : Z := 0x19758.
Definition GZ_SKIP_PC_U : Z := 0x19114.
