(* w5u-carry (       ): U/Layout.v, source md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* reloc-w5rtu 2bcf87fca9111e0779668bcb09a8e29d *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* w5u-carry: usegs is the header's Local Notation (the round trip's UBSan image) *)

Notation RGP := (symaddr (Symbols.Ubsan.s_crc_table + 0x110)%Z)%Z (only parsing).
Notation RLIBC := (symaddr Symbols.Ubsan.s___libc)%Z (only parsing).
Notation RTLL := (symaddr Symbols.Ubsan.s___thread_list_lock)%Z (only parsing).
Notation RTD := (symaddr Symbols.Ubsan.s_builtin_tls)%Z (only parsing).
Notation RTP := (symaddr (Symbols.Ubsan.s_builtin_tls + 0xc8)%Z)%Z (only parsing).
Notation RSYSINFO := (symaddr Symbols.Ubsan.s___sysinfo)%Z (only parsing).
Notation RDEFSTACK := (symaddr Symbols.Ubsan.s___default_stacksize)%Z (only parsing).
Notation RGOT_DYNAMIC := (symaddr (Symbols.Ubsan.Sec.s_got + 0x8)%Z)%Z (only parsing).
Notation RGOT_SSP := (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z)%Z (only parsing).
Notation RGUARD := (symaddr Symbols.Ubsan.s___stack_chk_guard)%Z (only parsing).
Notation RENVIRON := (symaddr Symbols.Ubsan.s____environ)%Z (only parsing).
Notation RPROGNAME := (symaddr Symbols.Ubsan.s___progname)%Z (only parsing).
Notation RHWCAP := (symaddr Symbols.Ubsan.s___hwcap)%Z (only parsing).
Notation RGOT3 := (symaddr (Symbols.Ubsan.Sec.s_got + 0x60)%Z)%Z (only parsing).

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stdio_close));
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stdio_seek)); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

Notation RSTDOUT := (symaddr Symbols.Ubsan.s___stdout_FILE)%Z (only parsing).
Notation RSTDOUT_BUF := (symaddr (Symbols.Ubsan.Sec.s_bss + 0x108a8)%Z)%Z (only parsing).
Notation RSTDERR := (symaddr Symbols.Ubsan.s___stderr_FILE)%Z (only parsing).
Notation F_STDOUT_WRITE := (symaddr Symbols.Ubsan.s___stdout_write)%Z (only parsing).
Notation F_STDIO_WRITE := (symaddr Symbols.Ubsan.s___stdio_write)%Z (only parsing).

Definition GLOBALS_TOP : Z := 0x40000.
Definition STATIC_SPLIT : Z := (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z).

Definition got_ssp := (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z)%Z.
Definition ssp_guard := (symaddr Symbols.Ubsan.s___stack_chk_guard)%Z.
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells usegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells usegs m ssp_guard [C8 canary].
