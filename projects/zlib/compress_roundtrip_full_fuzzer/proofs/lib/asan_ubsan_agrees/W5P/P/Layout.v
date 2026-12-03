(* w5-carry r2 (unit-d): P/Layout.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 3ff12caa78dabded293a13a1371613e4 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* w5-carry: psegs is the header's Local Notation (the round-trip image) *)

Notation RGP := 0x10800%Z (only parsing).
Notation RLIBC := 0x3bff0%Z (only parsing).
Notation RTLL := 0x3bc18%Z (only parsing).
Notation RTD := 0x3bc50%Z (only parsing).
Notation RTP := 0x3bd18%Z (only parsing).
Notation RSYSINFO := 0x3bfd8%Z (only parsing).
Notation RDEFSTACK := 0x2bb80%Z (only parsing).
Notation RGOT_DYNAMIC := 0x2a8e0%Z (only parsing).
Notation RGOT_SSP := 0x2a960%Z (only parsing).
Notation RGUARD := 0x3bfd0%Z (only parsing).
Notation RENVIRON := 0x3bc10%Z (only parsing).
Notation RPROGNAME := 0x3bfe0%Z (only parsing).
Notation RHWCAP := 0x3c058%Z (only parsing).
Notation RGOT3 := 0x2a938%Z (only parsing).

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0x23f4c);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 0x24108); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 (Z_to_bv 64 0);
   CB 80 tail].

Notation RSTDOUT := 0x2ba90%Z (only parsing).
Notation RSTDOUT_BUF := 0x3c438%Z (only parsing).
Notation RSTDERR := 0x2b9a0%Z (only parsing).
Notation F_STDOUT_WRITE := 0x24110%Z (only parsing).
Notation F_STDIO_WRITE := 0x23f78%Z (only parsing).

Definition GLOBALS_TOP : Z := 0x3d000.
Definition STATIC_SPLIT : Z := 0x2a000.

Definition got_ssp := 0x2a960%Z.
Definition ssp_guard := 0x3bfd0%Z.
Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 canary].
