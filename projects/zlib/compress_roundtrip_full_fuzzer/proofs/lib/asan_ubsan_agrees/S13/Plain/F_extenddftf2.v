(* reloc-zl14g5 7186c59f23f792048d6e875e10d0ea15 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (inv3) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.S13.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.S13.Plain Require Import PImg.
Import ListNotations.
Open Scope bv_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.S13.Common Require Import SF_buildtac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac flia ::= flia_fast.
Local Ltac blia ::= blia_fast.
(* [comment removed for export] *)
Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.

Definition extenddftf2_entry := 0x29790%Z.


(* [comment removed for export] *)
Local Ltac extend_tail shM64 :=
  zstep; zstep; rewrite (srai63_word shM64) by lia; decide_tests_b;
  do 11 zstep.

