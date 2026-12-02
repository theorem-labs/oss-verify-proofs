(*         slia pin shim: the B donor's named slia_W5R_P_Z_dkit over the tree's W5R/P/Z_dkit.v (tactic only, no global override) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_dkit.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 282a555adcf6a20416d20d30198a6573 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.F_memcpy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P Require Import Z_dkit.

Ltac slia_W5R_P_Z_dkit :=
  first [ exact I | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | k1_zsep_fast | lia | zsep ] ]
        | lia ].
