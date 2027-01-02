(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N6: gzip and auto-detect). NEW. crc32 calls for inflate's gzip arms on rt292, in the
   shape of Zg_infl_a_check.adler32_call (the model arguments first, len an argument), over             's
   ZL2C/Crc32Caller.crc32_callZ2 (md5                                 ,            used by md5): the buffer below
   crc32's 80-byte frame (the output, the input) OR at or above the caller's sp (CRC2 / CRC4 at inflate's sp + 116). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.ZChecksum ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.Crc32Null
  ubsan_halts.ZL2C.Crc32Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2C.Crc32Caller.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation wz := (Z_to_bv 64).

Lemma crc32_callK : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (crc B len lo : Z) (d : list byte),
  0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
  bytes_at psegs m B d -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  bv_unsigned ra mod 2 = 0 -> len = Z.of_nat (length d) ->
  evt psegs (crc32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_CRC32) fc None m (seg_rom psegs)).
Proof. intros. subst. apply Crc32Caller.crc32_callZ2; assumption. Qed.

Lemma wrap32_wrap64K : forall x, wrap32 (wrap64 x) = wrap32 x.
Proof. intros x. unfold wrap32, wrap64. rewrite <- Z.land_assoc. reflexivity. Qed.

(* ZL2C's crc32 walk (GzW/S1 S0FuzzBase and FuzzZ) sets this zify flag to false globally when it is loaded; W5N's
   proofs were built with it true. Every W5N file that loads this kit loads the walk first (through Crc32Caller), so
   this line, loaded after it, puts the flag back for them. *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
