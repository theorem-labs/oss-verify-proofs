(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): GzCrcA/CrcA_wrap.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta a16903b25b7dbce3cf628c1cb5852b5b *)
(** * GzCrcA.CrcA_wrap: crc32 (       ) on gzio_fuzzer's ASan image (gzio P2a)

    crc32(crc, buf, uInt len) zero-extends len (slli / srli 32) and jumps to crc32_z with the same stack, so its
    statements are [CrcA_kit]'s at crc32's address, with len < 2^32.  deflate's gzip header and deflateResetKeep
    (wrap 2) call it with buf = NULL; read_buf's wrap-2 arm calls it on the bytes it copied. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Crc.Entry Contracts.Crc.Models.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  Asan.Lib.ImageA Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.ZChecksum ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzCrcA.CrcA_top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZA_CRC32 : Z := (symaddr Symbols.Asan.s_crc32).

Section WRAP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition crc32_stmtA : Prop :=
  forall (Σ : rts RT) (lo crc B : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv asegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk asegs m lo (bv_unsigned sp) -> lo + ZA_CRC32_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^47 -> Z.of_nat (length d) < 2^32 ->
  (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  bytes_at asegs m B d -> acc asegs m B (Z.of_nat (length d)) ->
  a0 = wz crc -> a1 = wz B -> a2 = wz (Z.of_nat (length d)) ->
  evt asegs (crc32_z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_CRC32) fc None m (seg_rom asegs)).

(** crc32(crc, Z_NULL, len) returns 0 *)
Definition crc32_null_stmtA : Prop :=
  forall (Σ : rts RT) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk asegs m lo (bv_unsigned sp) -> lo + ZA_CRC32_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  a1 = wz 0 ->
  evt asegs (crc32_z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_CRC32) fc None m (seg_rom asegs)).

Local Lemma crc32_native : crc32_stmtA.
Proof using AF.
  unfold crc32_stmtA. intros until m. intros MI CC HA LOW STK LO TOP RC PB BH L32 DJ BY ACC -> -> ->.
  unfold ZA_CRC32. zstep. zstep. zstep.
  rewrite (Z.mod_small (Z.of_nat (length d)) 4294967296) by lia.
  eapply (crc32_z_specA RT AF Σ lo crc B d); try eassumption; reflexivity.
Qed.

Definition crc32_abi : Crc.Entry.abi :=
  ltac:(Crc.Entry.shadow_layout asegs ZA_CRC32_STACK ZA_CRC32 msteps stk bytes_at mem_inv
    client_consts acc (fun m lo => exists s : rts RT, ART RT s m /\ rt_sp0 RT s - STACK_WIN <= lo)
    (af_sp0_win RT AF) USTACK_TOP crc32_z_postA).

Theorem crc32_verified : Crc.Entry.framed crc32_abi.
Proof using AF. Crc.Entry.shadow_proof crc32_native Crc.Models.halt. Qed.

Lemma crc32_specA : crc32_stmtA.
Proof using AF. Crc.Entry.shadow_link crc32_abi crc32_verified Crc.Models.halt. Qed.

Lemma crc32_null_specA : crc32_null_stmtA.
Proof using AF.
  unfold crc32_null_stmtA. intros until m. intros MI HA LOW STK LO TOP ->.
  unfold ZA_CRC32. zstep. zstep. zstep.
  eapply (crc32_z_null_specA RT AF Σ lo); try eassumption; reflexivity.
Qed.
End WRAP.
