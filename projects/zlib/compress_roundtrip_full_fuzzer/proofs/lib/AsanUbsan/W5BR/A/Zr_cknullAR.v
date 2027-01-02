(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR B carry, first pass (mmap-port           ,                     ): W5AR/A/Zr_cknullAR.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * W5AR.A.Zr_cknullAR — adler32(adler, Z_NULL, len) and crc32(crc, Z_NULL, len) on the ASan round-trip image
      (RtImageA) (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 4)

    deflateResetKeep sets [strm->adler = s->wrap == 2 ? crc32(0L, Z_NULL, 0) : adler32(0L, Z_NULL, 0)].  Both
    NULL paths, walked at this image's own addresses:
    - adler32         (zero-extends len, tail-jumps adler32_z        ): 160-byte frame, the shadow base load,
      [len != 1], [buf == Z_NULL] -> 1 (W5A/A/Z_adler32.adler32_null_specA's walk, whose module carries gzio's
      adler32_z address and is red in c9; this copy cites none of it);
    - crc32         (tail-jumps crc32_z        ): 144-byte frame, [buf == Z_NULL] -> 0.
    NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition ZA_ADLER32_R : Z := 0x95b00.
Definition ZA_CRC32_R : Z := 0x96d40.

(** a checksum's return: callee-saved registers and sp kept, a0 = [v], its [n]-byte frame below sp scribbled *)
Definition cknull_postR (n : Z) (ra : word) (sp : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : fcsr0) (v : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(sp - n, sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp.

Lemma adler32_null_specR : forall (sp lo adler len : Z)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  stk asegs m lo sp -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= adler < 2^64 -> 0 <= len < 2^32 -> len <> 1 -> client_consts m -> mem_inv asegs m ->
  evt asegs (cknull_postR 176 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 lo m)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz adler) (wz 0) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ADLER32_R) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros ST LO LOS SPH HA HL HN CC MI. unfold ZA_ADLER32_R, cknull_postR.
  destruct CC as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  do 3 zstep.
  (* B (P4 W5B/A/Z_adler32.adler32_null_specA): adler32_z's frame is 176 bytes, and `mv t1,a2` precedes the shadow load *)
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ [] [72; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  zstep. lstep. lstep. clear G1. lstep.
  do 5 zstep.
  if_cases K; zify_cond K; [| exfalso; revert K; rewrite ?unsigned_lit by lia; lia].
  zstep. if_true.
  do 13 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. do 14 eexists. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST].
Qed.

Lemma crc32_null_specR : forall (sp lo crc len : Z)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  stk asegs m lo sp -> lo <= sp - 144 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= crc < 2^64 -> 0 <= len < 2^32 -> mem_inv asegs m ->
  evt asegs (cknull_postR 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 lo m)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz crc) (wz 0) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_CRC32_R) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros ST LO LOS SPH HC HL MI. unfold ZA_CRC32_R, cknull_postR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 144, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  do 3 zstep.
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  zstep. if_true.
  zstep. zstep.
  do 13 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. do 14 eexists. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST].
Qed.
