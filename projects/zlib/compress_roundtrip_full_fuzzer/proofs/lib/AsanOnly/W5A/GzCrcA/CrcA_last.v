(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): GzCrcA/CrcA_last.v, source md5                                  *)
(** * GzCrcA.CrcA_last: crc32_z's last braided block on gzio_fuzzer's ASan image (gzio P2a)

    From         (word 0's check passed) to        : the five lanes folded into one CRC through crc_word, four
    crc_table entries per word ([ubsan_halts.GzW.S1.cks.CkModel.braid_last]).  Composed from its two halves, CrcA_lastA
      (words 0-2) and CrcA_lastB
    (words 3-4), so that neither file nears the five-minute rule; the statement is the one the whole walk had. *)

From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzCrcA.CrcA_bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzCrcA.CrcA_lanes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzCrcA.CrcA_braid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export AsanOnly.W5A.GzCrcA.CrcA_lastA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzCrcA.CrcA_lastB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Section LAST.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (m : mem).
Hypothesis HA : ART RT Σ m.
Hypothesis MI : mem_inv asegs m.
Hypothesis ORc : shz_or RT Σ CRCA_CTAB 1024.

(** [ubsan_halts.GzW.S1.cks.CkModel.braid_last] through the two halves' values. *)
Lemma braid_last_halves : forall (c0 c1 c2 c3 c4 : Z) (bs : list Z), length bs = 20%nat ->
  ubsan_halts.GzW.S1.cks.CkModel.braid_last [c0; c1; c2; c3; c4] bs = last_tail (last_x2 c0 c1 c2 bs) c3 c4 bs.
Proof.
  intros c0 c1 c2 c3 c4 bs LEN.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 [|? ?]]]]]]]]]]]]]]]]]]]]];
    try (cbn [length] in LEN; lia).
  reflexivity.
Qed.

Lemma crcA_last : forall (q T2 T3 : Z) (blk : list byte) (L0 L1 L2 L3 L4 : word) (c0 c1 c2 c3 c4 : Z)
    (ra sp gp tp t0 t1 s1 a0 a2 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 : word) (F : bvmap 5 word) (fc : bv 32),
  length blk = 20%nat -> 0 < q -> q mod 4 = 0 -> q + 20 < 2^47 -> 0 <= T2 < 2^64 -> 0 <= T3 < 2^64 ->
  lane L0 c0 -> lane L1 c1 -> lane L2 c2 -> lane L3 c3 -> lane L4 c4 ->
  bytes_at asegs m q blk -> acc asegs m q 20 ->
  evt asegs (fun ms' => exists (t0' t1' a0' a2' a3' a4' a7' : word),
      ms' = MS (mkR ra sp gp tp t0' t1' (wz T2) L2 s1 a0' (wz (q + 20)) a2' a3' a4' (wz SHB) (wz CRCA_CTAB) a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz T3) t4 L3
                    (wz (ubsan_halts.GzW.S1.cks.CkModel.braid_last [c0; c1; c2; c3; c4] (map (fun b : byte =>
                      bv_unsigned b) blk))))
               F (wz CRCA_LBX) fc None m (seg_rom asegs)
      /\ bv_unsigned a2' = (T2 + T3 * -20) mod 2^64)
    (MS (mkR ra sp gp tp t0 t1 (wz T2) L2 s1 a0 (wz q) a2 L1 L4 (wz SHB) (wz CRCA_CTAB) a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz T3) t4 L3 L0)
        F (wz CRCA_LB) fc None m (seg_rom asegs)).
Proof using AF HA MI ORc.
  intros until fc. intros LEN PQ Q4 QH RT2 RT3 HL0 HL1 HL2 HL3 HL4 BY ACC.
  rewrite (braid_last_halves c0 c1 c2 c3 c4 _ ltac:(rewrite length_map; exact LEN)).
  eapply evt_cut; [apply (crcA_last1 RT AF Σ m HA MI ORc q T2 T3 blk L0 L1 L2 L3 L4 c0 c1 c2 c3 c4); assumption |].
  intros ms1 (t0' & t1' & a0' & a3' & a7' & A & -> & RA & MA).
  apply (crcA_last2 RT AF Σ m HA MI ORc q T2 T3 A _ blk L2 L3 L4 c3 c4); assumption.
Qed.
End LAST.
