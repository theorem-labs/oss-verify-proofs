(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/GzCrcA/CrcB_last.v from live:BOBGzCrcB/CrcB_last.v, source md5                                  *)
(** * GzCrcB.CrcB_last: crc32_z's last braided block on gzio_fuzzer's ASan image (gzio P2a)

    From         (word 0's check passed) to        : the five lanes folded into one CRC through crc_word, four
    crc_table entries per word ([ubsan_halts.GzW.S1.cks.CkModel.braid_last]).  Composed from its two halves, CrcB_lastA
      (words 0-2) and CrcB_lastB
    (words 3-4), so that neither file nears the five-minute rule; the statement is the one the whole walk had. *)

From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBGzCrcB.CrcB_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzCrcA.CrcA_lanes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_braid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export AsanUbsan.W5B.GzCrcA.CrcB_lastA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_lastB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Hypothesis MI : mem_inv bosegs m.
Hypothesis ORc : shz_or RT Σ CRCB_CTAB 1024.

(** [ubsan_halts.GzW.S1.cks.CkModel.braid_last] through the two halves' values. *)
Lemma braid_last_halves : forall (c0 c1 c2 c3 c4 : Z) (bs : list Z), length bs = 20%nat ->
  ubsan_halts.GzW.S1.cks.CkModel.braid_last [c0; c1; c2; c3; c4] bs = last_tail (last_x2 c0 c1 c2 bs) c3 c4 bs.
Proof.
  intros c0 c1 c2 c3 c4 bs LEN.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 [|? ?]]]]]]]]]]]]]]]]]]]]];
    try (cbn [length] in LEN; lia).
  reflexivity.
Qed.

Lemma crcB_last : forall (q T2 T3 : Z) (blk : list byte) (L0 L1 L2 L3 L4 : word) (c0 c1 c2 c3 c4 : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 s3 s6 s7 s8 s9 s10 s11 t3 t5 t6 : word) (fr : list cell) (F : bvmap 5 word) (fc : bv 32),
  length blk = 20%nat -> 0 < q -> q mod 4 = 0 -> q + 20 < 2^47 -> 0 <= T2 < 2^64 -> 0 <= T3 < 2^64 ->
  lane L0 c0 -> lane L1 c1 -> lane L2 c2 -> lane L3 c3 -> lane L4 c4 ->
  bytes_at bosegs m q blk -> acc bosegs m q 20 -> rw_cells bosegs m (bv_unsigned sp) (C8 (wz T3) :: fr) ->
  evt bosegs (fun ms' => exists (t1' a0' a2' a3' a4' : word),
      ms' = MS (mkR ra sp gp tp t0 t1' t2 s0 s1 a0' (wz (q + 20)) a2' a3' a4'
                    (wz (ubsan_halts.GzW.S1.cks.CkModel.braid_last [c0; c1; c2; c3; c4] (map (fun b : byte =>
                      bv_unsigned b) blk))) L4 (wz SHB) (wz CRCB_CTAB)
                    s3 L2 L1 s6 s7 s8 s9 s10 s11 t3 L3 t5 t6)
               F (wz CRCB_LBX) fc None m (seg_rom bosegs)
      /\ bv_unsigned a2' = (T2 + T3 * -20) mod 2^64)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz q) (wz T2) a3 a4 L0 L4 (wz SHB) (wz CRCB_CTAB)
             s3 L2 L1 s6 s7 s8 s9 s10 s11 t3 L3 t5 t6)
        F (wz CRCB_LB) fc None m (seg_rom bosegs)).
Proof using AF HA MI ORc.
  intros until fc. intros LEN PQ Q4 QH RT2 RT3 HL0 HL1 HL2 HL3 HL4 BY ACC FR0.
  rewrite (braid_last_halves c0 c1 c2 c3 c4 _ ltac:(rewrite length_map; exact LEN)).
  eapply evt_cut; [apply (crcB_last1 RT AF Σ m HA MI ORc q blk L0 L1 L2 L3 L4 c0 c1 c2 c3 c4); assumption |].
  intros ms1 (t1' & a0' & a4' & a5' & A & -> & RA & MA).
  eapply (crcB_last2 RT AF Σ m HA MI ORc q T2 T3 A _ blk L3 L4 c3 c4); eassumption.
Qed.
End LAST.
