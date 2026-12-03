(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcB Require Import CrcB_kit CrcB_bytes CrcB_braid CrcB_lastA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcA Require Import CrcA_lanes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Local Ltac sl := zstep; if_false.

Section LASTB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (m : mem).
Hypothesis HA : ART RT Σ m.
Hypothesis MI : mem_inv bsegs m.
Hypothesis ORc : shz_or RT Σ CRCA_CTAB 1024.

(** 0(sp) holds T3 (blks) *)
Lemma crcA_last2 : forall (q T2 T3 A20 x2 : Z) (blk : list byte) (L3 L4 : word) (c3 c4 : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a4 a5 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t5 t6 : word) (cs : list cell)
    (F : bvmap 5 word) (fc : bv 32),
  length blk = 20%nat -> 0 < q -> q mod 4 = 0 -> q + 20 < 2^47 -> 0 <= T2 < 2^64 -> 0 <= T3 < 2^64 ->
  lane L3 c3 -> lane L4 c4 -> 0 <= A20 < 2^64 -> A20 mod 2^32 = x2 ->
  rw_cells bsegs m (bv_unsigned sp) (C8 (wz T3) :: cs) ->
  bytes_at bsegs m q blk -> acc bsegs m q 20 ->
  evt bsegs (fun ms' => exists (t1' a0' a2' a3' a4' : word),
      ms' = MS (mkR ra sp gp tp t0 t1' t2 s0 s1 a0' (wz (q + 20)) a2' a3' a4'
                    (wz (last_tail x2 c3 c4 (map (fun b : byte => bv_unsigned b) blk))) L4 (wz SHB) (wz CRCA_CTAB)
                    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 L3 t5 t6)
               F (wz CRCA_LBX) fc None m (seg_rom bsegs)
      /\ bv_unsigned a2' = (T2 + T3 * -20) mod 2^64)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz q) (wz T2) (wz A20) a4 a5 L4 (wz SHB) (wz CRCA_CTAB)
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 L3 t5 t6)
        F (wz CRCA_LBM) fc None m (seg_rom bsegs)).
Proof using AF HA MI ORc.
  intros until fc. intros LEN PQ Q4 QH RT2 RT3 HL3 HL4 RA20 MA20 FR BY ACC.
  unfold CRCA_LBM, CRCA_LBX, CRCA_CTAB.
  pose proof ORc as ORc'. unfold CRCA_CTAB in ORc'.
  destruct blk as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 [|? ?]]]]]]]]]]]]]]]]]]]]];
    try (cbn [length] in LEN; lia).
  pose proof (bytes_at_ov_read bsegs m q _ 12 4 BY ltac:(cbn; lia)) as RW3.
  pose proof (bytes_at_ov_read bsegs m q _ 16 4 BY ltac:(cbn; lia)) as RW4.
  cbn [firstn skipn Z.of_nat Pos.of_succ_nat Pos.succ] in RW3, RW4.
  change (Z.of_nat 12) with 12 in RW3. change (Z.of_nat 16) with 16 in RW4.
  rewrite <- le4_w4 in RW3, RW4.
  set (w3 := CM.wle (bv_unsigned b12) (bv_unsigned b13) (bv_unsigned b14) (bv_unsigned b15)).
  set (w4' := CM.wle (bv_unsigned b16) (bv_unsigned b17) (bv_unsigned b18) (bv_unsigned b19)).
  unfold lane in HL3, HL4.
  assert (Rc3 : 0 <= c3 < 2^32) by (rewrite <- HL3; apply Z.mod_pos_bound; lia).
  assert (Rc4 : 0 <= c4 < 2^32) by (rewrite <- HL4; apply Z.mod_pos_bound; lia).
  assert (Rw3 : 0 <= w3 < 2^32) by (unfold w3; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw4 : 0 <= w4' < 2^32) by (unfold w4'; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rx2 : 0 <= x2 < 2^32) by (rewrite <- MA20; apply Z.mod_pos_bound; lia).
  last_cstep A20 MA20 x2 A21 RA21 MA21 y21 Ry21.
  last_cstep A21 MA21 y21 A22 RA22 MA22 y22 Ry22.
  last_cstep A22 MA22 y22 A23 RA23 MA23 y23 Ry23.
  last_wtrans A23 MA23 y23 ACC q 12 6 0x89edc (w4 b12 b13 b14 b15) L3 c3 w3 HL3 A30 RA30 MA30.
  set (x3 := Z.lxor (Z.lxor c3 w3) (CM.crc_word1 y23)) in MA30.
  assert (Rx3 : 0 <= x3 < 2^32) by (unfold x3; apply lxor32_range; [apply lxor32_range; lia| apply crc_word1_range; lia]).
  last_cstep A30 MA30 x3 A31 RA31 MA31 y31 Ry31.
  last_cstep A31 MA31 y31 A32 RA32 MA32 y32 Ry32.
  last_cstep A32 MA32 y32 A33 RA33 MA33 y33 Ry33.
  last_wtrans A33 MA33 y33 ACC q 16 6 0x89f9c (w4 b16 b17 b18 b19) L4 c4 w4' HL4 A40 RA40 MA40.
  set (x4 := Z.lxor (Z.lxor c4 w4') (CM.crc_word1 y33)) in MA40.
  assert (Rx4 : 0 <= x4 < 2^32) by (unfold x4; apply lxor32_range; [apply lxor32_range; lia| apply crc_word1_range; lia]).
  last_cstep A40 MA40 x4 A41 RA41 MA41 y41 Ry41.
  last_cstep A41 MA41 y41 A42 RA42 MA42 y42 Ry42.
  last_cstep A42 MA42 y42 A43 RA43 MA43 y43 Ry43.
  (* word 4's last step: the entry's zero shadow, -20, lwu the entry, y >> 8, blks from 0(sp), the length, the CRC *)
  zstep. zstep. zstep.
  rewrite (land_mod32 A43 255) by lia. rewrite MA43, shl2.
  pose proof (land255_range y43). pose proof (ctab_range (Z.land y43 255)). pose proof (tab_rdy m y43 MI).
  zstep. zstep. zstep. sl.
  zstep. zstep. rewrite zx32_wz by (apply ctab_range).
  zstep. zstep. zstep. zstep. zstep. zstep.
  change (bv_wrap 32 A43) with (A43 mod 2^32). rewrite MA43, (srl8_small y43) by lia.
  (* the model's braid_last tail, folded through the walk's names (no unfolding race in the conversion) *)
  assert (EBL : last_tail x2 c3 c4
                  (map (fun b : byte => bv_unsigned b) [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14; b15; b16; b17; b18; b19])
                = Z.lxor (CT.ctab (Z.land y43 255)) (Z.shiftr y43 8)).
  { unfold last_tail. cbn [CM.words_le map]. fold w3 w4'. unfold CM.crc_word.
    fold y21 y22 y23 x3 y31 y32 y33 x4 y41 y42 y43. unfold CM.crc_word1 at 1. apply Z.lxor_comm. }
  rewrite EBL.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  replace (T3 * 18446744073709551596 + T2) with ((T2 + T3 * -20) + T3 * 2^64) by lia.
  apply Z.mod_add. lia.
Qed.
End LASTB.
