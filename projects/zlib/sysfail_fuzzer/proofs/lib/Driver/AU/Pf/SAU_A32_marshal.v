(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition stat_sd (m : word -> option byte) A (w : word) := write_to_mem m (wa A) (le8 w).
Definition stat_pack m A w2 w3 w4 w5 :=
  stat_sd (stat_sd (stat_sd (stat_sd m A w2) (A+8) w3) (A+16) w4) (A+24) w5.

Local Ltac lens := rewrite ?length_le8; lia.
Lemma stat_pack_bytesSA : forall m A w2 w3 w4 w5,
  0 <= A -> A + 32 <= 2^64 ->
  bytes_at psegsAUS (stat_pack m A w2 w3 w4 w5) A (u64s [w2;w3;w4;w5]).
Proof.
  intros. unfold stat_pack, stat_sd. cbn [u64s]. rewrite app_nil_r.
  apply bytes_at_app. split.
  - do 3 (apply bytes_at_write_other; [|lens|lens|left; lens]). apply bytes_at_write_same; lens.
  - rewrite length_le8. change (Z.of_nat 8) with 8. apply bytes_at_app. split.
    + do 2 (apply bytes_at_write_other; [|lens|lens|left; lens]). apply bytes_at_write_same; lens.
    + rewrite length_le8. replace (A+8+Z.of_nat 8) with (A+16) by lia. apply bytes_at_app. split.
      * apply bytes_at_write_other; [apply bytes_at_write_same; lens|lens|lens|left; lens].
      * rewrite length_le8. replace (A+16+Z.of_nat 8) with (A+24) by lia. apply bytes_at_write_same; lens.
Qed.

Lemma stat_pack_aboveSA : forall m A w2 w3 w4 w5 x bs,
  0 <= A -> A + 32 <= x -> A + 32 <= 2^64 -> bytes_at psegsAUS m x bs ->
  bytes_at psegsAUS (stat_pack m A w2 w3 w4 w5) x bs.
Proof.
  intros. unfold stat_pack, stat_sd. do 4 (apply bytes_at_write_other; [|lens|lens|right; lens]). assumption.
Qed.

Local Lemma stat_reload : forall m A w, bytes_at psegsAUS m A (le8 w) ->
  ov_read_bytes psegsAUS m (wa A) 8 = Some (le8 w).
Proof.
  intros. apply (u64ro_read psegsAUS m A [w] 0); [cbn [u64s]; rewrite app_nil_r; assumption|reflexivity|lia|f_equal;lia].
Qed.



Lemma stat_marshalSA : forall RNG m A ra gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 V
  w0 w1 w2 w3 w4 w5 dig nf pres sz t3 t4 t5 t6 FR fc,
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rng RNG A 120 -> wr_at psegsAUS m A 32 ->
  bytes_at psegsAUS m (A+112) (le8 pres) -> bytes_at psegsAUS m (A+104) (le8 sz) -> bytes_at psegsAUS m (A+96) (le8 dig) ->
  evtF psegsAUS RNG (fun ms => ms = entry_ms psegsAUS AddrAUS.f_dsl_note (wz (AddrAUS.f_dsl_step+0x24e8))
    (wz A) gp tp t0 t1 t2 s0 (wz (A+32)) V (wz AddrAUS.d___str__86) pres sz dig nf w0 w1
    s2 s3 s4 w3 w4 V nf w0 w1 w2 t3 t4 t5 t6 FR fc (stat_pack m A w2 w3 w4 w5))
    (entry_ms psegsAUS (AddrAUS.f_dsl_step+0x24ac) ra (wz (A+32)) gp tp t0 t1 t2 s0 (wz (A+32))
      w5 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 w3 w4 V nf w0 w1 w2 t3 t4 t5 t6 FR fc m).
Proof.
  intros until fc. intros IMG STACK W HP HZ HD. pose proof W as (L & H & _).
  set (m0 := stat_sd m A w2). set (m1 := stat_sd m0 (A+8) w3).
  set (m2 := stat_sd m1 (A+16) w4). set (m3 := stat_sd m2 (A+24) w5).
  assert (W0 : wr_at psegsAUS m0 A 32) by (apply wr_at_write; exact W).
  assert (W1 : wr_at psegsAUS m1 A 32) by (apply wr_at_write; exact W0).
  assert (W2 : wr_at psegsAUS m2 A 32) by (apply wr_at_write; exact W1).
  pose proof (wr_at_store_ok psegsAUS m A 32 0 8 W ltac:(lia) ltac:(lia)) as S0. rewrite Z.add_0_r in S0.
  pose proof (wr_at_store_ok psegsAUS m0 A 32 8 8 W0 ltac:(lia) ltac:(lia)) as S1.
  pose proof (wr_at_store_ok psegsAUS m1 A 32 16 8 W1 ltac:(lia) ltac:(lia)) as S2.
  pose proof (wr_at_store_ok psegsAUS m2 A 32 24 8 W2 ltac:(lia) ltac:(lia)) as S3.
  assert (R0 : ov_read_bytes psegsAUS m3 (wa (A+112)) 8 = Some (le8 pres))
    by (exact (stat_reload _ _ _ (stat_pack_aboveSA m A w2 w3 w4 w5 (A+112) (le8 pres) L ltac:(lia) H HP))).
  assert (R1 : ov_read_bytes psegsAUS m3 (wa (A+104)) 8 = Some (le8 sz))
    by (exact (stat_reload _ _ _ (stat_pack_aboveSA m A w2 w3 w4 w5 (A+104) (le8 sz) L ltac:(lia) H HZ))).
  assert (R2 : ov_read_bytes psegsAUS m3 (wa (A+96)) 8 = Some (le8 dig))
    by (exact (stat_reload _ _ _ (stat_pack_aboveSA m A w2 w3 w4 w5 (A+96) (le8 dig) L ltac:(lia) H HD))).
  unfold entry_ms. zstep. try replace (A+32+-32) with A by lia. zstep. zstep.
  zstep. change (write_to_mem m (wz A) (le8 w2)) with m0. zstep. change (write_to_mem m0 (wz (A+8)) (le8 w3)) with m1. zstep. change (write_to_mem m1 (wz (A+16)) (le8 w4)) with m2. zstep. change (write_to_mem m2 (wz (A+24)) (le8 w5)) with m3.
  change (stat_pack m A w2 w3 w4 w5) with m3. clearbody m3. clear - IMG STACK R0 R1 R2.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evtF_done. reflexivity.
Qed.
