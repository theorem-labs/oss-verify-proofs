(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (       ,           ; RtM2FileBX stage 2):                   (       's             ) over                , md5                                  *)
(** * W5D.DrvErrnoA — DRAFT r0 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             

    The ASan image's errno cell is a 4-byte read-write cell IN EVERY MEMORY: it lies in a readable, writable segment
    whose image bytes are defined, so [mrd] falls back to them wherever the overlay has no byte.  So CLX's errno
    conjunct holds after any call that may change errno (close: DiagIoIfaceA's close_implA munches the cell).
    A copy of                   's seg_rw_* soundness lemmas and cells_c4_of (that file is not in this cone: it reads
    the AS symbolic-execution stack), with AS/AsanPlanSound's Z_to_le_bytes_to_Z and bytes_le_to_Z_cons. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition seg_rw_byte (SEGS : list Segment) (z : Z) : bool :=
  match find_segment SEGS z 1 with
  | Some s => (seg_writable s && seg_readable s &&
               match segment_byte_at (seg_bytes s) (Z.to_N (z - Z.of_N (seg_base s))) with Some _ => true | None => false end)%bool
  | None => false
  end.

Fixpoint seg_rw_go (SEGS : list Segment) (a : Z) (fuel : nat) : bool :=
  match fuel with O => true | S f => (seg_rw_byte SEGS a && seg_rw_go SEGS (a + 1) f)%bool end.
Definition seg_rw_ok (SEGS : list Segment) (a n : Z) : bool :=
  (Z.leb 0 a && Z.leb 0 n && Z.leb (a + n) (2 ^ 64) && seg_rw_go SEGS a (Z.to_nat n))%bool.

Lemma seg_rw_go_sound : forall SEGS f a, seg_rw_go SEGS a f = true -> forall i, 0 <= i < Z.of_nat f -> seg_rw_byte SEGS (a + i) = true.
Proof.
  induction f as [|f IH]; intros a H i Hi; [lia|]. cbn [seg_rw_go] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec i 0) as [->|Hne]; [rewrite Z.add_0_r; exact H1|].
  replace (a + i) with ((a + 1) + (i - 1)) by lia. apply (IH _ H2). lia.
Qed.

Lemma seg_rw_byte_sound : forall SEGS m z, 0 <= z < 2 ^ 64 -> seg_rw_byte SEGS z = true ->
  wview SEGS m (wa z) <> None /\ exists b, mrd SEGS m (wa z) = Some b.
Proof.
  intros SEGS m z Hz H. unfold seg_rw_byte in H.
  destruct (find_segment SEGS z 1) as [s|] eqn:F; [|discriminate].
  apply andb_prop in H as [H Hb]. apply andb_prop in H as [Hw Hr].
  destruct (segment_byte_at (seg_bytes s) (Z.to_N (z - Z.of_N (seg_base s)))) as [bb|] eqn:Hby; [|discriminate].
  assert (Hu : bv_unsigned (wa z) = z) by (apply wa_unsigned; exact Hz).
  unfold wview, mrd. destruct (m (wa z)) as [b0|].
  - split; [discriminate| exists b0; reflexivity].
  - match goal with |- context [find_segment SEGS ?x 1] => assert (Ex : x = z) by exact Hu; rewrite Ex end.
    rewrite F, Hw, Hby. split; [discriminate|].
    exists bb. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Common.PropExec.seg_rom,
      memory_read. change (Z.of_N 1) with 1.
    match goal with |- context [find_segment SEGS ?x 1] => assert (Ex2 : x = z) by exact Hu; rewrite Ex2 end.
    rewrite F, Hr. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite Hby. reflexivity.
Qed.

Lemma seg_rw_ok_sound : forall SEGS a n, seg_rw_ok SEGS a n = true -> forall m, wr_at SEGS m a n /\ stk SEGS m a (a + n).
Proof.
  intros SEGS a n H m. unfold seg_rw_ok in H.
  apply andb_prop in H as [H Hall]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3.
  assert (G : forall i, 0 <= i < n -> wview SEGS m (wa (a + i)) <> None /\ exists b, mrd SEGS m (wa (a + i)) = Some b).
  { intros i Hi. apply seg_rw_byte_sound; [lia|]. apply (seg_rw_go_sound _ _ _ Hall). lia. }
  split.
  - split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (G i Hi)).
  - split; [lia|]. split; [lia|]. intros x Hx. replace x with (a + (x - a)) by lia. apply G. lia.
Qed.

Lemma stk_bytes' : forall SEGS m a n, stk SEGS m a (a + Z.of_nat n) -> exists bs, length bs = n /\ bytes_at SEGS m a bs.
Proof.
  intros SEGS m a n (H1 & H2 & H).
  exists (map (fun i => match mrd SEGS m (wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n)).
  rewrite length_map, length_seq. split; [reflexivity|].
  split; [lia|]. split; [rewrite length_map, length_seq; lia|].
  intros i Hi. rewrite length_map, length_seq in Hi.
  rewrite nth_error_map, (nth_error_nth' (seq 0 n) 0%nat) by (rewrite length_seq; lia). rewrite seq_nth by lia. cbn [option_map Nat.add].
  destruct (H (a + Z.of_nat i) ltac:(lia)) as [_ [b Hb]]. rewrite Hb. reflexivity.
Qed.

Lemma bytes_le_to_Z_cons' : forall (b : byte) bs,
  bytes_le_to_Z (b :: bs) = bv_unsigned b + bytes_le_to_Z bs * 256.
Proof.
  intros b bs. cbn [bytes_le_to_Z]. pose proof (u8_range b) as Hb. pose proof (bytes_le_to_Z_nonneg bs) as Hr.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite <- Z.lxor_lor.
  - rewrite Z.add_nocarry_lxor; [reflexivity|].
    apply Z.bits_inj'; intros i Hi; rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + change 256 with (2 ^ 8). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
    + rewrite (Z_testbit_high 8 (bv_unsigned b) i) by lia. reflexivity.
  - apply Z.bits_inj'; intros i Hi; rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + change 256 with (2 ^ 8). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
    + rewrite (Z_testbit_high 8 (bv_unsigned b) i) by lia. reflexivity.
Qed.

Lemma Z_to_le_bytes_to_Z' : forall bs, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes]. rewrite bytes_le_to_Z_cons'.
  pose proof (u8_range b) as Hb. pose proof (bytes_le_to_Z_nonneg bs) as Hr.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace ((bv_unsigned b + bytes_le_to_Z bs * 256) / 256) with (bytes_le_to_Z bs) by lia. exact IH.
Qed.

Lemma cells_c4_of' : forall SEGS m a bs, length bs = 4%nat -> bytes_at SEGS m a bs -> exists v, cells_at SEGS m a [C4 v].
Proof.
  intros SEGS m a bs Hl Hb. exists (Z_to_bv 64 (bytes_le_to_Z bs)). split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le4.
  pose proof (bytes_le_to_Z_bound bs) as Bd. rewrite Hl in Bd. change (2 ^ (8 * Z.of_nat 4)) with 4294967296 in Bd.
  pose proof (bytes_le_to_Z_nonneg bs) as Bn.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  rewrite <- Hl at 1. rewrite Z_to_le_bytes_to_Z'. exact Hb.
Qed.

Lemma seg_rw_errno' : seg_rw_ok asegs ERRNO_A 4 = true. Proof. vm_compute. reflexivity. Qed.

(** the errno cell, in any memory *)
Theorem errno_any : forall m : word -> option byte, exists v, rw_cells asegs m ERRNO_A [C4 v].
Proof.
  intros m. destruct (seg_rw_ok_sound _ _ _ seg_rw_errno' m) as [We Se].
  destruct (stk_bytes' asegs m ERRNO_A 4 Se) as (bs & Hl & Hb). destruct (cells_c4_of' _ _ _ _ Hl Hb) as [v Hv].
  exists v. split; [exact Hv| exact We].
Qed.
