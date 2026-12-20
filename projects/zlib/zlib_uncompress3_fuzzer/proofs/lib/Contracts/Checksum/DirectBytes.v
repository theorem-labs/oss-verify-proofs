(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit Require Import FuzzMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Import Spatial Resource.
Import ListNotations.
Open Scope Z_scope.

Section Bridge.
Variable segs : list Segment.

Definition readable (m : heap) p n :=
  forall i, 0 <= i < Z.of_nat n -> exists b : byte,
    rdn segs m (Z_to_bv 64 (p+i)) 1 = Some [b].

Local Lemma read_index m n p i :
  (i < n)%nat -> nth i (bytes_at segs m p n) 0 = byte_at segs m (p + Z.of_nat i).
Proof.
  revert p n. induction i as [|i IH]; intros p [|n] H; try lia.
  - rewrite Z.add_0_r. reflexivity.
  - cbn [bytes_at nth]. rewrite IH by lia. f_equal. lia.
Qed.

Lemma pack m p n :
  0 <= p -> p + Z.of_nat n <= 2^64 -> readable m p n ->
  holds (data (seg_rom segs) p (bytes_at segs m p n)) m.
Proof.
  intros A B R. split; [|apply bytes_at_range].
  split; [exact A|]. rewrite length_map, bytes_at_length. split; [exact B|].
  intros i H. destruct (R (Z.of_nat i) ltac:(lia)) as [b E].
  rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite bytes_at_length; lia).
  rewrite read_index by lia. rewrite (byte_at_rdn _ _ _ _ E).
  cbn [rdn] in E. cbn zeta.
  destruct (match m (Z_to_bv 64 (p + Z.of_nat i)) with
    | Some b => Some b | None => seg_rom segs (Z_to_bv 64 (p + Z.of_nat i)) end)
    as [c|]; [|discriminate].
  injection E as ->. cbn [option_map]. f_equal. apply bv_eq.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. symmetry. apply Z.mod_small. exact (u8_range b).
Qed.

Lemma unpack m p bs :
  holds (data (seg_rom segs) p bs) m ->
  readable m p (length bs) /\ bytes_at segs m p (length bs) = bs.
Proof.
  intros [[A [B H]] Range].
  assert (Read : forall i, (i < length bs)%nat ->
      rdn segs m (Z_to_bv 64 (p + Z.of_nat i)) 1 = Some [Z_to_bv 8 (nth i bs 0)]).
  { intros i I. specialize (H i ltac:(rewrite length_map; lia)).
    rewrite nth_error_map, (nth_error_nth' _ 0 I) in H.
    cbn [rdn]. cbn zeta in H. rewrite H. reflexivity. }
  split.
  - intros i I. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    eexists. apply Read. lia.
  - apply nth_ext with (d:=0) (d':=0); [apply bytes_at_length|].
    intros i I. rewrite bytes_at_length in I.
    rewrite read_index by lia. rewrite (byte_at_rdn _ _ _ _ (Read i I)).
    rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small.
    apply (proj1 (Forall_forall _ _) Range). now apply nth_In.
Qed.
End Bridge.
