(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial Resource.
Import ListNotations.
Open Scope Z_scope.

Section Bridge.
Variable seg_rom : list Segment -> heap.
Variable bytes_at : list Segment -> heap -> Z -> nat -> list Z.
Variable byte_at : list Segment -> heap -> Z -> Z.
Definition one segs (m : heap) (a : word) : option (list byte) :=
  option_map (fun b => [b]) (match m a with Some b => Some b | None => seg_rom segs a end).
Hypothesis advance : forall ss m p n, bytes_at ss m p (S n) = byte_at ss m p :: bytes_at ss m (p+1) n.
Hypothesis bytes_at_length : forall ss m n p, length (bytes_at ss m p n) = n.
Hypothesis bytes_at_range : forall ss m n p, Forall (fun b => 0 <= b < 256) (bytes_at ss m p n).
Hypothesis byte_at_rdn : forall ss m a (b : byte),
  one ss m (Z_to_bv 64 a) = Some [b] -> byte_at ss m a = bv_unsigned b.
Variable segs : list Segment.

Definition readable (m : heap) p n :=
  forall i, 0 <= i < Z.of_nat n -> exists b : byte,
    one segs m (Z_to_bv 64 (p+i)) = Some [b].

Local Lemma read_index m n p i :
  (i < n)%nat -> nth i (bytes_at segs m p n) 0 = byte_at segs m (p + Z.of_nat i).
Proof.
  revert p n. induction i as [|i IH]; intros p [|n] H; try lia.
  - rewrite advance, Z.add_0_r. reflexivity.
  - rewrite advance. cbn [nth]. rewrite IH by lia. f_equal. lia.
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
  unfold one in E. cbn zeta.
  destruct (match m (Z_to_bv 64 (p + Z.of_nat i)) with
    | Some b => Some b | None => seg_rom segs (Z_to_bv 64 (p + Z.of_nat i)) end)
    as [c|]; [|discriminate].
  injection E as ->. cbn [option_map]. f_equal. apply bv_eq.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. symmetry. apply Z.mod_small. exact (bv_unsigned_in_range 8 b).
Qed.

Lemma unpack m p bs :
  holds (data (seg_rom segs) p bs) m ->
  readable m p (length bs) /\ bytes_at segs m p (length bs) = bs.
Proof.
  intros [[A [B H]] Range].
  assert (Read : forall i, (i < length bs)%nat ->
      one segs m (Z_to_bv 64 (p + Z.of_nat i)) = Some [Z_to_bv 8 (nth i bs 0)]).
  { intros i I. specialize (H i ltac:(rewrite length_map; lia)).
    rewrite nth_error_map, (nth_error_nth' _ 0 I) in H.
    unfold one. cbn zeta in H. rewrite H. reflexivity. }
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
