(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-reloc (       ): ZL2W/RtWrBytes.v                                  -> ZL2W/RtWrBytesU.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(** * ZL2W.RtWrBytesU — writable memory of the round-trip image holds bytes (          ,           ).  NEW.

    At this image every writable segment is readable (ZL2L.RtEnvLawsU.wview_mrd_r), so a range [wr_at] says is
    writable also reads back as SOME bytes.  This gives a contract's callee the bytes now in its output room from
    the room's [wr_at] alone: the [u8arr] of the room's present bytes that W5R's inflate walk reads. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2L.RtEnvLawsU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

Definition rd_or0 (m : mem) (Q : Z) (i : nat) : byte :=
  match mrd psegs m (wa (Q + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end.

(** the bytes a writable range reads back *)
Lemma wr_at_bytes : forall (m : mem) Q n, 0 <= n -> wr_at psegs m Q n ->
  exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs m Q bs.
Proof.
  intros m Q n Hn (HQ & Hhi & HW).
  exists (map (rd_or0 m Q) (seq 0 (Z.to_nat n))).
  rewrite length_map, length_seq, Z2Nat.id by exact Hn. split; [reflexivity|].
  split; [exact HQ|]. split; [rewrite length_map, length_seq, Z2Nat.id by exact Hn; exact Hhi|].
  intros i Hi. rewrite length_map, length_seq in Hi.
  rewrite nth_error_map, (nth_error_nth' (seq 0 (Z.to_nat n)) 0%nat) by (rewrite length_seq; exact Hi).
  rewrite seq_nth by exact Hi. cbn [option_map]. rewrite Nat.add_0_l. unfold rd_or0.
  destruct (RtEnvLawsU.wview_mrd_r m (wa (Q + Z.of_nat i))) as [b Hb]; [apply HW; lia|].
  rewrite Hb. reflexivity.
Qed.

(** the same as the [u8arr] of a list of byte values, the form W5R's walk reads *)
Lemma wr_at_u8arr : forall (m : mem) Q n, 0 <= n -> wr_at psegs m Q n ->
  exists old : list Z, Z.of_nat (length old) = n
    /\ u8arr psegs m Q (map (fun x => Z_to_bv 8 x) old) /\ Forall (fun x => 0 <= x < 256) old.
Proof.
  intros m Q n Hn HW. destruct (wr_at_bytes m Q n Hn HW) as (bs & Hl & Hb).
  assert (E : map (fun x => Z_to_bv 8 x) (map (fun b : byte => bv_unsigned b) bs) = bs).
  { rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. }
  exists (map (fun b : byte => bv_unsigned b) bs). rewrite length_map. split; [exact Hl|].
  rewrite E. split; [split; [exact Hb| rewrite Hl; exact HW]|].
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.
