(* UB twin of                 (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.SegTrip — small facts the loop twins use (              ,           ;        I3b link 1). *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Huff.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import ZBitsIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import DeflateSpec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Seg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.                                    

Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma iter1_step : forall c q q', inf_iter14 1 c q = Some q' -> inf_step14 c q = InfCont q'.
Proof.
  intros c q q' H. cbn [inf_iter14] in H.
  destruct (inf_step14 c q) as [x| | | |]; try discriminate H. injection H as <-. reflexivity.
Qed.

Lemma syms_within_b_app_r : forall W p t, syms_within_b W (p ++ t) = true -> syms_within_b W t = true.
Proof.
  intros W p t H. unfold syms_within_b in *. rewrite forallb_app in H.
  apply andb_prop in H. exact (proj2 H).
Qed.

Lemma syms_within_b_tail : forall W s t, syms_within_b W (s :: t) = true -> syms_within_b W t = true.
Proof.
  intros W s t H. unfold syms_within_b in *. cbn [forallb] in H. apply andb_prop in H. exact (proj2 H).
Qed.

Lemma syms_within_b_head : forall W len dist t, syms_within_b W (LzRef len dist :: t) = true -> Z.of_nat dist <= W.
Proof.
  intros W len dist t H. unfold syms_within_b in H. cbn [forallb] in H. apply andb_prop in H.
  destruct H as [H _]. apply Z.leb_le in H. exact H.
Qed.

(** A slow trip's segment: one state, or two through LIT. *)
Lemma segw_trip : forall W c q k, GoodW W c q ->
  (k = 1%nat \/ (k = 2%nat /\ exists qm, inf_iter14 1 c q = Some qm
     /\ h_mode (s_hdr (q_st qm)) = M_LIT /\ u_offset (s_cur (q_st qm)) = u_offset (s_cur (q_st q)))) ->
  SegW W c q k.
Proof.
  intros W c q k H [->|(-> & qm & E & Hm & Ho)]; [apply segw_one; exact H|].
  apply (segw_two W c q qm H E).
  apply goodw_plain; try (rewrite Hm; discriminate).
  rewrite Ho. exact (proj1 H).
Qed.

End RtBudS.
