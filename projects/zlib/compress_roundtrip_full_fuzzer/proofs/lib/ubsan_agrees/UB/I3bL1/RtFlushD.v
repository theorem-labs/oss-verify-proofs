(* U twin of                  (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * I3bL1.RtFlushD — piece (b6) of IH3 (iii), part 1: link 1's distance fact (RtEntry.RtDistW2) for RT's one call
    on a flush-point prefix (pc-inflate,           ;       ). The run up to the stall is a good segment
    (the block walk's SegW, I3bL1/BsPreW); the stall adds the TYPE state, and with 3 to 9 bits of the mark the LEN_
    state the fixed arm reaches, which has fewer than 6 bytes in (no fast call) and the TYPE state's offset
    ([typedo_cur]). RT leaves from the last of them (I3bL1/RtStall2), so Seg.rtdist_of_seg closes it. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import ZBitsBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import DeflateSpec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6C.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6D.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZRepro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproL0E.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.J1FrameE2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtEntry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.Seg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall.    (*          UB twins (RtStall* read UB's Inflate) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I14.                                    

Local Open Scope Z_scope.

(** TYPEDO keeps the cursor record (the offset lives there). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma typedo_cur : forall c q q1, inf_TYPEDO c q = InfCont q1 -> s_cur (q_st q1) = s_cur (q_st q).
Proof.
  intros c q q1 E. unfold inf_TYPEDO in E. cbv zeta in E.
  destruct (negb (h_last (s_hdr (q_st q)) =? 0)); [injection E as <-; reflexivity|].
  destruct (inf_nb 3 (q_br q)) as [b|b]; [| discriminate E].
  destruct (br_bits_of 2 (br_dropbits 1 b) =? 0); [injection E as <-; reflexivity|].
  destruct (br_bits_of 2 (br_dropbits 1 b) =? 1);
    [destruct (n_flush c =? Z_TREES); [discriminate E | injection E as <-; reflexivity]|].
  destruct (br_bits_of 2 (br_dropbits 1 b) =? 2); injection E as <-; reflexivity.
Qed.

(** RtDistW2 for a run whose last good segment ends at a TYPE state inside the partial-flush mark. *)
Theorem rt_stall_dist : forall W c q0 K q' j, zr_cflush_ok c -> SegW W c q0 K -> inf_iter14 K c q0 = Some q' ->
  h_mode (s_hdr (q_st q')) = M_TYPE -> h_last (s_hdr (q_st q')) = 0 -> br_wf (q_br q') ->
  br_stream (q_br q') = firstn j mark -> (j <= 9)%nat -> u_offset (s_cur (q_st q')) <= W ->
  RtDistW2 W c q0.
Proof.
  intros W c q0 K q' j Hc HS EK Hm Hl Hwf Hs Hj Ho.
  assert (HF : n_flush c <> Z_TREES) by (destruct Hc as [_ HT]; exact HT).
  assert (G' : GoodW W c q') by (apply goodw_plain; [exact Ho | | | | |]; rewrite Hm; discriminate).
  destruct (Nat.lt_ge_cases j 3) as [J3 | J3].
  - (* TYPEDO starves: RT leaves from q' *)
    assert (Hlen : (length (br_stream (q_br q')) < 3)%nat) by (rewrite Hs, length_firstn; cbn [length mark]; lia).
    destruct (typedo_starve c q' Hl Hwf Hlen) as (b' & E & _).
    apply (rtdist_of_seg W c q0 K q' HS EK G').
    intros q1. rewrite (zr_step_at_type14 c q' Hc Hm), E. discriminate.
  - (* the fixed arm to LEN_, then LEN starves: RT leaves from q2 *)
    rewrite (mark_split j ltac:(lia)) in Hs.
    destruct (typedo_mark c q' (j - 3) HF Hl Hwf Hs) as (q2 & E2 & W2 & S2 & M2 & L2 & TL2 & TB2 & Fr2).
    assert (Es : inf_step14 c q' = InfCont q2) by (rewrite (zr_step_at_type14 c q' Hc Hm); exact E2).
    assert (HI2 : inf_iter14 (K + 1) c q0 = Some q2).
    { rewrite (inf_iter14_add K 1 c q0 q' EK). cbn [inf_iter14]. rewrite Es. reflexivity. }
    assert (Hv : br_have (q_br q2) < 6).
    { pose proof (ZReproQ6A.br_stream_length (q_br q2) W2) as BL. pose proof W2 as (Hb & _ & Hv & _).
      rewrite S2, repeat_length in BL.
      assert (Bj : Z.of_nat (j - 3) <= 6) by (apply (Nat2Z.inj_le _ 6); lia).
      lia. }
    assert (G2 : GoodW W c q2).
    { apply goodw_len; [rewrite (typedo_cur c q' q2 E2); exact Ho | right; exact M2|].
      intros G. apply andb_prop in G as [G _]. apply andb_prop in G as [G _]. apply Z.leb_le in G. lia. }   (* [14] *)
    apply (rtdist_of_seg W c q0 (K + 1) q2 (segw_app W c q0 K q' 1 HS EK (segw_one W c q' G')) HI2 G2).
    set (q3 := qmode q2 M_LEN).
    assert (Bq3 : q_br q3 = q_br q2) by reflexivity.
    assert (Hlen3 : (length (br_stream (q_br q3)) < 7)%nat) by (rewrite Bq3, S2, repeat_length; lia).
    assert (Hz3 : br_stream (q_br q3) = repeat false (length (br_stream (q_br q3))))
      by (rewrite Bq3, S2, repeat_length; reflexivity).
    destruct (len_starve14 q3 ltac:(rewrite Bq3; exact W2) ltac:(rewrite Bq3; exact Hv) TL2 TB2 Hz3 Hlen3)
      as (b' & E3 & _).
    intros q4. rewrite (step_len_ c q2 M2). unfold inf_LEN_14. fold q3. rewrite E3. discriminate.
Qed.

End RtBudS.
