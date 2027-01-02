(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                  (                  , R-3's RT slice, by hand: gen_zu_chain's Require rule + the RtBudS wrap). *)
(** * I3bL1.RtStall3 — piece (b3) of IH3 (iii), part 4: from TYPE, inside the first 9 bits of the partial-flush
    mark, RT's loop leaves (pc-inflate,           ;       ). The leave keeps the output buffer and the return code
    and has no input left. With fewer than 3 bits TYPEDO starves; with 3 to 9 it takes the fixed arm and LEN
    starves on the zeros (I3bL1/RtStall2). (All 10 bits of the mark form a whole block, which the block walk
    reads.)
    [14] (       ,           , P3 at zlib 1.4): the loop is 1.4's ([Inflate14.inf_loop14]); TYPE and TYPEDO are the
    same arms at both versions ([step14_type] by [inf_step14_same]); LEN starves the same way
    ([RtStall2.len_starve14]). *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.BwStream Core.Spec.PngModel.ZBitsIn
  Core.Spec.PngModel.ZBitsBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.DeflateSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate14.   (* [14]
  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZReproQ6A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZReproQ6B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZReproQ6C.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZReproQ6D.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZReproQ6I.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZReproL0E.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1FrameE2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.I3bL1.RtStall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import NoAsan.UB.I3bL1.RtStall2.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.


Lemma mark_split : forall j, (3 <= j <= 10)%nat -> firstn j mark = [false; true; false] ++ repeat false (j - 3).
Proof.
  intros j H.
  do 11 (destruct j as [|j]; [try (exfalso; lia); reflexivity|]). exfalso. lia.
Qed.

Lemma step_len_ : forall c q, h_mode (s_hdr (q_st q)) = M_LEN_ -> inf_step14 c q = inf_LEN_14 q.
Proof. intros c q Hm. unfold inf_step14, q_mode. rewrite Hm. reflexivity. Qed.

Lemma step14_type : forall c q, h_mode (s_hdr (q_st q)) = M_TYPE -> inf_step14 c q = inf_step c q.
Proof. intros c q Hm. apply inf_step14_same; unfold q_mode; rewrite Hm; discriminate. Qed.

Lemma stall_from_type : forall c q j, zr_cflush_ok c -> h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) = 0 -> br_wf (q_br q) -> br_stream (q_br q) = firstn j mark -> (j <= 9)%nat ->
  exists K qL, inf_loop14 K c q = Some (InfLeave qL) /\ q_ret qL = q_ret q /\ q_ob qL = q_ob q
    /\ br_have (q_br qL) = 0.
Proof.
  intros c q j Hc Hm Hl Hwf Hs Hj.
  assert (HF : n_flush c <> Z_TREES) by (destruct Hc as [_ HT]; exact HT).
  destruct (Nat.lt_ge_cases j 3) as [J3 | J3].
  - assert (Hlen : (length (br_stream (q_br q)) < 3)%nat) by (rewrite Hs, length_firstn; cbn [length mark]; lia).
    destruct (typedo_starve c q Hl Hwf Hlen) as (b' & E & W & V & S).
    exists 1%nat, (qset_br q b'). rewrite inf_loop14_S, (step14_type c q Hm), (zr_step_at_type c q Hc Hm), E.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | exact V].
  - rewrite (mark_split j ltac:(lia)) in Hs.
    destruct (typedo_mark c q (j - 3) HF Hl Hwf Hs) as (q2 & E2 & W2 & S2 & M2 & L2 & TL2 & TB2 & Fr2).
    destruct Fr2 as (Fob & _ & _ & Fret & _).
    set (q3 := qmode q2 M_LEN).
    assert (Bq3 : q_br q3 = q_br q2) by reflexivity.
    assert (Hlen3 : (length (br_stream (q_br q3)) < 7)%nat) by (rewrite Bq3, S2, repeat_length; lia).
    assert (Hv3 : br_have (q_br q3) < 6).
    { pose proof (ZReproQ6A.br_stream_length (q_br q2) W2) as BL. pose proof W2 as (Hb & _ & Hv & _).
      rewrite S2, repeat_length in BL. rewrite Bq3.
      assert (Bj : Z.of_nat (j - 3) <= 6) by (apply (Nat2Z.inj_le _ 6); lia).
      lia. }
    assert (Hz3 : br_stream (q_br q3) = repeat false (length (br_stream (q_br q3))))
      by (rewrite Bq3, S2, repeat_length; reflexivity).
    destruct (len_starve14 q3 ltac:(rewrite Bq3; exact W2) Hv3 TL2 TB2 Hz3 Hlen3) as (b' & E3 & W3 & V3 & S3).
    exists 2%nat, (qset_br (qset_st q3 (set_back (q_st q3) 0)) b').
    rewrite inf_loop14_S, (step14_type c q Hm), (zr_step_at_type c q Hc Hm), E2. cbv beta iota.
    rewrite inf_loop14_S, (step_len_ c q2 M2).
    unfold inf_LEN_14. fold q3. rewrite E3.
    split; [reflexivity|]. split; [exact Fret|]. split; [exact Fob | exact V3].
Qed.

End RtBudS.
