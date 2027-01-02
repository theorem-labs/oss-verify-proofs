(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                  (                  , R-3's RT slice, by hand: gen_zu_chain's Require rule + the RtBudS wrap). *)
(** * I3bL1.RtStall2 — piece (b3) of IH3 (iii), part 2: RT's arms starving inside the partial-flush mark
    (pc-inflate,           ;       ).
    - [typedo_starve]: TYPEDO, not after the last block, on a stream of fewer than 3 bits, leaves;
    - [typedo_mark]: TYPEDO on [0, 1, 0] and zeros (a non-final fixed block) continues at LEN_ with the fixed tables
      and the zeros left;
    - [len_starve]: LEN with the fixed tables, fewer than 6 bytes in, on fewer than 7 zero bits, leaves.
    All three keep the output buffer and the return code; the leaves pull every byte (I3bL1.RtStall).
    [14] (       ,           , P3 at zlib 1.4): [len_starve14] is [len_starve] for 1.4's LEN ([Inflate14.inf_LEN14]):
    with fewer than 6 bytes in, the fast-path guard fails at 1.4 as at 1.3.1, so both arms are the slow one
    ([inf_LEN14_starved]). TYPEDO is the same arm at both versions. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Gap7Sib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BsSupport.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.I3bL1.RtStall.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.


Lemma typedo_starve : forall c q, h_last (s_hdr (q_st q)) = 0 -> br_wf (q_br q) ->
  (length (br_stream (q_br q)) < 3)%nat ->
  exists b', inf_TYPEDO c q = InfLeave (qset_br q b') /\ br_wf b' /\ br_have b' = 0
    /\ br_stream b' = br_stream (q_br q).
Proof.
  intros c q Hl Hwf Hlen. unfold inf_TYPEDO. cbv zeta. rewrite Hl. change (negb (0 =? 0)) with false.
  cbv iota.
  assert (HL : Z.of_nat (length (br_stream (q_br q))) < 3) by (apply (Nat2Z.inj_lt _ 3) in Hlen; exact Hlen).
  destruct (nb_starve 3 (q_br q) Hwf ltac:(lia) HL) as (b' & E & W & V & S).
  rewrite E. exists b'. split; [reflexivity|]. split; [exact W|]. split; [exact V | exact S].
Qed.

Lemma lenfix0_bits : c_bits (lenfix 0) = 7.
Proof. vm_compute. reflexivity. Qed.

Lemma len_starve : forall q, br_wf (q_br q) -> br_have (q_br q) < 6 ->
  t_lencode (s_tab (q_st q)) = TRlenfix -> t_lenbits (s_tab (q_st q)) = 9 ->
  br_stream (q_br q) = repeat false (length (br_stream (q_br q))) -> (length (br_stream (q_br q)) < 7)%nat ->
  exists b', inf_LEN q = InfLeave (qset_br (qset_st q (set_back (q_st q) 0)) b') /\ br_wf b' /\ br_have b' = 0
    /\ br_stream b' = br_stream (q_br q).
Proof.
  intros q Hwf Hh HtL HtB Hz Hlen. unfold inf_LEN. cbv zeta.
  rewrite (proj2 (Z.leb_gt 6 (br_have (q_br q))) Hh). cbn [andb]. cbv iota.
  rewrite HtL, HtB. unfold inf_decode.
  assert (Ht0 : c_bits (tbl_of (q_st q) TRlenfix 0) = 7) by exact lenfix0_bits.
  assert (HL : Z.of_nat (length (br_stream (q_br q))) < 7) by (apply (Nat2Z.inj_lt _ 7) in Hlen; exact Hlen).
  assert (HL1 : Z.of_nat (length (br_stream (q_br q))) < c_bits (tbl_of (q_st q) TRlenfix 0)) by (rewrite Ht0; exact HL).
  assert (HL2 : c_bits (tbl_of (q_st q) TRlenfix 0) <= 32) by (rewrite Ht0; lia).
  destruct (fetch_starve0 (tbl_of (q_st q) TRlenfix) 9 (q_br q) Hwf ltac:(lia) Hz HL1 HL2) as (b' & E & W & V & S).
  rewrite E. exists b'. split; [reflexivity|]. split; [exact W|]. split; [exact V | exact S].
Qed.

(** TYPEDO on [0, 1, 0, ...] takes the fixed arm. *)
Lemma typedo_ty1 : forall c q q1 s, n_flush c <> Z_TREES -> h_last (s_hdr (q_st q)) = 0 -> br_wf (q_br q) ->
  br_stream (q_br q) = [false; true; false] ++ s -> inf_TYPEDO c q = InfCont q1 -> h_mode (s_hdr (q_st q1)) = M_LEN_.
Proof.
  intros c q q1 s HF Hl Hwf Hs ET.
  unfold inf_TYPEDO in ET. cbv zeta in ET. rewrite Hl in ET. change (negb (0 =? 0)) with false in ET.
  cbv iota in ET.
  destruct (inf_nb 3 (q_br q)) as [b|b] eqn:EN; [| discriminate ET].
  destruct (inf_nb_ok 3 (q_br q) b Hwf ltac:(lia) EN) as (ES & Hwf1 & Hb3).
  pose proof (br_read_agree 1 b Hwf1 ltac:(lia)) as R1. change (Z.to_nat 1) with 1%nat in R1.
  assert (Hwfd1 : br_wf (br_dropbits 1 b)) by (apply br_wf_dropbits; [exact Hwf1 | lia]).
  assert (Hbd1 : br_bits (br_dropbits 1 b) = br_bits b - 1) by apply br_dropbits_bits.
  pose proof (br_read_agree 2 (br_dropbits 1 b) Hwfd1 ltac:(lia)) as R2. change (Z.to_nat 2) with 2%nat in R2.
  rewrite ES, Hs in R1. cbn in R1. injection R1 as B1 S1.
  rewrite <- S1 in R2. cbn in R2. injection R2 as B2 _.
  rewrite <- B2 in ET. change (Z.eqb 1 0) with false in ET. change (Z.eqb 1 1) with true in ET. cbv iota in ET.
  rewrite (proj2 (Z.eqb_neq (n_flush c) Z_TREES) HF) in ET. cbv iota in ET.
  injection ET as <-. reflexivity.
Qed.

(** The mark's first three bits: BFINAL 0, BTYPE 1 (fixed). *)
Lemma typedo_mark : forall c q k, n_flush c <> Z_TREES -> h_last (s_hdr (q_st q)) = 0 -> br_wf (q_br q) ->
  br_stream (q_br q) = [false; true; false] ++ repeat false k ->
  exists q1, inf_TYPEDO c q = InfCont q1 /\ br_wf (q_br q1) /\ br_stream (q_br q1) = repeat false k
    /\ h_mode (s_hdr (q_st q1)) = M_LEN_ /\ h_last (s_hdr (q_st q1)) = 0
    /\ t_lencode (s_tab (q_st q1)) = TRlenfix /\ t_lenbits (s_tab (q_st q1)) = 9
    /\ zr_q6_frame q q1.
Proof.
  intros c q k HF Hl Hwf Hs.
  assert (H3 : (3 <= length (br_stream (q_br q)))%nat) by (rewrite Hs; cbn [length app]; lia).
  destruct (bs_typedo_cont c q HF Hl Hwf H3) as (q1 & ET).
  exists q1. split; [exact ET|].
  destruct (zr_typedo_sound_plus c q q1 HF Hl Hwf ET) as [(HB & _) | (lastb & ty & r1 & R1 & R2 & HL1 & W1 & Fr & Arm)].
  { exfalso. rewrite (typedo_ty1 c q q1 (repeat false k) HF Hl Hwf Hs ET) in HB. discriminate HB. }
  rewrite Hs in R1. cbn in R1. injection R1 as <- <-.
  cbn in R2. injection R2 as <- E2.
  split; [exact W1|]. split; [symmetry; exact E2|].
  destruct Arm as [(T0 & _) | [(_ & M1 & TL & TB & _ & _) | (T2 & _)]]; [discriminate T0 | | discriminate T2].
  split; [exact M1|]. split; [exact HL1|]. split; [exact TL|]. split; [exact TB | exact Fr].
Qed.


(** ** [14] LEN at 1.4, starved *)

Lemma inf_LEN14_starved : forall q, br_have (q_br q) < 6 -> inf_LEN14 q = inf_LEN q.
Proof.
  intros q Hh. unfold inf_LEN14, inf_LEN. cbv zeta.
  rewrite (proj2 (Z.leb_gt 6 (br_have (q_br q))) Hh). cbn [andb]. reflexivity.
Qed.

Lemma len_starve14 : forall q, br_wf (q_br q) -> br_have (q_br q) < 6 ->
  t_lencode (s_tab (q_st q)) = TRlenfix -> t_lenbits (s_tab (q_st q)) = 9 ->
  br_stream (q_br q) = repeat false (length (br_stream (q_br q))) -> (length (br_stream (q_br q)) < 7)%nat ->
  exists b', inf_LEN14 q = InfLeave (qset_br (qset_st q (set_back (q_st q) 0)) b') /\ br_wf b' /\ br_have b' = 0
    /\ br_stream b' = br_stream (q_br q).
Proof.
  intros q Hwf Hh HtL HtB Hz Hlen. rewrite (inf_LEN14_starved q Hh).
  exact (len_starve q Hwf Hh HtL HtB Hz Hlen).
Qed.
End RtBudS.
