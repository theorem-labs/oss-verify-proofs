(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of               (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.RtOff — what one RT trip does to the offset (              ,           ;        I3b link 1).

    Only DIST (the base) and DISTEXT (base plus extra) write u_offset. So MATCH and LIT keep it, and a LEN trip that
    ends at LIT or TYPE keeps it ([len_off]); a LEN trip through LENEXT ends at LEN, MATCH or BAD ([lenext_res]). *)
(* [14] (pc-inflate           , P2 of TrArms road (A)): RT14. len_off is stated at 1.4 inf_LEN14 (the fast path also
   needs bits < 8); its proof destructs the 1.4 guard. The other lemmas name arms 1.4 did not change. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate14.   (* [14]
  *)
Local Open Scope Z_scope.

Ltac rsplit := repeat (match goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota).

Lemma match_off : forall q q', inf_MATCH q = InfCont q' -> u_offset (s_cur (q_st q')) = u_offset (s_cur (q_st q)).
Proof.
  intros q q' H. revert H. unfold inf_MATCH. cbv zeta. rsplit; intro H; try discriminate H;
    injection H as <-; reflexivity.
Qed.

Lemma match_res : forall q q', inf_MATCH q = InfCont q' ->
  h_mode (s_hdr (q_st q')) = M_LEN \/ h_mode (s_hdr (q_st q')) = M_BAD
  \/ h_mode (s_hdr (q_st q')) = h_mode (s_hdr (q_st q)).
Proof.
  intros q q' H. revert H. unfold inf_MATCH. cbv zeta. rsplit; intro H; try discriminate H;
    injection H as <-; cbn; tauto.
Qed.

Lemma distext_res : forall q q', inf_DISTEXT q = InfCont q' ->
  h_mode (s_hdr (q_st q')) = M_LEN \/ h_mode (s_hdr (q_st q')) = M_BAD
  \/ h_mode (s_hdr (q_st q')) = M_MATCH.
Proof.
  intros q q' H. unfold inf_DISTEXT in H. cbv zeta in H.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0).
  - destruct (match_res _ _ H) as [A|[A|A]]; [left; exact A | right; left; exact A | right; right; exact A].
  - destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b]; [|discriminate H].
    destruct (match_res _ _ H) as [A|[A|A]]; [left; exact A | right; left; exact A | right; right; exact A].
Qed.

Lemma dist_res : forall q q', inf_DIST q = InfCont q' ->
  h_mode (s_hdr (q_st q')) = M_LEN \/ h_mode (s_hdr (q_st q')) = M_BAD
  \/ h_mode (s_hdr (q_st q')) = M_MATCH.
Proof.
  intros q q' H. unfold inf_DIST in H. cbv zeta in H.
  destruct (inf_decode _ _ _ _) as [h b nb| b |]; try discriminate H.
  destruct (negb (Z.land (c_op h) 64 =? 0)).
  - injection H as <-. right; left. reflexivity.
  - exact (distext_res _ _ H).
Qed.

Lemma lenext_res : forall q q', inf_LENEXT q = InfCont q' ->
  h_mode (s_hdr (q_st q')) = M_LEN \/ h_mode (s_hdr (q_st q')) = M_BAD
  \/ h_mode (s_hdr (q_st q')) = M_MATCH.
Proof.
  intros q q' H. unfold inf_LENEXT in H. cbv zeta in H.
  destruct (if Z.eqb (u_extra (s_cur (q_st q))) 0 then NBOk (q_br q)
            else inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b]; [|discriminate H].
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0); exact (dist_res _ _ H).
Qed.

(** A LEN trip that ends at LIT or TYPE keeps the offset (fast or slow). *)
Lemma len_off : forall q r, inf_LEN14 q = InfCont r ->
  h_mode (s_hdr (q_st r)) = M_LIT \/ h_mode (s_hdr (q_st r)) = M_TYPE ->
  u_offset (s_cur (q_st r)) = u_offset (s_cur (q_st q)).
Proof.
  intros q r H Hm. unfold inf_LEN14 in H. cbv zeta in H.
  destruct (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8).   (* [14] the 1.4 fast guard *)
  - destruct (if_model _) as [y|]; [|discriminate H].
    injection H as <-.
    destruct (y_exit y); destruct (q_mode _); reflexivity.
  - destruct (inf_decode _ _ _ _) as [h b' nb| b' |]; try discriminate H.
    destruct (c_op h =? 0); [injection H as <-; reflexivity|].
    destruct (negb (Z.land (c_op h) 32 =? 0)); [injection H as <-; reflexivity|].
    destruct (negb (Z.land (c_op h) 64 =? 0)); [injection H as <-; reflexivity|].
    exfalso. destruct (lenext_res _ _ H) as [A|[A|A]]; rewrite A in Hm; destruct Hm as [B|B]; discriminate B.
Qed.

(* [14] the 1.3.1 statement, kept for the 1.3.1 proofs that the RT14 corollaries in LkTripW / LkTripDynW reuse *)
Lemma len_off131 : forall q r, inf_LEN q = InfCont r ->
  h_mode (s_hdr (q_st r)) = M_LIT \/ h_mode (s_hdr (q_st r)) = M_TYPE ->
  u_offset (s_cur (q_st r)) = u_offset (s_cur (q_st q)).
Proof.
  intros q r H Hm. unfold inf_LEN in H. cbv zeta in H.
  destruct (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q))).
  - destruct (if_model _) as [y|]; [|discriminate H].
    injection H as <-.
    destruct (y_exit y); destruct (q_mode _); reflexivity.
  - destruct (inf_decode _ _ _ _) as [h b' nb| b' |]; try discriminate H.
    destruct (c_op h =? 0); [injection H as <-; reflexivity|].
    destruct (negb (Z.land (c_op h) 32 =? 0)); [injection H as <-; reflexivity|].
    destruct (negb (Z.land (c_op h) 64 =? 0)); [injection H as <-; reflexivity|].
    exfalso. destruct (lenext_res _ _ H) as [A|[A|A]]; rewrite A in Hm; destruct Hm as [B|B]; discriminate B.
Qed.

(* [14] the slow LEN arm is 1.3.1's at 1.4: a false 1.3.1 fast guard makes the 1.4 guard false too *)
Lemma inf_LEN14_slow : forall q, (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q))) = false ->
  inf_LEN14 q = inf_LEN q.
Proof. intros q H. unfold inf_LEN14, inf_LEN. cbv zeta. rewrite H. reflexivity. Qed.

Lemma lit_off : forall q q', inf_LIT q = InfCont q' -> u_offset (s_cur (q_st q')) = u_offset (s_cur (q_st q)).
Proof.
  intros q q' H. unfold inf_LIT in H. cbv zeta in H.
  destruct (Z.eqb (o_left (q_ob q)) 0); [discriminate H|]. injection H as <-. reflexivity.
Qed.
