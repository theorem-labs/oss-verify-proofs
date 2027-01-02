(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Q6GzipTail — the gzip trailer tail: M_TYPE -> InfLeave, all exits.

    OWNER: q6-fixedtbl lane (zlib z-repro campaign,           ).  The
    wrap-6/flags-8 analogue of ZReproQ6E's wrap-5 tail and of Q6RawTail's
    wrap-0 one.  KEY ECONOMY (Q6E's): soundness never needs the trailer
    VALUES — the declarative [dec_stream] already returned before the
    trailer and discards the remainder, so a CRC or ISIZE mismatch only
    needs to be ABSORBED (BAD, then DATA_ERROR leave), and a pass needs
    only ret = Z_STREAM_END + output-slice preservation.  Value-level
    reads never enter.

    Exits from [inf_CHECK] at wrap 6 / flags 8 (both 32-bit reads live):
      A  starved at either read: InfLeave with the ENTRY ret (absorbed
         at run level: entry ret Z_OK <> Z_STREAM_END);
      B  either compare fails: InfCont at M_BAD (the composite below
         folds one more step into the DATA_ERROR leave);
      C  both pass: CHECK folds the output crc, LENGTH checks ISIZE,
         DONE leaves with Z_STREAM_END, output slice untouched.

    AMENDED v3 (q6-tailv3,           ): both lemmas take [br_wf (q_br q)]
    (right after the flags premise) and the Z_STREAM_END arm exports
    [(64 <= length (br_stream (q_br q)))%nat] — the trailer-unconsumed
    WITNESS the assemblies' dec-split needs: [zr_dec_split] may discard
    the CRC32+ISIZE suffix only if the walk-exit stream still carries
    its 64 bits, and the pass arm's two successful [inf_nb 32] reads
    (CHECK from the entry reader, LENGTH from [br_initbits] of the
    post-CHECK reader, so the 32 LENGTH bits are all byte-side) are
    exactly the evidence, via [inf_nb_ok] + [br_stream_length] (both
    wf-gated; the composed tail lifts the floor through BYTEBITS with
    [br_wf_dropbits]).  The [br_wf] premise is REQUIRED, not decorative:
    without it [br_pullbyte] succeeds on negative [br_have], so the pass
    path can fire from a zero-length stream and the length clause would
    be false.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.BwStream Core.Spec.PngModel.ZBitsIn
  Core.Spec.PngModel.InflateFast Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZReproQ6A Core.ZReproL0E
  Core.ZReproQ6C.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma zr_gz_check_tail : forall q,
  h_wrap (s_hdr (q_st q)) = 6 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  br_wf (q_br q) ->
  (exists q'', inf_CHECK q = InfLeave q'' /\ q_ret q'' = q_ret q)
  \/ (exists q'', inf_CHECK q = InfCont q''
        /\ h_mode (s_hdr (q_st q'')) = M_BAD)
  \/ (exists q'', inf_CHECK q = InfLeave q''
        /\ q_ret q'' = Z_STREAM_END
        /\ ob_slice (q_ob q'') 0 (o_put (q_ob q''))
           = ob_slice (q_ob q) 0 (o_put (q_ob q))
        /\ h_mode (s_hdr (q_st q'')) = M_DONE
        /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q))
        /\ (64 <= length (br_stream (q_br q)))%nat).
Proof.
  intros q Hw Hf Hwf.
  unfold inf_CHECK. cbv zeta.
  rewrite Hw.
  change (6 =? 0) with false. cbv beta iota.
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:EN;
    [| left; eexists; split; reflexivity].
  match goal with |- context [if ?t then qcheck _ _ else _] =>
    destruct t eqn:EFOLD end.
  all: match goal with |- context [if ?t then InfCont _ else _] =>
         destruct t eqn:EMISS end.
  all: try (right; left; eexists; split; reflexivity).
  (* pass: LENGTH at wrap 6 / flags 8 DOES read ISIZE *)
  all: unfold inf_LENGTH; cbv zeta.
  all: match goal with |- context [if negb (?w =? 0) && negb (?f =? 0)
                                   then _ else _] =>
         replace w with (h_wrap (s_hdr (q_st q))) by reflexivity;
         replace f with (h_flags (s_hdr (q_st q))) by reflexivity end.
  all: rewrite Hw, Hf.
  all: change (negb (6 =? 0) && negb (8 =? 0)) with true.
  all: cbv beta iota.
  all: match goal with |- context [inf_nb 32 ?br] =>
         destruct (inf_nb 32 br) as [b2|b2] eqn:EN2 end.
  all: try (left; eexists; split; reflexivity).
  all: match goal with |- context [if ?t then InfCont _ else _] =>
         destruct t eqn:ELEN end.
  all: try (right; left; eexists; split; reflexivity).
  all: unfold inf_DONE.
  all: right; right; eexists; split; [reflexivity|].
  all: split; [reflexivity|].
  all: split; [reflexivity|].
  all: split; [reflexivity|].
  all: split; [reflexivity|].
  (* v3: both 32-bit reads succeeded — CHECK from the entry reader,
     LENGTH from [br_initbits] of its landing, whose 32 bits are
     therefore all byte-side — so the ENTRY stream carries the whole
     8-byte trailer *)
  all: destruct (inf_nb_ok 32 (q_br q) b Hwf ltac:(lia) EN)
         as (ES & Hwf1 & Hb32).
  all: assert (Hwf2 : br_wf (br_initbits b))
         by (destruct Hwf1 as (_ & _ & Hhv & Hin);
             unfold br_wf, br_initbits; cbn [br_bits br_hold br_have br_in];
             change (Z.shiftl 1 0) with 1;
             repeat apply conj; try lia; exact Hin).
  all: destruct (inf_nb_ok 32 (br_initbits b) b2 Hwf2 ltac:(lia) EN2)
         as (ES2 & Hwf3 & Hb32').
  all: pose proof (br_stream_length b Hwf1) as HL1.
  all: pose proof (br_stream_length (br_initbits b) Hwf2) as HL2.
  all: pose proof (br_stream_length b2 Hwf3) as HL3.
  all: rewrite ES2 in HL3.
  all: assert (HBi : br_bits (br_initbits b) = 0) by reflexivity.
  all: assert (HHi : br_have (br_initbits b) = br_have b) by reflexivity.
  all: destruct Hwf3 as (_ & _ & Hhv3 & _).
  all: rewrite <- ES; lia.
Qed.

(** The composed tail: from the body walk's exit (M_TYPE, final block,
    wrap 6, flags 8), the machine leaves within 3 steps — with the entry
    ret (starved), with Z_DATA_ERROR (either trailer mismatch), or with
    Z_STREAM_END and the output slice preserved. *)
Lemma zr_gz_tail : forall c q,
  zr_cflush_ok c ->
  h_wrap (s_hdr (q_st q)) = 6 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  br_wf (q_br q) ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = q_ret q)
  \/ (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_DATA_ERROR)
  \/ (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_STREAM_END
     /\ ob_slice (q_ob q'') 0 (o_put (q_ob q''))
        = ob_slice (q_ob q) 0 (o_put (q_ob q))
     /\ h_mode (s_hdr (q_st q'')) = M_DONE
     /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q))
     /\ (64 <= length (br_stream (q_br q)))%nat).
Proof.
  intros c q Hfl Hw Hf Hwf Hmode Hlast.
  (* step 1: TYPE -> TYPEDO-final -> M_CHECK, byte-aligned *)
  set (q1 := qmode (qset_br q (br_bytebits (q_br q))) M_CHECK).
  assert (S1 : inf_step c q = InfCont q1).
  { unfold inf_step, q_mode. rewrite Hmode.
    unfold inf_TYPE.
    rewrite (zr_eqb_nB c Hfl), (zr_eqb_nT c Hfl). cbn [orb].
    unfold inf_TYPEDO. cbv zeta.
    rewrite (proj2 (Z.eqb_neq _ _) Hlast). reflexivity. }
  assert (Hw1 : h_wrap (s_hdr (q_st q1)) = 6) by exact Hw.
  assert (Hf1 : h_flags (s_hdr (q_st q1)) = 8) by exact Hf.
  assert (Hm1 : h_mode (s_hdr (q_st q1)) = M_CHECK) by reflexivity.
  (* v3: BYTEBITS drops [bits & 7] in-window bits, keeping wf *)
  assert (Hk : 0 <= Z.land (br_bits (q_br q)) 7 <= br_bits (q_br q)).
  { destruct Hwf as (Hb & _).
    replace 7 with (Z.ones 3) by reflexivity.
    rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    pose proof (Z.mod_le (br_bits (q_br q)) 8 ltac:(lia) ltac:(lia)).
    lia. }
  assert (Hwf1 : br_wf (q_br q1)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    unfold br_bytebits.
    apply br_wf_dropbits; [exact Hwf | exact Hk]. }
  (* step 2: the CHECK arm's three exits *)
  destruct (zr_gz_check_tail q1 Hw1 Hf1 Hwf1)
    as [ (q2 & E2 & R2) | [ (q2 & E2 & M2) | (q2 & E2 & R2 & OB2 & H) ] ].
  - (* starved: leave with entry ret; q_ret q1 = q_ret q *)
    left. exists 2%nat, q2. split.
    + cbn [inf_loop]. rewrite S1. cbv iota.
      unfold inf_step, q_mode. rewrite Hm1.
      rewrite E2. reflexivity.
    + rewrite R2. reflexivity.
  - (* mismatch: one more step into the DATA_ERROR leave *)
    right; left. exists 3%nat, (qset_ret q2 Z_DATA_ERROR). split.
    + cbn [inf_loop]. rewrite S1. cbv iota.
      unfold inf_step, q_mode. rewrite Hm1.
      rewrite E2. cbv iota.
      rewrite M2.
      unfold inf_BAD. reflexivity.
    + reflexivity.
  - (* pass: STREAM_END, slice preserved through both steps *)
    destruct H as (M2 & W2 & L2).
    right; right. exists 2%nat, q2. split.
    + cbn [inf_loop]. rewrite S1. cbv iota.
      unfold inf_step, q_mode. rewrite Hm1.
      rewrite E2. reflexivity.
    + split; [exact R2|].
      split; [rewrite OB2; reflexivity|].
      split; [exact M2|].
      split; [rewrite W2; reflexivity|].
      (* v3: the floor at q1 lifts to the entry through BYTEBITS *)
      pose proof (br_stream_length (q_br q) Hwf) as HL0.
      pose proof (br_stream_length (q_br q1) Hwf1) as HL1.
      assert (HB : br_bits (q_br q1)
                   = br_bits (q_br q) - Z.land (br_bits (q_br q)) 7)
        by reflexivity.
      assert (HH : br_have (q_br q1) = br_have (q_br q)) by reflexivity.
      lia.
Qed.

