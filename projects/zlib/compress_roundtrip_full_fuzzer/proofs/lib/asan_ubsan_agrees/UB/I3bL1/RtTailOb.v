(* UB twin of                  (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.RtTailOb — RT's run after its last block writes no output (              ,           ;        I3b link 1).
      NEW.

    [tail_from_type_ob]: from TYPE with the last-block bit set, a loop that leaves does so with the output buffer it
    started with: TYPE's byte-align, CHECK, LENGTH, DONE and BAD touch the bit reader, the check, the counters and the
    return code, never [q_ob]. The trailer lemmas export the return code and br_have; this gives the output. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import ZBitsIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0E.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTail.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.                                    

Local Open Scope Z_scope.

Ltac tail_split :=
  repeat match goal with
         | |- context [match ?x with NBOk _ => _ | NBLeave _ => _ end] => destruct x
         | |- context [if ?t then _ else _] => destruct t
         end.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma length_ob : forall q q', (inf_LENGTH q = InfCont q' \/ inf_LENGTH q = InfLeave q') -> q_ob q' = q_ob q.
Proof.
  intros q q'. unfold inf_LENGTH, inf_DONE. cbv zeta. tail_split;
    intros [H|H]; try discriminate H; injection H as <-; reflexivity.
Qed.

Lemma check_ob : forall q q', (inf_CHECK q = InfCont q' \/ inf_CHECK q = InfLeave q') -> q_ob q' = q_ob q.
Proof.
  intros q q'. unfold inf_CHECK. cbv zeta.
  destruct (h_wrap (s_hdr (q_st q)) =? 0).
  - intro H. exact (length_ob _ _ H).
  - destruct (inf_nb 32 (q_br q)) as [b|b].
    + match goal with |- context [if ?t then InfCont _ else _] => destruct t end.
      * intros [H|H]; try discriminate H. injection H as <-.
        match goal with |- context [if ?t then qcheck _ _ else _] => destruct t end; reflexivity.
      * intro H. rewrite (length_ob _ _ H).
        match goal with |- context [if ?t then qcheck _ _ else _] => destruct t end; reflexivity.
    + intros [H|H]; try discriminate H. injection H as <-. reflexivity.
Qed.

Lemma tail_step_ob : forall c q q', TailMode (h_mode (s_hdr (q_st q))) ->
  (inf_step14 c q = InfCont q' \/ inf_step14 c q = InfLeave q') -> q_ob q' = q_ob q.
Proof.
  intros c q q' Hm. unfold inf_step14, q_mode.
  destruct Hm as [E|[E|[E|E]]]; rewrite E.
  - exact (check_ob q q').
  - exact (length_ob q q').
  - unfold inf_DONE. intros [H|H]; try discriminate H. injection H as <-. reflexivity.
  - unfold inf_BAD. intros [H|H]; try discriminate H. injection H as <-. reflexivity.
Qed.

Lemma tail_loop_ob : forall m c q q'', TailMode (h_mode (s_hdr (q_st q))) ->
  inf_loop14 m c q = Some (InfLeave q'') -> q_ob q'' = q_ob q.
Proof.
  induction m as [|m IH]; intros c q q'' Hm H; [discriminate H|].
  cbn [inf_loop14] in H.
  destruct (inf_step14 c q) as [q1|q1| | |] eqn:ES; try discriminate H.
  - destruct (tail_cont c q q1 Hm ES) as [M1 _].
    rewrite (IH c q1 q'' (or_intror (or_intror (or_intror M1))) H).
    exact (tail_step_ob c q q1 Hm (or_introl ES)).
  - injection H as <-. exact (tail_step_ob c q q1 Hm (or_intror ES)).
Qed.

Lemma tail_from_type_ob : forall c m q q'',
  zr_cflush_ok c -> h_mode (s_hdr (q_st q)) = M_TYPE -> h_last (s_hdr (q_st q)) <> 0 ->
  inf_loop14 m c q = Some (InfLeave q'') -> q_ob q'' = q_ob q.
Proof.
  intros c m q q'' Hc Hm Hl H.
  destruct m as [|m]; [discriminate H|].
  cbn [inf_loop14] in H.
  assert (ES : inf_step14 c q = InfCont (qmode (qset_br q (br_bytebits (q_br q))) M_CHECK)).
  { unfold inf_step14, q_mode. rewrite Hm. unfold inf_TYPE.
    rewrite (zr_eqb_nB c Hc), (zr_eqb_nT c Hc). cbn [orb].
    unfold inf_TYPEDO. cbv zeta.
    rewrite (proj2 (Z.eqb_neq _ _) Hl). reflexivity. }
  rewrite ES in H.
  assert (HT : TailMode (h_mode (s_hdr (q_st (qmode (qset_br q (br_bytebits (q_br q))) M_CHECK)))))
    by (left; reflexivity).
  rewrite (tail_loop_ob m c _ q'' HT H). reflexivity.
Qed.

End RtBudS.
