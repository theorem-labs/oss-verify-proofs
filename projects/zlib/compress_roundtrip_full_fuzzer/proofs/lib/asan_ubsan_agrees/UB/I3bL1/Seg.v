(* UB twin of             (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.Seg — RtDistW2 one segment of RT's run at a time (              ,           ;        I3b link 1).

    [GoodW W c q]: RtDistW2's three clauses at one state. [SegW W c q k]: every state reached from [q] in fewer than
    [k] trips is good (the end state is the next segment's start). [segw_app] composes segments; [rtdist_of_seg]
    closes RtDistW2 from a segment that ends at the state RT leaves from, plus that state's own clauses. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import ZBitsIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6I.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W5Bridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.                                    

Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition GoodW (W : Z) (c : InfCtx) (q : InfSt) : Prop :=
  u_offset (s_cur (q_st q)) <= W
  /\ (forall a, rt_fast_args q = Some a -> FastW W a)
  /\ (forall qx a, rt_dyn_entry c q = Some qx -> rt_fast_args qx = Some a -> FastW W a).

Definition SegW (W : Z) (c : InfCtx) (q : InfSt) (k : nat) : Prop :=
  forall j x, (j < k)%nat -> inf_iter14 j c q = Some x -> GoodW W c x.

Lemma segw_nil : forall W c q, SegW W c q 0.
Proof. intros W c q j x Hj. lia. Qed.

Lemma segw_app : forall W c q k1 q1 k2,
  SegW W c q k1 -> inf_iter14 k1 c q = Some q1 -> SegW W c q1 k2 -> SegW W c q (k1 + k2).
Proof.
  intros W c q k1 q1 k2 H1 E H2 j x Hj Hx.
  destruct (Nat.lt_ge_cases j k1) as [L|G].
  - exact (H1 j x L Hx).
  - replace j with (k1 + (j - k1))%nat in Hx by lia.
    rewrite (inf_iter14_add k1 (j - k1) c q q1 E) in Hx.
    exact (H2 (j - k1)%nat x ltac:(lia) Hx).
Qed.

Lemma segw_one : forall W c q, GoodW W c q -> SegW W c q 1.
Proof.
  intros W c q H j x Hj Hx. assert (j = 0%nat) by lia. subst j.
  cbn [inf_iter14] in Hx. injection Hx as <-. exact H.
Qed.

Lemma segw_two : forall W c q qm, GoodW W c q -> inf_iter14 1 c q = Some qm -> GoodW W c qm -> SegW W c q 2.
Proof.
  intros W c q qm H0 E H1 j x Hj Hx.
  destruct j as [|[|j]]; [| |lia].
  - cbn [inf_iter14] in Hx. injection Hx as <-. exact H0.
  - rewrite E in Hx. injection Hx as <-. exact H1.
Qed.

Lemma segw_le : forall W c q k k', (k' <= k)%nat -> SegW W c q k -> SegW W c q k'.
Proof. intros W c q k k' L H j x Hj Hx. exact (H j x ltac:(lia) Hx). Qed.

(** RtDistW2 from a segment that ends where RT leaves. *)
Lemma rtdist_of_seg : forall W c q0 K qK,
  SegW W c q0 K -> inf_iter14 K c q0 = Some qK -> GoodW W c qK ->
  (forall q', inf_step14 c qK <> InfCont q') ->
  RtDistW2 W c q0.
Proof.
  intros W c q0 K qK HS EK HK Hstop j x Hx.
  assert (G : GoodW W c x).
  { destruct (Nat.lt_ge_cases j K) as [L|L]; [exact (HS j x L Hx)|].
    replace j with (K + (j - K))%nat in Hx by lia.
    rewrite (inf_iter14_add K (j - K) c q0 qK EK) in Hx.
    destruct (j - K)%nat as [|m].
    - cbn [inf_iter14] in Hx. injection Hx as <-. exact HK.
    - cbn [inf_iter14] in Hx. destruct (inf_step14 c qK) as [q'| | | |] eqn:ES; try discriminate Hx.
      exfalso. exact (Hstop q' eq_refl). }
  exact G.
Qed.

(** ** Good states *)

Lemma rt_dyn_entry_none : forall c q,
  h_mode (s_hdr (q_st q)) <> M_TABLE -> h_mode (s_hdr (q_st q)) <> M_LENLENS ->
  h_mode (s_hdr (q_st q)) <> M_CODELENS -> rt_dyn_entry c q = None.
Proof.
  intros c q H1 H2 H3. unfold rt_dyn_entry, q_mode.
  destruct (h_mode (s_hdr (q_st q))); try reflexivity; congruence.
Qed.

Lemma rt_fast_args_none' : forall q,
  h_mode (s_hdr (q_st q)) <> M_LEN -> h_mode (s_hdr (q_st q)) <> M_LEN_ -> rt_fast_args q = None.
Proof.
  intros q H1 H2. unfold rt_fast_args, q_mode.
  destruct (h_mode (s_hdr (q_st q))); try reflexivity; congruence.
Qed.

Lemma rt_fast_args_noroom' : forall q,
  (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = false -> rt_fast_args q = None.
Proof.
  intros q Hg. unfold rt_fast_args, q_mode. rewrite Hg.
  destruct (h_mode (s_hdr (q_st q))); reflexivity.
Qed.

Lemma rt_fast_args_w5' : forall q,
  (h_mode (s_hdr (q_st q)) = M_LEN \/ h_mode (s_hdr (q_st q)) = M_LEN_) ->
  (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = true ->
  rt_fast_args q = Some (w5_args q).
Proof.
  intros q Hm Hg. unfold rt_fast_args, q_mode.
  destruct Hm as [Hm|Hm]; rewrite Hm; rewrite Hg; reflexivity.
Qed.

(** A state at neither a LEN mode nor a table-building mode is good once its offset is. *)
Lemma goodw_plain : forall W c q, u_offset (s_cur (q_st q)) <= W ->
  h_mode (s_hdr (q_st q)) <> M_LEN -> h_mode (s_hdr (q_st q)) <> M_LEN_ ->
  h_mode (s_hdr (q_st q)) <> M_TABLE -> h_mode (s_hdr (q_st q)) <> M_LENLENS ->
  h_mode (s_hdr (q_st q)) <> M_CODELENS ->
  GoodW W c q.
Proof.
  intros W c q Ho H1 H2 H3 H4 H5. split; [exact Ho|]. split.
  - intros a E. rewrite (rt_fast_args_none' q H1 H2) in E. discriminate E.
  - intros qx a E. rewrite (rt_dyn_entry_none c q H3 H4 H5) in E. discriminate E.
Qed.

(** A LEN or LEN_ state: no room, or room with FastW at inf_LEN's record. *)
Lemma goodw_len : forall W c q, u_offset (s_cur (q_st q)) <= W ->
  (h_mode (s_hdr (q_st q)) = M_LEN \/ h_mode (s_hdr (q_st q)) = M_LEN_) ->
  ((Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = true -> FastW W (w5_args q)) ->
  GoodW W c q.
Proof.
  intros W c q Ho Hm HF. split; [exact Ho|]. split.
  - intros a E.
    destruct (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) eqn:Hg.
    + rewrite (rt_fast_args_w5' q Hm Hg) in E. injection E as <-. exact (HF eq_refl).
    + rewrite (rt_fast_args_noroom' q Hg) in E. discriminate E.
  - intros qx a E.
    assert (N : rt_dyn_entry c q = None)
      by (apply rt_dyn_entry_none; destruct Hm as [Hm|Hm]; rewrite Hm; discriminate).
    rewrite N in E. discriminate E.
Qed.

End RtBudS.
