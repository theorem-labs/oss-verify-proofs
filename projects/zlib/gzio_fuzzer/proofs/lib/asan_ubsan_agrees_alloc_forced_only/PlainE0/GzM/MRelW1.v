(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelO.
Import ListNotations.
Local Open Scope Z_scope.

(** [in_off] reads only where next_in points (GzM/MRelU's [gzu] has it for the setters that leave the input
    stream alone; these are the rest). *)
Lemma gzu_in_off_set_ain : forall {ptr DS IS} (v : Z) (g : gzst ptr DS IS), in_off (set_ain v g) = in_off g.
Proof. reflexivity. Qed.
Lemma gzu_in_off_set_in : forall {ptr DS IS} (v : gzbuf ptr) (g : gzst ptr DS IS), in_off (set_in v g) = in_off g.
Proof. reflexivity. Qed.
Lemma gzu_in_off_set_inb : forall {ptr DS IS} (v : list Z) (g : gzst ptr DS IS), in_off (set_inb v g) = in_off g.
Proof. reflexivity. Qed.
Lemma gzu_in_off_set_src_in : forall {ptr DS IS} (o : Z) (g : gzst ptr DS IS), in_off (set_src (SrcIn o) g) = o.
Proof. reflexivity. Qed.
Lemma gzu_in_off_set_src_user : forall {ptr DS IS} (bs : list Z) (o : Z) (g : gzst ptr DS IS),
  in_off (set_src (SrcUser bs o) g) = 0.
Proof. reflexivity. Qed.
#[global] Hint Rewrite @gzu_in_off_set_ain @gzu_in_off_set_in @gzu_in_off_set_inb @gzu_in_off_set_src_in
  @gzu_in_off_set_src_user : gzu.

(* ------------------------------------------------------------------------- *)
(* Buffer rules                                                              *)
(* ------------------------------------------------------------------------- *)

Section Bufs.
Context {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** A read of [out] below next_out reads the same bytes. *)
Lemma out_lsub_eq : forall (g1 : G1) (g2 : G2) off n, RG g1 g2 -> 0 <= off -> off + n <= s_nout (g_strm g1) ->
  lsub (b_data (g_out g1)) off n = lsub (b_data (g_out g2)) off n.
Proof.
  intros g1 g2 off n [C Hz Hi Ho W] Ho0 Hn. apply (agrees_lsub _ _ _ _ _ Ho).
  intros i Hi'. left. lia.
Qed.

(** gz_init's fresh [in] (nothing pending yet: size 0). *)
Lemma RG_in_fresh : forall (g1 : G1) (g2 : G2) q1 q2 b1 b2, RG g1 g2 -> g_size g1 = 0 ->
  is_some q1 = is_some q2 -> length b1 = length b2 ->
  RG (set_in (mkBuf q1 b1) g1) (set_in (mkBuf q2 b2) g2).
Proof.
  intros g1 g2 q1 q2 b1 b2 [C Hz Hi Ho W] Es Eq El. pose proof (wf_fresh _ W Es) as [Ein _]. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - apply agrees_none; [exact El|]. intros i Hr. unfold in_rng in Hr. unfold in_end in *. gsimp_in Hr. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; intros; lia.
Qed.

(** gz_init's fresh [out] (nothing in it yet: size 0, so next_out and x.have are 0). *)
Lemma RG_out_fresh : forall (g1 : G1) (g2 : G2) q1 q2 b1 b2, RG g1 g2 -> g_size g1 = 0 ->
  is_some q1 = is_some q2 -> length b1 = length b2 ->
  RG (set_out (mkBuf q1 b1) g1) (set_out (mkBuf q2 b2) g2).
Proof.
  intros g1 g2 q1 q2 b1 b2 [C Hz Hi Ho W] Es Eq El.
  pose proof (wf_fresh _ W Es) as [_ En]. pose proof (wf_have _ W) as Hh. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - apply agrees_none; [exact El|]. intros i [Hr|(_ & Hr)]; gsimp_in Hr; lia.
  - destruct W; constructor; gsimp; assumption.
Qed.

(** gz_init's success when compressing: the size, the deflate state, avail_out = size, next_out = x.next = 0. *)
Lemma RG_init_def : forall (g1 : G1) (g2 : G2) d1 d2 w1 w2 a1 a2, RG g1 g2 -> g_size g1 = 0 -> RD d1 d2 ->
  w1 = w2 -> a1 = a2 -> a1 = w1 -> 0 < w1 < 2 ^ 30 -> (Z.to_nat (2 * w1) <= length (b_data (g_in g1)))%nat ->
  RG (set_xnext 0 (set_nout 0 (set_aout a1 (set_size w1 (set_z (ZDef d1) g1)))))
     (set_xnext 0 (set_nout 0 (set_aout a2 (set_size w2 (set_z (ZDef d2) g2))))).
Proof.
  intros g1 g2 d1 d2 w w2 a a2 [C Hz Hi Ho W] Es HD <- <- -> Hw Hlen.
  pose proof (wf_fresh _ W Es) as [Ein En]. pose proof (wf_have _ W) as Hh.
  pose proof (wf_off _ W) as Hoff. pose proof (wf_ain _ W) as Ha.
  assert (Hsrc : forall off, s_src (g_strm g1) = SrcIn off -> off = 0 /\ s_ain (g_strm g1) = 0).
  { intros off E. unfold in_end in Ein. rewrite E in Ein. specialize (Hoff off E). lia. }
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact HD.
  - exact Hi.
  - apply agrees_none; [apply Ho|]. intros i [Hr|(_ & Hr)]; gsimp_in Hr; lia.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros off E; destruct (Hsrc off E); lia | intros E; lia | intros d E; inversion E; lia ].
Qed.

(** gz_init's success when direct: only the size. *)
Lemma RG_init_dir : forall (g1 : G1) (g2 : G2) w1 w2, RG g1 g2 -> g_size g1 = 0 -> w1 = w2 -> 0 < w1 < 2 ^ 30 ->
  (Z.to_nat (2 * w1) <= length (b_data (g_in g1)))%nat ->
  RG (set_size w1 g1) (set_size w2 g2).
Proof.
  intros g1 g2 w w2 [C Hz Hi Ho W] Es <- Hw Hlen.
  pose proof (wf_fresh _ W Es) as [Ein En]. pose proof (wf_have _ W) as Hh.
  pose proof (wf_off _ W) as Hoff. pose proof (wf_ain _ W) as Ha.
  assert (Hsrc : forall off, s_src (g_strm g1) = SrcIn off -> off = 0 /\ s_ain (g_strm g1) = 0).
  { intros off E. unfold in_end in Ein. rewrite E in Ein. specialize (Hoff off E). lia. }
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros off E; destruct (Hsrc off E); lia | intros d E; destruct (wf_def d E); lia | intros; lia ].
Qed.

(** x.next moved while writing (x.have is 0 then). *)
Lemma RG_xnext_w : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> 0 <= v1 -> g_mode g1 <> GZ_READ ->
  RG (set_xnext v1 g1) (set_xnext v2 g2).
Proof.
  intros g1 g2 v v2 [C Hz Hi Ho W] <- Hv Hm. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm' & Hr)]; [left; exact Hr|]. gsimp_in Hm'. contradiction.
  - destruct W; constructor; gsimp; assumption.
Qed.

(** [out] written out and emptied: avail_out = [v], next_out = x.next = 0. *)
Lemma RG_out_reset : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> 0 <= v1 <= g_size g1 ->
  g_mode g1 <> GZ_READ ->
  RG (set_xnext 0 (set_nout 0 (set_aout v1 g1))) (set_xnext 0 (set_nout 0 (set_aout v2 g2))).
Proof.
  intros g1 g2 v v2 [C Hz Hi Ho W] <- Hv Hm. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm' & Hr)]; [gsimp_in Hr; lia | gsimp_in Hm'; contradiction].
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros E; split; [exact (proj1 (wf_fresh E)) | reflexivity] | intros d E; destruct (wf_def d E); lia ].
Qed.

(** The input moved forward by [k] (consumed by deflate, or written out directly). *)
Lemma RG_in_advance : forall (g1 : G1) (g2 : G2) k1 k2, RG g1 g2 -> k1 = k2 -> 0 <= k1 <= s_ain (g_strm g1) ->
  RG (in_advance k1 g1) (in_advance k2 g2).
Proof.
  intros g1 g2 k k2 [C Hz Hi Ho W] <- Hk. pose proof (wf_off _ W) as Hoff.
  assert (Ein : (in_end (in_advance k g1) <= in_end g1)%nat).
  { unfold in_end, in_advance. gsimp. destruct (s_src (g_strm g1)) as [off|bs off]; gsimp; [|lia].
    specialize (Hoff off eq_refl). lia. }
  split.
  - destruct C; constructor; unfold in_advance; gsimp; try congruence.
    rewrite <- rc_src. reflexivity.
  - exact Hz.
  - eapply agrees_mono; [exact Hi|]. intros i Hr. unfold in_rng in *. lia.
  - exact Ho.
  - destruct W; constructor.
    + exact wf_xnext.
    + intros off E. unfold in_advance in E. gsimp_in E.
      destruct (s_src (g_strm g1)) as [o|bs o] eqn:Es; inversion E; subst. specialize (wf_off o eq_refl). lia.
    + intros bs off E. unfold in_advance in E |- *. gsimp_in E. gsimp.
      destruct (s_src (g_strm g1)) as [o|bs' o] eqn:Es; inversion E; subst. specialize (wf_uoff bs o eq_refl). lia.
    + unfold in_advance; gsimp; lia.
    + exact wf_size.
    + exact wf_want.
    + exact wf_skip.
    + exact wf_have.
    + exact wf_whave.
    + exact wf_nout.
    + intros off E. unfold in_advance in E |- *. gsimp_in E. gsimp.
      destruct (s_src (g_strm g1)) as [o|bs o] eqn:Es; inversion E; subst. specialize (wf_inroom o eq_refl). lia.
    + intros E. destruct (wf_fresh E) as [A B]. split; [lia | exact B].
    + intros d E. exact (wf_def d E).
    + exact wf_inlen.
    + exact wf_inlen2.
    + intros off E. unfold in_advance in E |- *. gsimp_in E. gsimp.
      destruct (s_src (g_strm g1)) as [o|bs o] eqn:Es; inversion E; subst. specialize (wf_inroomw o eq_refl). lia.
Qed.

Lemma RG_out_put : forall (g1 : G1) (g2 : G2) bs1 bs2, RG g1 g2 -> bs1 = bs2 -> zlen bs1 <= s_aout (g_strm g1) ->
  0 < g_size g1 -> RG (out_put bs1 g1) (out_put bs2 g2).
Proof.
  intros g1 g2 bs bs2 [C Hz Hi Ho W] <- Hb Hs. pose proof (wf_nout _ W) as Hn.
  assert (El : length (b_data (g_out g1)) = length (b_data (g_out g2))) by apply Ho.
  split.
  - destruct C; constructor; unfold out_put; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - unfold out_put. gsimp. rewrite <- (rc_nout _ _ C).
    eapply agrees_mono; [apply agrees_lput; exact Ho|].
    intros i [Hr|(Hm & Hr)]; [gsimp_in Hr | gsimp_in Hm; gsimp_in Hr].
    + destruct (Nat.lt_ge_cases i (Z.to_nat (s_nout (g_strm g1)))) as [L|L]; [left; left; exact L|].
      right. unfold zlen in Hr. lia.
    + left. right. split; assumption.
  - destruct W; constructor; unfold out_put; gsimp; try assumption; try lia.
    all: first [ intros d E; destruct (wf_def d E); unfold zlen in *; lia | intros E; lia | unfold zlen in *; lia ].
Qed.

(** A deflate state replaced by a related one. *)
Lemma RG_zdef : forall (g1 : G1) (g2 : G2) d d1 d2, RG g1 g2 -> RD d1 d2 -> s_z (g_strm g1) = ZDef d ->
  RG (set_z (ZDef d1) g1) (set_z (ZDef d2) g2).
Proof.
  intros g1 g2 d d1 d2 [C Hz Hi Ho W] HD Ez. split.
  - destruct C; constructor; gsimp; congruence.
  - exact HD.
  - exact Hi.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption.
    intros d' E. exact (wf_def d Ez).
Qed.

(** gz_zero's first round: [k] zeros at the start of [in], and they are the input. *)
(** WF's length of [in] after a write into it ([destruct W] names the field [wf_inlen]). *)
Ltac rinlen :=
  intros;
  match goal with |- (_ <= length (lput ?l ?o ?b))%nat => pose proof (length_lput_ge l o b) end;
  rmp; lia.

Lemma RG_in_zeros : forall (g1 : G1) (g2 : G2) k1 k2, RG g1 g2 -> k1 = k2 -> 0 <= k1 <= g_size g1 ->
  RG (set_src (SrcIn 0) (set_ain k1 (set_inb (lput (b_data (g_in g1)) 0 (zrep k1 0)) g1)))
     (set_src (SrcIn 0) (set_ain k2 (set_inb (lput (b_data (g_in g2)) 0 (zrep k2 0)) g2))).
Proof.
  intros g1 g2 k k2 [C Hz Hi Ho W] <- Hk. pose proof (wf_size _ W) as Hs. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Hi|].
    intros i Hr. unfold in_rng, in_end in Hr. gsimp_in Hr. right. unfold zrep. rewrite repeat_length. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros ? ? E; discriminate | intros off E; inversion E; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] | rinlen ].
Qed.

(** gz_zero's later rounds: the input is [k] bytes at the start of [in] that agree (the first round's zeros). *)
Lemma RG_src0 : forall (g1 : G1) (g2 : G2) k1 k2, RG g1 g2 -> k1 = k2 -> 0 <= k1 <= g_size g1 ->
  (forall i, (i < Z.to_nat k1)%nat -> nth i (b_data (g_in g1)) 0 = nth i (b_data (g_in g2)) 0) ->
  RG (set_src (SrcIn 0) (set_ain k1 g1)) (set_src (SrcIn 0) (set_ain k2 g2)).
Proof.
  intros g1 g2 k k2 [C Hz Hi Ho W] <- Hk Hag. pose proof (wf_size _ W) as Hs. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - split; [apply Hi|]. intros i Hr. unfold in_rng, in_end in Hr. gsimp_in Hr. apply Hag. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros ? ? E; discriminate | intros off E; inversion E; lia | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] ].
Qed.

(** Bytes appended to the pending input, at its end (gz_write's small writes, gzputc). *)
Lemma RG_in_append : forall (g1 : G1) (g2 : G2) h1 h2 bs1 bs2 a1 a2, RG g1 g2 ->
  in_user g1 = false -> h1 = in_off g1 + s_ain (g_strm g1) -> h1 = h2 -> bs1 = bs2 -> a1 = a2 ->
  0 <= a1 - s_ain (g_strm g1) <= zlen bs1 -> h1 + (a1 - s_ain (g_strm g1)) <= g_size g1 ->
  RG (set_ain a1 (set_inb (lput (b_data (g_in g1)) h1 bs1) g1))
     (set_ain a2 (set_inb (lput (b_data (g_in g2)) h2 bs2) g2)).
Proof.
  intros g1 g2 h h2 bs bs2 a a2 [C Hz Hi Ho W] Eu Eh <- <- <- Ha Hroom.
  unfold in_user in Eu. destruct (s_src (g_strm g1)) as [off|bs0 o] eqn:Es; [|discriminate].
  assert (h = off + s_ain (g_strm g1)) by (rewrite Eh; unfold in_off; rewrite Es; reflexivity). subst h.
  pose proof (wf_off _ W off Es) as Hoff. pose proof (wf_ain _ W) as Hain. pose proof (wf_size _ W) as Hs.
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Hi|].
    intros i Hr. unfold in_rng, in_end in *. gsimp_in Hr. rewrite Es in *.
    destruct (Nat.lt_ge_cases i (Z.to_nat off + Z.to_nat (s_ain (g_strm g1)))) as [L|L]; [left; exact L|].
    right. unfold zlen in Ha. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros ? ? E; rewrite Es in E; discriminate
               | intros o E; rewrite Es in E; inversion E; subst; lia
               | intros E; destruct (wf_fresh E) as [A B]; unfold in_end in A |- *; gsimp;
                 rewrite Es in A |- *; split; [lia | exact B]
               | rinlen ].
Qed.

(** next_in moved to a caller's buffer (gz_write's large writes): [in] is read no more. *)
Lemma RG_src_user : forall (g1 : G1) (g2 : G2) bs1 bs2 o1 o2, RG g1 g2 -> bs1 = bs2 -> o1 = o2 -> 0 <= o1 ->
  (s_ain (g_strm g1) = 0 \/ o1 + s_ain (g_strm g1) <= zlen bs1) ->
  RG (set_src (SrcUser bs1 o1) g1) (set_src (SrcUser bs2 o2) g2).
Proof.
  intros g1 g2 bs bs2 o o2 [C Hz Hi Ho W] <- <- Hoff Hl. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - apply agrees_none; [apply Hi|]. intros i Hr. unfold in_rng, in_end in Hr. gsimp_in Hr. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try discriminate.
    all: first [ intros ? ? E; inversion E; subst; lia | intros E; split; [reflexivity | apply wf_fresh, E] ].
Qed.

(** avail_in set while next_in points into a caller's buffer. *)
Lemma RG_ain_user : forall (g1 : G1) (g2 : G2) a1 a2, RG g1 g2 -> in_user g1 = true ->
  a1 = a2 -> 0 <= a1 < 2 ^ 31 ->
  (a1 = 0 \/ soff g1 + a1 <= zlen (ubuf g1)) -> RG (set_ain a1 g1) (set_ain a2 g2).
Proof.
  intros g1 g2 a a2 [C Hz Hi Ho W] Eu <- Ha Hl.
  unfold in_user in Eu. unfold soff, ubuf in Hl.
  destruct (s_src (g_strm g1)) as [off|bs o] eqn:Es; [discriminate|]. try rewrite Es in Hl. cbv beta iota in Hl. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - apply agrees_none; [apply Hi|]. intros i Hr. unfold in_rng, in_end in Hr. gsimp_in Hr. rewrite Es in Hr. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros bs9 off9 E; rewrite Es in E; inversion E; subst; specialize (wf_uoff _ _ Es); lia
               | intros o' E; rewrite Es in E; discriminate
               | intros E; split; [unfold in_end; gsimp; rewrite Es; reflexivity | apply wf_fresh, E] ].
Qed.

(** gz_write's small-write copy while next_in still points into a caller's buffer: [in] is not read. *)
Lemma RG_in_append_user : forall (g1 : G1) (g2 : G2) h1 h2 bs1 bs2 a1 a2, RG g1 g2 -> in_user g1 = true ->
  h1 = h2 -> bs1 = bs2 -> a1 = a2 -> 0 <= a1 < 2 ^ 31 ->
  (a1 = 0 \/ soff g1 + a1 <= zlen (ubuf g1)) ->
  RG (set_ain a1 (set_inb (lput (b_data (g_in g1)) h1 bs1) g1))
     (set_ain a2 (set_inb (lput (b_data (g_in g2)) h2 bs2) g2)).
Proof.
  intros g1 g2 h h2 bs bs2 a a2 [C Hz Hi Ho W] Eu <- <- <- Ha Hl.
  unfold in_user in Eu. unfold soff, ubuf in Hl.
  destruct (s_src (g_strm g1)) as [off|bs0 o] eqn:Es; [discriminate|]. try rewrite Es in Hl. cbv beta iota in Hl. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Hi|].
    intros i Hr. exfalso. unfold in_rng, in_end in Hr. gsimp_in Hr. rewrite Es in Hr. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros bs9 off9 E; rewrite Es in E; inversion E; subst; specialize (wf_uoff _ _ Es); lia
               | intros o' E; rewrite Es in E; discriminate
               | intros E; split; [unfold in_end; gsimp; rewrite Es; reflexivity | apply wf_fresh, E]
               | rinlen ].
Qed.

(** The two rules above with [in]'s bytes as their own argument: the walker simplifies [g_in] of the setter chain
    the bytes come from, but not the chain itself. *)
Lemma RG_in_append' : forall (g1 : G1) (g2 : G2) d1 d2 h1 h2 bs1 bs2 a1 a2, RG g1 g2 ->
  d1 = b_data (g_in g1) -> d2 = b_data (g_in g2) ->
  in_user g1 = false -> h1 = in_off g1 + s_ain (g_strm g1) -> h1 = h2 -> bs1 = bs2 -> a1 = a2 ->
  0 <= a1 - s_ain (g_strm g1) <= zlen bs1 -> h1 + (a1 - s_ain (g_strm g1)) <= g_size g1 ->
  RG (set_ain a1 (set_inb (lput d1 h1 bs1) g1)) (set_ain a2 (set_inb (lput d2 h2 bs2) g2)).
Proof. intros g1 g2 d1 d2 h1 h2 bs1 bs2 a1 a2 H -> ->. apply RG_in_append. exact H. Qed.

Lemma RG_in_append_user' : forall (g1 : G1) (g2 : G2) d1 d2 h1 h2 bs1 bs2 a1 a2, RG g1 g2 ->
  d1 = b_data (g_in g1) -> d2 = b_data (g_in g2) -> in_user g1 = true ->
  h1 = h2 -> bs1 = bs2 -> a1 = a2 -> 0 <= a1 < 2 ^ 31 -> (a1 = 0 \/ soff g1 + a1 <= zlen (ubuf g1)) ->
  RG (set_ain a1 (set_inb (lput d1 h1 bs1) g1)) (set_ain a2 (set_inb (lput d2 h2 bs2) g2)).
Proof. intros g1 g2 d1 d2 h1 h2 bs1 bs2 a1 a2 H -> ->. apply RG_in_append_user. exact H. Qed.

(** [if (avail_in == 0) next_in = in]: the input is empty, so nothing of [in] is read yet. *)
Lemma RG_src_in0 : forall (g1 : G1) (g2 : G2), RG g1 g2 -> s_ain (g_strm g1) = 0 ->
  RG (set_src (SrcIn 0) g1) (set_src (SrcIn 0) g2).
Proof.
  intros g1 g2 [C Hz Hi Ho W] Ea. pose proof (wf_size _ W) as Hs. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - apply agrees_none; [apply Hi|]. intros i Hr. unfold in_rng, in_end in Hr. gsimp_in Hr. rewrite Ea in Hr. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    all: first [ intros ? ? E; discriminate | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; rewrite Ea; split; [lia | apply wf_fresh, E] ].
Qed.

(** New bytes for [in] that agree where the old ones were read, and are no shorter (gzprintf's writes at and past
    next_in + avail_in). *)
Lemma RG_inb : forall (g1 : G1) (g2 : G2) d1 d2, RG g1 g2 -> agrees (in_rng g1) d1 d2 ->
  (length (b_data (g_in g1)) <= length d1)%nat -> RG (set_inb d1 g1) (set_inb d2 g2).
Proof.
  intros g1 g2 d1 d2 [C Hz Hi Ho W] Ha Hl. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Ha.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; intros; rmp; lia.
Qed.

(** [RG_in_append'] with [in]'s new bytes given by agreement (gzprintf's NULs before its output). *)
Lemma RG_in_append_ag : forall (g1 : G1) (g2 : G2) d1 d2 h1 h2 bs1 bs2 a1 a2, RG g1 g2 ->
  agrees (in_rng g1) d1 d2 -> (length (b_data (g_in g1)) <= length d1)%nat ->
  in_user g1 = false -> h1 = in_off g1 + s_ain (g_strm g1) -> h1 = h2 -> bs1 = bs2 -> a1 = a2 ->
  0 <= a1 - s_ain (g_strm g1) <= zlen bs1 -> h1 + (a1 - s_ain (g_strm g1)) <= g_size g1 ->
  RG (set_ain a1 (set_inb (lput d1 h1 bs1) g1)) (set_ain a2 (set_inb (lput d2 h2 bs2) g2)).
Proof.
  intros g1 g2 d1 d2 h1 h2 bs1 bs2 a1 a2 H Ha Hl Eu Eh E1 E2 E3 Hb Hr.
  pose proof (RG_inb g1 g2 d1 d2 H Ha Hl) as H'.
  change (RG (set_ain a1 (set_inb (lput (b_data (g_in (set_inb d1 g1))) h1 bs1) (set_inb d1 g1)))
             (set_ain a2 (set_inb (lput (b_data (g_in (set_inb d2 g2))) h2 bs2) (set_inb d2 g2)))).
  apply RG_in_append; [exact H' | exact Eu | exact Eh | exact E1 | exact E2 | exact E3 | exact Hb | exact Hr].
Qed.

(** Two writes of the same bytes at [nx] into lists of one length: the reads inside the written range agree. *)
Lemma lsub_lput_same : forall d1 d2 nx bs off n, length d1 = length d2 -> 0 <= nx <= off -> 0 <= n ->
  off + n <= nx + zlen bs -> (Z.to_nat nx <= length d1)%nat ->
  lsub (lput d1 nx bs) off n = lsub (lput d2 nx bs) off n.
Proof.
  intros d1 d2 nx bs off n EL Hnx Hn Hr Hd. apply nth_ext with (d := 0) (d' := 0).
  - rewrite !length_lsub. unfold lput. rewrite !length_app, !length_firstn, !length_skipn, EL; first [reflexivity | lia].
  - intros i _. rewrite !nth_lsub. destruct (Nat.ltb_spec i (Z.to_nat n)) as [L|L]; [|reflexivity].
    rewrite !nth_lput. unfold zlen in Hr.
    replace (Nat.min (Z.to_nat nx) (length d1)) with (Z.to_nat nx) by lia.
    replace (Nat.min (Z.to_nat nx) (length d2)) with (Z.to_nat nx) by lia.
    destruct (Nat.ltb_spec (Z.to_nat off + i) (Z.to_nat nx)) as [L1|L1]; [lia|].
    destruct (Nat.ltb_spec (Z.to_nat off + i) (Z.to_nat nx + length bs)) as [L2|L2]; [reflexivity | lia].
Qed.

Lemma length_lput_in : forall l off bs, (Z.to_nat off + length bs <= length l)%nat -> length (lput l off bs) = length l.
Proof. intros l off bs H. unfold lput. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

(** gzprintf's test of [in[nx + size - 1]] after its writes: it reads the bytes written there, whatever [in] held. *)


(** The same tests over two lists of one length: the bytes tested were written by both. *)
Lemma lget_vp_eq : forall d1 d2 q nx bs, length d1 = length d2 ->
  lget (lput (lset1 (lset1 d1 q 0) nx 0) nx bs) q = lget (lput (lset1 (lset1 d2 q 0) nx 0) nx bs) q.
Proof.
  intros d1 d2 q nx bs EL. unfold lget, lset1.
  assert (A : agrees (fun _ => False) d1 d2) by (apply agrees_none; [exact EL | intros _ []]).
  apply agrees_lput with (off := q) (bs := [0]) in A. apply agrees_lput with (off := nx) (bs := [0]) in A.
  apply agrees_lput with (off := nx) (bs := bs) in A. destruct A as [_ A]. apply A.
  left. left. right. cbn [length]. lia.
Qed.

Lemma lget_vp0_eq : forall d1 d2 q nx, length d1 = length d2 ->
  lget (lset1 (lset1 d1 q 0) nx 0) q = lget (lset1 (lset1 d2 q 0) nx 0) q.
Proof.
  intros d1 d2 q nx EL. unfold lget, lset1.
  assert (A : agrees (fun _ => False) d1 d2) by (apply agrees_none; [exact EL | intros _ []]).
  apply agrees_lput with (off := q) (bs := [0]) in A. apply agrees_lput with (off := nx) (bs := [0]) in A.
  destruct A as [_ A]. apply A. left. right. cbn [length]. lia.
Qed.

(** gzprintf's [memmove(in, in + size, left)] after its gz_comp: the moved bytes are the input again. *)
Lemma RG_memmove : forall (g1 : G1) (g2 : G2) sz left, RG g1 g2 -> 0 <= sz -> 0 <= left <= g_size g1 ->
  (Z.to_nat (sz + left) <= length (b_data (g_in g1)))%nat ->
  lsub (b_data (g_in g1)) sz left = lsub (b_data (g_in g2)) sz left ->
  RG (set_ain left (set_src (SrcIn 0) (set_inb (lput (b_data (g_in g1)) 0 (lsub (b_data (g_in g1)) sz left)) g1)))
     (set_ain left (set_src (SrcIn 0) (set_inb (lput (b_data (g_in g2)) 0 (lsub (b_data (g_in g2)) sz left)) g2))).
Proof.
  intros g1 g2 sz left [C Hz Hi Ho W] Hsz Hl Hlen Eb. rewrite <- Eb.
  pose proof (length_lsub (b_data (g_in g1)) sz left) as Ell. pose proof (wf_size _ W) as Hs.
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - gsimp. eapply agrees_mono; [apply agrees_lput; exact Hi|].
    intros i Hr. unfold in_rng, in_end in Hr. gsimp_in Hr. right. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    7: first [ intros ? ? E; discriminate | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] | rinlen ].
    6: first [ intros ? ? E; discriminate | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] | rinlen ].
    5: first [ intros ? ? E; discriminate | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] | rinlen ].
    4: first [ intros ? ? E; discriminate | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] | rinlen ].
    3: first [ intros ? ? E; discriminate | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] | rinlen ].
    2: first [ intros ? ? E; discriminate | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] | rinlen ].
    1: first [ intros ? ? E; discriminate | intros o E; inversion E; subst; lia
               | intros E; unfold in_end; gsimp; split; [lia | apply wf_fresh, E] | rinlen ].
Qed.

End Bufs.

(** No input left to read while next_in is past the start of [in]: none is pending (the pending input lies inside
    [in]'s first [size] bytes). *)
Lemma zok_of_avail0 : forall {ptr DS IS} (g : gzst ptr DS IS), WF g -> zlen (in_avail g) = 0 -> 0 < in_off g ->
  s_ain (g_strm g) = 0.
Proof.
  intros ptr DS IS g W. pose proof (wf_ain _ W) as Ha. pose proof (wf_size _ W) as Hs.
  unfold in_avail, in_off. destruct (s_src (g_strm g)) as [off|bs off] eqn:Es; intros Hz Ho; [|lia].
  rewrite zlen_lsub_eq in Hz.
  destruct (Z.eq_dec (g_size g) 0) as [E0|E0].
  - pose proof (wf_inroomw _ W off Es) as Hr. lia.
  - destruct (Z.eq_dec (g_mode g) GZ_READ) as [Em|Em].
    + pose proof (wf_inroom _ W off Es Em) as Hr. pose proof (wf_inlen _ W ltac:(lia)) as Hl. unfold zlen in Hz. lia.
    + pose proof (wf_inroomw _ W off Es) as Hr. pose proof (wf_inlen2 _ W Em ltac:(lia)) as Hl. unfold zlen in Hz. lia.
Qed.

Lemma ain_of_avail0 : forall {ptr DS IS} (g : gzst ptr DS IS), WF g -> zlen (in_avail g) = 0 -> s_ain (g_strm g) = 0.
Proof.
  intros ptr DS IS g W. pose proof (wf_ain _ W) as Ha. pose proof (wf_size _ W) as Hs. pose proof (wf_inlen _ W) as Hl.
  pose proof (wf_fresh _ W) as Hf.
  unfold in_avail. destruct (s_src (g_strm g)) as [off|bs off] eqn:Es; intros Hz.
  - pose proof (wf_off _ W off Es) as Ho. rewrite zlen_lsub_eq in Hz.
    destruct (Z.eq_dec (g_size g) 0) as [E0|E0].
    + destruct (Hf E0) as [Hf0 _]. unfold in_end in Hf0. rewrite Es in Hf0. lia.
    + destruct (Z.eq_dec (g_mode g) GZ_READ) as [Em|Em].
      * pose proof (wf_inroom _ W off Es Em) as Hr. specialize (Hl ltac:(lia)). unfold zlen in Hz. lia.
      * pose proof (wf_inroomw _ W off Es) as Hr. pose proof (wf_inlen2 _ W Em ltac:(lia)) as Hl2.
        unfold zlen in Hz. lia.
  - destruct (wf_uoff _ W bs off Es) as [Ho [H0|Hb]]; [exact H0|].
    rewrite zlen_lsub_eq in Hz. lia.
Qed.

(** Input pending in [in] starts at its start (gzprintf's [ZOK]), and no input pending.  Constants, not
    notations: [lia] reads an implication in the context as a case split, and the write side's posts would put
    one there per call (each [lia] of a walk then took seconds). *)
Definition zok {ptr DS IS} (g : gzst ptr DS IS) : Prop := 0 < in_off g -> s_ain (g_strm g) = 0.
Definition ain0 {ptr DS IS} (g : gzst ptr DS IS) : Prop := s_ain (g_strm g) = 0.

Lemma zok_eq : forall {ptr DS IS} (g h : gzst ptr DS IS), zok g -> in_off h = in_off g ->
  s_ain (g_strm h) = s_ain (g_strm g) -> zok h.
Proof. unfold zok. intros ptr DS IS g h Z E1 E2 Hp. rewrite E2. apply Z. lia. Qed.
Lemma zok_off0 : forall {ptr DS IS} (g : gzst ptr DS IS), in_off g = 0 -> zok g.
Proof. unfold zok. intros ptr DS IS g E Hp. lia. Qed.
Lemma zok_ain0 : forall {ptr DS IS} (g : gzst ptr DS IS), s_ain (g_strm g) = 0 -> zok g.
Proof. unfold zok. intros ptr DS IS g E _. exact E. Qed.
Lemma zok_avail0 : forall {ptr DS IS} (g : gzst ptr DS IS), WF g -> zlen (in_avail g) = 0 -> zok g.
Proof. unfold zok. intros ptr DS IS g W Hz Hp. exact (zok_of_avail0 g W Hz Hp). Qed.
Lemma ain0_eq : forall {ptr DS IS} (g h : gzst ptr DS IS), ain0 g -> s_ain (g_strm h) = s_ain (g_strm g) -> ain0 h.
Proof. unfold ain0. intros ptr DS IS g h Z E. rewrite E. exact Z. Qed.
(** Input pending at [g] and [zok g]: next_in is at the start of [in], so any state with [g]'s offset is [zok]
    (an append at next_in + avail_in). *)
Lemma zok_nz : forall {ptr DS IS} (g h : gzst ptr DS IS), zok g -> s_ain (g_strm g) <> 0 -> in_off h = in_off g ->
  zok h.
Proof. unfold zok. intros ptr DS IS g h Z N E Hp. exfalso. apply N, Z. lia. Qed.

Definition ins {ptr DS IS} (g : gzst ptr DS IS) : Prop := soff g + s_ain (g_strm g) <= g_size g.

(** A premise about [ain0] or [zok] from the arithmetic facts. *)
Ltac rprem_z := first [ rprem
                      | lazymatch goal with
                        | |- ain0 _ => unfold ain0; lia
                        | |- zok _ => apply zok_ain0; lia
                        end ].
(** [zok] / [ain0] of a state a walk reached: from the implications in the context, then kept from another state's,
    or from its fields.  [zok] stays folded: unfolded in every hypothesis, [lia] case-splits on each. *)
Ltac rzokg :=
  match goal with
  | |- zok ?X =>
      first [ assumption
            | rtests; rspec_with rprem_z; rhyp; rmp;
              first [ assumption
                    | apply zok_ain0; first [assumption | req | rarith]
                    | apply zok_off0; first [req | rarith]
                    | match goal with H : zok ?Y |- _ =>
                        first [ apply (zok_eq Y X H); req | apply (zok_nz Y X H); [rarith | req] ]
                      end
                    | apply zok_avail0; [eapply rg_wf; eassumption | first [assumption | rarith]] ] ]
  | |- ain0 ?X =>
      first [ assumption
            | rtests; rspec_with rprem_z; rhyp; rmp;
              first [ assumption
                    | match goal with H : ain0 ?Y |- _ => apply (ain0_eq Y X H); req end
                    | unfold ain0 in *; rarith ] ]
  end.
(** ... as a premise of a call rule. *)
Ltac rzokp := first [ assumption | rzokg ].
(** A leaf in the unfolded form (the API's [IOK], after [intro]): [zok] of the state, folded, gives its avail_in. *)
Ltac rzexp :=
  match goal with Hp : 0 < in_off ?Y |- _ =>
    let E := fresh "E" in
    assert (E : s_ain (g_strm Y) = 0) by (revert Hp; change (zok Y); rzokg);
    rarith
  end.

(** [in] starts with [k] zeros (gz_zero's first round wrote them). *)
Definition zin {ptr DS IS} (g : gzst ptr DS IS) (k : Z) : Prop :=
  forall i, (i < Z.to_nat k)%nat -> nth i (b_data (g_in g)) 0 = 0.

Lemma nth_lput_zrep0 : forall l k i, (i < Z.to_nat k)%nat -> nth i (lput l 0 (zrep k 0)) 0 = 0.
Proof.
  intros l k i Hi. rewrite nth_lput. cbn [Z.to_nat Nat.min]. unfold zrep. rewrite repeat_length.
  destruct (Nat.ltb i 0) eqn:E1; [apply Nat.ltb_lt in E1; lia|].
  destruct (Nat.ltb i (0 + Z.to_nat k)) eqn:E2; [| apply Nat.ltb_ge in E2; lia].
  apply nth_repeat.
Qed.

(** [zin] of a state from the equations on [in] in the context. *)
Ltac rzin :=
  unfold zin in *; let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi;
  do 6 (try match goal with H : g_in ?a = _ |- context [g_in ?a] => rewrite H end);
  simpl;
  first [ apply nth_lput_zrep0; lia
        | match goal with Zh : forall j, _ -> nth j (b_data (g_in ?x)) 0 = 0 |- nth _ (b_data (g_in ?x)) 0 = 0 =>
            apply Zh; lia end ].

(** Two inputs that agree on [0, k) because both are zeros there. *)
Ltac ragree0 :=
  let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; simpl; unfold zin in *;
  repeat match goal with
  | Zh : forall j, _ -> nth j (b_data (g_in ?x)) 0 = 0 |- context [nth i (b_data (g_in ?x)) 0] =>
      rewrite (Zh i) by lia
  end;
  reflexivity.

(** next_in points into a caller's buffer at [g]: by computation, or by a hypothesis. *)
Ltac is_user g :=
  first [ let k := eval simpl in (in_user g) in lazymatch k with true => idtac end
        | match goal with E : in_user g = true |- _ => idtac end ].

(** The buffer rules, for [rg]. *)
Ltac rg_W :=
  match goal with
  | |- MRel.RG _ _ (set_src (SrcIn 0) (set_ain _ (set_inb (lput _ 0 (zrep _ 0)) _))) _ => eapply RG_in_zeros
  | |- MRel.RG _ _ (set_src (SrcIn 0) (set_ain _ _)) _ => eapply RG_src0
  | |- MRel.RG _ _ (set_src (SrcIn 0) _) _ => eapply RG_src_in0
  | |- MRel.RG _ _ (set_ain _ (set_src (SrcIn 0) (set_inb (lput _ 0 (lsub _ _ _)) _))) _ => eapply RG_memmove
  | |- MRel.RG _ _ (set_ain _ (set_inb (lput (b_data (g_in _)) _ _) ?g)) _ =>
      first [ is_user g; eapply RG_in_append_user' | eapply RG_in_append' ]
  | |- MRel.RG _ _ (set_ain _ (set_inb (lset1 (b_data (g_in _)) _ _) ?g)) _ =>
      first [ is_user g; eapply RG_in_append_user' | eapply RG_in_append' ]
  | |- MRel.RG _ _ (set_ain _ (set_inb (lput _ _ _) _)) _ => eapply RG_in_append_ag
  | |- MRel.RG _ _ (set_inb (lput _ _ _) _) _ => eapply RG_inb
  | |- MRel.RG _ _ (set_inb (lset1 _ _ _) _) _ => eapply RG_inb
  | |- MRel.RG _ _ (set_src (SrcUser _ _) _) _ => eapply RG_src_user
  | |- MRel.RG _ _ (set_ain _ ?g) _ => is_user g; eapply RG_ain_user
  | |- MRel.RG _ _ (set_in (mkBuf _ _) _) _ => eapply RG_in_fresh
  | |- MRel.RG _ _ (set_out (mkBuf _ _) _) _ => eapply RG_out_fresh
  | |- MRel.RG _ _ (set_xnext 0 (set_nout 0 (set_aout _ (set_size _ (set_z (ZDef _) _))))) _ => eapply RG_init_def
  | |- MRel.RG _ _ (set_xnext 0 (set_nout 0 (set_aout _ _))) _ => eapply RG_out_reset
  | |- MRel.RG _ _ (set_size _ _) _ => eapply RG_init_dir
  | |- MRel.RG _ _ (set_xnext _ _) _ => eapply RG_xnext_w
  | |- MRel.RG _ _ (in_advance _ _) _ => eapply RG_in_advance
  | |- MRel.RG _ _ (out_put _ _) _ => eapply RG_out_put
  | |- MRel.RG _ _ (set_z (ZDef _) _) _ => eapply RG_zdef
  end.
(** next_in in [in] at a state with input pending, from [in_user g = true -> s_ain (g_strm g) = 0] in the context
    (perhaps behind the walker's implications). *)
Ltac rnot_user :=
  match goal with |- in_user ?g = false =>
    let E := fresh "E" in destruct (in_user g) eqn:E; [exfalso | reflexivity];
    rtests; rspec_with rprem2; rhyp; rmp; rarith
  end.
(** More side-goal rules for [rgW], defined after it (they call it back). *)
Ltac rgW_ext := fail.
Ltac rgW := try rsync; repeat (first [rg_W | rg_step]);
  first [eassumption | req | rarith | rzlib | ragree0 | rnot_user | rgW_ext].

(** New bytes for [in] that agree where the old ones were read: identical writes over [in]'s bytes. *)
Ltac ragree_in :=
  match goal with
  | |- agrees _ (lput _ _ _) (lput _ _ _) => apply agrees_lput; ragree_in
  | |- agrees _ (lset1 _ _ _) (lset1 _ _ _) => unfold lset1; ragree_in
  | |- agrees _ _ _ => eapply rg_in; rgW
  end.
Ltac ragree_put :=
  match goal with |- agrees _ _ _ =>
    eapply agrees_mono; [ragree_in |];
    let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; cbv beta;
    repeat match goal with |- _ \/ _ => left end;
    first [exact Hi | exfalso; unfold in_rng, in_end in Hi; gsimp_in Hi; rarith]
  end.
(** ... and are no shorter. *)
Ltac rlen_put :=
  match goal with |- (length _ <= length _)%nat =>
    gsimp; unfold lset1;
    repeat match goal with
    | |- context [length (lput ?l ?o ?b)] =>
        lazymatch goal with _ : (length l <= length (lput l o b))%nat |- _ => fail
        | _ => pose proof (length_lput_ge l o b) end
    | H : context [length (lput ?l ?o ?b)] |- _ =>
        lazymatch goal with _ : (length l <= length (lput l o b))%nat |- _ => fail
        | _ => pose proof (length_lput_ge l o b) end
    end;
    lia
  end.
Ltac ruser_long :=
  match goal with
  | |- s_ain (g_strm ?X) = 0 \/ _ =>
      first [ left; rtests; rmp;
              first [ assumption | rarith
                    | eapply ain_of_avail0; [eapply rg_wf; eassumption | first [assumption | rarith]] ]
            | right; rarith ]
  | |- _ = 0 \/ _ <= zlen _ => first [right; rarith | left; rarith]
  end.
Ltac rnone0 := let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; exfalso; simpl in Hi; lia.
Ltac rnu_prep :=
  repeat match goal with H : strm_eq ?a ?x |- _ =>
    lazymatch goal with _ : in_user a = in_user x |- _ => fail | _ => pose proof (in_user_strm x a H) end end.
Ltac rnu :=
  match goal with |- in_user _ = false =>
    rnu_prep; rtests; rspec_with rprem2; rhyp; rmp;
    first [assumption | (autorewrite with gzv in *; congruence)]
  end.
Ltac rins_prep :=
  repeat match goal with H : strm_eq ?a ?x |- _ =>
    lazymatch goal with _ : ssig a = ssig x |- _ => fail | _ => pose proof (ssig_strm x a H) end end;
  repeat match goal with H : in_user ?x = false |- _ =>
    lazymatch goal with _ : in_off x = soff x |- _ => fail | _ => pose proof (in_off_soff x H) end end.
Ltac rins :=
  match goal with |- ins _ =>
    rnu_prep; rtests; rspec_with rprem2; rhyp; rmp;
    first [ assumption
          | rins_prep; unfold ins in *; autorewrite with gzv in *; unfold ssig, soff, ubuf in *;
            repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end;
            repeat match goal with H : _ |- _ => progress gsimp_in H end;
            gsimp; rarith ]
  end.
Ltac rgW_ext ::= first [ragree_put | rlen_put | ruser_long | rnone0 | rnu | rins | (progress gsimp; rarith)].

(** A side goal of a call rule: a relation, an equation, arithmetic, a read of [out] or of the input. *)
Ltac rsideW :=
  first [ rgW
        | eapply out_lsub_eq; [eassumption | rarith | rarith]
        | symmetry; apply in_avail_rg; assumption
        | let H := rh_of in rewrite ?(rh_strerror _ _ _ _ _ H), ?(rh_vsnprintf _ _ _ _ _ H); reflexivity
        | assumption ].

Ltac nrm_W E := unfold not_writing in E.

(** The deflate state's bounds of a related plain state that holds one. *)
Ltac rwfdef :=
  repeat match goal with
  | E : s_z (g_strm ?x) = ZDef ?d, H : MRel.RG _ _ ?x _ |- _ =>
      lazymatch goal with
      | _ : 0 < g_size x /\ _ |- _ => fail
      | _ => pose proof (wf_def _ (rg_wf _ _ _ _ H) d E)
      end
  end.

(** deflate on related states: the same results, related states (its call conditions as side goals). *)
Ltac rdefl :=
  match goal with
  | |- _ (match gd_deflate _ ?d1 ?i1 ?ao1 ?fl1 with _ => _ end) (match gd_deflate _ ?d2 ?i2 ?ao2 ?fl2 with _ => _ end) =>
      replace i2 with i1 by (first [reflexivity | symmetry; apply in_avail_rg; rgW]);
      replace ao2 with ao1 by req; replace fl2 with fl1 by req
  end;
  match goal with
  | |- _ (match gd_deflate ?q1 ?d1 ?i ?ao ?fl with _ => _ end) (match gd_deflate ?q2 ?d2 ?i ?ao ?fl with _ => _ end) =>
      let H := rh_of in
      let HD := fresh "HD" in
      let e1 := fresh "e" in let n1 := fresh "n" in let o1 := fresh "o" in let c1 := fresh "c" in
      let e2 := fresh "e" in let n2 := fresh "n" in let o2 := fresh "o" in let c2 := fresh "c" in
      let E1 := fresh "Ed" in let E2 := fresh "Ed" in
      rwfdef;
      pose proof (rh_d_deflate _ _ _ _ _ H d1 d2 i ao fl) as HD; cbv zeta in HD;
      specialize (HD ltac:(assumption) ltac:(rarith) ltac:(rarith) ltac:(rarith));
      destruct (gd_deflate q1 d1 i ao fl) as [[[e1 n1] o1] c1] eqn:E1;
      destruct (gd_deflate q2 d2 i ao fl) as [[[e2 n2] o2] c2] eqn:E2;
      unfold dz_st, dz_used, dz_out, dz_rc in HD; rewrite ?E1, ?E2 in HD; cbn [fst snd] in HD
  end.
Ltac rfinW := rtests; rmp; rfin_with ltac:(idtac; rgW).

(** deflateParams on related states: the same output, related states (gzsetparams). *)
Ltac rparams :=
  match goal with |- _ ?m1 ?m2 =>
    match m1 with context [gd_params _ ?d1 ?ao1 ?lv1 ?sg1] =>
    match m2 with context [gd_params _ ?d2 ?ao2 ?lv2 ?sg2] =>
      replace ao2 with ao1 by req; replace lv2 with lv1 by req; replace sg2 with sg1 by req
    end end
  end;
  match goal with |- _ ?m1 ?m2 =>
    match m1 with context [gd_params ?q1 ?d1 ?ao ?lv ?sg] =>
    match m2 with context [gd_params ?q2 ?d2 ?ao ?lv ?sg] =>
      let H := rh_of in
      let HP := fresh "HP" in
      let e1 := fresh "e" in let o1 := fresh "o" in let c1 := fresh "c" in
      let e2 := fresh "e" in let o2 := fresh "o" in let c2 := fresh "c" in
      let E1 := fresh "Ep" in let E2 := fresh "Ep" in
      rwfdef;
      pose proof (rh_d_params _ _ _ _ _ H d1 d2 ao lv sg) as HP; cbv zeta in HP;
      specialize (HP ltac:(assumption) ltac:(rarith));
      destruct (gd_params q1 d1 ao lv sg) as [[e1 o1] c1] eqn:E1;
      destruct (gd_params q2 d2 ao lv sg) as [[e2 o2] c2] eqn:E2;
      rewrite ?E1, ?E2 in HP; cbn [fst snd] in HP
    end end
  end.

(** gz_zero's loop calls gz_comp on [if size > len then len else size]: case such tests first. *)
Ltac rbind_case m1 m2 nrm ::= rbind_case_on m1 m2 nrm.

(** The deflate loop's exit short of Z_FINISH: a round that wrote nothing used all its input (RelHyps' deflate
    rule), so none is left to read. *)
Ltac rallin :=
  match goal with |- zlen (in_avail ?X) = 0 =>
    autorewrite with gzu;
    match goal with |- context [in_avail (in_advance ?n ?Y)] =>
      rewrite (zlen_in_avail_adv Y n);
      [ autorewrite with gzu;
        (* the deflate rule's all-input clause, whatever of its premises are already discharged *)
        first [ match goal with HA : ?k = zlen (in_avail _) |- _ => rarith end
              | match goal with HA : _ -> ?k = zlen ?i |- _ =>
                  let E := fresh "E" in assert (E : k = zlen i) by (apply HA; first [assumption | rarith]); rarith end
              | match goal with HA : _ -> _ -> ?k = zlen ?i |- _ =>
                  let E := fresh "E" in assert (E : k = zlen i) by (apply HA; first [assumption | rarith]); rarith end
              | match goal with HA : _ -> _ -> _ -> ?k = zlen ?i |- _ =>
                  let E := fresh "E" in assert (E : k = zlen i) by (apply HA; first [assumption | rarith]); rarith end ]
      | rarith
      | autorewrite with gzv; eapply soff_nonneg; eapply rg_wf; eassumption ]
    end
  end.
(** ... so with next_in past the start of [in], none is pending. *)
Ltac rzok :=
  match goal with Hp : 0 < in_off ?X |- s_ain (g_strm ?X) = 0 =>
    apply (zok_of_avail0 X);
    [ eapply rg_wf; eassumption
    | first [assumption | rspec_with rprem2; rhyp; rmp; assumption | rarith]
    | exact Hp ]
  end.
Ltac rleaf_ext ::= first [rallin | rzok | rzokg | rzexp | rnu | rins].

(* ------------------------------------------------------------------------- *)
(* gz_write after the pending seek                                           *)
(* ------------------------------------------------------------------------- *)

(** gz_write's part after the pending seek as its own function ([gz_write_tail] unfolds gz_write into it by
    computation), so that its proof starts from the state the seek left, without gz_init's and the seek's facts. *)
Section WTail.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable gfuel : nat.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).

Definition gzw_tail (g1 : G) (buf : list Z) (len : Z) : M (G * Z)%type :=
  if len <? g_size g1 then
    '(g2, fl) <- gz_wbuf_loop ops gfuel gfuel g1 buf len ;;
    ret (g2, match fl with
             | None => len
             | Some lft => if negb (g_again g2 =? 0) then len - lft else 0
             end)
  else
    '(g2, r2) <- (if negb (s_ain (g_strm g1) =? 0) then gz_comp ops gfuel g1 Z_NO_FLUSH else ret (g1, 0)) ;;
    if r2 =? -1 then ret (g2, 0)
    else
      '(g3, fl) <- gz_wdir_loop ops gfuel gfuel (set_src (SrcUser buf 0) g2) len ;;
      match fl with
      | None => ret (set_src (SrcIn 0) g3, len)
      | Some lft => ret (g3, if negb (g_again g3 =? 0) then len - lft else 0)
      end.

(** gz_comp after gz_init, likewise. *)
Definition gzc_tail (g0 : G) (flush : Z) : M (G * Z)%type :=
  if negb (g_direct g0 =? 0) then gz_direct_loop ops gfuel g0
  else
    '(g1, stop) <-
      (if negb (g_reset g0 =? 0) then
         if (s_ain (g_strm g0) =? 0) && (flush =? Z_NO_FLUSH) then ret (g0, true)
         else
           match s_z (g_strm g0) with
           | ZDef d => ret (set_reset 0 (set_z (ZDef (gd_reset ops d)) g0), false)
           | _ => gunr ops
           end
       else ret (g0, false)) ;;
    if stop then ret (g1, 0)
    else
      '(g2, r2) <- gz_dloop ops gfuel gfuel g1 flush Z_OK ;;
      if r2 =? -1 then ret (g2, -1)
      else ret (if flush =? Z_FINISH then set_reset 1 g2 else g2, 0).

Lemma gz_comp_tail : forall g flush, gz_comp ops gfuel g flush =
  '(g0, r0) <- (if g_size g =? 0 then gz_init ops g else ret (g, 0)) ;;
  if r0 =? -1 then ret (g0, -1) else gzc_tail g0 flush.
Proof. reflexivity. Qed.

Lemma gz_write_tail : forall g buf len, gz_write ops gfuel g buf len =
  if len =? 0 then ret (g, 0)
  else
    '(g0, r0) <- (if g_size g =? 0 then gz_init ops g else ret (g, 0)) ;;
    if r0 =? -1 then ret (g0, 0)
    else
      '(g1, r1) <- gz_seek_pending ops gfuel g0 ;;
      if r1 =? -1 then ret (g1, 0)
      else gzw_tail g1 buf len.
Proof. reflexivity. Qed.

End WTail.

Arguments gzw_tail : simpl never.
Arguments gzc_tail : simpl never.

(* ------------------------------------------------------------------------- *)
(* gz_init, gz_comp                                                          *)
(* ------------------------------------------------------------------------- *)

(** The walk's arithmetic side goals (lengths, sizes, counters, offsets) are linear facts about the fields; the
    walk's boolean tests are in the context both as boolean equations and as propositions.  The helpers below
    clear the implications, the disjunctions and the negations, or the boolean equations, for the arithmetic. *)
Local Ltac wclear_split :=
  repeat match goal with
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => clear H end end
  | H : _ \/ _ |- _ => clear H
  | H : ~ _ |- _ => clear H
  end.
Local Ltac wclear_bool := repeat match goal with H : @eq bool _ _ |- _ => clear H end.
Local Ltac wclear_impl :=
  repeat match goal with
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => clear H end end
  end.
Local Ltac rarith_pre :=
  rgzu_hyps; try (progress autorewrite with gzu); unfold UINT_MAX, INT_MAX, GZ_MAXPUT, GZ_READ, GZ_WRITE, GZ_NONE in *;
  rewrite ?MRelO.zlen_app, ?zlen_one in *; rwf; rbounds; simpl in *; rmul2; gsimp; try rsync; rpow;
  rewrite ?MRelO.zlen_app, ?zlen_one, ?zlen_cons, ?zlen_nil in *;
  unfold Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK, Z_OK, Z_STREAM_END,
    Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR in *;
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end.
(** The arithmetic of an [ins _] leaf: without the implications and the boolean equations, then with the
    disjunctions and negations kept, then without the boolean equations only, then whole. *)
Local Ltac wlia_k1 := wclear_split; wclear_bool; lia.
Local Ltac wlia_k2 := wclear_impl; wclear_bool; lia.
Local Ltac wlia_k3 := wclear_bool; lia.
Local Ltac wlia_p := wclear_split; wclear_bool; lia. (** ... after specializing the implications whose premise that arithmetic shows: *) Local Ltac wlia_k2s := rspec_with wlia_p; wclear_split; wclear_bool; lia. Local Ltac wlia_ins := first [ wlia_k1 | wlia_k2 | wlia_k2s | wlia_k3 | lia ].
(** The equations of gzv rewrite [in_user], [ssig] and [soff] of a state a setter or [in_advance] built, and those of
    gzu [in_avail], [in_off] and [in_end] of such a state; a hypothesis with no such term is not changed by them, so
    the hypotheses with one are rewritten, then the goal (the form of [rgzu_hyps]). *)
Local Ltac rgzv_hyps :=
  repeat match goal with
  | H : context [in_user (_ _ _)] |- _ => progress autorewrite with gzv in H
  | H : context [ssig (_ _ _)] |- _ => progress autorewrite with gzv in H
  | H : context [soff (_ _ _)] |- _ => progress autorewrite with gzv in H
  end.
Local Ltac rgzv_all := rgzv_hyps; try (progress autorewrite with gzv).
Local Ltac rgzuv_hyps :=
  repeat match goal with
  | H : context [in_avail (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [in_off (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [in_end (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [in_user (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [ssig (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  | H : context [soff (_ _ _)] |- _ => progress autorewrite with gzu gzv in H
  end.
(** [rprem], [rprem2], [rnu] and [rins] with that rewriting; each closes its goal or fails. *)
Local Ltac rprem_r := first [ assumption | reflexivity
                            | unfold Z_OK, Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_STREAM_ERROR, Z_ERRNO, Z_MEM_ERROR, Z_BUF_ERROR,
                                Z_DATA_ERROR in *; lia
                            | lazymatch goal with |- context [in_user _] => intros; rgzv_all; congruence end ].
Local Ltac rprem2_r := first [ rprem_r
                             | lazymatch goal with
                               | |- 0 < in_off _ => fail
                               | |- _ = -1 => fail
                               | |- _ = true => fail
                               | |- _ = false => fail
                               | |- in_user _ = true -> _ => fail
                               | _ => rarith
                               end ].
Local Ltac rnu_r :=
  match goal with |- in_user _ = false =>
    rnu_prep; rtests; rspec_with rprem2_r; rhyp; rmp;
    first [assumption | (rgzv_all; congruence)]
  end.
Local Ltac rins_r :=
  match goal with |- ins _ =>
    rnu_prep; rtests; rspec_with rprem2_r; rhyp; rmp;
    first [ assumption
          | rins_prep; unfold ins in *; rgzv_all; unfold ssig, soff, ubuf in *;
            repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end;
            repeat match goal with H : _ |- _ => progress gsimp_in H end;
            gsimp; rarith ]
  end.
(** A write handle's [in_user _ = false] and [ins _] leaves: they follow from the stream equalities and the facts
    already in the context, mostly without specializing every implication of the context first; then with the
    implications whose premise is a hypothesis, an equation or a stream fact; the full rules run when that is not
    enough. *)
Local Ltac rnu_fast :=
  match goal with |- in_user _ = false =>
    rnu_prep; rtests; rhyp; rmp;
    first [assumption | (rgzv_all; congruence)]
  end.
Local Ltac rprem_c := first [ assumption | reflexivity
                            | lazymatch goal with |- context [in_user _] => intros; rgzv_all; congruence end ].
Local Ltac rnu_c :=
  match goal with |- in_user _ = false =>
    rnu_prep; rtests; rspec_with rprem_c; rhyp; rmp;
    first [assumption | (rgzv_all; congruence)]
  end.
Local Ltac rins_fast :=
  match goal with |- ins _ =>
    rnu_prep; rtests; rhyp; rmp;
    first [ assumption
          | rins_prep; unfold ins in *; rgzv_all; unfold ssig, soff, ubuf in *;
            repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end;
            repeat match goal with H : _ |- _ => progress gsimp_in H end;
            gsimp; rarith_pre; wlia_ins ]
  end.
(** next_in in [in] at a state with input pending: from the context's facts as they stand, then with the
    implications whose premise is a hypothesis, an equation or a stream fact, then as before. *)
Local Ltac rnot_user_fast :=
  match goal with |- in_user ?g = false =>
    let E := fresh "E" in destruct (in_user g) eqn:E; [exfalso | reflexivity];
    rtests; rhyp; rmp; rarith
  end.
Local Ltac rnot_user_c :=
  match goal with |- in_user ?g = false =>
    let E := fresh "E" in destruct (in_user g) eqn:E; [exfalso | reflexivity];
    rtests; rspec_with rprem_c; rhyp; rmp; rarith
  end.
Local Ltac rnot_user_full :=
  match goal with |- in_user ?g = false =>
    let E := fresh "E" in destruct (in_user g) eqn:E; [exfalso | reflexivity];
    rtests; rspec_with rprem2; rhyp; rmp; rarith
  end.
(** A premise: as [rprem2], with the arithmetic run on the context without implications, disjunctions, negations and boolean equations. *) Local Ltac rprem_s := first [ rprem_c | lazymatch goal with | |- 0 < in_off _ => fail | |- _ = -1 => fail | |- _ = true => fail | |- _ = false => fail | |- in_user _ = true -> _ => fail | _ => wlia_p end ]. Local Ltac rins_s := match goal with |- ins _ => rnu_prep; rtests; rspec_with rprem_s; rhyp; rmp; first [ assumption | rins_prep; unfold ins in *; rgzv_all; unfold ssig, soff, ubuf in *; repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end; repeat match goal with H : _ |- _ => progress gsimp_in H end; gsimp; rarith_pre; wlia_ins ] end. Local Ltac rnot_user ::= first [ rnot_user_fast | rnot_user_c | rnot_user_full ].
Local Ltac rgW_ext ::= first [ ragree_put | rlen_put | ruser_long | rnone0 | rnu_fast | rnu_c | rnu_r | rnu | rins_fast | rins_s | rins_r | rins
                             | (progress gsimp; rarith) ].
Local Ltac rfin_with_e rgt :=
  cbn [fst snd]; first [ exact I | assumption | reflexivity
        | match goal with
          | |- Ro _ _ _ => unfold Ro; cbn [fst snd]; rfin_with_e rgt
          | |- Rgz _ _ _ => unfold Rgz; cbn [fst snd]; rfin_with_e rgt
          | |- Rprod _ _ _ _ => unfold Rprod; cbn [fst snd]; rfin_with_e rgt
          | |- Ropt _ _ _ => unfold Ropt; cbn [fst snd]; rfin_with_e rgt
          | |- MRel.RGo _ _ _ _ => unfold MRel.RGo; cbn [fst snd]; rfin_with_e rgt
          | |- _ /\ _ => split; rfin_with_e rgt
          | |- _ \/ _ =>
              first [ right; assumption | left; assumption | left; rfin_with_e rgt | right; rfin_with_e rgt
                    | match goal with H : _ \/ _ |- _ => destruct H as [H|H]; rfin_with_e rgt end
                    (* a result code the walker left open: its two cases *)
                    | match goal with H : ?r = -1 -> _ |- _ =>
                        lazymatch goal with
                        | _ : r = -1 |- _ => fail | _ : r <> -1 |- _ => fail
                        | _ => destruct (Z.eq_dec r (-1)); rmp; rfin_with_e rgt
                        end
                      end ]
          | |- _ -> _ => let Hi := fresh "Hi" in intro Hi; try (progress autorewrite with gzv in Hi); rmp; rfin_with_e rgt
          | |- MRel.RG _ _ _ _ => rgt
          | |- wkeep _ _ => unfold wkeep; rfin_with_e rgt
          | |- in_end _ = in_end _ =>
              first [ req | apply in_end_strm; req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply in_end_strm in H; autorewrite with gzu in H end;
                      radv; rgzu_hyps; try (progress autorewrite with gzu); req ]
          | |- in_user _ = in_user _ =>
              first [ req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply in_user_strm in H; autorewrite with gzu gzv in H end;
                      rgzuv_hyps; try (progress autorewrite with gzu gzv); req ]
          | |- ssig _ = ssig _ =>
              first [ req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply ssig_strm in H; autorewrite with gzu gzv in H end;
                      rgzuv_hyps; try (progress autorewrite with gzu gzv); req ]
          | |- in_user _ = false =>
              first [req | rnu_fast | rnu_c | rnu_r | rnu | rarith | radv; req | exfalso; rarith | rleaf2 | rleaf_ext]
          | |- ins _ => first [req | rins_fast | rins_s | rins_r | rins | rarith | radv; req | exfalso; rarith | rleaf2 | rleaf_ext]
          | |- _ => first [req | rarith | radv; req | exfalso; rarith | rleaf2 | rleaf_ext]
          end ].
(** The finisher of MRelW1 with [rfin_with_e]. *)
Local Ltac rfinW_e := rtests; rmp; rfin_with_e ltac:(idtac; rgW).
(** The walk's arithmetic side goals by the graded contexts of an [ins _] leaf: without the implications, disjunctions,
    negations and boolean equations; without the implications and boolean equations; with the implications whose
    premise that arithmetic shows specialized; without the boolean equations; then the whole context. *)
Local Ltac rarith ::= rarith_pre; wlia_ins.
Section Write.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Variable gfuel : nat.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** next_in points into a caller's buffer only with no input pending (true between API calls: gz_write's large
    writes end with deflate having used all of it).  Small writes need it: they append at next_in + avail_in. *)
Local Notation UOK g := (in_user g = true -> s_ain (g_strm g) = 0).
(** ... and input pending in [in] starts at its start (gzprintf compresses [in]'s first [size] bytes and moves the
    rest down from [in + size]).  A gz_comp short of Z_FINISH leaves no input pending, so the next write resets
    next_in to [in]; only a failed one leaves next_in past the start with input after it. *)
Local Notation ZOK g := (zok g).

(** The calls rules so far, with their side goals. *)
Local Ltac rcW0 :=
  let H := rh_of in
  first [ apply (rh_free _ _ _ _ _ H) | apply (rh_i_init2 _ _ _ _ _ H)
        | eapply (W_malloc H); rsideW | eapply (W_fresh H); rsideW | eapply (W_write H); rsideW
        | eapply (W_lseek H); rsideW | eapply (W_close H); rsideW | eapply (W_d_init2 H); rsideW
        | apply (rh_d_end _ _ _ _ _ H); assumption | apply (rh_i_end _ _ _ _ _ H); assumption
        | eapply (R_c_write H); rsideW | eapply (R_c_read H); rsideW | eapply (R_c_lseek H); rsideW
        | eapply (R_c_close H); rsideW | eapply (R_c_open H); rsideW
        | match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rsideW | rsideW | rsideW | exact Hn]
          end
        | eapply (R_gz_error_f H); rsideW | eapply (R_gz_reset H); rsideW ].

Local Ltac rlong :=
  unfold in_short; gsimp;
  match goal with |- context [s_src (g_strm ?g)] => change (in_short g = false) end;
  first [eapply in_short_rg1; eassumption | eapply in_short_rg2; eassumption].
Local Ltac rin_read :=
  match goal with
  | |- _ (in_read ?o1 ?a ?k1) (in_read ?o2 ?b ?k2) =>
      rewrite (in_read_long o1 _ a k1) by rlong; rewrite (in_read_long o2 _ b k2) by rlong
  end.
Ltac rwalk_norm ::= rin_read.

(** gz_init: on success something is allocated; a failure leaves the handle in error; where next_in points and
    avail_in are kept. *)
Lemma R_gz_init : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_size g1 = 0 -> 0 < g_want g1 < 2 ^ 30 ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ (snd r1 <> -1 -> 0 < g_size (fst r1))
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK)
                   /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
                   /\ (snd r1 <> -1 -> ZOK g1 -> ZOK (fst r1))
                   /\ (snd r1 <> -1 -> ain0 g1 -> ain0 (fst r1))
                   /\ in_user (fst r1) = in_user g1 /\ (ins g1 -> ins (fst r1)))
     (gz_init ops1 g1) (gz_init ops2 g2).
Proof.
  intros g1 g2 H Es Ew. unfold gz_init. rwalk rcW0 nrm_W; try rfinW_e; rdone.
Qed.

(** The write-out loop: the bytes below next_out, from x.next; the mode is kept; the input too. *)
Lemma R_gz_wloop : forall n (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 <> GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ wkeep g1 (fst r1) /\ g_in (fst r2) = g_in g2
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK)
                   /\ (snd r1 <> -1 -> s_ain (g_strm (fst r1)) = s_ain (g_strm g1)))
     (gz_wloop ops1 n g1) (gz_wloop ops2 n g2).
Proof.
  induction n as [|n IH]; intros g1 g2 H Hm; cbn [gz_wloop].
  - runr.
  - rwalk ltac:(first [rcW0 | eapply IH; rsideW]) nrm_W; try rfinW_e; rdone.
Qed.

(** The direct write loop: the pending input itself, all of it; the mode is kept. *)
Lemma R_gz_direct_loop : forall n (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 <> GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ wkeep g1 (fst r1) /\ g_in (fst r2) = g_in g2
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK) /\ (snd r1 <> -1 -> s_ain (g_strm (fst r1)) = 0))
     (gz_direct_loop ops1 n g1) (gz_direct_loop ops2 n g2).
Proof.
  induction n as [|n IH]; intros g1 g2 H Hm; cbn [gz_direct_loop].
  - runr.
  - rwalk ltac:(first [rcW0 | eapply IH; rsideW]) nrm_W; try rfinW_e; rdone.
Qed.

(** The deflate loop: write out a full [out] (or flush), deflate the pending input into the rest.  Short of
    Z_FINISH it ends with no input left to read (deflate uses all of it once the output has room), and with none
    pending it leaves none. *)
Lemma R_gz_dloop : forall n (g1 : G1) (g2 : G2) flush prev, RG g1 g2 -> g_mode g1 <> GZ_READ ->
  0 <= flush <= Z_BLOCK ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ wkeep g1 (fst r1) /\ g_in (fst r2) = g_in g2
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK)
                   /\ (snd r1 <> -1 -> flush <> Z_FINISH -> zlen (in_avail (fst r1)) = 0)
                   /\ (snd r1 <> -1 -> s_ain (g_strm g1) = 0 -> s_ain (g_strm (fst r1)) = 0))
     (gz_dloop ops1 gfuel n g1 flush prev) (gz_dloop ops2 gfuel n g2 flush prev).
Proof.
  induction n as [|n IH]; intros g1 g2 flush prev H Hm Hf; cbn [gz_dloop].
  - runr.
  - rwalk ltac:(first [rcW0 | eapply R_gz_wloop; rsideW | eapply IH; rsideW]) nrm_W.
    (* the leaves so far; the deflate call's goals are walked on after rdefl *)
    all: try (lazymatch goal with |- context [gd_deflate] => fail | _ => rfinW_e end).
    3: try rdefl.
    2: try rdefl.
    1: try rdefl.
    3: rwalk ltac:(first [rcW0 | eapply R_gz_wloop; rsideW | eapply IH; rsideW]) nrm_W.
    2: rwalk ltac:(first [rcW0 | eapply R_gz_wloop; rsideW | eapply IH; rsideW]) nrm_W.
    1: rwalk ltac:(first [rcW0 | eapply R_gz_wloop; rsideW | eapply IH; rsideW]) nrm_W.
    9: try rfinW_e.
    8: try rfinW_e.
    7: try rfinW_e.
    6: try rfinW_e.
    5: try rfinW_e.
    4: try rfinW_e.
    3: try rfinW_e.
    2: try rfinW_e.
    1: try rfinW_e.
    all: rdone.
Qed.

(** gz_comp: allocate when nothing is (size 0), then write directly or compress.  With something allocated, the
    input stream's end and [in] are kept (gzvprintf's memmove and gz_zero's reused zeros read them after).  Short
    of Z_FINISH, nothing is left to read; with none pending before, none is after. *)
Local Notation Rcomp g1 g2 flush := (fun (r1 : G1 * Z) (r2 : G2 * Z) =>
  Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1
  /\ (g_size g1 <> 0 -> wkeep g1 (fst r1) /\ g_in (fst r2) = g_in g2)
  /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK)
  /\ (snd r1 <> -1 -> flush <> Z_FINISH -> zlen (in_avail (fst r1)) = 0)
  /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
  /\ (snd r1 <> -1 -> flush <> Z_FINISH -> ZOK (fst r1))
  /\ (snd r1 <> -1 -> ain0 g1 -> ain0 (fst r1))
  /\ in_user (fst r1) = in_user g1 /\ (ins g1 -> ins (fst r1))).

(** After gz_init: write directly, or (a pending reset first) compress. *)
Lemma R_gzc_tail : forall (g1 : G1) (g2 : G2) flush, RG g1 g2 -> g_mode g1 <> GZ_READ -> 0 <= flush <= Z_BLOCK ->
  RM (Rcomp g1 g2 flush) (gzc_tail ops1 gfuel g1 flush) (gzc_tail ops2 gfuel g2 flush).
Proof.
  intros g1 g2 flush H Hm Hf. unfold gzc_tail.
  rwalk ltac:(first [rcW0 | eapply R_gz_direct_loop; rsideW | eapply R_gz_dloop; rsideW]) nrm_W.
  8: try rfinW_e.
  7: try rfinW_e.
  6: try rfinW_e.
  5: try rfinW_e.
  4: try rfinW_e.
  3: try rfinW_e.
  2: try rfinW_e.
  1: try rfinW_e.
  all: rdone.
Qed.

Lemma R_gz_comp : forall (g1 : G1) (g2 : G2) flush, RG g1 g2 -> g_mode g1 <> GZ_READ -> 0 <= flush <= Z_BLOCK ->
  0 < g_want g1 < 2 ^ 30 -> RM (Rcomp g1 g2 flush) (gz_comp ops1 gfuel g1 flush) (gz_comp ops2 gfuel g2 flush).
Proof.
  intros g1 g2 flush H Hm Hf Hw. rewrite (gz_comp_tail ops1), (gz_comp_tail ops2).
  rwalk ltac:(first [rcW0 | eapply R_gz_init; rsideW | eapply R_gzc_tail; rsideW]) nrm_W.
  3: try rfinW_e.
  2: try rfinW_e.
  1: try rfinW_e.
  all: rdone.
Qed.

(** gz_comp at Z_NO_FLUSH (the writers' compressions): [Rcomp] with its [flush <> Z_FINISH] premises dropped, so that
    the walker's modus ponens reaches its facts. *)
Local Notation Rcompnf g1 g2 := (fun (r1 : G1 * Z) (r2 : G2 * Z) =>
  Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1
  /\ (g_size g1 <> 0 -> wkeep g1 (fst r1) /\ g_in (fst r2) = g_in g2)
  /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK)
  /\ (snd r1 <> -1 -> zlen (in_avail (fst r1)) = 0)
  /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
  /\ (snd r1 <> -1 -> ZOK (fst r1))
  /\ (snd r1 <> -1 -> ain0 g1 -> ain0 (fst r1))
  /\ in_user (fst r1) = in_user g1 /\ (ins g1 -> ins (fst r1))).

Lemma R_gz_comp_nf : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 <> GZ_READ -> 0 < g_want g1 < 2 ^ 30 ->
  RM (Rcompnf g1 g2) (gz_comp ops1 gfuel g1 Z_NO_FLUSH) (gz_comp ops2 gfuel g2 Z_NO_FLUSH).
Proof.
  intros g1 g2 H Hm Hw. eapply (rh_mono _ _ _ _ _ RH).
  - apply R_gz_comp; [exact H | exact Hm | unfold Z_NO_FLUSH, Z_BLOCK; lia | exact Hw].
  - intros r1 r2 (A & B & C & D & E & F & G & I & J & K).
    assert (N : Z_NO_FLUSH <> Z_FINISH) by (unfold Z_NO_FLUSH, Z_FINISH; lia).
    exact (conj A (conj B (conj C (conj D (conj (fun Hr => E Hr N) (conj F (conj (fun Hr => G Hr N) (conj I (conj J K))))))))).
Qed.

End Write.
