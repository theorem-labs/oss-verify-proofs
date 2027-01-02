(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueMem — G5: whole-file mode (stream_mem, oneshot) from DH and IH (          ,           ).

    1. The deflate-only run of stream_mem's steps ([dcont]) is total and writes one J1 frame [enc] of the data
       ([dcont_total], from DH_INIT / DH_STEP).
    2. The real run interleaves inflate: each step is RtGlueDefl's [dloop_sim] with RtGlueFeed's [FEED_ok] (STOPPABLE
       := False: nothing reads a file), then the drain after a marker ([drain_loop]); the run ends in Z_STREAM_END
       with every count agreeing ([stream_mem_ok]). *)

From Stdlib Require Import ZArith List Lia Bool Arith Wf_nat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.J1FrameE1
  Core.ZL2.RtLoop Core.ZL2.RtGlueIface Core.ZL2.RtGlueFuel Core.ZL2.RtGlueDefl Core.ZL2.RtGlueIrun Core.ZL2.RtGlueJ1
  Core.ZL2.RtGlueFeed Core.ZL2.RtGluePlan Core.ZL2.RtGlueSettings.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. dstep_only: its exit, and more fuel *)

Lemma dstep_only_mono : forall zo n m s din fl room st, (n <= m)%nat ->
  rle (dstep_only zo n s din fl room st) (dstep_only zo m s din fl room st).
Proof.
  intros zo. induction n as [|n IH]; intros m s din fl room st Hle; [apply rle_nofuel|].
  destruct m as [|m]; [lia|]. cbn [dstep_only]. rle_go. apply IH; lia.
Qed.

Lemma dstep_only_more : forall zo n m s din fl room st res, (n <= m)%nat ->
  dstep_only zo n s din fl room st = ROk res -> dstep_only zo m s din fl room st = ROk res.
Proof.
  intros zo n m s din fl room st res Hle H. destruct (dstep_only_mono zo n m s din fl room st Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma dstep_only_exit : forall zo n s din fl room st x s' o,
  dstep_only zo n s din fl room st = ROk (x, s', o) -> (fl = RZ_FINISH -> x = DXEnd) /\ (fl <> RZ_FINISH -> x = DXBreak).
Proof.
  intros zo. induction n as [|n IH]; intros s din fl room st x s' o H; cbn [dstep_only] in H; [discriminate|].
  destruct (d_call zo s din room fl) as [[[ret s1] used] made].
  unfold chk in H.
  destruct ((ret =? RZ_OK) || (ret =? RZ_BUF_ERROR) || (ret =? (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK)))
    eqn:Ek; cbn [rbind] in H; [|discriminate].
  destruct (ret =? RZ_STREAM_END) eqn:Ee.
  - inversion H; subst. split; [reflexivity|]. intros Hf. exfalso.
    apply Z.eqb_eq in Ee. subst ret. destruct (Z.eqb_spec fl RZ_FINISH) as [E|E]; [contradiction|].
    cbn in Ek. discriminate.
  - destruct (negb (fl =? RZ_FINISH) && is_nil (skipn (Z.to_nat used) din) && negb (rlen made =? room)) eqn:Eb.
    + inversion H; subst. split; [|reflexivity]. intros Hf. subst fl. cbn in Eb. discriminate.
    + destruct (RT_STALL_MAX <? _); [discriminate|].
      destruct (dstep_only zo n s1 _ fl room _) as [[[x2 s2] more]| |] eqn:Er; cbn [rbind] in H; try discriminate.
      inversion H; subst. exact (IH _ _ _ _ _ _ _ _ Er).
Qed.

Section MemRun.
Variables (zo : zops) (pl : rt_plan) (fs : rt_fs) (D : list Z).
Variable dh_reach : DH_REACH zo.
Hypotheses (HDI : DH_INIT zo dh_reach) (HDS : DH_STEP zo dh_reach) (HDC : DH_CNT zo dh_reach).
Hypothesis Hplan : plan_ok pl.
Hypothesis Hset : harness_set (p_set pl).
Hypothesis HD : bytes D.
Hypothesis HDl : rlen D < 2 ^ 63.

Definition stg := p_set pl.
Definition ff := j1f_of (s_format stg).
Definition ww := s_window stg.

(** stream_mem's while loop, deflate only *)
Fixpoint dmem (fuel : nat) (s : DS zo) (off : Z) (dk : nat) (fin : bool) (out : list Z)
    : rres (DS zo * list Z * nat * bool) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      if off <? rlen D then
        let stp := dstep pl dk in
        let piece := Z.min (rlen D - off) (st_in stp) in
        let fl := if p_finlast pl && (off + piece =? rlen D) then RZ_FINISH else st_flush stp in
        rbind (dstep_only zo fuel' s (firstn (Z.to_nat piece) (skipn (Z.to_nat off) D)) fl (droom fl (st_out stp)) 0)
          (fun '(_, s', o) => dmem fuel' s' (off + piece) (S dk) (fin || (fl =? RZ_FINISH)) (out ++ o))
      else ROk (s, out, dk, fin)
  end.

Definition dfinal (fuel : nat) (s : DS zo) (dk : nat) (fin : bool) (out : list Z) : rres (list Z) :=
  if fin then ROk out
  else rbind (dstep_only zo fuel s [] RZ_FINISH (droom RZ_FINISH (st_out (dstep pl dk))) 0)
         (fun '(_, _, o) => ROk (out ++ o)).

Definition dcont (fuel : nat) (s : DS zo) (off : Z) (dk : nat) (fin : bool) (out : list Z) : rres (list Z) :=
  rbind (dmem fuel s off dk fin out) (fun '(s', out', dk', fin') => dfinal fuel s' dk' fin' out').

Lemma dmem_mono : forall n m s off dk fin out, (n <= m)%nat -> rle (dmem n s off dk fin out) (dmem m s off dk fin out).
Proof.
  induction n as [|n IH]; intros m s off dk fin out Hle; [apply rle_nofuel|].
  destruct m as [|m]; [lia|]. cbn [dmem]. rle_go; first [apply dstep_only_mono; lia | apply IH; lia].
Qed.

Lemma dcont_mono : forall n m s off dk fin out, (n <= m)%nat -> rle (dcont n s off dk fin out) (dcont m s off dk fin out).
Proof.
  intros n m s off dk fin out Hle. unfold dcont, dfinal.
  rle_go; first [apply dmem_mono; lia | apply dstep_only_mono; lia].
Qed.

Lemma dcont_more : forall n m s off dk fin out enc, (n <= m)%nat ->
  dcont n s off dk fin out = ROk enc -> dcont m s off dk fin out = ROk enc.
Proof.
  intros n m s off dk fin out enc Hle H. destruct (dcont_mono n m s off dk fin out Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma dmem_more : forall n m s off dk fin out res, (n <= m)%nat ->
  dmem n s off dk fin out = ROk res -> dmem m s off dk fin out = ROk res.
Proof.
  intros n m s off dk fin out res Hle H. destruct (dmem_mono n m s off dk fin out Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma dfinal_more : forall n m s dk fin out enc, (n <= m)%nat ->
  dfinal n s dk fin out = ROk enc -> dfinal m s dk fin out = ROk enc.
Proof.
  intros n m s dk fin out enc Hle H. unfold dfinal in *. destruct fin; [exact H|].
  destruct (dstep_only zo n s [] RZ_FINISH (droom RZ_FINISH (st_out (dstep pl dk))) 0) as [[[x s'] o]| |] eqn:E;
    cbn [rbind] in H; try discriminate.
  rewrite (dstep_only_more zo n m _ _ _ _ _ _ Hle E). exact H.
Qed.

Lemma firstn_add_skipn : forall (l : list Z) a b, firstn a l ++ firstn b (skipn a l) = firstn (a + b) l.
Proof.
  induction l as [|x l IH]; intros a b.
  - destruct a, b; reflexivity.
  - destruct a as [|a]; [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.

Lemma dfls_not_finish : forall fl, In fl dfls -> fl <> RZ_FINISH.
Proof. intros fl H. unfold dfls in H. cbn in H. unfold RZ_FINISH. intros ->. intuition discriminate. Qed.

(** The deflate-only run from any reachable step boundary ends, in one J1 frame of all of D. *)
Lemma dcont_total : forall gap s off dk out,
  (Z.to_nat (rlen D - off) <= gap)%nat -> 0 <= off <= rlen D ->
  dh_reach stg s (firstn (Z.to_nat off) D) out ->
  exists F enc, dcont F s off dk false out = ROk enc /\ J1Frame ff ww enc D /\ exists rest, enc = out ++ rest.
Proof using zo pl D dh_reach HDS Hplan Hset HD.
  induction gap as [gap IH] using lt_wf_ind.
  intros s off dk out Hg Hoff Hr.
  destruct Hplan as [Hpd _].
  destruct (Z.ltb_spec off (rlen D)) as [Hlt|Hge].
  - set (stp := dstep pl dk). set (piece := Z.min (rlen D - off) (st_in stp)).
    set (fl := if p_finlast pl && (off + piece =? rlen D) then RZ_FINISH else st_flush stp).
    set (p := firstn (Z.to_nat piece) (skipn (Z.to_nat off) D)).
    destruct (Hpd dk) as (Hin & Hout & Hfl). fold stp in Hin, Hout, Hfl.
    assert (Hpiece : 1 <= piece <= RT_PIECE_MAX) by (unfold piece; lia).
    assert (Hpiece2 : piece <= rlen D - off) by (unfold piece; lia).
    assert (Hlenp : rlen p = piece)
      by (unfold p; unfold rlen at 1; rewrite length_firstn, length_skipn; unfold rlen in Hlt, Hpiece2; lia).
    assert (Hbp : bytes p) by (apply bytes_firstn, bytes_skipn, HD).
    assert (Hfed : firstn (Z.to_nat off) D ++ p = firstn (Z.to_nat (off + piece)) D)
      by (unfold p; rewrite firstn_add_skipn; f_equal; lia).
    assert (Hhs : harness_dstep p (st_out stp) fl).
    { split; [exact Hbp|]. split; [exact Hout|]. unfold fl.
      destruct (p_finlast pl && (off + piece =? rlen D)); [right; split; [reflexivity | lia]|].
      left. split; [exact Hfl | lia]. }
    destruct (HDS stg s _ out p (st_out stp) fl Hset Hr Hhs) as [n0 [x [s' [o (Hd & Hbr & Hend)]]]].
    destruct (dstep_only_exit _ _ _ _ _ _ _ _ _ _ Hd) as [HxF HxB].
    destruct (Z.eq_dec fl RZ_FINISH) as [EF|NF].
    + (* the finish step carries the last piece *)
      assert (Hlast : off + piece = rlen D).
      { unfold fl in EF. destruct (p_finlast pl && (off + piece =? rlen D)) eqn:Eb.
        - apply andb_true_iff in Eb as [_ Eb]. apply Z.eqb_eq in Eb. exact Eb.
        - exfalso. exact (dfls_not_finish _ Hfl EF). }
      specialize (HxF EF). subst x.
      destruct (Hend eq_refl) as (Hfr & _ & _ & _).
      rewrite Hfed, Hlast in Hfr. rewrite firstn_all2 in Hfr by (unfold rlen in *; lia).
      exists (S (S n0)), (out ++ o). split; [|split; [exact Hfr | exists o; reflexivity]].
      unfold dcont. cbn [dmem].
      destruct (Z.ltb_spec off (rlen D)); [|lia]. fold stp piece fl p.
      rewrite (dstep_only_more zo n0 (S n0) _ _ _ _ _ _ ltac:(lia) Hd). cbn [rbind dmem].
      destruct (Z.ltb_spec (off + piece) (rlen D)); [lia|]. cbn [rbind].
      unfold dfinal. rewrite EF, Z.eqb_refl. reflexivity.
    + (* a break *)
      specialize (HxB NF). subst x.
      destruct (Hbr eq_refl) as [Hr' _]. rewrite Hfed in Hr'.
      destruct (IH (Z.to_nat (rlen D - (off + piece))) ltac:(lia) s' (off + piece) (S dk) (out ++ o)
                  (le_n _) ltac:(lia) Hr') as [F' [enc [Hc [Hfr [rest Hrest]]]]].
      unfold dcont in Hc. destruct (dmem F' s' (off + piece) (S dk) false (out ++ o)) as [res| |] eqn:Em;
        cbn [rbind] in Hc; try discriminate.
      exists (S (Nat.max n0 F')), enc. split; [|split; [exact Hfr | exists (o ++ rest); rewrite Hrest, app_assoc; reflexivity]].
      unfold dcont. cbn [dmem].
      destruct (Z.ltb_spec off (rlen D)); [|lia]. fold stp piece fl p.
      rewrite (dstep_only_more zo n0 (Nat.max n0 F') _ _ _ _ _ _ ltac:(lia) Hd). cbn [rbind].
      assert (Ef : (false || (fl =? RZ_FINISH)) = false) by (apply Z.eqb_neq in NF; rewrite NF; reflexivity).
      rewrite Ef.
      rewrite (dmem_more F' (Nat.max n0 F') _ _ _ _ _ _ ltac:(lia) Em). cbn [rbind].
      destruct res as [[[s2 out2] dk2] fin2].
      exact (dfinal_more F' (S (Nat.max n0 F')) _ _ _ _ _ ltac:(lia) Hc).
  - (* all of D taken: the finish step with no input *)
    assert (Eoff : off = rlen D) by lia. subst off.
    rewrite firstn_all2 in Hr by (unfold rlen; lia).
    destruct (Hpd dk) as (_ & Hout & _).
    assert (Hhs : harness_dstep [] (st_out (dstep pl dk)) RZ_FINISH)
      by (split; [constructor|]; split; [exact Hout | right; split; [reflexivity | unfold rlen; cbn; lia]]).
    destruct (HDS stg s D out [] (st_out (dstep pl dk)) RZ_FINISH Hset Hr Hhs) as [n0 [x [s' [o (Hd & _ & Hend)]]]].
    destruct (dstep_only_exit _ _ _ _ _ _ _ _ _ _ Hd) as [HxF _]. rewrite (HxF eq_refl) in *.
    destruct (Hend eq_refl) as (Hfr & _ & _ & _). rewrite app_nil_r in Hfr.
    exists (S n0), (out ++ o). split; [|split; [exact Hfr | exists o; reflexivity]].
    unfold dcont. cbn [dmem]. destruct (Z.ltb_spec (rlen D) (rlen D)); [lia|]. cbn [rbind].
    unfold dfinal. rewrite (dstep_only_more zo n0 (S n0) _ _ _ _ _ _ ltac:(lia) Hd). reflexivity.
Qed.

(** r9 (          ,           ,           s2): with fewer than 2^32 data bytes and DH_LEN, the frame dcont writes
    is in enc64 (at most 2^64 - 6 bytes): dcont_total's run, with DH_LEN read at the finish step. *)
Hypothesis HD32 : rlen D < 2 ^ 32.
Hypothesis HDLEN : DH_LEN zo dh_reach.

Lemma rlen_firstn_le : forall (l : list Z) n, rlen (firstn n l) <= rlen l.
Proof. intros l n. unfold rlen. rewrite length_firstn. lia. Qed.

Lemma dcont_total64 : forall gap s off dk out,
  (Z.to_nat (rlen D - off) <= gap)%nat -> 0 <= off <= rlen D ->
  dh_reach stg s (firstn (Z.to_nat off) D) out ->
  exists F enc, dcont F s off dk false out = ROk enc /\ J1Frame ff ww enc D /\ (exists rest, enc = out ++ rest)
                /\ enc64 enc.
Proof.
  induction gap as [gap IH] using lt_wf_ind.
  intros s off dk out Hg Hoff Hr.
  destruct Hplan as [Hpd _].
  destruct (Z.ltb_spec off (rlen D)) as [Hlt|Hge].
  - set (stp := dstep pl dk). set (piece := Z.min (rlen D - off) (st_in stp)).
    set (fl := if p_finlast pl && (off + piece =? rlen D) then RZ_FINISH else st_flush stp).
    set (p := firstn (Z.to_nat piece) (skipn (Z.to_nat off) D)).
    destruct (Hpd dk) as (Hin & Hout & Hfl). fold stp in Hin, Hout, Hfl.
    assert (Hpiece : 1 <= piece <= RT_PIECE_MAX) by (unfold piece; lia).
    assert (Hpiece2 : piece <= rlen D - off) by (unfold piece; lia).
    assert (Hlenp : rlen p = piece)
      by (unfold p; unfold rlen at 1; rewrite length_firstn, length_skipn; unfold rlen in Hlt, Hpiece2; lia).
    assert (Hbp : bytes p) by (apply bytes_firstn, bytes_skipn, HD).
    assert (Hfed : firstn (Z.to_nat off) D ++ p = firstn (Z.to_nat (off + piece)) D)
      by (unfold p; rewrite firstn_add_skipn; f_equal; lia).
    assert (Hfed32 : rlen (firstn (Z.to_nat off) D ++ p) < 2 ^ 32)
      by (rewrite Hfed; pose proof (rlen_firstn_le D (Z.to_nat (off + piece))); lia).
    assert (Hhs : harness_dstep p (st_out stp) fl).
    { split; [exact Hbp|]. split; [exact Hout|]. unfold fl.
      destruct (p_finlast pl && (off + piece =? rlen D)); [right; split; [reflexivity | lia]|].
      left. split; [exact Hfl | lia]. }
    destruct (HDS stg s _ out p (st_out stp) fl Hset Hr Hhs) as [n0 [x [s' [o (Hd & Hbr & Hend)]]]].
    pose proof (HDLEN stg s _ out p (st_out stp) fl n0 x s' o Hset Hr Hhs Hfed32 Hd) as HE.
    destruct (dstep_only_exit _ _ _ _ _ _ _ _ _ _ Hd) as [HxF HxB].
    destruct (Z.eq_dec fl RZ_FINISH) as [EF|NF].
    + (* the finish step carries the last piece *)
      assert (Hlast : off + piece = rlen D).
      { unfold fl in EF. destruct (p_finlast pl && (off + piece =? rlen D)) eqn:Eb.
        - apply andb_true_iff in Eb as [_ Eb]. apply Z.eqb_eq in Eb. exact Eb.
        - exfalso. exact (dfls_not_finish _ Hfl EF). }
      specialize (HxF EF). subst x.
      destruct (Hend eq_refl) as (Hfr & _ & _ & _).
      rewrite Hfed, Hlast in Hfr. rewrite firstn_all2 in Hfr by (unfold rlen in *; lia).
      exists (S (S n0)), (out ++ o). split; [|split; [exact Hfr | split; [exists o; reflexivity | exact HE]]].
      unfold dcont. cbn [dmem].
      destruct (Z.ltb_spec off (rlen D)); [|lia]. fold stp piece fl p.
      rewrite (dstep_only_more zo n0 (S n0) _ _ _ _ _ _ ltac:(lia) Hd). cbn [rbind dmem].
      destruct (Z.ltb_spec (off + piece) (rlen D)); [lia|]. cbn [rbind].
      unfold dfinal. rewrite EF, Z.eqb_refl. reflexivity.
    + (* a break *)
      specialize (HxB NF). subst x.
      destruct (Hbr eq_refl) as [Hr' _]. rewrite Hfed in Hr'.
      destruct (IH (Z.to_nat (rlen D - (off + piece))) ltac:(lia) s' (off + piece) (S dk) (out ++ o)
                  (le_n _) ltac:(lia) Hr') as [F' [enc [Hc [Hfr [[rest Hrest] HE']]]]].
      unfold dcont in Hc. destruct (dmem F' s' (off + piece) (S dk) false (out ++ o)) as [res| |] eqn:Em;
        cbn [rbind] in Hc; try discriminate.
      exists (S (Nat.max n0 F')), enc.
      split; [|split; [exact Hfr | split; [exists (o ++ rest); rewrite Hrest, app_assoc; reflexivity | exact HE']]].
      unfold dcont. cbn [dmem].
      destruct (Z.ltb_spec off (rlen D)); [|lia]. fold stp piece fl p.
      rewrite (dstep_only_more zo n0 (Nat.max n0 F') _ _ _ _ _ _ ltac:(lia) Hd). cbn [rbind].
      assert (Ef : (false || (fl =? RZ_FINISH)) = false) by (apply Z.eqb_neq in NF; rewrite NF; reflexivity).
      rewrite Ef.
      rewrite (dmem_more F' (Nat.max n0 F') _ _ _ _ _ _ ltac:(lia) Em). cbn [rbind].
      destruct res as [[[s2 out2] dk2] fin2].
      exact (dfinal_more F' (S (Nat.max n0 F')) _ _ _ _ _ ltac:(lia) Hc).
  - (* all of D taken: the finish step with no input *)
    assert (Eoff : off = rlen D) by lia. subst off.
    rewrite firstn_all2 in Hr by (unfold rlen; lia).
    destruct (Hpd dk) as (_ & Hout & _).
    assert (Hhs : harness_dstep [] (st_out (dstep pl dk)) RZ_FINISH)
      by (split; [constructor|]; split; [exact Hout | right; split; [reflexivity | unfold rlen; cbn; lia]]).
    destruct (HDS stg s D out [] (st_out (dstep pl dk)) RZ_FINISH Hset Hr Hhs) as [n0 [x [s' [o (Hd & _ & Hend)]]]].
    pose proof (HDLEN stg s D out [] (st_out (dstep pl dk)) RZ_FINISH n0 x s' o Hset Hr Hhs
                  ltac:(rewrite app_nil_r; exact HD32) Hd) as HE.
    destruct (dstep_only_exit _ _ _ _ _ _ _ _ _ _ Hd) as [HxF _]. rewrite (HxF eq_refl) in *.
    destruct (Hend eq_refl) as (Hfr & _ & _ & _). rewrite app_nil_r in Hfr.
    exists (S n0), (out ++ o). split; [|split; [exact Hfr | split; [exists o; reflexivity | exact HE]]].
    unfold dcont. cbn [dmem]. destruct (Z.ltb_spec (rlen D) (rlen D)); [lia|]. cbn [rbind].
    unfold dfinal. rewrite (dstep_only_more zo n0 (S n0) _ _ _ _ _ _ ltac:(lia) Hd). reflexivity.
Qed.

End MemRun.
