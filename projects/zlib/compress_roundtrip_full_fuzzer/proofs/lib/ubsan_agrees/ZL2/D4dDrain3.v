(** * ZL2.D4dDrain3 —        D4d: a deflate() call that leaves input has filled the room; at Z_FINISH, a call
      that does not end the stream has filled it.  Class-free.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [call_fill]: from a state meeting [DR] (D4dRank's [rkI], D4dDrain's [LW], D4dDrain2's [GS], at most 7 bits
    pending, block_start >= 0, room >= 0, and the compression function's match-length bound), and at FINISH_STATE
    only Z_FINISH with no input, a deflate() call answers [FF]: off Z_FINISH, input left means no room; at Z_FINISH,
    anything but Z_STREAM_END means no room.  These are the two fill facts of D4dLoop's [CallFacts].  (The
    stored-corner fix,             "no room" is D4dDrain2's [RF], no room or at least 6 bytes written.) *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require M2L0Keep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored plain_halts.ZL2.D4dRoom ubsan_agrees.ZL2.D4dRoom2 plain_halts.ZL2.D4dDrain ubsan_agrees.ZL2.D4dDrain2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. What deflate_run's state needs, and the queue's drain *)

Definition DR (s : DSt) : Prop :=
  rkI s /\ LW s /\ GS (d_cfg s) /\ 0 <= bw_valid (ts_bw (d_ts s)) <= 16 /\ 0 <= zs_availout (d_strm s)
  /\ (dg_level (d_cfg s) <> 0 -> MLc (d_cfg s) (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)))
  /\ (dg_level (d_cfg s) = 0 -> bw_valid (ts_bw (d_ts s)) <= 16 /\ 0 <= ls_blockstart (d_ls s) /\ ls_lookahead (d_ls s) = 0).

Lemma dr_frame : forall a b, DR a -> d_cfg b = d_cfg a -> d_ls b = d_ls a -> ts_symnext (d_ts b) = ts_symnext (d_ts a) ->
  (0 <= bw_valid (ts_bw (d_ts b)) <= 7 \/ bw_valid (ts_bw (d_ts b)) = bw_valid (ts_bw (d_ts a))) ->
  0 <= zs_availout (d_strm b) -> DR b.
Proof.
  intros a b (I & L & G & V & A & M & Z0) C Ls S Vb Ab. unfold DR, LW, rkI in *. rewrite C, Ls, S.
  split; [exact I|]. split; [exact L|]. split; [exact G|].
  split; [destruct Vb as [Vb|Vb]; [lia | rewrite Vb; exact V]|]. split; [exact Ab|]. split; [exact M|].
  intros Hl. destruct (Z0 Hl) as (Z1 & Z2 & Z3).
  split; [destruct Vb as [Vb|Vb]; [lia | rewrite Vb; exact Z1]|]. split; assumption.
Qed.

Lemma dr_sq : forall s, DR s -> bw_out (ts_bw (d_ts s)) = [] -> dg_level (d_cfg s) = 0 -> SQ (d_cfg s) s.
Proof.
  intros s (I & L & G & V & A & _ & Z0) Q Hl. destruct (Z0 Hl) as (Z1 & Z2 & Z3).
  destruct L as (_ & W1 & W2 & W3 & W4). destruct I as (_ & _ & I3).
  unfold SQ. split; [reflexivity|]. split; [exact Q|]. split; [lia|]. split; [exact W1|].
  split; [lia|]. split; [lia|]. split; [exact A | exact Z3].
Qed.

Lemma bw_flush_7 : forall b, 0 <= bw_valid b <= 16 -> 0 <= bw_valid (bw_flush b) <= 7.
Proof.
  intros [o bf v] H. cbn [bw_valid] in H. unfold bw_flush. cbn [bw_valid].
  destruct (Z.eqb_spec v 16); [cbn [bw_valid]; lia|].
  destruct (Z.leb_spec 8 v); cbn [bw_valid]; lia.
Qed.

Lemma fp_v7 : forall s, 0 <= bw_valid (ts_bw (d_ts s)) <= 16 -> 0 <= bw_valid (ts_bw (d_ts (flush_pending s))) <= 7.
Proof. intros s H. rewrite fp_valid. apply bw_flush_7. exact H. Qed.

Lemma fp_av : forall s, 0 <= zs_availout (d_strm s) ->
  0 <= zs_availout (d_strm (flush_pending s)) <= zs_availout (d_strm s).
Proof. intros s H. destruct (oi_fp1 s) as (_ & _ & R). destruct (R H) as (A & B & _). lia. Qed.

Lemma fp_status2 : forall s, d_status (flush_pending s) = d_status s.
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma fp_full : forall s, 0 <= zs_availout (d_strm s) -> bw_out (ts_bw (d_ts (flush_pending s))) <> [] ->
  zs_availout (d_strm (flush_pending s)) = 0.
Proof.
  intros s H N. destruct (Z.eqb_spec (zs_availout (d_strm (flush_pending s))) 0) as [Z0|Z0]; [exact Z0|].
  exfalso. exact (N (M2L0Keep.fp_drained_any s H Z0)).
Qed.

Lemma zlib_header_q : forall s, d_cfg (zlib_header s) = d_cfg s /\ d_ls (zlib_header s) = d_ls s
  /\ ts_symnext (d_ts (zlib_header s)) = ts_symnext (d_ts s)
  /\ bw_valid (ts_bw (d_ts (zlib_header s))) = bw_valid (ts_bw (d_ts s))
  /\ zs_availout (d_strm (zlib_header s)) = zs_availout (d_strm s).
Proof.
  intros s. unfold zlib_header. cbv zeta.
  destruct (negb (Z.eqb (ls_strstart (d_ls s)) 0)); repeat split; reflexivity.
Qed.

Lemma gzip_header_q : forall s, d_cfg (gzip_header s) = d_cfg s /\ d_ls (gzip_header s) = d_ls s
  /\ ts_symnext (d_ts (gzip_header s)) = ts_symnext (d_ts s)
  /\ bw_valid (ts_bw (d_ts (gzip_header s))) = bw_valid (ts_bw (d_ts s))
  /\ zs_availout (d_strm (gzip_header s)) = zs_availout (d_strm s).
Proof. intros s. unfold gzip_header. cbv zeta. repeat split; reflexivity. Qed.

(** ** 2. The answer, and the trailer *)

(** (the stored-corner fix,             "no room" became D4dDrain2's [RF a0], against the room [a0] the call was
    given: no room, or at least 6 bytes written) *)
Definition FF (f c a0 : Z) (t : DSt) : Prop :=
  (f <> Z_FINISH -> zs_in (d_strm t) <> [] -> RF a0 t)
  /\ (f = Z_FINISH -> c <> Z_STREAM_END -> RF a0 t).

Lemma ff_av0 : forall f c a0 t, zs_availout (d_strm t) = 0 -> FF f c a0 t.
Proof. intros f c a0 t H. split; intros; left; exact H. Qed.

Lemma ff_end : forall f a0 t, f = Z_FINISH -> FF f Z_STREAM_END a0 t.
Proof. intros f a0 t Ff. split; [intros N; exfalso; exact (N Ff) | intros _ Nc; exfalso; exact (Nc eq_refl)]. Qed.

Lemma ff_le : forall f c a0 a1 t, a0 <= a1 -> FF f c a0 t -> FF f c a1 t.
Proof.
  intros f c a0 a1 t L (F1 & F2). unfold RF in *.
  split; [intros A B; destruct (F1 A B) as [X|X]; [left; exact X | right; lia]
         | intros A B; destruct (F2 A B) as [X|X]; [left; exact X | right; lia]].
Qed.

Lemma trailer_fill : forall s c t, 0 <= zs_availout (d_strm s) -> deflate_trailer s = DfRet c t ->
  c <> Z_STREAM_END -> zs_availout (d_strm t) = 0.
Proof.
  intros s c t A E N. unfold deflate_trailer in E. cbv zeta in E.
  match type of E with context [flush_pending (setD_ts ?T s)] => set (u := setD_ts T s) in E end.
  assert (Au : 0 <= zs_availout (d_strm u)) by exact A.
  pose proof (fp_full u Au) as Fu.
  set (s1 := flush_pending u) in E, Fu.
  injection E as Ec Et. subst c t.
  revert N. destruct (Z.ltb 0 (d_wrap s1)); kvs;
    destruct (Z.eqb_spec (zlen (bw_out (ts_bw (d_ts s1)))) 0) as [Z0|Z0]; cbn [negb]; intros N.
  - exfalso. exact (N eq_refl).
  - apply Fu. intros D. apply Z0. rewrite D. reflexivity.
  - exfalso. exact (N eq_refl).
  - apply Fu. intros D. apply Z0. rewrite D. reflexivity.
Qed.

Lemma ff_trailer : forall f s c a0 t, 0 <= zs_availout (d_strm s) -> deflate_trailer s = DfRet c t -> f = Z_FINISH ->
  FF f c a0 t.
Proof.
  intros f s c a0 t A E Ff.
  split; [intros N; exfalso; exact (N Ff) | intros _ Nc; left; exact (trailer_fill s c t A E Nc)].
Qed.

(** ** 3. deflate_run, deflate_body, deflate *)

Theorem run_fill : forall f s c t, DR s -> bw_out (ts_bw (d_ts s)) = [] -> deflate_run f s = DfRet c t ->
  FF f c (zs_availout (d_strm s)) t.
Proof.
  intros f s c t Ds Qs E. pose proof Ds as (Is & Ls & Gs & Vs & As & Mc & Z0f).
  unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _) eqn:Ec.
  - destruct (dispatch f s) as [bs sa] eqn:Ed.
    destruct (dispatch_f f s bs sa Ls Gs (dr_sq s Ds Qs) Mc Ed) as ((F1 & F2 & F3 & F4) & _).
    assert (Oa : OI s sa).
    { destruct Gs as (Gw & Gp). apply (dispatch_oi f s bs sa Is); [split; [exact Qs | lia] | lia | lia | exact Ed]. }
    destruct Oa as (_ & _ & Ra). destruct (Ra As) as (Aa & _).
    destruct bs; cbv iota in E.
    + (* need_more *)
      injection E as <- <-. destruct (Z.eqb_spec (zs_availout (d_strm sa)) 0) as [Z0|Z0];
        [apply ff_av0; exact Z0|].
      split; [intros _ N; exact (F1 eq_refl N)|].
      intros Ff _. destruct (F3 Ff) as [D|[A0|(_ & A0)]]; [discriminate D | left; exact A0 | right; exact A0].
    + (* block_done *)
      match type of E with context [flush_pending ?X] => set (sc := X) in E end.
      assert (Isc : zs_in (d_strm sc) = zs_in (d_strm sa) /\ zs_availout (d_strm sc) = zs_availout (d_strm sa))
        by (unfold sc; repeat match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity).
      destruct Isc as (Ic & Ac).
      destruct (fp_parts sc) as (_ & Ise & _).
      pose proof (fp_av sc ltac:(lia)) as Ase.
      destruct (Z.eqb_spec (zs_availout (d_strm (flush_pending sc))) 0) as [Z0|Z0];
        [injection E as <- <-; apply ff_av0; exact Z0|].
      destruct (negb (f =? Z_FINISH)) eqn:Ef.
      * injection E as <- <-. apply negb_true_iff, Z.eqb_neq in Ef.
        split; [intros _ N; exfalso; apply N; rewrite Ise, Ic; exact (F2 eq_refl) | intros Ff; exfalso; exact (Ef Ff)].
      * apply negb_false_iff, Z.eqb_eq in Ef. destruct (F3 Ef) as [D|[A0|(D & _)]];
          [discriminate D | exfalso; lia | discriminate D].
    + (* finish_started *)
      pose proof (proj1 (F4 (or_introl eq_refl))) as Ff. destruct (F3 Ff) as [D|[A0|(D & _)]];
        [discriminate D | | discriminate D].
      injection E as <- <-. apply ff_av0. match goal with |- context [if ?c then _ else _] => destruct c end; exact A0.
    + (* finish_done *)
      pose proof (proj1 (F4 (or_intror eq_refl))) as Ff.
      replace (negb (f =? Z_FINISH)) with false in E by (rewrite Ff; reflexivity). cbv iota in E.
      destruct (Z.leb _ 0); [injection E as <- <-; exact (ff_end f _ _ Ff)|].
      exact (ff_trailer f (setD_status FINISH_STATE sa) c _ t Aa E Ff).
  - apply orb_false_iff in Ec. destruct Ec as (Ec & _). apply orb_false_iff in Ec. destruct Ec as (Ec & _).
    apply negb_false_iff, Z.eqb_eq in Ec.
    destruct (negb (f =? Z_FINISH)) eqn:Ef.
    + injection E as <- <-. apply negb_true_iff, Z.eqb_neq in Ef.
      split; [intros _ N; exfalso; exact (N (zlen_nil' _ Ec)) | intros Ff; exfalso; exact (Ef Ff)].
    + apply negb_false_iff, Z.eqb_eq in Ef.
      destruct (Z.leb _ 0); [injection E as <- <-; exact (ff_end f _ s Ef) | exact (ff_trailer f s c _ t As E Ef)].
Qed.

Theorem body_fill : forall f s c t, DR s -> bw_out (ts_bw (d_ts s)) = [] ->
  (d_status s = FINISH_STATE -> zs_in (d_strm s) = []) -> deflate_body f s = DfRet c t ->
  FF f c (zs_availout (d_strm s)) t.
Proof.
  intros f s c t Ds Qs Fs E. unfold deflate_body in E. cbv zeta in E.
  destruct ((Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)) eqn:Eb.
  - exfalso. apply andb_prop in Eb. destruct Eb as (E1 & E2). apply Z.eqb_eq in E1.
    apply negb_true_iff, Z.eqb_neq in E2. apply E2. rewrite (Fs E1). reflexivity.
  - set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
    assert (D0 : DR s0 /\ bw_out (ts_bw (d_ts s0)) = [])
      by (unfold s0; destruct ((Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0));
          split; [exact Ds | exact Qs | exact Ds | exact Qs]).
    destruct D0 as (D0 & Q0).
    assert (As0e : zs_availout (d_strm s0) = zs_availout (d_strm s))
      by (unfold s0; destruct ((Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0)); reflexivity).
    assert (Hh : forall h, (h = zlib_header \/ h = gzip_header) ->
              (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)
               then DfRet Z_OK (setD_lastflush (-1) (flush_pending (h s0)))
               else deflate_run f (flush_pending (h s0))) = DfRet c t -> FF f c (zs_availout (d_strm s)) t).
    { intros h Hh E2.
      assert (HP : d_cfg (h s0) = d_cfg s0 /\ d_ls (h s0) = d_ls s0 /\ ts_symnext (d_ts (h s0)) = ts_symnext (d_ts s0)
                   /\ bw_valid (ts_bw (d_ts (h s0))) = bw_valid (ts_bw (d_ts s0))
                   /\ zs_availout (d_strm (h s0)) = zs_availout (d_strm s0))
        by (destruct Hh as [-> | ->]; [apply zlib_header_q | apply gzip_header_q]).
      destruct HP as (C1 & L1 & S1 & V1 & A1).
      pose proof D0 as (_ & _ & _ & V0 & A0 & _).
      destruct (fp_parts (h s0)) as (FL & _ & FS & _).
      assert (Ah : 0 <= zs_availout (d_strm (h s0))) by lia.
      destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)) eqn:Ep.
      - injection E2 as <- <-. apply ff_av0. apply fp_full; [exact Ah|]. apply negb_true_iff, Z.eqb_neq in Ep.
        intros D. apply Ep. rewrite D. reflexivity.
      - apply negb_false_iff, Z.eqb_eq in Ep. pose proof (fp_av (h s0) Ah) as Afp.
        apply (ff_le f c (zs_availout (d_strm (flush_pending (h s0))))); [lia|].
        apply (run_fill f (flush_pending (h s0)) c t); [|exact (zlen_nil' _ Ep) | exact E2].
        apply (dr_frame s0); [exact D0 | rewrite fp_cfg; exact C1 | rewrite FL; exact L1 | rewrite FS; exact S1 | |].
        + left. apply fp_v7. lia.
        + lia. }
    destruct (Z.eqb (d_status s0) INIT_STATE); [exact (Hh zlib_header (or_introl eq_refl) E)|].
    destruct (Z.eqb (d_status s0) GZIP_STATE); [exact (Hh gzip_header (or_intror eq_refl) E)|].
    rewrite <- As0e. exact (run_fill f s0 c t D0 Q0 E).
Qed.

Theorem call_fill : forall f t0 c t1, 0 <= f <= 5 -> DR t0 ->
  (d_status t0 = FINISH_STATE -> f = Z_FINISH /\ zs_in (d_strm t0) = []) ->
  deflate f t0 = DfRet c t1 -> FF f c (zs_availout (d_strm t0)) t1.
Proof.
  intros f t0 c t1 Hf D0 Fs E. pose proof D0 as (Is & Ls & Gs & Vs & As & Mc & Z0f).
  unfold deflate in E. cbv zeta in E.
  replace ((Z.ltb Z_BLOCK f) || (Z.ltb f 0)) with false in E
    by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; unfold Z_BLOCK; lia).
  cbv iota in E.
  destruct ((Z.eqb (d_status t0) FINISH_STATE) && negb (Z.eqb f Z_FINISH)) eqn:Ef.
  { exfalso. apply andb_prop in Ef. destruct Ef as (E1 & E2). apply Z.eqb_eq in E1.
    apply negb_true_iff, Z.eqb_neq in E2. exact (E2 (proj1 (Fs E1))). }
  destruct (Z.eqb_spec (zs_availout (d_strm t0)) 0) as [Z0|Z0]; [injection E as <- <-; apply ff_av0; exact Z0|].
  set (s0 := setD_lastflush f t0) in E.
  assert (Ds0 : DR s0) by exact D0.
  assert (Fs0 : d_status s0 = FINISH_STATE -> zs_in (d_strm s0) = []) by (intros H; exact (proj2 (Fs H))).
  assert (As0 : 0 <= zs_availout (d_strm s0)) by exact As.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0)) eqn:Ep.
  - destruct (Z.eqb_spec (zs_availout (d_strm (flush_pending s0))) 0) as [Z1|Z1];
      [injection E as <- <-; apply ff_av0; exact Z1|].
    destruct (fp_parts s0) as (FL & FI & FS & _).
    pose proof (fp_av s0 As0) as Afp.
    apply (ff_le f c (zs_availout (d_strm (flush_pending s0)))); [exact (proj2 Afp)|].
    apply (body_fill f (flush_pending s0) c t1); [ | exact (M2L0Keep.fp_drained_any s0 As0 Z1) | | exact E].
    + assert (Vs0 : 0 <= bw_valid (ts_bw (d_ts s0)) <= 16) by exact Vs.
      apply (dr_frame s0); [exact Ds0 | apply fp_cfg | exact FL | exact FS | left; apply fp_v7; lia |].
      pose proof (fp_av s0 As0). lia.
    + intros H. rewrite FI. apply Fs0. rewrite <- (fp_status2 s0). exact H.
  - apply negb_false_iff, Z.eqb_eq in Ep.
    match type of E with context [if ?c then DfRet Z_BUF_ERROR s0 else _] => destruct c eqn:Eb end.
    + injection E as <- <-. apply andb_prop in Eb. destruct Eb as (Eb & E3). apply andb_prop in Eb.
      destruct Eb as (E1 & _). apply Z.eqb_eq in E1. apply negb_true_iff, Z.eqb_neq in E3.
      split; [intros _ N; exfalso; exact (N (zlen_nil' _ E1)) | intros Ff; exfalso; exact (E3 Ff)].
    + exact (body_fill f s0 c t1 Ds0 (zlen_nil' _ Ep) Fs0 E).
Qed.
