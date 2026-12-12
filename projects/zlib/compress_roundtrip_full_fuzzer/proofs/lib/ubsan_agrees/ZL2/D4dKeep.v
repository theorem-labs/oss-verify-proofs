(** * ZL2.D4dKeep —        D4d: what a deflate() call keeps of the light invariant, class-free.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [call_keep]: from a state meeting D4dDrain3's [DR], with a known status and (at FINISH_STATE) only Z_FINISH with no
    input and no lookahead, the call's end state [KK]: the light window facts, the same geometry, the match-length
    bound off level 0, at level 0 at most 7 bits pending with block_start >= 0 and no lookahead, a known status, and
    at FINISH_STATE the call was a Z_FINISH call and left no input and no lookahead.  What this does NOT keep: the bits
    pending in 0..16 off level 0 (a block flush keeps that only for code lengths <= 16, a tree fact the classes carry). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.D4dRoom ubsan_agrees.ZL2.D4dRoom2
  plain_halts.ZL2.D4dDrain ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dDrain3.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The kept facts, and moving them along *)

Definition KK (f : Z) (t0 t1 : DSt) : Prop :=
  LW t1 /\ d_cfg t1 = d_cfg t0
  /\ (dg_level (d_cfg t0) <> 0 -> MLc (d_cfg t0) (ls_matchlen (d_ls t1)) (ls_lookahead (d_ls t1)))
  /\ (dg_level (d_cfg t0) = 0 ->
      0 <= bw_valid (ts_bw (d_ts t1)) <= 16 /\ 0 <= ls_blockstart (d_ls t1) /\ ls_lookahead (d_ls t1) = 0)
  /\ rkSt t1
  /\ (d_status t1 = FINISH_STATE -> f = Z_FINISH /\ zs_in (d_strm t1) = [] /\ ls_lookahead (d_ls t1) = 0)
  /\ (d_status t0 = BUSY_STATE \/ d_status t0 = FINISH_STATE -> d_status t1 = BUSY_STATE \/ d_status t1 = FINISH_STATE).

Definition FC (f : Z) (t : DSt) : Prop :=
  d_status t = FINISH_STATE -> f = Z_FINISH /\ zs_in (d_strm t) = [] /\ ls_lookahead (d_ls t) = 0.

Lemma kk_refl : forall f s, DR s -> rkSt s -> FC f s -> KK f s s.
Proof.
  intros f s (I & L & G & V & A & M & Z0) St F.
  split; [exact L|]. split; [reflexivity|]. split; [exact M|].
  split; [intros H; destruct (Z0 H) as (V7 & B & La); split; [lia | split; assumption]|].
  split; [exact St|]. split; [exact F | intros H; exact H].
Qed.

Lemma kk_tr : forall f s y x, KK f s y -> d_cfg x = d_cfg y -> d_ls x = d_ls y -> zs_in (d_strm x) = zs_in (d_strm y) ->
  (d_status x = d_status y \/ d_status x = BUSY_STATE) ->
  (dg_level (d_cfg s) = 0 -> 0 <= bw_valid (ts_bw (d_ts x)) <= 16) -> KK f s x.
Proof.
  intros f s y x (L & C & M & Z0 & St & F & Bu) Cx Lx Ix Sx Vx.
  split; [unfold LW in *; rewrite Cx, Lx; exact L|]. split; [rewrite Cx; exact C|].
  split; [intros H; rewrite Lx; exact (M H)|].
  split; [intros H; destruct (Z0 H) as (_ & B & La); rewrite Lx; split; [exact (Vx H)|]; split; assumption|].
  destruct Sx as [Sx|Sx].
  - split; [unfold rkSt in *; rewrite Sx; exact St|].
    split; [intros H; rewrite Sx in H; destruct (F H) as (Ff & I0 & L0); rewrite Ix, Lx; split; [exact Ff|]; split; assumption|].
    rewrite Sx. exact Bu.
  - split; [unfold rkSt; rewrite Sx; right; right; left; reflexivity|].
    split; [intros H; rewrite Sx in H; discriminate H | intros _; left; exact Sx].
Qed.

Lemma kk_rebase : forall f a s t, d_cfg a = d_cfg s ->
  (d_status s = BUSY_STATE \/ d_status s = FINISH_STATE -> d_status a = BUSY_STATE \/ d_status a = FINISH_STATE) ->
  KK f a t -> KK f s t.
Proof.
  intros f a s t C Sb (L & Ct & M & Z0 & St & F & Bu). unfold KK. rewrite <- C.
  exact (conj L (conj Ct (conj M (conj Z0 (conj St (conj F (fun H => Bu (Sb H)))))))).
Qed.

(** ** 2. The pieces: the queue's drain, the markers, the trailer *)

Lemma kk_fp : forall f s y, KK f s y -> (dg_level (d_cfg s) = 0 -> 0 <= bw_valid (ts_bw (d_ts y)) <= 16) ->
  KK f s (flush_pending y).
Proof.
  intros f s y K V. destruct (fp_parts y) as (FL & FI & _).
  apply (kk_tr f s y _ K (fp_cfg y) FL FI (or_introl (fp_status2 y))). intros H. pose proof (fp_v7 y (V H)). lia.
Qed.

Lemma tr_align_v : forall ts, 0 <= bw_valid (ts_bw ts) <= 16 -> 0 <= bw_valid (ts_bw (tr_align ts)) <= 7.
Proof.
  intros ts H. unfold tr_align. cbv zeta. cbn [ts_bw set_bw]. apply bw_flush_7.
  pose proof (bw_send_v (Z.shiftl STATIC_TREES 1) 3 (ts_bw ts) ltac:(lia) H ltac:(lia)) as H1.
  unfold send_code. rewrite eob_len. apply bw_send_v; [lia | exact H1 | lia].
Qed.

Lemma kk_ls : forall f s y x, KK f s y -> d_cfg x = d_cfg y -> zs_in (d_strm x) = zs_in (d_strm y) ->
  d_status x = d_status y ->
  ls_windowsize (d_ls x) = ls_windowsize (d_ls y) -> ls_lookahead (d_ls x) = ls_lookahead (d_ls y) ->
  ls_matchlen (d_ls x) = ls_matchlen (d_ls y) ->
  (ls_strstart (d_ls x) = ls_strstart (d_ls y) \/ ls_strstart (d_ls x) = 0) ->
  (ls_blockstart (d_ls x) = ls_blockstart (d_ls y) \/ ls_blockstart (d_ls x) = 0) ->
  (dg_level (d_cfg s) = 0 -> 0 <= bw_valid (ts_bw (d_ts x)) <= 16) -> KK f s x.
Proof.
  intros f s y x (L & C & M & Z0 & St & F & Bu) Cx Ix Sx Wx Lx Mx SSx BSx Vx.
  destruct L as (Gk & W1 & W2 & W3 & W4).
  split; [split; [rewrite Cx; exact Gk|]; unfold LWl; rewrite Cx, Wx, Lx;
          destruct SSx as [SSx|SSx]; rewrite SSx; repeat split; lia|].
  split; [rewrite Cx; exact C|].
  split; [intros H; rewrite Mx, Lx; exact (M H)|].
  split; [intros H; destruct (Z0 H) as (_ & B & La); split; [exact (Vx H)|];
          split; [destruct BSx as [BSx|BSx]; rewrite BSx; lia | rewrite Lx; exact La]|].
  split; [unfold rkSt in *; rewrite Sx; exact St|].
  split; [intros H; rewrite Sx in H; destruct (F H) as (Ff & I0 & L0); rewrite Ix, Lx; split; [exact Ff|]; split; assumption|].
  rewrite Sx. exact Bu.
Qed.

Lemma kk_bdsc : forall f s sa, KK f s sa -> (dg_level (d_cfg s) = 0 -> 0 <= bw_valid (ts_bw (d_ts sa)) <= 16) ->
  KK f s (bd_sc f sa) /\ zs_in (d_strm (bd_sc f sa)) = zs_in (d_strm sa) /\ d_status (bd_sc f sa) = d_status sa
  /\ (0 <= bw_valid (ts_bw (d_ts sa)) <= 16 -> 0 <= bw_valid (ts_bw (d_ts (bd_sc f sa))) <= 16).
Proof.
  intros f s sa K V16. pose proof K as (L & C & M & Z0 & St & F).
  unfold bd_sc. cbv zeta.
  destruct (Z.eqb f Z_PARTIAL_FLUSH).
  - split; [|split; [reflexivity|]; split; [reflexivity | intros V; pose proof (tr_align_v _ V); cbn [d_ts setD_ts]; lia]].
    apply (kk_tr f s sa _ K); try reflexivity; [left; reflexivity|].
    intros H. cbn [d_ts setD_ts]. pose proof (tr_align_v _ (V16 H)). lia.
  - destruct (negb (Z.eqb f Z_BLOCK)).
    + assert (V0 : bw_valid (ts_bw (tr_stored_block [] 0 0 (d_ts sa))) = 0) by exact (proj2 (tsb_parts _ _ _ _)).
      destruct (Z.eqb f Z_FULL_FLUSH).
      * unfold clear_hash.
        match goal with |- context [if ?c then _ else _] => destruct c end.
        -- split; [apply (kk_ls f s sa _ K); kvs; try reflexivity;
                   [right; reflexivity | right; reflexivity | intros _; rewrite V0; lia]|].
           kvs. split; [reflexivity|]. split; [reflexivity | intros _; rewrite V0; lia].
        -- split; [apply (kk_ls f s sa _ K); kvs; try reflexivity;
                   [left; reflexivity | left; reflexivity | intros _; rewrite V0; lia]|].
           kvs. split; [reflexivity|]. split; [reflexivity | intros _; rewrite V0; lia].
      * split; [|kvs; split; [reflexivity|]; split; [reflexivity | intros _; rewrite V0; lia]].
        apply (kk_tr f s sa _ K); try reflexivity; [left; reflexivity|].
        intros _. kvs. rewrite V0. lia.
    + split; [exact K|]. split; [reflexivity|]. split; [reflexivity | intros V; exact V].
Qed.

Lemma trailer_frame : forall x c t, deflate_trailer x = DfRet c t ->
  d_cfg t = d_cfg x /\ d_ls t = d_ls x /\ zs_in (d_strm t) = zs_in (d_strm x) /\ d_status t = d_status x
  /\ (0 <= bw_valid (ts_bw (d_ts x)) <= 16 -> 0 <= bw_valid (ts_bw (d_ts t)) <= 7).
Proof.
  intros x c t E. unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-.
  match goal with |- context [flush_pending (setD_ts ?T x)] => set (u := setD_ts T x) end.
  assert (Vu : bw_valid (ts_bw (d_ts u)) = bw_valid (ts_bw (d_ts x)))
    by (unfold u; cbn [d_ts setD_ts]; destruct (Z.eqb (d_wrap x) 2); reflexivity).
  destruct (fp_parts u) as (FL & FI & _).
  assert (Q : forall y, (y = flush_pending u \/ y = setD_wrap (- d_wrap (flush_pending u)) (flush_pending u)) ->
              d_cfg y = d_cfg x /\ d_ls y = d_ls x /\ zs_in (d_strm y) = zs_in (d_strm x) /\ d_status y = d_status x
              /\ (0 <= bw_valid (ts_bw (d_ts x)) <= 16 -> 0 <= bw_valid (ts_bw (d_ts y)) <= 7)).
  { intros y Hy. destruct Hy as [-> | ->]; kvs; rewrite fp_cfg, FL, FI, fp_status2;
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]);
      intros V; apply fp_v7; rewrite Vu; exact V. }
  destruct (Z.ltb 0 (d_wrap (flush_pending u))); [apply Q; right; reflexivity | apply Q; left; reflexivity].
Qed.

Lemma kk_trailer : forall f s x c t, KK f s x -> (dg_level (d_cfg s) = 0 -> 0 <= bw_valid (ts_bw (d_ts x)) <= 16) ->
  deflate_trailer x = DfRet c t -> KK f s t.
Proof.
  intros f s x c t K V E. destruct (trailer_frame x c t E) as (C & L & I & S & Vt).
  apply (kk_tr f s x t K C L I (or_introl S)). intros H. pose proof (Vt (V H)). lia.
Qed.

(** ** 3. deflate_run, deflate_body, deflate *)

Theorem run_keep : forall f s c t, DR s -> bw_out (ts_bw (d_ts s)) = [] -> rkSt s -> FC f s ->
  deflate_run f s = DfRet c t -> KK f s t.
Proof.
  intros f s c t Ds Qs Sts Fs E. pose proof Ds as (Is & Ls & Gs & Vs & As & Mc & Z0f).
  assert (GWs : GW s).
  { pose proof Ls as (Gk & W1 & W2 & W3 & W4). pose proof Gs as (Gw & Gp). unfold GW, SV. repeat split; lia. }
  assert (K0 : KK f s s) by exact (kk_refl f s Ds Sts Fs).
  unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _) eqn:Ec.
  - destruct (dispatch f s) as [bs sa] eqn:Ed.
    destruct (dispatch_f f s bs sa Ls Gs (dr_sq s Ds Qs) Mc Ed) as ((F1 & F2 & F3 & F4) & La & Mk & Sk).
    destruct (dispatch_spec f s bs sa Is GWs Ed) as (_ & (Ss & Ws)).
    pose proof (RtParamsFacts.cf_dispatch f s) as Ca. rewrite Ed in Ca. cbn [snd] in Ca.
    assert (NF : d_status s <> FINISH_STATE).
    { intros H. destruct (Fs H) as (Ff & I0 & L0).
      apply orb_true_iff in Ec. destruct Ec as [Ec|Ec]; [apply orb_true_iff in Ec; destruct Ec as [Ec|Ec]|].
      - apply negb_true_iff, Z.eqb_neq in Ec. apply Ec. rewrite I0. reflexivity.
      - apply negb_true_iff, Z.eqb_neq in Ec. exact (Ec L0).
      - apply andb_prop in Ec. destruct Ec as (_ & Ec). apply negb_true_iff, Z.eqb_neq in Ec. exact (Ec H). }
    assert (V16 : dg_level (d_cfg s) = 0 -> 0 <= bw_valid (ts_bw (d_ts sa)) <= 16)
      by (intros H; destruct (Sk H) as (_ & V & _); lia).
    assert (Ka : KK f s sa).
    { split; [exact La|]. split; [exact Ca|]. split; [exact Mk|].
      split; [intros H; destruct (Sk H) as (_ & V & _ & B & _ & _ & L0); split; [exact V|]; split; [lia | exact L0]|].
      split; [unfold rkSt in *; rewrite Ss; exact Sts|].
      split; [intros H; exfalso; apply NF; rewrite <- Ss; exact H|]. intros H; rewrite Ss; exact H. }
    assert (Kb : (bs = FinishStarted \/ bs = FinishDone) -> KK f s (setD_status FINISH_STATE sa)).
    { intros Hb. destruct (F4 Hb) as (Ff & I0 & L0).
      destruct Ka as (L1 & C1 & M1 & Z1 & _ & _ & _).
      split; [exact L1|]. split; [exact C1|]. split; [exact M1|]. split; [exact Z1|].
      split; [unfold rkSt; right; right; right; reflexivity|].
      split; [intros _; split; [exact Ff|]; split; assumption | intros _; right; reflexivity]. }
    destruct bs; cbv iota in E.
    + injection E as <- <-. match goal with |- context [if ?c then _ else _] => destruct c end;
        apply (kk_tr f s sa _ Ka); try reflexivity; try (left; reflexivity);
        intros H; destruct (Sk H) as (_ & V & _); exact V.
    + match type of E with context [flush_pending ?X] => change X with (bd_sc f sa) in E end.
      destruct (kk_bdsc f s sa Ka V16) as (Kc & _ & _ & Vc).
      pose proof (kk_fp f s (bd_sc f sa) Kc (fun H => Vc (V16 H))) as Ke.
      pose proof Ke as (_ & _ & _ & Ze & _).
      match type of E with context [if Z.eqb (zs_availout ?X) 0 then _ else _] => destruct (Z.eqb (zs_availout X) 0) end.
      * injection E as <- <-. apply (kk_tr f s _ _ Ke); try reflexivity; [left; reflexivity | intros H; exact (proj1 (Ze H))].
      * destruct (negb (f =? Z_FINISH)); [injection E as <- <-; exact Ke|].
        destruct (Z.leb _ 0); [injection E as <- <-; exact Ke|].
        apply (kk_trailer f s _ c t Ke); [|exact E]. intros H. destruct (Ze H) as (V & _). lia.
    + injection E as <- <-. pose proof (Kb (or_introl eq_refl)) as K1. pose proof K1 as (_ & _ & _ & Z1 & _).
      match goal with |- context [if ?c then _ else _] => destruct c end;
        [apply (kk_tr f s _ _ K1); try reflexivity; [left; reflexivity | intros H; exact (proj1 (Z1 H))] | exact K1].
    + pose proof (Kb (or_intror eq_refl)) as K1. pose proof (proj1 (F4 (or_intror eq_refl))) as Ff.
      replace (negb (f =? Z_FINISH)) with false in E by (rewrite Ff; reflexivity). cbv iota in E.
      destruct (Z.leb _ 0); [injection E as <- <-; exact K1|].
      apply (kk_trailer f s _ c t K1); [|exact E]. intros H. exact (V16 H).
  - destruct (negb (f =? Z_FINISH)); [injection E as <- <-; exact K0|].
    destruct (Z.leb _ 0); [injection E as <- <-; exact K0|].
    apply (kk_trailer f s s c t K0); [|exact E]. intros _. exact Vs.
Qed.

Lemma header_in : forall s, zs_in (d_strm (zlib_header s)) = zs_in (d_strm s) /\ d_status (zlib_header s) = BUSY_STATE
  /\ zs_in (d_strm (gzip_header s)) = zs_in (d_strm s) /\ d_status (gzip_header s) = BUSY_STATE.
Proof. intros s. unfold zlib_header, gzip_header. cbv zeta. repeat split; reflexivity. Qed.

Theorem body_keep : forall f s c t, DR s -> bw_out (ts_bw (d_ts s)) = [] -> rkSt s -> FC f s ->
  deflate_body f s = DfRet c t -> KK f s t.
Proof.
  intros f s c t Ds Qs Sts Fs E. pose proof Ds as (Is & Ls & Gs & Vs & As & Mc & Z0f).
  assert (K0 : KK f s s) by exact (kk_refl f s Ds Sts Fs).
  unfold deflate_body in E. cbv zeta in E.
  destruct ((Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)) eqn:Eb;
    [injection E as <- <-; exact K0|].
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (K00 : KK f s s0 /\ DR s0 /\ bw_out (ts_bw (d_ts s0)) = [] /\ rkSt s0 /\ FC f s0 /\ d_cfg s0 = d_cfg s
                /\ (d_status s = BUSY_STATE \/ d_status s = FINISH_STATE ->
                    d_status s0 = BUSY_STATE \/ d_status s0 = FINISH_STATE)).
  { unfold s0. destruct ((Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0)).
    - split; [apply (kk_tr f s s _ K0); try reflexivity; [right; reflexivity | intros H; exact (proj1 (proj1 (proj2 (proj2 (proj2 K0))) H))]|].
      split; [exact Ds|]. split; [exact Qs|]. split; [unfold rkSt; right; right; left; reflexivity|].
      split; [intros H; discriminate H|]. split; [reflexivity | intros _; left; reflexivity].
    - exact (conj K0 (conj Ds (conj Qs (conj Sts (conj Fs (conj eq_refl (fun H => H))))))). }
  destruct K00 as (K1 & D0 & Q0 & St0 & F0 & C0 & Sb0).
  assert (Hh : forall h, (h = zlib_header \/ h = gzip_header) ->
            (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)
             then DfRet Z_OK (setD_lastflush (-1) (flush_pending (h s0)))
             else deflate_run f (flush_pending (h s0))) = DfRet c t -> KK f s t).
  { intros h Hh E2.
    assert (HP : d_cfg (h s0) = d_cfg s0 /\ d_ls (h s0) = d_ls s0 /\ ts_symnext (d_ts (h s0)) = ts_symnext (d_ts s0)
                 /\ bw_valid (ts_bw (d_ts (h s0))) = bw_valid (ts_bw (d_ts s0))
                 /\ zs_availout (d_strm (h s0)) = zs_availout (d_strm s0)
                 /\ zs_in (d_strm (h s0)) = zs_in (d_strm s0) /\ d_status (h s0) = BUSY_STATE).
    { destruct (header_in s0) as (I1 & S1 & I2 & S2).
      destruct Hh as [-> | ->]; [destruct (zlib_header_q s0) as (A & B & C & D & G) | destruct (gzip_header_q s0) as (A & B & C & D & G)];
        repeat split; assumption. }
    destruct HP as (C1 & L1 & S1 & V1 & A1 & I1 & B1).
    pose proof D0 as (_ & _ & _ & V0 & A0 & _).
    assert (Kh : KK f s (h s0)).
    { apply (kk_tr f s s0 _ K1 C1 L1 I1 (or_intror B1)). intros H. rewrite V1.
      pose proof K1 as (_ & _ & _ & Z1 & _). exact (proj1 (Z1 H)). }
    assert (Kf : KK f s (flush_pending (h s0))) by (apply kk_fp; [exact Kh | intros _; lia]).
    pose proof Kf as (_ & _ & _ & Zf & _).
    destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)) eqn:Ep.
    - injection E2 as <- <-. apply (kk_tr f s _ _ Kf); try reflexivity; [left; reflexivity | intros H; exact (proj1 (Zf H))].
    - apply negb_false_iff, Z.eqb_eq in Ep.
      destruct (fp_parts (h s0)) as (FL & FI & FS & _).
      assert (Df : DR (flush_pending (h s0))).
      { apply (dr_frame s0); [exact D0 | rewrite fp_cfg; exact C1 | rewrite FL; exact L1 | rewrite FS; exact S1 | |].
        + left. apply fp_v7. lia.
        + pose proof (fp_av (h s0) ltac:(lia)). lia. }
      apply (kk_rebase f (flush_pending (h s0)) s t); [rewrite fp_cfg, C1; exact C0 | intros _; rewrite fp_status2; left; exact B1|].
      apply (run_keep f _ c t Df (zlen_nil' _ Ep)); [| |exact E2].
      + unfold rkSt. rewrite fp_status2, B1. right; right; left; reflexivity.
      + intros H. rewrite fp_status2, B1 in H. discriminate H. }
  destruct (Z.eqb (d_status s0) INIT_STATE); [exact (Hh zlib_header (or_introl eq_refl) E)|].
  destruct (Z.eqb (d_status s0) GZIP_STATE); [exact (Hh gzip_header (or_intror eq_refl) E)|].
  apply (kk_rebase f s0 s t C0 Sb0). exact (run_keep f s0 c t D0 Q0 St0 F0 E).
Qed.

Theorem call_keep : forall f t0 c t1, 0 <= f <= 5 -> DR t0 -> rkSt t0 -> FC f t0 ->
  deflate f t0 = DfRet c t1 -> KK f t0 t1.
Proof.
  intros f t0 c t1 Hf D0 St0 F0 E. pose proof D0 as (Is & Ls & Gs & Vs & As & Mc & Z0f).
  assert (K0 : KK f t0 t0) by exact (kk_refl f t0 D0 St0 F0).
  unfold deflate in E. cbv zeta in E.
  replace ((Z.ltb Z_BLOCK f) || (Z.ltb f 0)) with false in E
    by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; unfold Z_BLOCK; lia).
  cbv iota in E.
  destruct ((Z.eqb (d_status t0) FINISH_STATE) && negb (Z.eqb f Z_FINISH)); [injection E as <- <-; exact K0|].
  destruct (Z.eqb (zs_availout (d_strm t0)) 0); [injection E as <- <-; exact K0|].
  set (s0 := setD_lastflush f t0) in E.
  assert (Ds0 : DR s0) by exact D0.
  assert (K1 : KK f t0 s0) by exact K0.
  pose proof K0 as (_ & _ & _ & Z1 & _).
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0)) eqn:Ep.
  - assert (Kf : KK f t0 (flush_pending s0)) by (apply kk_fp; [exact K1 | intros _; exact Vs]).
    pose proof Kf as (_ & _ & _ & Zf & _).
    destruct (Z.eqb_spec (zs_availout (d_strm (flush_pending s0))) 0) as [Z2|Z2].
    + injection E as <- <-. apply (kk_tr f t0 _ _ Kf); try reflexivity; [left; reflexivity | intros H; exact (proj1 (Zf H))].
    + destruct (fp_parts s0) as (FL & FI & FS & _).
      assert (Df : DR (flush_pending s0)).
      { apply (dr_frame s0); [exact Ds0 | apply fp_cfg | exact FL | exact FS | left; apply fp_v7; exact Vs |].
        pose proof (fp_av s0 As). lia. }
      apply (kk_rebase f (flush_pending s0) t0 t1); [rewrite fp_cfg; reflexivity | intros H; rewrite fp_status2; exact H|].
      apply (body_keep f _ c t1 Df (M2L0Keep.fp_drained_any s0 As Z2)); [| |exact E].
      * unfold rkSt. rewrite fp_status2. exact St0.
      * intros H. rewrite fp_status2 in H. rewrite FI, FL. exact (F0 H).
  - apply negb_false_iff, Z.eqb_eq in Ep.
    match type of E with context [if ?c then DfRet Z_BUF_ERROR s0 else _] => destruct c end;
      [injection E as <- <-; exact K1|].
    exact (body_keep f s0 c t1 Ds0 (zlen_nil' _ Ep) St0 F0 E).
Qed.
