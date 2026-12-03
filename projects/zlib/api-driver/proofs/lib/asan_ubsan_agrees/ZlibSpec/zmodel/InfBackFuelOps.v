(** * spec/zmodel/InfBackFuelOps — the record steps keep BK_FUEL's invariant (g-residue,           ;        's
    BK_FUEL)

    [IW] / [muw] (InfBackFuelBM's record part of [bk_finv] / [back_mu]) through inflateBack's record updates:
    [put_byte] (with room), [stored_copy] / [match_copy_trip] (with a nonnegative length), the mode set to TYPE,
    and [back_fast] (InfBackFuelFastB's [back_fast_mu], which lowers [muw]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InfBack InfBackArrs1 InfBackArrs5 InfBackFuelFast InfBackFuelFastB InfBackFuelBM.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Ltac iw_open H :=
  destruct H as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19
                 & I20).
Ltac iw_close := repeat match goal with |- _ /\ _ => split end; try assumption; try lia.

Lemma modet_le : forall m, modet m <= 1.
Proof. intros m. unfold modet. destruct (_ || _); lia. Qed.
Lemma modet_nonneg : forall m, 0 <= modet m.
Proof. intros m. unfold modet. destruct (_ || _); lia. Qed.

Lemma IW_put_byte : forall w v, IW w -> 1 <= ir_left (w_r w) ->
  IW (put_byte w v) /\ ir_have (w_r (put_byte w v)) = ir_have (w_r w) /\ muw (put_byte w v) = muw w
  /\ is_mode (w_s (put_byte w v)) = is_mode (w_s w).
Proof.
  intros [s c r] v H L. dst s. destruct r as [nx hv pt lf hd bt rin rout ret]. cbn in L.
  unfold IW in H. cbn in H. iw_open H.
  unfold put_byte, muw. cbn. rewrite wrap32_id by lia.
  split; [|split; [reflexivity | split; reflexivity]]. unfold IW. cbn. iw_close.
Qed.

Lemma IW_stored_copy : forall w, IW w -> 0 <= is_length (w_s w) < 2 ^ 31 ->
  IW (stored_copy w) /\ ir_have (w_r (stored_copy w)) <= ir_have (w_r w) /\ muw (stored_copy w) <= muw w
  /\ is_mode (w_s (stored_copy w)) = is_mode (w_s w) /\ 0 <= is_length (w_s (stored_copy w)) < 2 ^ 31.
Proof.
  intros [s c r] H L. dst s. destruct r as [nx hv pt lf hd bt rin rout ret]. cbn in L.
  unfold IW in H. cbn in H. iw_open H.
  unfold stored_copy, muw. cbn.
  set (cp := Z.min (Z.min f_length hv) lf).
  assert (Hcp : 0 <= cp /\ cp <= hv /\ cp <= lf /\ cp <= f_length) by (subst cp; lia).
  rewrite (wrap32_id (hv - cp)) by lia. rewrite (wrap32_id (lf - cp)) by lia. rewrite (wrap32_id (f_length - cp)) by lia.
  split; [|split; [lia | split; [lia | split; [reflexivity | lia]]]]. unfold IW. cbn. iw_close.
  intros j Hj. apply I5. lia.
Qed.

Lemma IW_match_copy_trip : forall w, IW w -> 0 <= is_length (w_s w) < 2 ^ 31 ->
  IW (match_copy_trip w) /\ ir_have (w_r (match_copy_trip w)) = ir_have (w_r w) /\ muw (match_copy_trip w) = muw w
  /\ is_mode (w_s (match_copy_trip w)) = is_mode (w_s w) /\ 0 <= is_length (w_s (match_copy_trip w)) < 2 ^ 31.
Proof.
  intros [s c r] H L. dst s. destruct r as [nx hv pt lf hd bt rin rout ret]. cbn in L.
  unfold IW in H. cbn in H. iw_open H.
  unfold match_copy_trip, muw. cbn.
  pose proof (wrap32_range (f_wsize - f_offset)) as W0.
  destruct (Z.ltb_spec (wrap32 (f_wsize - f_offset)) lf) as [LT|GE]; cbn.
  - pose proof (wrap32_range (lf - wrap32 (f_wsize - f_offset))) as W1.
    rewrite (wrap32_id (lf - wrap32 (f_wsize - f_offset))) in * by lia.
    destruct (Z.ltb_spec f_length (lf - wrap32 (f_wsize - f_offset))) as [L2|G2]; cbn.
    + rewrite (wrap32_id (f_length - f_length)) by lia. rewrite (wrap32_id (lf - f_length)) by lia.
      split; [|split; [reflexivity | split; [reflexivity | split; [reflexivity | lia]]]]. unfold IW. cbn. iw_close.
    + rewrite (wrap32_id (f_length - (lf - wrap32 (f_wsize - f_offset)))) by lia.
      rewrite (wrap32_id (lf - (lf - wrap32 (f_wsize - f_offset)))) by lia.
      split; [|split; [reflexivity | split; [reflexivity | split; [reflexivity | lia]]]]. unfold IW. cbn. iw_close.
  - destruct (Z.ltb_spec f_length lf) as [L2|G2]; cbn.
    + rewrite (wrap32_id (f_length - f_length)) by lia. rewrite (wrap32_id (lf - f_length)) by lia.
      split; [|split; [reflexivity | split; [reflexivity | split; [reflexivity | lia]]]]. unfold IW. cbn. iw_close.
    + rewrite (wrap32_id (f_length - lf)) by lia. rewrite (wrap32_id (lf - lf)) by lia.
      split; [|split; [reflexivity | split; [reflexivity | split; [reflexivity | lia]]]]. unfold IW. cbn. iw_close.
Qed.

Lemma IW_setTYPE : forall w, IW w -> is_mode (w_s w) <> BAD -> is_mode (w_s w) <> DONE ->
  IW (wset_s w (iset_mode (w_s w) TYPE)) /\ ir_have (w_r (wset_s w (iset_mode (w_s w) TYPE))) = ir_have (w_r w)
  /\ muw (wset_s w (iset_mode (w_s w) TYPE)) = muw w.
Proof.
  intros [s c r] H NB ND. dst s. destruct r as [nx hv pt lf hd bt rin rout ret]. cbn in NB, ND.
  unfold IW in H. cbn in H. iw_open H.
  unfold muw, modet. cbn. split; [|split; [reflexivity|]].
  - unfold IW. cbn. iw_close.
    all: first [ (left; reflexivity) | (intros X; unfold TYPE, LEN in X; discriminate X)
               | (intros _; apply I19; exact NB) | (intros _; pose proof (I19 NB); lia) ].
  - replace (f_mode =? DONE) with false by (symmetry; apply Z.eqb_neq; exact ND).
    replace (f_mode =? BAD) with false by (symmetry; apply Z.eqb_neq; exact NB). reflexivity.
Qed.

(** LEN's tables, read off [tables_ok] *)
Lemma tables_ok_facts : forall s, tables_ok s = true ->
  1 <= is_lenbits s <= 15 /\ 1 <= is_distbits s <= 15
  /\ (exists extL, tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true)
  /\ (exists extD, tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true).
Proof.
  intros s T. Transparent tables_okf. unfold tables_ok, tables_okf in T.
  destruct (is_lencode s) as [o1| |] eqn:EL, (is_distcode s) as [o2| |] eqn:ED; try discriminate T.
  - rewrite !andb_true_iff in T. destruct T as [T TD]. destruct T as [_ TL].
    pose proof (tab_ok_root _ _ _ _ TL) as (R1 & _). pose proof (tab_ok_root _ _ _ _ TD) as (R2 & _).
    split; [exact R1|]. split; [exact R2|].
    split; [exists o2; exact TL | exists (is_next s - o2); exact TD].
  - rewrite andb_true_iff in T. destruct T as [T1 T2]. apply Z.eqb_eq in T1. apply Z.eqb_eq in T2.
    rewrite T1, T2. split; [lia|]. split; [lia|].
    split; [exists 512; exact lenfix_ok | exists 32; exact distfix_ok].
Qed.

Lemma IW_back_fast : forall w, IW w -> is_mode (w_s w) = LEN -> 6 <= ir_have (w_r w) -> 258 <= ir_left (w_r w) ->
  IW (back_fast w) /\ ir_have (w_r (back_fast w)) <= ir_have (w_r w) /\ muw (back_fast w) < muw w.
Proof.
  intros [s c r] H HM Hhv Hlf. pose proof H as H0. unfold IW in H. cbn [w_s w_c w_r] in *. iw_open H.
  destruct (tables_ok_facts s (I7 HM)) as (LB & DB & TLx & TDx).
  assert (B8 : ir_bits r < 8) by (apply I19; rewrite HM; unfold LEN, BAD; discriminate).
  pose proof (back_fast_mu s c r ltac:(lia) Hlf I4 I16 I18 ltac:(lia) I14 I15 I12 ltac:(lia) I3 I5 ltac:(lia)
                ltac:(lia) TLx TDx) as BF.
  cbv zeta in BF.
  destruct BF as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & M13 & M14 & M15).
  pose proof (back_fast_tabs (mkW s c r)) as TB. cbn [w_s] in TB.
  pose proof (AL3_tabs _ _ TB) as (AL1 & AL2 & AL3).
  set (w' := back_fast (mkW s c r)) in *. clearbody w'.
  assert (Tok : tables_ok (w_s w') = tables_ok s).
  { unfold tables_ok. unfold tabs in TB. injection TB as _ _ Ec En Elc Edc Elb Edb. rewrite Ec, En, Elc, Edc, Elb, Edb.
    reflexivity. }
  assert (Trep : tables_rep (w_s w') <-> tables_rep s).
  { unfold tables_rep. unfold tabs in TB. injection TB as _ _ Ec En Elc Edc Elb Edb. rewrite Ec, Elc, Edc, Elb, Edb.
    reflexivity. }
  assert (Arrb : ARRB (is_lens (w_s w')) (is_work (w_s w')) (is_codes (w_s w'))).
  { unfold tabs in TB. injection TB as El Ew Ec _ _ _ _ _. rewrite El, Ew, Ec. exact I11. }
  split; [| split; [lia|]].
  - unfold IW. rewrite M10. split; [lia|]. split; [lia|]. split; [exact M6|]. split; [lia|].
    split; [intros j Hj; apply I5; lia|].
    split; [destruct M15 as [E|[E|E]]; rewrite E; [exact I6 | right; right; right; right; right; reflexivity
                                                   | left; reflexivity]|].
    split; [intros _; rewrite Tok; exact (I7 HM)|].
    split; [rewrite AL1; exact I8|]. split; [rewrite AL2; exact I9|]. split; [rewrite AL3; exact I10|].
    split; [exact Arrb|]. split; [rewrite M13; exact I12|]. split; [rewrite M11; exact I13|].
    split; [rewrite M11; lia|]. split; [rewrite M11, M12; exact I15|].
    split; [exact M7|]. split; [exact M8|]. split; [rewrite M11; exact M9|].
    split; [intros _; lia|]. intros _. apply Trep. exact (I20 HM).
  - unfold muw. cbn [w_s w_r]. pose proof (modet_le (is_mode (w_s w'))). rewrite HM.
    replace (modet LEN) with 1 by reflexivity. lia.
Qed.
