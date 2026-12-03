(*         (lane A, P3;           ): the complete depth profiles of K leaves, as a list, and its completeness.
   gen fuel d s r lists the nondecreasing depth lists (all depths >= d) of r leaves that exactly fill s open slots at
   depth d: c leaves at depth d (0 <= c <= s), then 2 (s - c) slots at depth d + 1. profiles K = gen K 1 2 K.
   gen_complete: every nondecreasing h whose Kraft sum fills the slots is listed (no soundness is needed: the
   certificate checker re-checks every profile it uses). ovf K keeps the profiles with a leaf at depth >= 8, the only
   ones zlib's 7-bit repair changes.                  's gen is this function line for line. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HuffTree HuffBuild HuffPen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint gen (fuel : nat) (d s r : Z) : list (list Z) :=
  match fuel with
  | O => []
  | S k =>
      if r <? s then []
      else flat_map (fun c => map (fun t => repeat d (Z.to_nat c) ++ t)
                                  (if c =? s then (if r =? c then [[]] else [])
                                   else gen k (d + 1) (2 * (s - c)) (r - c)))
                    (ziota 0 (Z.to_nat (s + 1)))
  end.

Definition profiles (K : Z) : list (list Z) := gen (Z.to_nat K) 1 2 K.

Definition ovf (K : Z) : list (list Z) := filter (fun h => 8 <=? last h 0) (profiles K).

Lemma ziota_In : forall n a x, In x (ziota a n) <-> a <= x < a + Z.of_nat n.
Proof.
  induction n as [|n IH]; intros a x; cbn [ziota In]; [lia|].
  rewrite IH. lia.
Qed.

Lemma zsum_pow_le : forall D d h, (forall x, In x h -> d <= x <= D) ->
  zsum (map (fun x => 2 ^ (D - x)) h) <= Z.of_nat (length h) * 2 ^ (D - d).
Proof.
  intros D d h. induction h as [|x h IH]; intros H; cbn [map zsum length]; [lia|].
  assert (Hx : d <= x <= D) by (apply H; now left).
  assert (2 ^ (D - x) <= 2 ^ (D - d)) by (apply Z.pow_le_mono_r; lia).
  specialize (IH (fun y Hy => H y (or_intror Hy))). lia.
Qed.

Lemma zsum_pow_pos : forall D h, (forall x, In x h -> x <= D) -> h <> [] ->
  0 < zsum (map (fun x => 2 ^ (D - x)) h).
Proof.
  intros D h H NE. destruct h as [|x h]; [congruence|]. cbn [map zsum].
  assert (0 < 2 ^ (D - x)) by (apply Z.pow_pos_nonneg; [lia| specialize (H x (or_introl eq_refl)); lia]).
  assert (0 <= zsum (map (fun x => 2 ^ (D - x)) h)).
  { apply zsum_nonneg. intros y Hy. apply in_map_iff in Hy as (z & <- & _). apply Z.pow_nonneg. lia. }
  lia.
Qed.

(* the leading block of d's of a nondecreasing list whose entries are all >= d *)
Lemma split_lead : forall d h, nondec h -> (forall x, In x h -> d <= x) ->
  exists c h', h = repeat d c ++ h' /\ nondec h' /\ (forall x, In x h' -> d + 1 <= x).
Proof.
  intros d h. induction h as [|x h IH]; intros ND H.
  - exists O, []. cbn. repeat split; try exact I. intros x [].
  - apply nondec_cons_inv in ND as [ND Hle].
    destruct (Z.eq_dec x d) as [->|Nx].
    + destruct (IH ND (fun y Hy => H y (or_intror Hy))) as (c & h' & E & ND' & H').
      exists (S c), h'. subst h. cbn. repeat split; [exact ND'| exact H'].
    + exists O, (x :: h). cbn. split; [reflexivity|]. split.
      * apply nondec_cons; [exact ND| exact Hle].
      * intros y [<-|Hy]; [specialize (H x (or_introl eq_refl)); lia|].
        specialize (Hle y Hy). specialize (H x (or_introl eq_refl)). lia.
Qed.

Lemma zsum_pow_repeat : forall D d c,
  zsum (map (fun x => 2 ^ (D - x)) (repeat d c)) = Z.of_nat c * 2 ^ (D - d).
Proof. intros D d c. induction c as [|c IH]; cbn [repeat map zsum]; [lia|]. rewrite IH. lia. Qed.

Theorem gen_complete : forall fuel d s D h,
  0 <= s -> d <= D -> D < d + Z.of_nat fuel ->
  nondec h -> (forall x, In x h -> d <= x <= D) ->
  zsum (map (fun x => 2 ^ (D - x)) h) = s * 2 ^ (D - d) ->
  In h (gen fuel d s (zlen h)).
Proof.
  induction fuel as [|k IH]; intros d s D h S0 dD FU ND RG KR; [lia|].
  cbn [gen].
  assert (P0 : 0 < 2 ^ (D - d)) by (apply Z.pow_pos_nonneg; lia).
  assert (SL : s <= zlen h).
  { pose proof (zsum_pow_le D d h RG) as LE. unfold zlen. nia. }
  replace (zlen h <? s) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct (split_lead d h ND (fun x Hx => proj1 (RG x Hx))) as (c & h' & E & ND' & H').
  assert (RG' : forall x, In x h' -> d + 1 <= x <= D).
  { intros x Hx. split; [exact (H' x Hx)|]. apply RG. rewrite E. apply in_or_app. now right. }
  assert (KR' : zsum (map (fun x => 2 ^ (D - x)) h') = (s - Z.of_nat c) * 2 ^ (D - d)).
  { rewrite E, map_app, zsum_app, zsum_pow_repeat in KR. lia. }
  assert (N0 : 0 <= zsum (map (fun x => 2 ^ (D - x)) h')).
  { apply zsum_nonneg. intros y Hy. apply in_map_iff in Hy as (z & <- & _). apply Z.pow_nonneg. lia. }
  assert (CS : Z.of_nat c <= s) by nia.
  assert (LH : zlen h = Z.of_nat c + zlen h') by (subst h; unfold zlen; rewrite app_length, repeat_length; lia).
  apply in_flat_map. exists (Z.of_nat c). split.
  { apply ziota_In. lia. }
  apply in_map_iff. exists h'. split; [rewrite Nat2Z.id; symmetry; exact E|].
  destruct (Z.eqb_spec (Z.of_nat c) s) as [EC|NC].
  - assert (h' = []).
    { destruct h' as [|y h'']; [reflexivity|]. exfalso.
      assert (0 < zsum (map (fun x => 2 ^ (D - x)) (y :: h''))).
      { apply zsum_pow_pos; [intros x Hx; exact (proj2 (RG' x Hx))| discriminate]. }
      nia. }
    subst h'. assert (LH0 : zlen (@nil Z) = 0) by reflexivity. rewrite LH0 in LH.
    replace (zlen h =? Z.of_nat c) with true by (symmetry; apply Z.eqb_eq; lia).
    now left.
  - assert (NE : h' <> []).
    { intros ->. cbn in KR'. nia. }
    assert (dD' : d + 1 <= D).
    { destruct h' as [|y h'']; [congruence|]. specialize (RG' y (or_introl eq_refl)). lia. }
    replace (zlen h - Z.of_nat c) with (zlen h') by lia.
    apply (IH (d + 1) (2 * (s - Z.of_nat c)) D h'); try lia; try assumption.
    rewrite KR'. replace (D - d) with (1 + (D - (d + 1))) by lia.
    rewrite Z.pow_add_r by lia. lia.
Qed.

(* a profile with a deepest leaf >= 8 is in ovf K *)
Lemma last_max : forall h x, nondec h -> In x h -> x <= last h 0.
Proof.
  induction h as [|y h IH]; intros x ND Hx; [destruct Hx|].
  apply nondec_cons_inv in ND as [ND Hle].
  destruct h as [|z h'].
  - destruct Hx as [<-|[]]. cbn. lia.
  - change (last (y :: z :: h') 0) with (last (z :: h') 0).
    destruct Hx as [<-|Hx].
    + specialize (Hle z (or_introl eq_refl)). specialize (IH z ND (or_introl eq_refl)). lia.
    + exact (IH x ND Hx).
Qed.

Theorem ovf_complete : forall K h,
  2 <= K -> zlen h = K -> nondec h -> (forall x, In x h -> 1 <= x <= K - 1) ->
  zsum (map (fun x => 2 ^ (K - x)) h) = 2 ^ K ->
  (exists x, In x h /\ 8 <= x) ->
  In h (ovf K).
Proof.
  intros K h K2 LK ND RG KR (x & Hx & X8).
  unfold ovf. apply filter_In. split.
  - unfold profiles. rewrite <- LK at 2.
    apply (gen_complete (Z.to_nat K) 1 2 K h); try lia; try exact ND.
    + intros y Hy. specialize (RG y Hy). lia.
    + rewrite KR. replace K with (1 + (K - 1)) at 1 by lia. rewrite Z.pow_add_r by lia. lia.
  - apply Z.leb_le. pose proof (last_max h x ND Hx). lia.
Qed.
