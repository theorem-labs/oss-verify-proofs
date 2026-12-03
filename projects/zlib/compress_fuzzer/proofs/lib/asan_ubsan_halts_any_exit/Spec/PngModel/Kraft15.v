(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope nat_scope.

(** ** 1. The tail above [maxBits] vanishes

    [kraft_at maxBits b len] is 0 for [len < b], so once the peel passes
    [maxBits] there is nothing left -- PROVIDED no length exceeds [maxBits].
    This is where the range half earns its keep: it is not merely the other
    conjunct of [ValidLengths], it is a HYPOTHESIS of the sum half's proof.
    Without it the tail is nonzero, and by an easy-to-miss route -- [nat]
    subtraction truncates, so a length above [maxBits] contributes
    [2 ^ (maxBits - len) = 2 ^ 0 = 1] rather than a fraction. *)
(** Two one-line shape lemmas.  They exist because [list_sum] is
    [fold_right Init.Nat.add 0], so [list_sum (x :: l)] does NOT contain
    [list_sum l] as a subterm and an induction hypothesis about the tail will not
    [rewrite] into it.  Stating the two steps as named lemmas rather
    than as a [cbn] delta list keeps the peel below readable. *)
Lemma list_sum_nil : list_sum (@nil nat) = 0.
Proof. reflexivity. Qed.

Lemma list_sum_cons : forall x l, list_sum (x :: l) = x + list_sum l.
Proof. reflexivity. Qed.

Lemma kraft_tail_vanishes : forall L maxBits,
  (forall len, In len L -> len <= maxBits) ->
  kraft_sum_from L maxBits (S maxBits) = 0.
Proof.
  intros L maxBits Hub.
  induction L as [|len l IH].
  - apply kraft_sum_from_nil.
  - rewrite kraft_sum_from_cons.
    rewrite (kraft_at_lt maxBits (S maxBits) len)
      by (specialize (Hub len (or_introl eq_refl)); lia).
    rewrite IH by (intros x Hx; apply Hub; now right).
    reflexivity.
Qed.

(** ** 2. The peel, iterated

    [Huff.kraft_sum_from_step_bl] takes one level off.  This takes them all off,
    in the shape [seq] produces, so the result is an ordinary [list_sum] over
    levels rather than a [maxBits]-fold nest.  The induction is on the NUMBER OF
    LEVELS REMAINING with [b] free, not on [b] -- the peel moves [b] upward and
    an induction on [b] would be recursing the wrong way. *)
Lemma kraft_sum_from_hist : forall n L maxBits b,
  b + n = S maxBits ->
  (forall len, In len L -> len <= maxBits) ->
  kraft_sum_from L maxBits b
  = list_sum (map (fun j => bl_count L j * 2 ^ (maxBits - j)) (seq b n)).
Proof.
  induction n as [|n IH]; intros L maxBits b Hbn Hub.
  - (* no levels left: b = S maxBits, and the tail is 0 *)
    replace b with (S maxBits) by lia.
    cbn [seq map]. rewrite list_sum_nil.
    exact (kraft_tail_vanishes L maxBits Hub).
  - rewrite (kraft_sum_from_step_bl maxBits b L).
    cbn [seq map]. rewrite list_sum_cons.
    rewrite (IH L maxBits (S b)) by (lia || exact Hub).
    reflexivity.
Qed.

(** The whole sum, from level 0.  [bl_count L 0 = 0] ([Huff.bl_count_0]) is what
    makes the [b = 0] term drop, so the useful range is [1 .. maxBits]. *)
Lemma kraft_sum_hist : forall L maxBits,
  (forall len, In len L -> len <= maxBits) ->
  kraft_sum L maxBits
  = list_sum (map (fun j => bl_count L j * 2 ^ (maxBits - j)) (seq 1 maxBits)).
Proof.
  intros L maxBits Hub. unfold kraft_sum.
  rewrite (kraft_sum_from_hist (S maxBits) L maxBits 0) by (lia || exact Hub).
  cbn [seq map]. rewrite list_sum_cons.
  rewrite (bl_count_0 L). lia.
Qed.

Theorem kraft_from_histogram : forall L maxBits,
  (forall len, In len L -> len <= maxBits) ->
  list_sum (map (fun j => bl_count L j * 2 ^ (maxBits - j)) (seq 1 maxBits))
    <= 2 ^ maxBits ->
  ValidLengths L maxBits.
Proof.
  intros L maxBits Hub Hsum. unfold ValidLengths. split; [exact Hub|].
  rewrite (kraft_sum_hist L maxBits Hub). exact Hsum.
Qed.

Theorem kraft_to_histogram : forall L maxBits,
  ValidLengths L maxBits ->
  list_sum (map (fun j => bl_count L j * 2 ^ (maxBits - j)) (seq 1 maxBits))
    <= 2 ^ maxBits.
Proof.
  intros L maxBits [Hub Hsum].
  rewrite <- (kraft_sum_hist L maxBits Hub). exact Hsum.
Qed.

Theorem kraft_sum_is_nc : forall L maxBits,
  (forall len, In len L -> len <= maxBits) ->
  kraft_sum L maxBits = nc L maxBits + bl_count L maxBits.
Proof.
  intros L maxBits Hub.
  pose proof (nc_kraft_conservation L maxBits maxBits (Nat.le_refl maxBits)) as Hc.
  rewrite (kraft_sum_from_step_bl maxBits maxBits L) in Hc.
  rewrite (kraft_tail_vanishes L maxBits Hub) in Hc.
  replace (maxBits - maxBits) with 0 in Hc by lia.
  cbn [Nat.pow] in Hc. unfold kraft_sum. lia.
Qed.

Theorem valid_lengths_iff_nc : forall L maxBits,
  (forall len, In len L -> len <= maxBits) ->
  (ValidLengths L maxBits <-> nc L maxBits + bl_count L maxBits <= 2 ^ maxBits).
Proof.
  intros L maxBits Hub. unfold ValidLengths. split.
  - intros [_ Hk]. rewrite <- (kraft_sum_is_nc L maxBits Hub). exact Hk.
  - intro Hnc. split; [exact Hub|].
    rewrite (kraft_sum_is_nc L maxBits Hub). exact Hnc.
Qed.

(** The producer's direction on its own, which is the one that was missing:
    [Huff.nc_count_bound] gives [ValidLengths -> nc bound], never the reverse. *)
Corollary valid_lengths_of_nc : forall L maxBits,
  (forall len, In len L -> len <= maxBits) ->
  nc L maxBits + bl_count L maxBits <= 2 ^ maxBits ->
  ValidLengths L maxBits.
Proof.
  intros L maxBits Hub Hnc.
  apply (valid_lengths_iff_nc L maxBits Hub). exact Hnc.
Qed.

(** ** 3c. FROM THE TOP-LEVEL BOUND TO A PER-LEVEL OBLIGATION

    [valid_lengths_of_nc] asks for [nc L maxBits + bl_count L maxBits <= 2 ^
    maxBits] -- one inequality at the TOP level.  A proof that walks levels (which
    is the shape [gb_pass1] and [gb_pass2] have: both iterate over [bits]) cannot
    produce that directly; it produces one fact per level.  This section converts
    between the two, so the producer's obligation matches the producer's control
    flow.

    THE PER-LEVEL CONTENT, spelled out because it is the combinatorial heart of a
    prefix code and it is not obvious from the [nc] recurrence.  Since
    [nc L (S b) = 2 * (nc L b + bl_count L b)] ([Huff.nc_succ]), the step
    obligation

        nc L (S b) + bl_count L (S b) <= 2 ^ (S b)

    is equivalent to

        bl_count L (S b) <= 2 * (2 ^ b - (nc L b + bl_count L b))

    -- "the number of codes at level [b+1] fits in twice the slots left over at
    level [b]".  [nc_level_step] below is that restatement, and it is the form a
    counting argument over the heap would actually establish. *)
Theorem nc_bound_by_levels : forall L maxBits,
  (forall b, b < maxBits ->
     nc L b + bl_count L b <= 2 ^ b ->
     nc L (S b) + bl_count L (S b) <= 2 ^ (S b)) ->
  nc L maxBits + bl_count L maxBits <= 2 ^ maxBits.
Proof.
  intros L maxBits Hstep.
  induction maxBits as [|m IH].
  - (* the base is FREE: nc L 0 = 0, bl_count L 0 = 0, and 2 ^ 0 = 1 *)
    rewrite nc_0, bl_count_0. cbn [Nat.pow]. lia.
  - apply (Hstep m (Nat.lt_succ_diag_r m)).
    apply IH. intros b Hb Hprev. apply Hstep; [lia|exact Hprev].
Qed.

(** The step obligation in slot-counting form. *)
Lemma nc_level_step : forall L b,
  nc L b + bl_count L b <= 2 ^ b ->
  bl_count L (S b) <= 2 * (2 ^ b - (nc L b + bl_count L b)) ->
  nc L (S b) + bl_count L (S b) <= 2 ^ (S b).
Proof.
  intros L b Hprev Hfit.
  rewrite nc_succ. cbn [Nat.pow]. lia.
Qed.

(** The interface a level-walking producer should aim at: establish the fit at
    each level, and [ValidLengths ... 15] follows.  Both hypotheses are per-level and neither
    mentions [kraft_sum]. *)
Theorem valid_lengths_by_levels : forall L maxBits,
  (forall len, In len L -> len <= maxBits) ->
  (forall b, b < maxBits ->
     nc L b + bl_count L b <= 2 ^ b ->
     bl_count L (S b) <= 2 * (2 ^ b - (nc L b + bl_count L b))) ->
  ValidLengths L maxBits.
Proof.
  intros L maxBits Hub Hfit.
  apply (valid_lengths_of_nc L maxBits Hub).
  apply nc_bound_by_levels.
  intros b Hb Hprev.
  exact (nc_level_step L b Hprev (Hfit b Hb Hprev)).
Qed.

(** ** 4. CONTROLS

    A conversion lemma with no controls is a lemma that can be true about the
    wrong object.  Both directions are exercised at a REALISTIC width -- 286
    entries, the true [lcodes] bound -- with mixed depths, and the negative
    control sits at the same width and the same shape so the positive
    discriminates on the arithmetic rather than on the vector being small. *)

(** The maximally skewed complete Huffman code: one symbol at each depth 1..14,
    two at depth 15.  Sums to EXACTLY [2 ^ 15], so it also pins the boundary. *)
Definition skew : list nat :=
  [1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;15] ++ repeat 0 270.

Example skew_width : length skew = 286.
Proof. vm_compute. reflexivity. Qed.

Lemma skew_ub : forall len, In len skew -> len <= 15.
Proof.
  intros len Hin. unfold skew in Hin.
  apply in_app_or in Hin as [Hin|Hin].
  - cbn in Hin. lia.
  - apply repeat_spec in Hin. lia.
Qed.

(** POSITIVE: the histogram form computes, and it agrees with the list form. *)
Example skew_hist_value :
  list_sum (map (fun j => bl_count skew j * 2 ^ (15 - j)) (seq 1 15)) = 32768.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Example skew_sum_value : kraft_sum skew 15 = 32768.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

(** The two views AGREE at the witness -- [kraft_sum_hist] as a tripwire rather
    than as an assertion.  If the conversion were off by a level this fails. *)
Example skew_views_agree :
  kraft_sum skew 15
  = list_sum (map (fun j => bl_count skew j * 2 ^ (15 - j)) (seq 1 15)).
Proof. exact (kraft_sum_hist skew 15 skew_ub). Qed.

(** ...and the same equality by COMPUTATION, independently of the lemma, so the
    tripwire is not testing the lemma against itself. *)
Example skew_views_agree_computed :
  Nat.eqb (kraft_sum skew 15)
          (list_sum (map (fun j => bl_count skew j * 2 ^ (15 - j)) (seq 1 15)))
  = true.
Proof. vm_compute. reflexivity. Qed.

(** The interface, exercised end to end at the witness. *)
Example skew_valid : ValidLengths skew 15.
Proof.
  apply (kraft_from_histogram skew 15 skew_ub).
  rewrite skew_hist_value. apply Nat.leb_le. vm_compute. reflexivity.
Qed.

(** NEGATIVE CONTROL, same width and same shape: one extra 15-bit symbol and the
    code overflows by exactly 1.  The histogram bound must FAIL, otherwise
    [kraft_from_histogram]'s hypothesis is satisfiable by anything and the
    interface is vacuous. *)
Definition skew_over : list nat :=
  [1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;15;15] ++ repeat 0 269.

Example skew_over_width : length skew_over = 286.
Proof. vm_compute. reflexivity. Qed.

Example skew_over_hist_value :
  list_sum (map (fun j => bl_count skew_over j * 2 ^ (15 - j)) (seq 1 15)) = 32769.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Example skew_over_hist_exceeds :
  Nat.leb (list_sum (map (fun j => bl_count skew_over j * 2 ^ (15 - j)) (seq 1 15)))
          (2 ^ 15) = false.
Proof. vm_compute. reflexivity. Qed.

Example skew_over_not_valid : ~ ValidLengths skew_over 15.
Proof.
  (* [Nat.leb_le] FIRST, then rewrite: converting the sum to its literal 32769
     before moving to the boolean destroys the very subterm
     [skew_over_hist_exceeds] is stated about. *)
  intro HV. apply kraft_to_histogram in HV.
  apply Nat.leb_le in HV.
  rewrite skew_over_hist_exceeds in HV. discriminate.
Qed.

(** CONTROLS on the [nc] form, at the same 286-entry witness.  The two-term
    identity must agree with the fifteen-term sum and with the direct
    computation -- three routes to 32768, so a wrong level offset in any of them
    shows up as a disagreement rather than as a plausible number. *)
Example skew_nc_value : nc skew 15 + bl_count skew 15 = 32768.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Example skew_nc_agrees_with_sum :
  kraft_sum skew 15 = nc skew 15 + bl_count skew 15.
Proof. exact (kraft_sum_is_nc skew 15 skew_ub). Qed.

Example skew_nc_agrees_computed :
  Nat.eqb (kraft_sum skew 15) (nc skew 15 + bl_count skew 15) = true.
Proof. vm_compute. reflexivity. Qed.

(** NEGATIVE CONTROL: the over-full vector must fail the [nc] test too, at the
    same width, otherwise the two-term form is weaker than the sum it replaces. *)
Example skew_over_nc_exceeds :
  Nat.leb (nc skew_over 15 + bl_count skew_over 15) (2 ^ 15) = false.
Proof. vm_compute. reflexivity. Qed.

Example skew_over_not_valid_via_nc : ~ ValidLengths skew_over 15.
Proof.
  intro HV.
  assert (Hub : forall len, In len skew_over -> len <= 15).
  { intros len Hin. unfold skew_over in Hin.
    apply in_app_or in Hin as [Hin|Hin].
    - cbn in Hin. lia.
    - apply repeat_spec in Hin. lia. }
  apply (valid_lengths_iff_nc skew_over 15 Hub) in HV.
  apply Nat.leb_le in HV. rewrite skew_over_nc_exceeds in HV. discriminate.
Qed.

(** CONTROLS on the per-level route.  [skew] is EXACTLY tight, so it exercises
    the level boundary rather than sitting comfortably inside it: at every level
    [b] the leftover slot count is 1, and the single code at level [b+1] uses one
    of the two slots that leftover buys.  A route that were off by a factor of two
    would pass on a slack witness and fail here. *)
Example skew_levels_tight :
  map (fun b => (2 ^ b - (nc skew b + bl_count skew b))) (seq 0 15)
  = [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1].
Proof. vm_compute. reflexivity. Qed.

(** ...and the per-level interface FIRES at it, so the theorem is not vacuous. *)
Example skew_valid_by_levels : ValidLengths skew 15.
Proof.
  apply (valid_lengths_by_levels skew 15 skew_ub).
  intros b Hb Hprev.
  (* [b < 15] with [b] symbolic: fifteen concrete levels, each decided by
     computation.  [destruct] rather than [lia] because the goal mentions
     [bl_count skew (S b)], which only reduces once [b] is a literal.

     [do 15], NOT [repeat].  With [repeat] this does not terminate and dies as
     "Out of memory" after 100 s: past level 14 the hypothesis [b < 15] is
     contradictory, so [lia] closes the ZERO branch too, the inner tactic never
     fails, and [repeat] keeps destructing forever -- each round leaving another
     vm_computed goal behind.  The OOM is the symptom of a non-failing [repeat],
     not of expensive arithmetic; the arithmetic here is a millisecond. *)
  do 15 (destruct b as [|b]; [vm_compute; lia|]). lia.
Qed.

(** NEGATIVE CONTROL: the over-full vector must break the fit at SOME level,
    otherwise the per-level condition is not equivalent to Kraft.  It breaks at
    the top: level 15 wants three codes where the leftover buys two. *)
Example skew_over_level_15_overfull :
  Nat.leb (bl_count skew_over 15)
          (2 * (2 ^ 14 - (nc skew_over 14 + bl_count skew_over 14))) = false.
Proof. vm_compute. reflexivity. Qed.

(** LIVENESS CONTROL for the generic-in-[maxBits] claim, which is otherwise a
    claim about a binder nobody exercised: the same theorem at [maxBits = 7],
    which is the [ValidLengths cl 7] premise for the code-length tree.
    [twt_lens]'s shape, padded to the 19 entries [cl] has. *)
Definition cl7 : list nat := [3;3;3;3;3;0;0;0;0;0;2] ++ repeat 0 8.

Lemma cl7_ub : forall len, In len cl7 -> len <= 7.
Proof.
  intros len Hin. unfold cl7 in Hin.
  apply in_app_or in Hin as [Hin|Hin].
  - cbn in Hin. lia.
  - apply repeat_spec in Hin. lia.
Qed.

Example cl7_width : length cl7 = 19.
Proof. vm_compute. reflexivity. Qed.

Example cl7_valid_at_7 : ValidLengths cl7 7.
Proof.
  apply (kraft_from_histogram cl7 7 cl7_ub).
  apply Nat.leb_le. vm_compute. reflexivity.
Qed.

Definition twt3 : list nat := [3;3;3;3;3;0;0;0;0;0;2].

Lemma twt3_ub : forall len, In len twt3 -> len <= 3.
Proof. intros len Hin. unfold twt3 in Hin. cbn in Hin. lia. Qed.

Example twt3_sum_is_7 : kraft_sum twt3 3 = 7.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Example twt3_budget_is_8 : (2 ^ 3)%nat = 8.
Proof. vm_compute. reflexivity. Qed.

(** POSITIVE at slack 1, through the [nc] route -- so the two-term identity is
    exercised where a one-off exponent error cannot hide. *)
Example twt3_nc_is_7 : nc twt3 3 + bl_count twt3 3 = 7.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Example twt3_valid : ValidLengths twt3 3.
Proof.
  apply (valid_lengths_of_nc twt3 3 twt3_ub).
  rewrite twt3_nc_is_7. apply Nat.leb_le. vm_compute. reflexivity.
Qed.

(** ...and through the per-level route, independently. *)
Example twt3_valid_by_levels : ValidLengths twt3 3.
Proof.
  apply (valid_lengths_by_levels twt3 3 twt3_ub).
  intros b Hb Hprev.
  do 3 (destruct b as [|b]; [vm_compute; lia|]). lia.
Qed.

(** NEGATIVE CONTROL ONE STEP AWAY: two more 3-bit codes and the sum is 9 > 8.
    The nearest failing vector, not an extreme one -- so the positive above is
    discriminating at the boundary rather than merely inside it. *)
Definition twt3_over : list nat := [3;3;3;3;3;3;3;0;0;0;2].

Example twt3_over_sum_is_9 : kraft_sum twt3_over 3 = 9.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Example twt3_over_rejected : valid_lengths_b twt3_over 3 = false.
Proof. vm_compute. reflexivity. Qed.

Example twt3_over_not_valid : ~ ValidLengths twt3_over 3.
Proof.
  intro HV.
  assert (Hub : forall len, In len twt3_over -> len <= 3)
    by (intros len Hin; unfold twt3_over in Hin; cbn in Hin; lia).
  apply (valid_lengths_iff_nc twt3_over 3 Hub) in HV.
  apply Nat.leb_le in HV.
  assert (E : Nat.leb (nc twt3_over 3 + bl_count twt3_over 3) (2 ^ 3) = false)
    by (vm_compute; reflexivity).
  rewrite E in HV. discriminate.
Qed.

Definition twt3_exact : list nat := [3;3;3;3;3;3;0;0;0;0;2].

Example twt3_exact_sum_is_8 : kraft_sum twt3_exact 3 = 8.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Example twt3_exact_valid : valid_lengths_b twt3_exact 3 = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions kraft_tail_vanishes.
Print Assumptions kraft_sum_from_hist.
Print Assumptions kraft_sum_hist.
Print Assumptions kraft_from_histogram.
Print Assumptions kraft_to_histogram.
Print Assumptions kraft_sum_is_nc.
Print Assumptions valid_lengths_iff_nc.
Print Assumptions valid_lengths_of_nc.
Print Assumptions nc_bound_by_levels.
Print Assumptions nc_level_step.
Print Assumptions valid_lengths_by_levels.
Print Assumptions skew_valid_by_levels.
Print Assumptions skew_over_level_15_overfull.
Print Assumptions skew_nc_agrees_with_sum.
Print Assumptions skew_over_not_valid_via_nc.
Print Assumptions skew_valid.
Print Assumptions skew_over_not_valid.
Print Assumptions cl7_valid_at_7.
Print Assumptions twt3_valid.
Print Assumptions twt3_valid_by_levels.
Print Assumptions twt3_over_not_valid.
Print Assumptions twt3_exact_valid.
