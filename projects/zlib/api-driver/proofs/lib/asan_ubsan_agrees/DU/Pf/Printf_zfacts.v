(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





 *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma Zrange_forallb : forall (P : Z -> bool) (lo : Z) (n : nat),
  forallb P (map (fun k => lo + Z.of_nat k) (seq 0 n)) = true ->
  forall c, lo <= c < lo + Z.of_nat n -> P c = true.
Proof.
  intros P lo n H c Hc. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat (c - lo)). split; [lia|]. apply in_seq. lia.
Qed.

Notation M64 := 18446744073709551615.

(** [(unsigned)(c-'0') <= 9] *)
Lemma digit_testb : forall c, 0 <= c < 0 + Z.of_nat 256 ->
  Bool.eqb (Z.land (c + -48) M64 <=? 9) (is_digit c) = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma digit_test : forall c, 0 <= c < 256 -> (Z.land (c + -48) M64 <= 9 <-> is_digit c = true).
Proof.
  intros c Hc. pose proof (digit_testb c ltac:(cbn; lia)) as E.
  destruct (Z.leb_spec0 (Z.land (c + -48) M64) 9); destruct (is_digit c); cbn in E; try discriminate.
  all: split; intros; first [reflexivity | assumption | discriminate | lia].
Qed.
Lemma digit_range : forall c, is_digit c = true <-> 48 <= c <= 57.
Proof. intros c. unfold is_digit. rewrite andb_true_iff, !Z.leb_le. lia. Qed.

(** [(unsigned)(c-' ') < 32] *)
Lemma sp_testb : forall c, 0 <= c < 0 + Z.of_nat 256 ->
  Bool.eqb (Z.land (c + -32) M64 <? 32) ((32 <=? c) && (c <? 64)) = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma sp_test : forall c, 0 <= c < 256 -> (Z.land (c + -32) M64 < 32 <-> 32 <= c < 64).
Proof.
  intros c Hc. pose proof (sp_testb c ltac:(cbn; lia)) as E.
  destruct (Z.ltb_spec0 (Z.land (c + -32) M64) 32); destruct (Z.leb_spec0 32 c); destruct (Z.ltb_spec0 c 64); cbn in E; try discriminate; lia.
Qed.

(** the flag bit [1U << (c-' ')] (sllw) and its FLAGMASK test *)
Definition flagw (c : Z) : Z := Z.land (bv_swrap 32 (Z.shiftl 1 ((c + -32) mod 32))) M64.

Lemma flag_noneb : forall c, 32 <= c < 32 + Z.of_nat 32 ->
  Bool.eqb (Z.land (flagw c) 75913 =? 0) (match flag_bit c with None => true | Some _ => false end) = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma flag_none : forall c, 32 <= c < 64 -> (Z.land (flagw c) 75913 = 0 <-> flag_bit c = None).
Proof.
  intros c Hc. pose proof (flag_noneb c ltac:(cbn; lia)) as E.
  destruct (Z.eqb_spec (Z.land (flagw c) 75913) 0); destruct (flag_bit c); cbn in E; try discriminate.
  all: split; intros; first [reflexivity | assumption | discriminate | congruence | lia].
Qed.
Lemma flag_someb : forall c, 32 <= c < 32 + Z.of_nat 32 ->
  match flag_bit c with None => true | Some b => (flagw c =? b) && (0 <=? b) && (b <? 131072) end = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma flag_some : forall c b, 32 <= c < 64 -> flag_bit c = Some b -> flagw c = b /\ 0 <= b < 131072.
Proof.
  intros c b Hc Hb. pose proof (flag_someb c ltac:(cbn; lia)) as E. rewrite Hb in E.
  rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3]. apply Z.eqb_eq in E1. apply Z.leb_le in E2. apply Z.ltb_lt in E3. lia.
Qed.
Lemma flag_bit_range : forall c, flag_bit c <> None -> 32 <= c < 64.
Proof.
  intros c H. unfold flag_bit in H.
  destruct (Z.leb_spec0 32 c); destruct (Z.ltb_spec0 c 64); cbn in H; try lia; exfalso; apply H; reflexivity.
Qed.

(** the accumulated flags stay below 2^17 *)
Lemma lor_bound17 : forall a b, 0 <= a < 131072 -> 0 <= b < 131072 -> 0 <= Z.lor a b < 131072.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  change 131072 with (2^17) in *.
  destruct (Z.eq_dec a 0) as [->|]; [rewrite Z.lor_0_l; lia|].
  destruct (Z.eq_dec b 0) as [->|]; [rewrite Z.lor_0_r; lia|].
  apply Z.log2_lt_cancel. rewrite Z.log2_lor by lia. rewrite Z.log2_pow2 by lia. apply Z.max_lub_lt; apply Z.log2_lt_pow2; lia.
Qed.

(** parse_flags characterised by the run of flag characters *)
Lemma parse_flags_cons_some : forall c s fl b, flag_bit c = Some b -> parse_flags (c :: s) fl = parse_flags s (Z.lor fl b).
Proof. intros c s fl b H. cbn. rewrite H. reflexivity. Qed.
Lemma parse_flags_cons_none : forall c s fl, flag_bit c = None -> parse_flags (c :: s) fl = (fl, c :: s).
Proof. intros c s fl H. cbn. rewrite H. reflexivity. Qed.
Lemma parse_flags_range : forall s fl, 0 <= fl < 131072 -> 0 <= fst (parse_flags s fl) < 131072.
Proof.
  induction s as [|c s IH]; intros fl Hfl; cbn; [exact Hfl|].
  destruct (flag_bit c) as [b|] eqn:E; [|exact Hfl].
  apply IH. pose proof (flag_some c b (flag_bit_range c ltac:(congruence)) E) as [_ Hb]. apply lor_bound17; lia.
Qed.

(** getint characterised: digits consumed, no overflow at any step *)
Lemma getint_cons_digit : forall c s i, is_digit c = true ->
  getint (c :: s) i = if (214748364 <? i) || (INT_MAX - 10 * i <? c - 48) then None else getint s (10 * i + (c - 48)).
Proof. intros c s i H. cbn [getint]. rewrite H. reflexivity. Qed.
Lemma getint_cons_nondigit : forall c s i, is_digit c = false -> getint (c :: s) i = Some (i, c :: s).
Proof. intros c s i H. cbn [getint]. rewrite H. reflexivity. Qed.
Lemma getint_some_range : forall s i w s', 0 <= i <= INT_MAX -> getint s i = Some (w, s') -> 0 <= w <= INT_MAX.
Proof.
  induction s as [|c s IH]; intros i w s' Hi H; cbn [getint] in H.
  - inversion H; subst. exact Hi.
  - destruct (is_digit c) eqn:D.
    + destruct (214748364 <? i) eqn:E1; [discriminate|]. destruct (INT_MAX - 10 * i <? c - 48) eqn:E2; [discriminate|]. cbn in H.
      apply Z.ltb_ge in E1. apply Z.ltb_ge in E2. apply digit_range in D. unfold INT_MAX in *. eapply IH; [|exact H]. lia.
    + inversion H; subst. exact Hi.
Qed.

(** [a ^ INT_MAX] for 0 <= a <= INT_MAX *)
Lemma lxor_imax : forall x, 0 <= x <= 2147483647 -> Z.lxor x 2147483647 = 2147483647 - x.
Proof.
  intros x Hx. change 2147483647 with (Z.ones 31).
  assert (E : Z.lxor x (Z.ones 31) = (Z.lnot x) mod 2^31).
  { rewrite <- Z.land_ones by lia. apply Z.bits_inj'. intros i Hi.
    rewrite Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases i 31).
    - rewrite Z.ones_spec_low by lia. rewrite xorb_true_r, andb_true_r. reflexivity.
    - rewrite Z.ones_spec_high by lia. rewrite xorb_false_r, andb_false_r.
      destruct (Z.eq_dec x 0) as [->|]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 31; [apply Z.log2_lt_pow2; cbn in *; lia|lia]. }
  rewrite E. unfold Z.ones. rewrite Z.shiftl_1_l. change (Z.pred (2^31)) with (2^31 - 1).
  replace (Z.lnot x) with (-x - 1) by (unfold Z.lnot; lia).
  rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by (cbn in *; lia). lia.
Qed.

(* [comment removed for export] *)
Lemma conv_state_cases : forall s ty ps n, conv_state s = Some (ty, ps, n) ->
  (exists t s', s = t :: s' /\ t <> 108 /\ conv_type t = Some ty /\ ps = BARE /\ n = 1%nat)
  \/ (exists t2 s', s = 108 :: t2 :: s' /\ t2 <> 108 /\ conv_type_l t2 = Some ty /\ ps = LPRE /\ n = 2%nat)
  \/ (exists t3 s', s = 108 :: 108 :: t3 :: s' /\ conv_type_ll t3 = Some ty /\ ps = LLPRE /\ n = 3%nat).
Proof.
  intros s ty ps n H. unfold conv_state in H. destruct s as [|t s1]; [discriminate|].
  destruct (Z.eqb_spec t 108) as [E|NE].
  - destruct s1 as [|t2 s2]; [discriminate|]. destruct (Z.eqb_spec t2 108) as [E2|NE2].
    + destruct s2 as [|t3 s3]; [discriminate|]. destruct (conv_type_ll t3) as [ty'|] eqn:CZ; [|discriminate].
      injection H as <- <- <-. right. right. exists t3, s3. subst t t2. repeat split; first [reflexivity | exact CZ].
    + destruct (conv_type_l t2) as [ty'|] eqn:CZ; [|discriminate].
      injection H as <- <- <-. right. left. exists t2, s2. subst t. repeat split; first [reflexivity | exact NE2 | exact CZ].
  - destruct (conv_type t) as [ty'|] eqn:CT; [|discriminate]. injection H as <- <- <-.
    left. exists t, s1. repeat split; first [reflexivity | exact NE | exact CT].
Qed.

(** the shape of a successful [parse_dir] *)
Lemma parse_dir_shape : forall s d rest, parse_dir s = Some (d, rest) ->
  match s with c0 :: c0b :: _ => is_digit c0 && (c0b =? 36) = false | [c0] => is_digit c0 = false | [] => True end /\
  let (fl, s1) := parse_flags s 0 in
  d_fl d = fl /\
  exists c1 s1b, s1 = c1 :: s1b /\ c1 <> 42 /\
  exists s2, getint s1 0 = Some (d_w d, s2) /\
  exists c2 s2b, s2 = c2 :: s2b /\
  exists ps n,
  ( (c2 <> 46 /\ d_p d = -1 /\ d_xp d = false /\ conv_state s2 = Some (d_ty d, ps, n) /\ d_t d = nth (n - 1)%nat s2 0 /\ rest = skipn n s2)
  \/ (c2 = 46 /\ d_xp d = true /\ exists c3 s3b, s2b = c3 :: s3b /\ c3 <> 42 /\
      exists s3, getint s2b 0 = Some (d_p d, s3) /\ conv_state s3 = Some (d_ty d, ps, n) /\ d_t d = nth (n - 1)%nat s3 0 /\ rest = skipn n s3) ).
Proof.
  intros s d rest H. unfold parse_dir in H.
  split. { destruct s as [|c0 [|c0b s0]]; try exact I. { destruct (is_digit c0); [discriminate|reflexivity]. } destruct (is_digit c0 && (c0b =? 36)); [discriminate|reflexivity]. }
  match type of H with (if ?pp then None else _) = _ => destruct pp; [discriminate|] end.
  destruct (parse_flags s 0) as [fl s1].
  destruct s1 as [|c1 s1b]; [discriminate|].
  destruct (Z.eqb_spec c1 42) as [E42|N42]; [discriminate|].
  destruct (getint (c1 :: s1b) 0) as [[w s2]|] eqn:G; [|discriminate].
  destruct s2 as [|c2 s2b]; [discriminate|].
  destruct (Z.eqb_spec c2 46) as [E46|N46].
  - destruct s2b as [|c3 s3b]; [discriminate|]. destruct (Z.eqb_spec c3 42) as [E42'|N42']; [discriminate|].
    destruct (getint (c3 :: s3b) 0) as [[p s3]|] eqn:G2; [|discriminate].
    destruct (conv_state s3) as [[[ty ps] n]|] eqn:CS; [|discriminate].
    injection H as <- <-. cbn. split; [reflexivity|]. exists c1, s1b. split; [reflexivity|]. split; [exact N42|].
    exists (c2 :: c3 :: s3b). split; [first [reflexivity | exact G]|]. exists c2, (c3 :: s3b). split; [reflexivity|].
    exists ps, n.
    right. split; [exact E46|]. split; [reflexivity|]. exists c3, s3b. split; [reflexivity|]. split; [exact N42'|].
    exists s3. split; [first [reflexivity | exact G2]|]. split; [exact CS|]. split; reflexivity.
  - destruct (conv_state (c2 :: s2b)) as [[[ty ps] n]|] eqn:CS; [|discriminate]. injection H as <- <-. cbn - [conv_state].
    split; [reflexivity|]. exists c1, s1b. split; [reflexivity|]. split; [exact N42|].
    exists (c2 :: s2b). split; [first [reflexivity | exact G]|]. exists c2, s2b. split; [reflexivity|].
    exists ps, n.
    left. split; [exact N46|]. repeat split; first [reflexivity | exact CS].
Qed.

(** the parse helpers return suffixes *)
Lemma parse_flags_suffix : forall s acc fl s1, parse_flags s acc = (fl, s1) -> exists n, s1 = skipn n s /\ (n <= length s)%nat.
Proof.
  induction s as [|c s IH]; intros acc fl s1 H; cbn in H.
  - injection H as _ <-. exists 0%nat. split; [reflexivity | cbn; lia].
  - destruct (flag_bit c) as [b|].
    + destruct (IH _ _ _ H) as (n & -> & Hn). exists (S n). split; [reflexivity | cbn; lia].
    + injection H as _ <-. exists 0%nat. split; [reflexivity | cbn; lia].
Qed.
Lemma getint_suffix : forall s acc w s1, getint s acc = Some (w, s1) -> exists n, s1 = skipn n s /\ (n <= length s)%nat.
Proof.
  induction s as [|c s IH]; intros acc w s1 H; cbn [getint] in H.
  - injection H as _ <-. exists 0%nat. split; [reflexivity | cbn; lia].
  - destruct (is_digit c).
    + destruct (_ || _); [discriminate|]. destruct (IH _ _ _ H) as (n & -> & Hn). exists (S n). split; [reflexivity | cbn; lia].
    + injection H as _ <-. exists 0%nat. split; [reflexivity | cbn; lia].
Qed.

(** the conversion classes: type code (states[BARE]) and switch target per character *)
Definition STATES0 : list Z :=
  [25; 0; 11; 0; 25; 25; 25; 0; 0; 0; 0; 5; 0; 0; 0; 0; 0; 0; 9; 0; 0; 0; 0; 11; 0; 0; 0; 0; 0; 0; 0; 0; 25; 0; 10; 10; 25; 25; 25; 3; 10; 7; 0; 1; 27; 9; 11; 24; 0; 0; 9; 6; 11; 0; 0; 11; 0; 6].
Lemma conv_type_range : forall t ty, conv_type t = Some ty -> 65 <= t <= 122.
Proof.
  intros t ty H. unfold conv_type in H.
  repeat match type of H with (if ?c then _ else _) = _ => destruct c eqn:?; [try (injection H as <-)|] end; try discriminate;
  repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E | E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] end; try lia.
Qed.
Lemma states0_conv : forall t ty, conv_type t = Some ty -> znth STATES0 (t - 65) = ty.
Proof.
  intros t ty H. unfold conv_type in H.
  repeat match type of H with (if ?c then _ else _) = _ => destruct c eqn:?; [injection H as <-|] end; try discriminate;
  repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E; subst; reflexivity | E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] end.
Qed.
(** switch(t) targets (jump table @       , entries relative to it) *)
(* unused in this slice, removed at assembly: conv_target *)
Lemma conv_type_ty : forall t ty, conv_type t = Some ty -> ty = 9 \/ ty = 10 \/ ty = 11 \/ ty = 25.
Proof.
  intros t ty H. unfold conv_type, T_PTR, T_INT, T_UINT, T_DBL in H.
  repeat match type of H with (if ?c then _ else _) = _ => destruct c; [injection H as <-; lia|] end. discriminate.
Qed.

(* [comment removed for export] *)
Definition STATES1 : list Z :=
  [25; 0; 0; 0; 25; 25; 25; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 14; 0; 0; 0; 0; 0; 0; 0; 0; 25; 0; 11; 13; 25; 25; 25; 0; 13; 0; 0; 2; 0; 9; 14; 0; 0; 0; 9; 0; 14; 0; 0; 14; 0; 0].
Definition STATES2 : list Z :=
  [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 12; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 19; 0; 0; 0; 0; 19; 0; 0; 0; 0; 9; 12; 0; 0; 0; 0; 0; 12; 0; 0; 12; 0; 0].
Lemma conv_type_l_inv : forall t ty, conv_type_l t = Some ty ->
  ((t = 100 \/ t = 105) /\ ty = T_LONG) \/ ((t = 117 \/ t = 120 \/ t = 88) /\ ty = T_ULONG).
Proof.
  intros t ty H. unfold conv_type_l in H.
  repeat match type of H with (if ?c then _ else _) = _ => destruct c eqn:?; [injection H as <-|] end; try discriminate H;
  repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end; subst; auto 10.
Qed.
Lemma conv_type_ll_inv : forall t ty, conv_type_ll t = Some ty ->
  ((t = 100 \/ t = 105) /\ ty = T_LLONG) \/ ((t = 117 \/ t = 120 \/ t = 88) /\ ty = T_ULLONG).
Proof.
  intros t ty H. unfold conv_type_ll in H.
  repeat match type of H with (if ?c then _ else _) = _ => destruct c eqn:?; [injection H as <-|] end; try discriminate H;
  repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end; subst; auto 10.
Qed.
Lemma conv_type_l_range : forall t ty, conv_type_l t = Some ty -> 65 <= t <= 122.
Proof. intros t ty H. destruct (conv_type_l_inv t ty H) as [[[-> | ->] _] | [[-> | [-> | ->]] _]]; lia. Qed.
Lemma conv_type_ll_range : forall t ty, conv_type_ll t = Some ty -> 65 <= t <= 122.
Proof. intros t ty H. destruct (conv_type_ll_inv t ty H) as [[[-> | ->] _] | [[-> | [-> | ->]] _]]; lia. Qed.
Lemma states1_conv : forall t ty, conv_type_l t = Some ty -> znth STATES1 (t - 65) = ty.
Proof. intros t ty H. destruct (conv_type_l_inv t ty H) as [[[-> | ->] ->] | [[-> | [-> | ->]] ->]]; reflexivity. Qed.
Lemma states2_conv : forall t ty, conv_type_ll t = Some ty -> znth STATES2 (t - 65) = ty.
Proof. intros t ty H. destruct (conv_type_ll_inv t ty H) as [[[-> | ->] ->] | [[-> | [-> | ->]] ->]]; reflexivity. Qed.
Lemma states0_l : znth STATES0 (108 - 65) = LPRE.
Proof. reflexivity. Qed.
Lemma states1_l : znth STATES1 (108 - 65) = LLPRE.
Proof. reflexivity. Qed.
(** every pop type a [conv_state] yields *)
Lemma conv_state_ty : forall s ty ps n, conv_state s = Some (ty, ps, n) ->
  ty = 9 \/ ty = 10 \/ ty = 11 \/ ty = 25 \/ ty = 12 \/ ty = 13 \/ ty = 14 \/ ty = 19.
Proof.
  intros s ty ps n H.
  destruct (conv_state_cases _ _ _ _ H) as [(t & s' & _ & _ & CT & _ & _) | [(t2 & s' & _ & _ & CL & _ & _) | (t3 & s' & _ & CLL & _ & _)]].
  - pose proof (conv_type_ty _ _ CT). lia.
  - destruct (conv_type_l_inv _ _ CL) as [[_ ->] | [_ ->]]; unfold T_LONG, T_ULONG; lia.
  - destruct (conv_type_ll_inv _ _ CLL) as [[_ ->] | [_ ->]]; unfold T_LLONG, T_ULLONG; lia.
Qed.

Lemma land_M64_neg : forall x, - 2^64 <= x < 0 -> Z.land x 18446744073709551615 = x + 2^64.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite <- (Z.mod_add x 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

(** printf_core's [fl &= ~ZERO_PAD] mask and its LEFT_ADJ test [slli 50; bgez] *)
Lemma nzmask_bits : forall n, 0 <= n < 0 + Z.of_nat 64 -> Bool.eqb (Z.testbit 18446744073709486079 n) (negb (Z.testbit 65536 n)) = true.
Proof. apply Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma nzmask_eq : forall fl, 0 <= fl < 131072 -> Z.land fl 18446744073709486079 = Z.land fl (Z.lnot 65536).
Proof.
  intros fl Hfl. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, Z.lnot_spec by lia.
  destruct (Z.lt_ge_cases n 64).
  - pose proof (nzmask_bits n ltac:(cbn; lia)) as E. destruct (Z.testbit 18446744073709486079 n), (Z.testbit 65536 n); cbn in E; try discriminate; reflexivity.
  - replace (Z.testbit fl n) with false; [reflexivity|]. symmetry.
    destruct (Z.eq_dec fl 0) as [->|]; [apply Z.bits_0|]. apply Z.bits_above_log2; [lia|].
    apply Z.lt_le_trans with 17%Z; [apply Z.log2_lt_pow2; cbn in *; lia|lia].
Qed.
(* unused in this slice, removed at assembly: land_bound *)
