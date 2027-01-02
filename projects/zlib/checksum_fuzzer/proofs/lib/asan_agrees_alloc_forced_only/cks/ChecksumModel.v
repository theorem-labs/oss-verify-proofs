(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines
   stand once at the top; lines that got too long are broken; a new comment says what the modules hold; the proofs are
   the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/cks/CkXt.v,
   sha256 74e9d89f415c3d046268b5976b616273fb855fc363dcf03b63549020c9dbd51b;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/cks/CkMultmodp.v,
   sha256 1e3be4cfc13eb8ef9d1595bdecd3398256a6deaa103b3b37b3c2c1eab78c0db6. *)
(* 2 modules, each named after the file that it was; other files name them ChecksumModel.<module>. What they hold:
   - the arithmetic behind crc32 and crc32's combine functions, whose model is in cks/CkModel.v: CkXt, CkMultmodp. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool btauto.Btauto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module CkXt.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.btauto.Btauto.
Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Local Open Scope Z_scope.



Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition xt (c : Z) : Z := Z.lxor (Z.shiftr c 1) (if Z.odd c then POLY else 0).

Lemma bstep_xt : forall b, bstep b = xt b.
Proof. intros b. unfold bstep, xt. destruct (Z.odd b); [reflexivity | now rewrite Z.lxor_0_r]. Qed.

Fixpoint xtn (n : nat) (c : Z) : Z :=
  match n with O => c | S k => xtn k (xt c) end.

Lemma xtn_O : forall c, xtn 0 c = c. Proof. reflexivity. Qed.
Lemma xtn_S : forall n c, xtn (S n) c = xtn n (xt c). Proof. reflexivity. Qed.

Lemma xtn_add : forall m n c, xtn (m + n) c = xtn n (xtn m c).
Proof.
  induction m as [|m IH]; intros n c; cbn; [reflexivity | apply IH].
Qed.

Lemma xtn_S_out : forall n c, xtn (S n) c = xt (xtn n c).
Proof.
  intros n c. replace (S n) with (n + 1)%nat by lia.
  rewrite xtn_add. reflexivity.
Qed.


Lemma odd_lxor : forall a b, Z.odd (Z.lxor a b) = xorb (Z.odd a) (Z.odd b).
Proof.
  intros a b. rewrite <- !Z.bit0_odd. rewrite Z.lxor_spec. reflexivity.
Qed.

Lemma shiftr_lxor : forall a b n,
  Z.shiftr (Z.lxor a b) n = Z.lxor (Z.shiftr a n) (Z.shiftr b n).
Proof.
  intros a b n. apply Z.bits_inj'. intros m Hm.
  rewrite Z.lxor_spec, !Z.shiftr_spec, Z.lxor_spec by lia. reflexivity.
Qed.

Lemma xt_xor : forall a b, xt (Z.lxor a b) = Z.lxor (xt a) (xt b).
Proof.
  intros a b. unfold xt. rewrite shiftr_lxor, odd_lxor.
  destruct (Z.odd a), (Z.odd b); cbn [xorb];
    apply Z.bits_inj'; intros m Hm;
    rewrite ?Z.lxor_spec, ?Z.bits_0; btauto.
Qed.

Lemma xtn_xor : forall n a b, xtn n (Z.lxor a b) = Z.lxor (xtn n a) (xtn n b).
Proof.
  induction n as [|n IH]; intros a b; cbn; [reflexivity|].
  rewrite xt_xor. apply IH.
Qed.

Lemma xt_0 : xt 0 = 0. Proof. reflexivity. Qed.

Lemma xtn_0 : forall n, xtn n 0 = 0.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [xtn]. rewrite xt_0. exact IH. Qed.


Lemma lxor_bound32 : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.lxor a b < 4294967296.
Proof.
  intros a b Ha Hb.
  assert (Hn : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  split; [exact Hn|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|Hz]; [rewrite E; lia|].
  replace 4294967296 with (2 ^ 32) by reflexivity.
  apply (proj2 (Z.log2_lt_pow2 (Z.lxor a b) 32 ltac:(lia))).
  eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
  apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [E|Ha0]; [rewrite E; cbn; lia|].
    apply (proj1 (Z.log2_lt_pow2 a 32 ltac:(lia))). cbn. lia.
  - destruct (Z.eq_dec b 0) as [E|Hb0]; [rewrite E; cbn; lia|].
    apply (proj1 (Z.log2_lt_pow2 b 32 ltac:(lia))). cbn. lia.
Qed.

Lemma xt_range : forall c, 0 <= c < 4294967296 -> 0 <= xt c < 4294967296.
Proof.
  intros c Hc. unfold xt.
  assert (H1 : 0 <= Z.shiftr c 1 < 4294967296).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
    apply Z.le_lt_trans with c; [apply Z.div_le_upper_bound; lia | lia]. }
  destruct (Z.odd c).
  - apply lxor_bound32; [exact H1 | unfold POLY; lia].
  - rewrite Z.lxor_0_r. exact H1.
Qed.

Lemma xtn_range : forall n c, 0 <= c < 4294967296 -> 0 <= xtn n c < 4294967296.
Proof.
  induction n as [|n IH]; intros c Hc; cbn; [exact Hc | apply IH, xt_range, Hc].
Qed.


Lemma xt_even : forall v, 0 <= v -> Z.odd v = false -> xt v = Z.shiftr v 1.
Proof. intros v _ Hv. unfold xt. rewrite Hv. apply Z.lxor_0_r. Qed.

Lemma odd_shiftl_S : forall b k, 0 <= b -> Z.odd (Z.shiftl b (Z.of_nat (S k))) = false.
Proof.
  intros b k Hb. rewrite <- Z.bit0_odd, Z.shiftl_spec_low by lia. reflexivity.
Qed.

Lemma shiftr_shiftl_S : forall b k, 0 <= b ->
  Z.shiftr (Z.shiftl b (Z.of_nat (S k))) 1 = Z.shiftl b (Z.of_nat k).
Proof.
  intros b k Hb. rewrite Z.shiftr_shiftl_l by lia.
  f_equal. lia.
Qed.

Lemma xtn_shiftl : forall k m b, 0 <= b ->
  xtn k (Z.shiftl b (Z.of_nat (k + m))) = Z.shiftl b (Z.of_nat m).
Proof.
  induction k as [|k IH]; intros m b Hb; cbn [xtn].
  - f_equal.
  - replace (S k + m)%nat with (S (k + m)) by lia.
    rewrite xt_even by
      (first [ apply Z.shiftl_nonneg; exact Hb | apply odd_shiftl_S; exact Hb ]).
    rewrite shiftr_shiftl_S by exact Hb. apply IH. exact Hb.
Qed.

Corollary xtn_shiftl_exact : forall k b, 0 <= b ->
  xtn k (Z.shiftl b (Z.of_nat k)) = b.
Proof.
  intros k b Hb.
  replace (Z.of_nat k) with (Z.of_nat (k + 0)) by (f_equal; lia).
  rewrite (xtn_shiftl k 0 b Hb). cbn [Z.of_nat]. apply Z.shiftl_0_r.
Qed.

Lemma xtn_shifted_byte : forall n k b, 0 <= b -> (k <= n)%nat ->
  xtn n (Z.shiftl b (Z.of_nat k)) = xtn (n - k) b.
Proof.
  intros n k b Hb Hk.
  replace n with (k + (n - k))%nat at 1 by lia.
  rewrite xtn_add, xtn_shiftl_exact by exact Hb. reflexivity.
Qed.


Definition byteZ (c : Z) (k : nat) : Z :=
  Z.land (Z.shiftr c (8 * Z.of_nat k)) 255.

Lemma byteZ_range : forall c k, 0 <= byteZ c k < 256.
Proof.
  intros c k. unfold byteZ.
  replace 255 with (Z.ones 8) by reflexivity.
  rewrite Z.land_ones by lia.
  change (2 ^ 8) with 256. apply Z.mod_pos_bound. lia.
Qed.

Definition crc_tab (n : Z) : Z := xtn 8 n.

Definition crc_step (c b : Z) : Z := xtn 8 (Z.lxor c b).

Definition crc_fold (c : Z) (bs : list Z) : Z := fold_left crc_step bs c.

Definition crc32_math (init : Z) (bs : list Z) : Z :=
  Z.lxor (crc_fold (Z.lxor init M32) bs) M32.

Lemma crc_fold_nil : forall c, crc_fold c [] = c. Proof. reflexivity. Qed.
Lemma crc_fold_cons : forall c b bs, crc_fold c (b :: bs) = crc_fold (crc_step c b) bs.
Proof. reflexivity. Qed.
Lemma crc_fold_app : forall bs cs c, crc_fold c (bs ++ cs) = crc_fold (crc_fold c bs) cs.
Proof. intros bs cs c. unfold crc_fold. apply fold_left_app. Qed.

Lemma crc_fold_range : forall bs c, 0 <= c < 4294967296 ->
  (forall b, In b bs -> 0 <= b < 256) -> 0 <= crc_fold c bs < 4294967296.
Proof.
  induction bs as [|b bs IH]; intros c Hc Hb; [exact Hc|].
  rewrite crc_fold_cons. apply IH.
  - unfold crc_step. apply xtn_range. apply lxor_bound32; [exact Hc|].
    assert (Hb0 : 0 <= b < 256) by (apply Hb; left; reflexivity). lia.
  - intros x Hx. apply Hb. right. exact Hx.
Qed.


Definition wordLE (b0 b1 b2 b3 : Z) : Z :=
  Z.lxor b0 (Z.lxor (Z.shiftl b1 8) (Z.lxor (Z.shiftl b2 16) (Z.shiftl b3 24))).

Lemma xtn_wordLE : forall n b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 -> (24 <= n)%nat ->
  xtn n (wordLE b0 b1 b2 b3)
  = Z.lxor (xtn n b0)
      (Z.lxor (xtn (n - 8) b1) (Z.lxor (xtn (n - 16) b2) (xtn (n - 24) b3))).
Proof.
  intros n b0 b1 b2 b3 H0 H1 H2 H3 Hn. unfold wordLE.
  rewrite !xtn_xor.
  replace 8 with (Z.of_nat 8) by reflexivity.
  replace 16 with (Z.of_nat 16) by reflexivity.
  replace 24 with (Z.of_nat 24) by reflexivity.
  rewrite (xtn_shifted_byte n 8 b1) by (assumption || lia).
  rewrite (xtn_shifted_byte n 16 b2) by (assumption || lia).
  rewrite (xtn_shifted_byte n 24 b3) by (assumption || lia).
  reflexivity.
Qed.

Theorem crc_step4 : forall c b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  crc_step (crc_step (crc_step (crc_step c b0) b1) b2) b3
  = xtn 32 (Z.lxor c (wordLE b0 b1 b2 b3)).
Proof.
  intros c b0 b1 b2 b3 H0 H1 H2 H3. unfold crc_step.
  rewrite (xtn_xor 32 c (wordLE b0 b1 b2 b3)).
  rewrite (xtn_wordLE 32 b0 b1 b2 b3) by (assumption || lia).
  cbn [Nat.sub].
  rewrite !xtn_xor, <- !xtn_add.
  cbn [Nat.add].
  rewrite !Z.lxor_assoc. reflexivity.
Qed.

Definition braid_tab (k : nat) (i : Z) : Z := xtn ((23 - k) * 8) (Z.shiftl i 24).

Lemma braid_tab_alt : forall k i, 0 <= i -> (k <= 3)%nat ->
  braid_tab k i = xtn ((23 - k) * 8 - 24) i.
Proof.
  intros k i Hi Hk. unfold braid_tab.
  replace 24 with (Z.of_nat 24) by reflexivity.
  rewrite (xtn_shifted_byte ((23 - k) * 8) 24 i) by (assumption || lia).
  reflexivity.
Qed.

Definition braid_round4 (b0 b1 b2 b3 : Z) : Z :=
  Z.lxor (braid_tab 0 b0)
    (Z.lxor (braid_tab 1 b1) (Z.lxor (braid_tab 2 b2) (braid_tab 3 b3))).

Theorem braid_round4_xtn : forall b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  braid_round4 b0 b1 b2 b3 = xtn 160 (wordLE b0 b1 b2 b3).
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3. unfold braid_round4.
  rewrite !braid_tab_alt by (assumption || lia).
  rewrite (xtn_wordLE 160 b0 b1 b2 b3) by (assumption || lia).
  cbn [Nat.sub Nat.mul]. reflexivity.
Qed.

Definition absorb4 (c w : Z) : Z := xtn 32 (Z.lxor c w).

Lemma braid_round4_absorb : forall c b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  xtn 128 (absorb4 c (wordLE b0 b1 b2 b3))
  = xtn 160 (Z.lxor c (wordLE b0 b1 b2 b3)).
Proof.
  intros. unfold absorb4. rewrite <- xtn_add. reflexivity.
Qed.


Lemma testbit_high : forall v n m, 0 <= v < 2 ^ n -> 0 <= n <= m ->
  Z.testbit v m = false.
Proof.
  intros v n m Hv Hm.
  destruct (Z.eq_dec v 0) as [E|Hv0]; [rewrite E; apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|].
  assert (Z.log2 v < n) by (apply (proj1 (Z.log2_lt_pow2 v n ltac:(lia))); lia).
  lia.
Qed.

Lemma land_shiftl_disj : forall x y k, 0 <= x < 2 ^ k -> 0 <= k -> 0 <= y ->
  Z.land x (Z.shiftl y k) = 0.
Proof.
  intros x y k Hx Hk Hy. apply Z.bits_inj'. intros m Hm.
  rewrite Z.land_spec, Z.bits_0, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec m k) as [Hlt|Hge].
  - rewrite (Z.testbit_neg_r y (m - k)) by lia. apply Bool.andb_false_r.
  - rewrite (testbit_high x k m Hx) by lia. reflexivity.
Qed.

Lemma lxor_shiftl_add : forall a b k, 0 <= k -> 0 <= a < 2 ^ k -> 0 <= b ->
  Z.lxor a (Z.shiftl b k) = a + 2 ^ k * b.
Proof.
  intros a b k Hk Ha Hb. rewrite <- Z.add_nocarry_lxor.
  - rewrite Z.shiftl_mul_pow2 by lia. lia.
  - apply land_shiftl_disj; [exact Ha | exact Hk | exact Hb].
Qed.

Lemma wordLE_sum : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  wordLE b0 b1 b2 b3 = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3. unfold wordLE.
  replace (Z.shiftl b3 24) with (Z.shiftl (Z.shiftl b3 8) 16) by (rewrite Z.shiftl_shiftl by lia; reflexivity).
  rewrite <- (Z.shiftl_lxor b2 (Z.shiftl b3 8) 16).
  rewrite (lxor_shiftl_add b2 b3 8) by (change (2 ^ 8) with 256; lia).
  replace (Z.shiftl (b2 + 2 ^ 8 * b3) 16) with (Z.shiftl (Z.shiftl (b2 + 2 ^ 8 * b3) 8) 8)
    by (rewrite Z.shiftl_shiftl by lia; reflexivity).
  rewrite <- (Z.shiftl_lxor b1 _ 8).
  rewrite (lxor_shiftl_add b1 (b2 + 2 ^ 8 * b3) 8) by (change (2 ^ 8) with 256; lia).
  rewrite (lxor_shiftl_add b0 _ 8) by (change (2 ^ 8) with 256; lia).
  change (2 ^ 8) with 256. lia.
Qed.

Lemma byteZ_divmod : forall v k, byteZ v k = (v / 2 ^ (8 * Z.of_nat k)) mod 256.
Proof.
  intros v k. unfold byteZ. change 255 with (Z.ones 8).
  rewrite Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma wordLE_bytes : forall v, 0 <= v < 4294967296 ->
  wordLE (byteZ v 0) (byteZ v 1) (byteZ v 2) (byteZ v 3) = v.
Proof.
  intros v Hv.
  assert (B0 : byteZ v 0 = v mod 256).
  { rewrite byteZ_divmod. change (2 ^ (8 * Z.of_nat 0)) with 1. rewrite Z.div_1_r. reflexivity. }
  assert (B1 : byteZ v 1 = (v / 256) mod 256).
  { rewrite byteZ_divmod. change (2 ^ (8 * Z.of_nat 1)) with 256. reflexivity. }
  assert (B2 : byteZ v 2 = (v / 65536) mod 256).
  { rewrite byteZ_divmod. change (2 ^ (8 * Z.of_nat 2)) with 65536. reflexivity. }
  assert (B3 : byteZ v 3 = (v / 16777216) mod 256).
  { rewrite byteZ_divmod. change (2 ^ (8 * Z.of_nat 3)) with 16777216. reflexivity. }
  pose proof (Z.mod_pos_bound v 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (v / 256) 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (v / 65536) 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (v / 16777216) 256 ltac:(lia)).
  rewrite wordLE_sum by (rewrite ?B0, ?B1, ?B2, ?B3; lia).
  rewrite B0, B1, B2, B3.
  assert (E1 : v = 256 * (v / 256) + v mod 256) by (apply Z.div_mod; lia).
  assert (E2 : v / 256 = 256 * (v / 65536) + (v / 256) mod 256).
  { replace (v / 65536) with (v / 256 / 256) by (rewrite Z.div_div by lia; reflexivity).
    apply Z.div_mod. lia. }
  assert (E3 : v / 65536 = 256 * (v / 16777216) + (v / 65536) mod 256).
  { replace (v / 16777216) with (v / 65536 / 256) by (rewrite Z.div_div by lia; reflexivity).
    apply Z.div_mod. lia. }
  assert (E4 : (v / 16777216) mod 256 = v / 16777216).
  { apply Z.mod_small. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  lia.
Qed.
End CkXt.

Module CkMultmodp.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.btauto.Btauto.
Import CkTables CkModel CkXt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma forallb_seq_nth : forall (f : nat -> bool) s n i,
  forallb f (seq s n) = true -> (s <= i < s + n)%nat -> f i = true.
Proof.
  intros f s n. revert s. induction n as [|n IH]; intros s i Hf Hi; [lia|].
  cbn [seq forallb] in Hf. apply andb_prop in Hf as [H1 H2].
  destruct (Nat.eq_dec i s) as [->|Hne]; [exact H1|].
  apply (IH (S s)); [exact H2 | lia].
Qed.

Lemma forallb_nth : forall (f : Z -> bool) (l : list Z) d i,
  forallb f l = true -> f d = true -> f (nth i l d) = true.
Proof.
  intros f l d. induction l as [|x l IH]; intros i Hl Hd.
  - destruct i; exact Hd.
  - cbn in Hl. apply andb_prop in Hl as [H1 H2]. destruct i as [|i]; [exact H1 | apply IH; assumption].
Qed.

Ltac xor_ac :=
  cbn [xorb andb orb negb];
  rewrite ?Z.lxor_0_l, ?Z.lxor_0_r, ?Z.lxor_nilpotent;
  first [ reflexivity
        | apply Z.bits_inj'; intros ?n ?Hn; rewrite ?Z.lxor_spec, ?Z.bits_0;
          repeat match goal with |- context [Z.testbit ?x ?m] => generalize (Z.testbit x m); intro end;
          btauto ].

Definition xlin (f : Z -> Z) : Prop := forall a b, f (Z.lxor a b) = Z.lxor (f a) (f b).

Lemma xlin_0 : forall f, xlin f -> f 0 = 0.
Proof.
  intros f Hf. pose proof (Hf 0 0) as H. rewrite Z.lxor_0_l in H.
  rewrite Z.lxor_nilpotent in H. exact H.
Qed.

Lemma pow2_split : forall a n, 0 <= n -> 0 <= a < 2 ^ (n + 1) -> 2 ^ n <= a ->
  a = Z.lxor (a - 2 ^ n) (2 ^ n).
Proof.
  intros a n Hn Ha Hge.
  rewrite <- Z.add_nocarry_lxor.
  - lia.
  - replace (2 ^ n) with (Z.shiftl 1 n) at 2 by (rewrite Z.shiftl_1_l; reflexivity).
    apply land_shiftl_disj; [| lia | lia]. rewrite Z.pow_add_r in Ha by lia. change (2 ^ 1) with 2 in Ha. lia.
Qed.

Lemma xlin_ext : forall f g n, xlin f -> xlin g ->
  (forall j, (j < n)%nat -> f (2 ^ Z.of_nat j) = g (2 ^ Z.of_nat j)) ->
  forall a, 0 <= a < 2 ^ Z.of_nat n -> f a = g a.
Proof.
  intros f g n Hf Hg Hb. induction n as [|n IH]; intros a Ha.
  - assert (a = 0) by (cbn in Ha; lia). subst a. rewrite (xlin_0 f Hf), (xlin_0 g Hg). reflexivity.
  - destruct (Z.lt_ge_cases a (2 ^ Z.of_nat n)) as [Hlt|Hge].
    + apply IH; [intros j Hj; apply Hb; lia | lia].
    + rewrite (pow2_split a (Z.of_nat n)) by (rewrite <- ?Nat2Z.inj_succ; lia).
      rewrite Hf, Hg. f_equal.
      * apply IH; [intros j Hj; apply Hb; lia |].
        rewrite Nat2Z.inj_succ, Z.pow_succ_r in Ha by lia. lia.
      * apply Hb. lia.
Qed.


Lemma xt_nonneg : forall c, 0 <= c -> 0 <= xt c.
Proof.
  intros c Hc. unfold xt. apply Z.lxor_nonneg. rewrite Z.shiftr_nonneg.
  destruct (Z.odd c); unfold POLY; lia.
Qed.

Lemma xtn_nonneg : forall n c, 0 <= c -> 0 <= xtn n c.
Proof. induction n as [|n IH]; intros c Hc; [exact Hc | cbn [xtn]; apply IH, xt_nonneg, Hc]. Qed.

Lemma xt_nz : forall c, 0 <= c < 2 ^ 32 -> xt c = 0 -> c = 0.
Proof.
  intros c Hc H. unfold xt in H.
  assert (Hs : 0 <= Z.shiftr c 1 < 2 ^ 31).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. change (2 ^ 31) with 2147483648. lia. }
  destruct (Z.odd c) eqn:Ho.
  - exfalso.
    assert (Ht : Z.testbit (Z.lxor (Z.shiftr c 1) POLY) 31 = true).
    { rewrite Z.lxor_spec. rewrite (testbit_high (Z.shiftr c 1) 31 31) by lia. reflexivity. }
    rewrite H, Z.bits_0 in Ht. discriminate.
  - rewrite Z.lxor_0_r in H. rewrite Z.shiftr_div_pow2 in H by lia. change (2 ^ 1) with 2 in H.
    pose proof (Zmod_odd c) as Hm. rewrite Ho in Hm. lia.
Qed.

Lemma xtn_nz : forall n c, 0 <= c < 2 ^ 32 -> xtn n c = 0 -> c = 0.
Proof.
  induction n as [|n IH]; intros c Hc H; [exact H|].
  cbn [xtn] in H. apply xt_nz; [exact Hc|]. apply (IH (xt c)); [|exact H].
  apply xt_range. exact Hc.
Qed.

Definition xp (e : nat) : Z := xtn e X0.
Definition xpZ (e : Z) : Z := xp (Z.to_nat e).

Lemma X0_range : 0 <= X0 < 2 ^ 32. Proof. unfold X0. lia. Qed.
Lemma xp_range : forall e, 0 <= xp e < 2 ^ 32.
Proof. intros e. unfold xp. apply (xtn_range e X0 X0_range). Qed.
Lemma xp_nz : forall e, xp e <> 0.
Proof. intros e H. pose proof (xtn_nz e X0 X0_range H). unfold X0 in *. lia. Qed.
Lemma xpZ_range : forall e, 0 <= xpZ e < 2 ^ 32. Proof. intros; apply xp_range. Qed.
Lemma xpZ_nz : forall e, xpZ e <> 0. Proof. intros; apply xp_nz. Qed.

Lemma xp_add : forall e j, xtn j (xp e) = xp (e + j).
Proof. intros. unfold xp. rewrite xtn_add. reflexivity. Qed.

Lemma xtn_xlin : forall n, xlin (xtn n).
Proof. intros n a b. apply xtn_xor. Qed.


Lemma mm_loop_0 : forall a b p,
  mm_loop 0 a b p = if Z.testbit a 0 then Z.lxor p b else p.
Proof.
  intros a b p. cbn [mm_loop Z.of_nat]. change (2 ^ 0) with 1. rewrite Z.mod_1_r.
  cbn [Z.eqb andb]. destruct (Z.testbit a 0); reflexivity.
Qed.

Lemma mm_loop_nohit : forall i a b p, Z.testbit a (Z.of_nat (S i)) = false ->
  mm_loop (S i) a b p = mm_loop i a (bstep b) p.
Proof. intros i a b p H. cbn [mm_loop]. rewrite H. reflexivity. Qed.

Lemma mm_loop_hit : forall i a b p, Z.testbit a (Z.of_nat (S i)) = true ->
  a mod 2 ^ Z.of_nat (S i) <> 0 ->
  mm_loop (S i) a b p = mm_loop i a (bstep b) (Z.lxor p b).
Proof.
  intros i a b p H Hm. cbn [mm_loop]. rewrite H. cbn [andb].
  destruct (Z.eqb_spec (a mod 2 ^ Z.of_nat (S i)) 0); [lia | reflexivity].
Qed.

Lemma mm_loop_exit : forall i a b p, Z.testbit a (Z.of_nat i) = true ->
  a mod 2 ^ Z.of_nat i = 0 ->
  mm_loop i a b p = Z.lxor p b.
Proof.
  intros i a b p H Hm. destruct i as [|i]; cbn [mm_loop]; rewrite H, Hm; reflexivity.
Qed.

Definition mm_inv (i : nat) (a : Z) : Prop := a mod 2 ^ (Z.of_nat i + 1) <> 0.

Lemma mm_inv_start : forall a, a mod 2 ^ 32 <> 0 -> mm_inv 31 a.
Proof. intros a H. exact H. Qed.

Lemma testbit_false_mod : forall a i, 0 <= i ->
  Z.testbit a i = false -> a mod 2 ^ (i + 1) = a mod 2 ^ i.
Proof.
  intros a i Hi Hb. apply Z.bits_inj'. intros m Hm.
  destruct (Z.lt_ge_cases m i) as [Hlt|Hge].
  - rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (Z.mod_pow2_bits_high a i m) by lia.
    destruct (Z.eq_dec m i) as [->|Hne].
    + rewrite Z.mod_pow2_bits_low by lia. exact Hb.
    + rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma mm_inv_nohit : forall i a, mm_inv (S i) a ->
  Z.testbit a (Z.of_nat (S i)) = false -> mm_inv i a.
Proof.
  intros i a H Hb. unfold mm_inv in *.
  replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
  rewrite <- (testbit_false_mod a (Z.of_nat (S i))) by (lia || exact Hb). exact H.
Qed.

Lemma mm_inv_hit : forall i a, a mod 2 ^ Z.of_nat (S i) <> 0 -> mm_inv i a.
Proof. intros i a H. unfold mm_inv. rewrite Nat2Z.inj_succ in H. rewrite Z.add_1_r. exact H. Qed.

Lemma mm_inv_0 : forall a, mm_inv 0 a -> Z.testbit a 0 = true.
Proof.
  intros a H. unfold mm_inv in H. change (2 ^ (Z.of_nat 0 + 1)) with 2 in H.
  rewrite Z.bit0_odd. pose proof (Zmod_odd a) as Hm. destruct (Z.odd a); [reflexivity | lia].
Qed.

Lemma mm_loop_0_inv : forall a b p, mm_inv 0 a -> mm_loop 0 a b p = Z.lxor p b.
Proof. intros a b p H. rewrite mm_loop_0, (mm_inv_0 a H). reflexivity. Qed.

Lemma bstep_range : forall b, 0 <= b < 2 ^ 32 -> 0 <= bstep b < 2 ^ 32.
Proof. intros b Hb. rewrite bstep_xt. apply (xt_range b Hb). Qed.

Lemma mm_loop_range : forall i a b p, 0 <= b < 2 ^ 32 -> 0 <= p < 2 ^ 32 ->
  0 <= mm_loop i a b p < 2 ^ 32.
Proof.
  induction i as [|i IH]; intros a b p Hb Hp.
  - rewrite mm_loop_0. destruct (Z.testbit a 0); [apply (lxor_bound32 p b Hp Hb) | exact Hp].
  - cbn [mm_loop]. destruct (Z.testbit a (Z.of_nat (S i))); cbn [andb].
    + destruct (a mod 2 ^ Z.of_nat (S i) =? 0).
      * apply (lxor_bound32 p b Hp Hb).
      * apply IH; [apply bstep_range, Hb | apply (lxor_bound32 p b Hp Hb)].
    + apply IH; [apply bstep_range, Hb | exact Hp].
Qed.

Lemma multmodp_range : forall a b, 0 <= b < 2 ^ 32 -> 0 <= multmodp a b < 2 ^ 32.
Proof. intros a b Hb. unfold multmodp. apply mm_loop_range; [exact Hb | lia]. Qed.


Fixpoint msum (i : nat) (a b : Z) : Z :=
  Z.lxor (if Z.testbit a (Z.of_nat i) then b else 0)
         (match i with O => 0 | S i' => msum i' a (xt b) end).

Lemma msum_S : forall i a b,
  msum (S i) a b = Z.lxor (if Z.testbit a (Z.of_nat (S i)) then b else 0) (msum i a (xt b)).
Proof. reflexivity. Qed.

Lemma msum_bits_zero : forall i a b,
  (forall j, (j <= i)%nat -> Z.testbit a (Z.of_nat j) = false) -> msum i a b = 0.
Proof.
  induction i as [|i IH]; intros a b H.
  - cbn [msum]. rewrite (H 0%nat) by lia. reflexivity.
  - rewrite msum_S, (H (S i)) by lia. rewrite IH by (intros; apply H; lia). reflexivity.
Qed.

Lemma mod_pow2_zero_bits : forall a i j, 0 <= j < i -> a mod 2 ^ i = 0 -> Z.testbit a j = false.
Proof.
  intros a i j Hj H. rewrite <- (Z.mod_pow2_bits_low a i j) by lia. rewrite H. apply Z.bits_0.
Qed.

Theorem mm_loop_msum : forall i a b p, mm_loop i a b p = Z.lxor p (msum i a b).
Proof.
  induction i as [|i IH]; intros a b p.
  - rewrite mm_loop_0. cbn [msum Z.of_nat]. destruct (Z.testbit a 0); xor_ac.
  - cbn [mm_loop]. rewrite msum_S, bstep_xt.
    destruct (Z.testbit a (Z.of_nat (S i))) eqn:Hb; cbn [andb].
    + destruct (Z.eqb_spec (a mod 2 ^ Z.of_nat (S i)) 0) as [Hm|Hm].
      * rewrite (msum_bits_zero i) by (intros j Hj; apply (mod_pow2_zero_bits a (Z.of_nat (S i))); [lia | exact Hm]).
        xor_ac.
      * rewrite IH. xor_ac.
    + rewrite IH. xor_ac.
Qed.

Corollary multmodp_msum : forall a b, multmodp a b = msum 31 a b.
Proof. intros. unfold multmodp. rewrite mm_loop_msum. apply Z.lxor_0_l. Qed.

Lemma msum_xor_b : forall i a b1 b2,
  msum i a (Z.lxor b1 b2) = Z.lxor (msum i a b1) (msum i a b2).
Proof.
  induction i as [|i IH]; intros a b1 b2.
  - cbn [msum Z.of_nat]. destruct (Z.testbit a 0); xor_ac.
  - rewrite !msum_S, xt_xor, IH. destruct (Z.testbit a (Z.of_nat (S i))); xor_ac.
Qed.

Lemma msum_xor_a : forall i a1 a2 b,
  msum i (Z.lxor a1 a2) b = Z.lxor (msum i a1 b) (msum i a2 b).
Proof.
  induction i as [|i IH]; intros a1 a2 b.
  - cbn [msum Z.of_nat]. rewrite Z.lxor_spec. destruct (Z.testbit a1 0), (Z.testbit a2 0); xor_ac.
  - rewrite !msum_S, IH, Z.lxor_spec.
    destruct (Z.testbit a1 (Z.of_nat (S i))), (Z.testbit a2 (Z.of_nat (S i))); xor_ac.
Qed.

Lemma msum_0_b : forall i a, msum i a 0 = 0.
Proof.
  induction i as [|i IH]; intros a.
  - cbn [msum Z.of_nat]. destruct (Z.testbit a 0); reflexivity.
  - rewrite msum_S, xt_0, IH. destruct (Z.testbit a (Z.of_nat (S i))); reflexivity.
Qed.

Lemma msum_xt : forall i a b, msum i a (xt b) = xt (msum i a b).
Proof.
  induction i as [|i IH]; intros a b.
  - cbn [msum Z.of_nat]. destruct (Z.testbit a 0); rewrite ?Z.lxor_0_r; [reflexivity | symmetry; apply xt_0].
  - rewrite !msum_S. rewrite xt_xor, <- IH. destruct (Z.testbit a (Z.of_nat (S i))); reflexivity.
Qed.

Lemma msum_xtn : forall e i a b, msum i a (xtn e b) = xtn e (msum i a b).
Proof.
  induction e as [|e IH]; intros i a b; [reflexivity|].
  cbn [xtn]. rewrite IH, msum_xt. reflexivity.
Qed.

Lemma msum_xlin_a : forall i b, xlin (fun a => msum i a b).
Proof. intros i b a1 a2. apply msum_xor_a. Qed.
Lemma msum_xlin_b : forall i a, xlin (msum i a).
Proof. intros i a b1 b2. apply msum_xor_b. Qed.

Lemma msum31_X0_basis : forall j, (j < 32)%nat -> msum 31 (2 ^ Z.of_nat j) X0 = 2 ^ Z.of_nat j.
Proof.
  intros j Hj.
  apply Z.eqb_eq.
  apply (forallb_seq_nth (fun j => msum 31 (2 ^ Z.of_nat j) X0 =? 2 ^ Z.of_nat j) 0 32 j); [| lia].
  vm_compute. reflexivity.
Qed.

Lemma pow2_xp : forall j, (j < 32)%nat -> 2 ^ Z.of_nat j = xp (31 - j).
Proof.
  intros j Hj. apply Z.eqb_eq.
  apply (forallb_seq_nth (fun j => 2 ^ Z.of_nat j =? xp (31 - j)) 0 32 j); [| lia].
  vm_compute. reflexivity.
Qed.

Theorem msum31_X0 : forall a, 0 <= a < 2 ^ 32 -> msum 31 a X0 = a.
Proof.
  intros a Ha.
  apply (xlin_ext (fun a => msum 31 a X0) (fun a => a) 32 (msum_xlin_a 31 X0) (fun _ _ => eq_refl)).
  - intros j Hj. apply msum31_X0_basis. exact Hj.
  - exact Ha.
Qed.

Theorem multmodp_xp_xp : forall e j, multmodp (xp e) (xp j) = xp (e + j).
Proof.
  intros e j. rewrite multmodp_msum. unfold xp at 2. rewrite msum_xtn.
  rewrite (msum31_X0 (xp e) (xp_range e)). apply xp_add.
Qed.

Theorem multmodp_xp : forall e b, 0 <= b < 2 ^ 32 -> multmodp (xp e) b = xtn e b.
Proof.
  intros e b Hb. rewrite multmodp_msum.
  apply (xlin_ext (msum 31 (xp e)) (xtn e) 32 (msum_xlin_b 31 (xp e)) (xtn_xlin e)); [|exact Hb].
  intros j Hj. rewrite (pow2_xp j Hj). rewrite <- multmodp_msum, multmodp_xp_xp.
  rewrite xp_add. f_equal. lia.
Qed.

Corollary multmodp_xpZ : forall e b, 0 <= b < 2 ^ 32 -> multmodp (xpZ e) b = xtn (Z.to_nat e) b.
Proof. intros. apply multmodp_xp. assumption. Qed.

Corollary multmodp_xpZ_xpZ : forall e j, 0 <= e -> 0 <= j ->
  multmodp (xpZ e) (xpZ j) = xpZ (e + j).
Proof.
  intros e j He Hj. unfold xpZ. rewrite multmodp_xp_xp. f_equal. lia.
Qed.


Lemma x2n_range : forall k, 0 <= x2n k < 2 ^ 32.
Proof.
  intros k. unfold x2n.
  pose proof (forallb_nth (fun v => (0 <=? v) && (v <? 2 ^ 32)) x2n_table 0 (Z.to_nat k)
                ltac:(vm_compute; reflexivity) eq_refl) as H.
  cbn beta in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma x2n_nz : forall k, 0 <= k < 32 -> x2n k <> 0.
Proof.
  intros k Hk. apply Z.eqb_neq.
  replace k with (Z.of_nat (Z.to_nat k)) by lia.
  apply negb_true_iff.
  apply (forallb_seq_nth (fun j => negb (x2n (Z.of_nat j) =? 0)) 0 32 (Z.to_nat k)); [| lia].
  vm_compute. reflexivity.
Qed.

Lemma x2n_nz_mod : forall k, 0 <= k < 32 -> x2n k mod 2 ^ 32 <> 0.
Proof. intros k Hk. rewrite Z.mod_small by apply x2n_range. apply x2n_nz, Hk. Qed.

Lemma x2n_mod32_nz : forall k, x2n (k mod 32) mod 2 ^ 32 <> 0.
Proof. intros k. apply x2n_nz_mod. apply Z.mod_pos_bound. lia. Qed.

Lemma x2n_0 : x2n 0 = xp 1.
Proof. vm_compute. reflexivity. Qed.

Lemma x2n_sq : forall k, (k < 31)%nat ->
  multmodp (x2n (Z.of_nat k)) (x2n (Z.of_nat k)) = x2n (Z.of_nat (S k)).
Proof.
  intros k Hk. apply Z.eqb_eq.
  apply (forallb_seq_nth (fun k => multmodp (x2n (Z.of_nat k)) (x2n (Z.of_nat k)) =? x2n (Z.of_nat (S k))) 0 31 k); [| lia].
  vm_compute. reflexivity.
Qed.

Theorem x2n_xp : forall k, (k < 32)%nat -> x2n (Z.of_nat k) = xp (2 ^ k).
Proof.
  induction k as [|k IH]; intros Hk.
  - exact x2n_0.
  - rewrite <- x2n_sq by lia. rewrite IH by lia. rewrite multmodp_xp_xp. f_equal.
    rewrite Nat.pow_succ_r'. lia.
Qed.

Corollary x2n_xpZ : forall k, 0 <= k < 32 -> x2n k = xpZ (2 ^ k).
Proof.
  intros k Hk. replace k with (Z.of_nat (Z.to_nat k)) by lia.
  rewrite x2n_xp by lia. unfold xpZ. f_equal. rewrite Z2Nat.inj_pow, Nat2Z.id by lia.
  f_equal.
Qed.


Lemma shiftr1_bound : forall n b, 0 <= n < 2 ^ (b + 1) -> 0 <= b -> 0 <= Z.shiftr n 1 < 2 ^ b.
Proof.
  intros n b Hn Hb. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  rewrite Z.pow_add_r in Hn by lia. change (2 ^ 1) with 2 in Hn.
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma x2n_loop_xpZ : forall f (b : nat) n k E,
  0 <= n < 2 ^ Z.of_nat b -> 0 <= k -> k + Z.of_nat b <= 32 -> (b <= f)%nat -> 0 <= E ->
  x2n_loop f n k (xpZ E) = xpZ (E + n * 2 ^ k).
Proof.
  induction f as [|f IH]; intros b n k E Hn Hk Hkb Hbf HE.
  - assert (b = 0%nat) by lia. subst b. cbn in Hn. cbn [x2n_loop]. f_equal. lia.
  - cbn [x2n_loop]. destruct (Z.eqb_spec n 0) as [->|Hn0].
    + f_equal. lia.
    + destruct b as [|b]; [cbn in Hn; lia|].
      rewrite Nat2Z.inj_succ in *.
      assert (Hs : 0 <= Z.shiftr n 1 < 2 ^ Z.of_nat b) by (apply shiftr1_bound; lia).
      rewrite (Z.mod_small k 32) by lia.
      rewrite (x2n_xpZ k) by lia.
      assert (Hodd : n = 2 * Z.shiftr n 1 + (if Z.odd n then 1 else 0)).
      { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        pose proof (Zmod_odd n) as Hm. destruct (Z.odd n); lia. }
      destruct (Z.odd n).
      * rewrite multmodp_xpZ_xpZ by lia.
        rewrite (IH b) by (lia || nia). f_equal.
        rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. rewrite Hodd at 2. lia.
      * rewrite (IH b) by lia. f_equal.
        rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. rewrite Hodd at 2. lia.
Qed.

Theorem x2nmodp_xpZ : forall n k, 0 <= k <= 32 -> 0 <= n < 2 ^ (32 - k) ->
  x2nmodp n k = xpZ (n * 2 ^ k).
Proof.
  intros n k Hk Hn. unfold x2nmodp.
  change X0 with (xpZ 0).
  rewrite (x2n_loop_xpZ 64 (Z.to_nat (32 - k))); try lia.
  - f_equal.
  - rewrite Z2Nat.id by lia. exact Hn.
Qed.

Corollary x2nmodp_3 : forall n, 0 <= n < 2 ^ 29 -> x2nmodp n 3 = xpZ (8 * n).
Proof.
  intros n Hn. rewrite x2nmodp_xpZ by (lia || (change (2 ^ (32 - 3)) with (2 ^ 29); lia)).
  f_equal. change (2 ^ 3) with 8. lia.
Qed.

Corollary crc32_combine_gen_xpZ : forall n, 0 <= n < 2 ^ 29 -> crc32_combine_gen n = xpZ (8 * n).
Proof.
  (* 1.4: crc32_combine_gen64 is 0 at a negative length *)
  intros n Hn. unfold crc32_combine_gen, crc32_combine_gen64. rewrite (proj2 (Z.ltb_ge n 0)) by lia.
  apply x2nmodp_3. assumption.
Qed.

Corollary x2nmodp_range : forall n k, 0 <= k <= 32 -> 0 <= n < 2 ^ (32 - k) ->
  0 <= x2nmodp n k < 2 ^ 32.
Proof. intros. rewrite x2nmodp_xpZ by assumption. apply xpZ_range. Qed.

Corollary x2nmodp_nz : forall n k, 0 <= k <= 32 -> 0 <= n < 2 ^ (32 - k) ->
  x2nmodp n k <> 0.
Proof. intros. rewrite x2nmodp_xpZ by assumption. apply xpZ_nz. Qed.

Corollary x2nmodp_nz_mod : forall n k, 0 <= k <= 32 -> 0 <= n < 2 ^ (32 - k) ->
  x2nmodp n k mod 2 ^ 32 <> 0.
Proof.
  intros. rewrite Z.mod_small by (apply x2nmodp_range; assumption). apply x2nmodp_nz; assumption.
Qed.

Theorem multmodp_x2nmodp_3 : forall n c, 0 <= n < 2 ^ 29 -> 0 <= c < 2 ^ 32 ->
  multmodp (x2nmodp n 3) c = xtn (Z.to_nat (8 * n)) c.
Proof. intros n c Hn Hc. rewrite x2nmodp_3 by exact Hn. apply multmodp_xpZ. exact Hc. Qed.

Lemma x2n_loop_range : forall f n k p, 0 <= p < 2 ^ 32 -> 0 <= x2n_loop f n k p < 2 ^ 32.
Proof.
  induction f as [|f IH]; intros n k p Hp; cbn [x2n_loop]; [exact Hp|].
  destruct (n =? 0); [exact Hp|]. apply IH. destruct (Z.odd n); [apply multmodp_range|]; exact Hp.
Qed.

Lemma x2nmodp_range_any : forall n k, 0 <= x2nmodp n k < 2 ^ 32.
Proof. intros. unfold x2nmodp. apply x2n_loop_range. unfold X0. lia. Qed.
End CkMultmodp.
