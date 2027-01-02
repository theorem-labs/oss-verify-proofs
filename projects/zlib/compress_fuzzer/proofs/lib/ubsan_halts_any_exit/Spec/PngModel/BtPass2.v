(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  BtWin BtCensus1 BtCensus2 BtCensus3 BtCensus4 BtPass1 BtLevels GenBitlen.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BtPass2 () := "I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4Tree00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7BtPass25Pass28Pass2Inv00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7BtPass1;pk_hmaxf_ltC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9HEAP_SIZEI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic2eq00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7BtPass25Pass24histC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9BtCensus36pcountC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees5tr_dlC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7BtPass25Pass24lcntC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7BtPass25Pass25bsumrC47Corelib4Init5Logic6eq_indI47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_transC57Corelib7BinNums6IntDef1Z6to_natC57Corelib7BinNums6IntDef1Z3subC57Corelib7BinNums6IntDef1Z3addC47Corelib4Init5Logic7f_equalC47Corelib4Init3Nat3addC56Stdlib6ZArith4Znat5Z2Nat7inj_addK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5BtWin4wsumC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5BtWin3indC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7BtPass28wsum_appC56Stdlib6ZArith4Znat5Z2Nat2idC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z4succC56Stdlib6ZArith9BinIntDef1Z4succK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith4Znat5Z2Nat8inj_succK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5BtWin>wsum_one_pointC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5BtWin7ind_0_1C46Stdlib9micromega;ZifyClasses:impl_morphC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses6eq_iffK46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic5False00K47Corelib4Init5Logic3and01C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5BtWin8wsum_extC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8BtLevels9wsum_zeroC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula07C46Stdlib6ZArith:ZArith_dec;Z_le_gt_decC56Stdlib6ZArith6BinInt1Z2gtK46Stdlib9micromega=RingMicromega3Op206".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** Window split *)

Lemma wsum_app : forall f lo j k,
  wsum f lo (j + k) = wsum f lo j + wsum f (lo + Z.of_nat j) k.
Proof.
  intros f lo j; revert lo.
  induction j as [|j IH]; intros lo k.
  - cbn [Nat.add wsum]. cbn [Z.of_nat]. rewrite Z.add_0_r. lia.
  - cbn [Nat.add]. rewrite !(wsum_split_first f lo).
    rewrite IH. rewrite Nat2Z.inj_succ. 
    replace (lo + Z.succ (Z.of_nat j)) with (lo + 1 + Z.of_nat j) by lia.
    lia.
Qed.

(** ** Right-open histogram sums, [b .. b+k) *)

Section Pass2.

Variables (elems maxc1 M : Z) (t1 tf : Tree) (hp3 : zarr) (hmaxf ndf : Z).
Hypothesis Hpk : BtParked elems maxc1 t1 tf hp3 hmaxf ndf.
Hypothesis HM : 1 <= M <= 15.
Hypothesis Hmf0 : 0 <= hmaxf.
Variables (t2 : Tree) (blc2 : zarr).
Hypothesis Hrng2 : forall p, hmaxf + 1 <= p < HEAP_SIZE ->
                   1 <= t_len t2 (hp3 p) <= M.
Hypothesis Hnn2 : forall b, 0 <= blc2 b.

Fixpoint bsumr (k : nat) (b : Z) : Z :=
  match k with
  | O => 0
  | S k' => blc2 b + bsumr k' (b + 1)
  end.

Lemma bsumr_split : forall j k b,
  bsumr (j + k) b = bsumr j b + bsumr k (b + Z.of_nat j).
Proof.
  induction j as [|j IH]; intros k b.
  - cbn [Nat.add bsumr]. cbn [Z.of_nat]. rewrite Z.add_0_r. lia.
  - cbn [Nat.add bsumr]. rewrite IH, Nat2Z.inj_succ.
    replace (b + Z.succ (Z.of_nat j)) with (b + 1 + Z.of_nat j) by lia.
    lia.
Qed.

Lemma bsumr_is_wsum : forall k b, bsumr k b = wsum blc2 b k.
Proof.
  induction k as [|k IH]; intro b; cbn [bsumr wsum]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma bsumr_nonneg : forall k b, 0 <= bsumr k b.
Proof.
  induction k as [|k IH]; intro b; cbn [bsumr]; [lia|].
  pose proof (Hnn2 b). pose proof (IH (b + 1)). lia.
Qed.

(** Leaf count and leaf-length histogram over a window. *)
Definition lcnt (t : Tree) (lo : Z) (n : nat) : Z :=
  wsum (fun p => ind (hp3 p <=? maxc1)) lo n.

Definition hist (t : Tree) (b lo : Z) (n : nat) : Z :=
  wsum (fun p => ind ((hp3 p <=? maxc1) && (Z.eqb (t_len t (hp3 p)) b)))
       lo n.

(** ** The walk invariant *)

Record Pass2Inv (bits n h : Z) (t : Tree) : Prop :=
mkPass2Inv {
  q2_bits : 1 <= bits <= M;
  q2_n    : 0 <= n <= blc2 bits;
  q2_h    : hmaxf + 1 <= h <= HEAP_SIZE;
  q2_hi   : forall b, bits < b <= M ->
            hist t b h (Z.to_nat (HEAP_SIZE - h)) = blc2 b;
  q2_at   : hist t bits h (Z.to_nat (HEAP_SIZE - h)) = blc2 bits - n;
  q2_rng  : forall p, h <= p < HEAP_SIZE -> hp3 p <= maxc1 ->
            bits <= t_len t (hp3 p) <= M;
  q2_bal  : lcnt t h (Z.to_nat (HEAP_SIZE - h))
            = bsumr (Z.to_nat (M - bits)) (bits + 1) + (blc2 bits - n);
  q2_lo   : forall p, hmaxf <= p < h ->
            t_len t (hp3 p) = t_len t2 (hp3 p);
  q2_int  : forall p, hmaxf <= p < HEAP_SIZE -> maxc1 < hp3 p ->
            t_len t (hp3 p) = t_len t2 (hp3 p);
  q2_out  : forall y, pcount hp3 hmaxf y = 0 -> tr_dl t y = tr_dl t2 y
}.

(** Total leaf balance at entry, taken as a hypothesis: BtLevels supplies
    "pass-1's histogram counts every leaf once" and BtAdjust's pointwise
    value shows the adjust conserves the sum.  Spelled over the FULL window
    below the root, which is where every leaf lives. *)
Hypothesis Htot :
  lcnt t2 (hmaxf + 1) (Z.to_nat (HEAP_SIZE - (hmaxf + 1)))
  = bsumr (Z.to_nat M) 1.

Lemma pass2_entry :
  Pass2Inv M (blc2 M) HEAP_SIZE t2.
Proof.
  constructor.
  - lia.
  - pose proof (Hnn2 M). lia.
  - pose proof (pk_hmaxf_lt _ _ _ _ _ _ _ Hpk). lia.
  - intros b Hb. lia.
  - replace (HEAP_SIZE - HEAP_SIZE) with 0 by lia.
    cbn [Z.to_nat]. unfold hist. cbn [wsum]. lia.
  - intros p Hp Hl. lia.
  - replace (HEAP_SIZE - HEAP_SIZE) with 0 by lia.
    replace (Z.to_nat (M - M)) with O by lia.
    cbn [Z.to_nat bsumr]. unfold lcnt. cbn [wsum]. lia.
  - intros p Hp. reflexivity.
  - intros p Hp Hm. reflexivity.
  - intros y Hy. reflexivity.
Qed.


Lemma wsum_ind_pos : forall (f : Z -> bool) lo n,
  1 <= wsum (fun i => ind (f i)) lo n ->
  exists i, lo <= i < lo + Z.of_nat n /\ f i = true.
Proof.
  intros f lo n; revert lo.
  induction n as [|k IH]; intros lo H; cbn [wsum] in H.
  - lia.
  - destruct (f lo) eqn:E.
    + exists lo. rewrite Nat2Z.inj_succ. split; [lia | exact E].
    + cbn [ind] in H.
      destruct (IH (lo + 1) ltac:(lia)) as [i [Hi Hf]].
      exists i. rewrite Nat2Z.inj_succ. split; [lia | exact Hf].
Qed.

(** With leaves still owed, the cursor sits at least two above the root:
    the total balance says an unvisited leaf exists, and no leaf is the
    root slot. *)
Lemma pass2_leaf_below : forall bits n h t,
  Pass2Inv bits n h t -> 1 <= n ->
  hmaxf + 2 <= h.
Proof.
  intros bits n h t Hinv Hn.
  destruct Hinv as [Hb Hnr Hh Hhi Hat Hrng Hbal Hlo Hint Hout].
  pose proof (pk_hmaxf_lt _ _ _ _ _ _ _ Hpk) as Hlt.
  (* split the total leaf count at the cursor *)
  assert (Hsplit : Z.to_nat (HEAP_SIZE - (hmaxf + 1))
                   = (Z.to_nat (h - (hmaxf + 1)) + Z.to_nat (HEAP_SIZE - h))%nat).
  { rewrite <- Z2Nat.inj_add by lia. f_equal. lia. }
  assert (Hlow : lcnt t2 (hmaxf + 1) (Z.to_nat (h - (hmaxf + 1)))
                 = bsumr (Z.to_nat (bits - 1)) 1 + n).
  { pose proof Htot as Ht.
    rewrite Hsplit in Ht.
    unfold lcnt in *.
    rewrite wsum_app in Ht.
    rewrite Z2Nat.id in Ht by lia.
    replace (hmaxf + 1 + (h - (hmaxf + 1))) with h in Ht by lia.
    (* the total histogram splits below/at/above [bits] *)
    assert (Hbs : bsumr (Z.to_nat M) 1
                  = bsumr (Z.to_nat (bits - 1)) 1
                    + (blc2 bits + bsumr (Z.to_nat (M - bits)) (bits + 1))).
    { replace (Z.to_nat M)
        with (Z.to_nat (bits - 1) + S (Z.to_nat (M - bits)))%nat
        by (rewrite <- Z2Nat.inj_succ by lia;
            rewrite <- Z2Nat.inj_add by lia; f_equal; lia).
      rewrite bsumr_split.
      rewrite Z2Nat.id by lia.
      replace (1 + (bits - 1)) with bits by lia.
      cbn [bsumr].
      replace (bits + 1) with (bits + 1) by lia.
      lia. }
    unfold lcnt in Hbal. lia. }
  assert (Hpos : 1 <= wsum (fun p => ind (hp3 p <=? maxc1)) (hmaxf + 1)
                        (Z.to_nat (h - (hmaxf + 1)))).
  { unfold lcnt in Hlow.
    pose proof (bsumr_nonneg (Z.to_nat (bits - 1)) 1). lia. }
  destruct (wsum_ind_pos _ _ _ Hpos) as [p [Hp _]].
  rewrite Z2Nat.id in Hp by lia.
  lia.
Qed.


(** ** Window growth and write stability *)

Lemma hist_grow : forall t b h,
  h <= HEAP_SIZE ->
  hist t b (h - 1) (Z.to_nat (HEAP_SIZE - (h - 1)))
  = ind ((hp3 (h - 1) <=? maxc1) && (Z.eqb (t_len t (hp3 (h - 1))) b))
    + hist t b h (Z.to_nat (HEAP_SIZE - h)).
Proof.
  intros t b h Hh. unfold hist.
  replace (Z.to_nat (HEAP_SIZE - (h - 1)))
    with (S (Z.to_nat (HEAP_SIZE - h)))
    by (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
  rewrite wsum_split_first.
  replace (h - 1 + 1) with h by lia.
  reflexivity.
Qed.

Lemma lcnt_grow : forall t h,
  h <= HEAP_SIZE ->
  lcnt t (h - 1) (Z.to_nat (HEAP_SIZE - (h - 1)))
  = ind (hp3 (h - 1) <=? maxc1) + lcnt t h (Z.to_nat (HEAP_SIZE - h)).
Proof.
  intros t h Hh. unfold lcnt.
  replace (Z.to_nat (HEAP_SIZE - (h - 1)))
    with (S (Z.to_nat (HEAP_SIZE - h)))
    by (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
  rewrite wsum_split_first.
  replace (h - 1 + 1) with h by lia.
  reflexivity.
Qed.

Lemma lcnt_tree_irrel : forall t t' lo n, lcnt t lo n = lcnt t' lo n.
Proof. intros. reflexivity. Qed.

Lemma hist_setlen_out : forall t m v b lo n,
  (forall p, lo <= p < lo + Z.of_nat n -> hp3 p <> m) ->
  hist (t_setlen t m v) b lo n = hist t b lo n.
Proof.
  intros t m v b lo n H. unfold hist.
  apply wsum_ext. intros p Hp.
  rewrite t_len_setlen_other' by (apply H; exact Hp).
  reflexivity.
Qed.

(** A leaf slot is never the root slot. *)
Lemma leaf_not_root : forall p, hmaxf <= p < HEAP_SIZE ->
  hp3 p <= maxc1 -> hmaxf + 1 <= p.
Proof.
  intros p Hp Hl.
  destruct (Z.eq_dec p hmaxf) as [->|Hne]; [|lia].
  rewrite (bp_root _ _ _ _ _ _ _ Hpk) in Hl.
  pose proof (bp_ndf _ _ _ _ _ _ _ Hpk).
  pose proof (bp_maxc _ _ _ _ _ _ _ Hpk).
  lia.
Qed.

(** ** The three steps *)

Lemma pass2_step_skip : forall bits n h t,
  Pass2Inv bits n h t -> 1 <= n -> maxc1 < hp3 (h - 1) ->
  Pass2Inv bits n (h - 1) t.
Proof.
  intros bits n h t Hinv Hn Hm.
  pose proof (pass2_leaf_below bits n h t Hinv Hn) as Hh2.
  destruct Hinv as [Hb Hnr Hh Hhi Hat Hrng Hbal Hlo Hint Hout].
  assert (Elf : (hp3 (h - 1) <=? maxc1) = false)
    by (apply Z.leb_gt; lia).
  constructor; try assumption.
  - lia.
  - intros b Hbr. rewrite hist_grow by lia.
    rewrite Elf. cbn [andb ind]. rewrite (Hhi b Hbr). lia.
  - rewrite hist_grow by lia.
    rewrite Elf. cbn [andb ind]. lia.
  - intros p Hp Hl.
    destruct (Z.eq_dec p (h - 1)) as [->|Hne]; [lia|].
    apply Hrng; [lia | exact Hl].
  - rewrite lcnt_grow by lia.
    rewrite Elf. cbn [ind]. lia.
  - intros p Hp. apply Hlo. lia.
Qed.

Lemma pass2_step_take : forall bits n h t t',
  Pass2Inv bits n h t -> 1 <= n -> hp3 (h - 1) <= maxc1 ->
  ((t' = t /\ t_len t (hp3 (h - 1)) = bits)
   \/ t' = t_setlen t (hp3 (h - 1)) bits) ->
  Pass2Inv bits (n - 1) (h - 1) t'.
Proof.
  intros bits n h t t' Hinv Hn Hm Hcase.
  pose proof (pk_hmaxf_lt _ _ _ _ _ _ _ Hpk) as Hwlt.
  destruct Hinv as [Hb Hnr Hh Hhi Hat Hrng Hbal Hlo Hint Hout].
  assert (Hleaf1 : hmaxf + 1 <= h - 1)
    by (apply leaf_not_root; [lia | exact Hm]).
  assert (Elf : (hp3 (h - 1) <=? maxc1) = true)
    by (apply Z.leb_le; lia).
  set (m := hp3 (h - 1)) in *.
  (* the new slot's length is [bits], and nothing else moves *)
  assert (Hlen' : t_len t' m = bits).
  { destruct Hcase as [[-> Hd]| ->]; [exact Hd|].
    rewrite t_len_setlen_same'. unfold u16. apply Z.mod_small. lia. }
  assert (Hoth : forall p, hmaxf <= p < HEAP_SIZE -> p <> h - 1 ->
                 t_len t' (hp3 p) = t_len t (hp3 p)).
  { intros p Hp Hne.
    destruct Hcase as [[-> _]| ->]; [reflexivity|].
    rewrite t_len_setlen_other'; [reflexivity|].
    apply (pk_distinct _ _ _ _ _ _ _ Hpk); lia. }
  assert (Hvalne : forall y, maxc1 < y -> t_len t' y = t_len t y).
  { intros y Hy.
    destruct Hcase as [[-> _]| ->]; [reflexivity|].
    rewrite t_len_setlen_other'; [reflexivity | lia]. }
  constructor; try assumption.
  - lia.
  - lia.
  - intros b Hbr.
    rewrite hist_grow by lia. fold m.
    rewrite Elf, Hlen'.
    replace (Z.eqb bits b) with false
      by (symmetry; apply Z.eqb_neq; lia).
    cbn [andb ind].
    rewrite <- (Hhi b Hbr).
    unfold hist. rewrite Z.add_0_l.
    apply wsum_ext. intros p Hp.
    rewrite Z2Nat.id in Hp by lia.
    rewrite (Hoth p ltac:(lia) ltac:(lia)). reflexivity.
  - rewrite hist_grow by lia. fold m.
    rewrite Elf, Hlen', Z.eqb_refl. cbn [andb ind].
    replace (hist t' bits h (Z.to_nat (HEAP_SIZE - h)))
      with (hist t bits h (Z.to_nat (HEAP_SIZE - h))).
    + rewrite Hat. lia.
    + unfold hist. apply wsum_ext. intros p Hp.
      rewrite Z2Nat.id in Hp by lia.
      rewrite (Hoth p ltac:(lia) ltac:(lia)). reflexivity.
  - intros p Hp Hl.
    destruct (Z.eq_dec p (h - 1)) as [->|Hne].
    + fold m. rewrite Hlen'. lia.
    + rewrite (Hoth p ltac:(lia) Hne). apply Hrng; [lia | exact Hl].
  - rewrite lcnt_grow by lia. fold m.
    rewrite Elf. cbn [ind].
    rewrite (lcnt_tree_irrel t' t). lia.
  - intros p Hp.
    rewrite (Hoth p ltac:(lia) ltac:(lia)).
    apply Hlo. lia.
  - intros p Hp Hup.
    destruct Hcase as [[-> _]| ->]; [apply Hint; assumption|].
    rewrite t_len_setlen_other' by lia.
    apply Hint; assumption.
  - intros y Hy.
    assert (Hym : y <> m).
    { intro He. subst y.
      pose proof (pcount_member hp3 hmaxf (h - 1) ltac:(lia)) as Hmem.
      fold m in Hmem. lia. }
    destruct Hcase as [[-> _]| ->]; [apply Hout; exact Hy|].
    unfold t_setlen. cbn [tr_dl]. rewrite zset_other by exact Hym.
    apply Hout. exact Hy.
Qed.

Lemma pass2_step_group : forall bits h t,
  Pass2Inv bits 0 h t -> 2 <= bits ->
  Pass2Inv (bits - 1) (blc2 (bits - 1)) h t.
Proof.
  intros bits h t Hinv Hb2.
  destruct Hinv as [Hb Hnr Hh Hhi Hat Hrng Hbal Hlo Hint Hout].
  assert (Hzero : hist t (bits - 1) h (Z.to_nat (HEAP_SIZE - h)) = 0).
  { transitivity (wsum (fun _ : Z => 0) h (Z.to_nat (HEAP_SIZE - h)));
      [|apply wsum_zero].
    apply wsum_ext. intros p Hp.
    rewrite Z2Nat.id in Hp by lia.
    destruct (Z.leb (hp3 p) maxc1) eqn:El.
    - apply Z.leb_le in El.
      assert (bits <= t_len t (hp3 p) <= M) by (apply Hrng; [lia | lia]).
      replace (Z.eqb (t_len t (hp3 p)) (bits - 1)) with false
        by (symmetry; apply Z.eqb_neq; lia).
      rewrite andb_false_r. reflexivity.
    - reflexivity. }
  constructor; try assumption.
  - lia.
  - pose proof (Hnn2 (bits - 1)). lia.
  - intros b Hbr.
    destruct (Z.eq_dec b bits) as [->|Hne].
    + rewrite Hat. lia.
    + apply Hhi. lia.
  - rewrite Hzero. lia.
  - intros p Hp Hl.
    assert (bits <= t_len t (hp3 p) <= M) by (apply Hrng; assumption).
    lia.
  - rewrite Hbal.
    replace (Z.to_nat (M - (bits - 1))) with (S (Z.to_nat (M - bits)))
      by (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
    cbn [bsumr].
    replace (bits - 1 + 1) with bits by lia.
    lia.
Qed.


(** ** The walk *)

Lemma pass2_walk : forall fuel bits n h t ol,
  (h - hmaxf) + bits + 1 <= Z.of_nat fuel ->
  Pass2Inv bits n h t ->
  match gb_pass2 fuel hp3 maxc1 t blc2 bits n h ol with
  | (t3, _) => exists h', Pass2Inv 1 0 h' t3
  end.
Proof.
  induction fuel as [|f IH]; intros bits n h t ol Hf Hinv.
  - pose proof (q2_h _ _ _ _ Hinv). pose proof (q2_bits _ _ _ _ Hinv).
    cbn [Z.of_nat] in Hf. lia.
  - rewrite Nat2Z.inj_succ in Hf.
    pose proof (q2_h _ _ _ _ Hinv) as Hhr.
    pose proof (q2_bits _ _ _ _ Hinv) as Hbr.
    pose proof (q2_n _ _ _ _ Hinv) as Hnr.
    cbn [gb_pass2].
    destruct (Z.eqb n 0) eqn:En.
    + apply Z.eqb_eq in En. subst n.
      destruct (Z.leb bits 1) eqn:Eb.
      * apply Z.leb_le in Eb.
        assert (E1 : bits = 1) by lia. subst bits.
        exists h. exact Hinv.
      * apply Z.leb_gt in Eb.
        apply IH; [lia|].
        apply pass2_step_group; [exact Hinv | lia].
    + apply Z.eqb_neq in En.
      assert (Hn1 : 1 <= n) by lia.
      destruct (Z.ltb maxc1 (hp3 (h - 1))) eqn:Em.
      * apply Z.ltb_lt in Em.
        apply IH; [lia|].
        apply pass2_step_skip; [exact Hinv | exact Hn1 | exact Em].
      * apply Z.ltb_ge in Em.
        destruct (Z.eqb (t_len t (hp3 (h - 1))) bits) eqn:El.
        -- apply Z.eqb_eq in El.
           apply IH; [lia|].
           apply (pass2_step_take bits n h t t);
             [exact Hinv | exact Hn1 | exact Em | left; auto].
        -- apply IH; [lia|].
           apply (pass2_step_take bits n h t (t_setlen t (hp3 (h - 1)) bits));
             [exact Hinv | exact Hn1 | exact Em | right; reflexivity].
Qed.

(** ** The exit package *)

Lemma pass2_exit : forall h t,
  Pass2Inv 1 0 h t ->
  (forall b, 1 <= b <= M ->
     hist t b (hmaxf + 1) (Z.to_nat (HEAP_SIZE - (hmaxf + 1))) = blc2 b)
  /\ (forall p, hmaxf + 1 <= p < HEAP_SIZE -> hp3 p <= maxc1 ->
      1 <= t_len t (hp3 p) <= M)
  /\ (forall p, hmaxf <= p < HEAP_SIZE -> maxc1 < hp3 p ->
      t_len t (hp3 p) = t_len t2 (hp3 p))
  /\ (forall y, pcount hp3 hmaxf y = 0 -> tr_dl t y = tr_dl t2 y).
Proof.
  ltac2:(KReplay.run1 (kr_t_BtPass2 ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000S10g000Ng001jS11g003RS12g0040S13O1g004US14f1f0O4g0053p,5elemsp,5maxc1p,2t1p,2tfp,3hp3p,5hmaxfp,3ndfp,3HpkO8g006VS15p,5hmaxfg0072S16O2Q11Q12Q13O1Q14f3f2g008QS17Q10Q17g008lS18Q12Q13O1f0O2S19Q18f0p,1MO2S1:O2S1;g009HS1<Q10g009bS1=f5f1g00;DS1>p,5hmaxfQ12Q13O1O2S1?g00;aS1@g00<AS1AQ16Q1?O2S1BO1S1CO4p,4blc2f1O1O3pB1000i201bpB1120Q17Q10Q17Q18Q1?f0O2S1DQ15f0Q16O2S1EO2S1FQ18p,3hp3f1O1p,5maxc1O2S1GQ17Q18Q12Q13O1g00<^S1Hf6p,3hp3f2O1O2S1IO2Q18Q1Ip,1MO2O2pB1000pB1000i211ppB1121Q17Q10Q17Q18p,5hmaxff0O2S1JQ1EO2S1KQ15p,5maxc1p,3hp3f1O1O2S1LQ1<Q10Q1IQ1Hp,2t2p,3hp3f2O1O2S1MO3pB1000pB1000pB1121Q10Q1<Q10g00>9p,3hp3p,5hmaxff0O3Q14O3S1NQ1<Q10g00?YS1Of5f1O2Q1Op,2t2f1O2S1PO3pB1000i221ypB1122O2O2O2f1Q17Q18Q12Q13O1Q12Q13O1O2Q18Q12Q13O1p,1MO2O2S1QQ17Q18Q14Q14O2Q18Q14p,4blc2Q12Q13O1O1S1RO2O2Q17Q18Q1?f?O2Q18f?Q16O2O2Q10Q17Q15Q12Q13O1f0O2Q1:O2Q1<Q10Q1=fAf1fBQ1@Q1AQ16fBO2O1O4p,4blc2f1O1O3pB1000pB1120Q1<Q10Q1=f@Q12Q13O1fAQ1@Q1AQ16fAO2O1O4Q1AQ1RQ14O2S1SO3Q10Q17Q18fCf0O2Q1EO2Q1GQ17Q18Q12Q13O1Q1HfDp,3hp3f2O1O2S1TO2Q18Q1Tp,1MO2O2pB1000pB1000pB1121Q1<Q10g00A4S1UfBfCQ1@Q1AQ16fCO2O1O3Q1>g00BVS1VQ1@Q1Ap,1MQ12Q13O1O2S1WO1S1XQ1>Q12Q13O1Q12Q13O1O2O2S1YQ1SO2O3Q10Q17Q1JQ15f0fEO2O2Q1<Q10Q1HfEp,3hp3f1O1O2Q1Hp,2t2p,3hp3f1O1O2O3pB1000pB1121Q10Q1KQ1LQ1<Q10Q1HfGp,3hp3f2O1O2Q1MO3pB1000pB1000pB1121Q10Q1NQ1<Q10Q1OfGf1O2Q1PO3pB1000pB1122g00D9S1Zg00DUS1[Q1@Q1>Q1AfGQ1?O2S1\Q1AQ16fGO2S1]O2S1^O1Q1[Q1<Q1[Q1Cf0O3i231npB0123Q10Q10Q10g00E4S1_g00ETS1`O1g00F@S1aQ1`O1g00F`S1bQ10g00G>S1cQ10f2O2S1df1Q1cQ10f3O2O4S1eg00G\S1fQ10O1g00H:S1gg00H^S1hQ10O1g00IIS1ig00IhS1jQ1jg00JHS1kg00JhS1lQ10g00KSS1mQ10g00L6S1nQ10Q13O2S1og00LYS1pQ10Q1nQ10g00M<S1qQ13O1O2S1rg00MaS1sQ10Q12Q13O1O2S1tO3S1uO3S1vg00NDS1wQ1pQ10Q1mQ10Q1nQ10g00NkS1xQ13O1O2S1yQ1uO3Q1mQ10Q1oQ1yO3O3O4g00OPS1zO7g00P0Q1hQ10O1Q1kO2S1{g00PRS1|f0f2g00QDS1}g00Q^S1~g00R>S20O2S21Q1<Q1~g00R^f0f2O2Q20O3dg00SJQ10Q14f1O3S22O4S23i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128i294__x3pB0129Q10Q10Q10Q1<Q10Q1Af0Q1>f1Q12Q13O1O2S24O2S25Q1>Q1Af2Q24O2Q1Af0f2O2O2O3pB1127pB1128pB1129f0fHp,5hmaxfQ16O3i2:7__arithpB212:Q1<Q10Q1BQ1^O3Q1<Q10Q1BQ1>Q1AfHQ1?O2S26Q1AQ16fHO2O2O3g00SiS27Q1[g00TGS28g00TiS29Q16g00UHS2:p,5hmaxfQ12Q13O1O2S2;O2S2<O1S2=Q2=Q28Q2:Q29fIQ2;O2Q29Q16fIO2O2S2>O1g00UgS2?Q10Q1[i2;1zpB112;Q1[Q10Q1[pB112;f0Q2<O1i2<1fpB012<Q28Q28Q1}Q10Q1[pB112;Q28O2S2@O6Q2?Q10Q1[Q28Q2<Q2>f0O6O6i2=1HpB012=f0O1pB212=g00VDS2AQ1@Q1\O1Q1@Q1]O1O2S2Bg00V[Q1\Q1]p-0Q10Q10Q1_Q1`O1Q1aQ1`O1Q1bQ10Q1df1g00W>S2CQ10O1O4S2DQ1fQ10O1g00W\S2EQ1hQ10O1Q1iQ1jQ1jQ1kg00X@S2FQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1ug00XdS2GQ1oO4Q1zO7g00YKS2HQ1hQ10O1Q1iQ1jQ1jQ1kf4O6S2IO7g00YoS2JQ1jO1Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1sQ10Q14O2S2KQ2GQ1vO4Q1zO7O8Q1{Q23pB2124pB2125pB2126pB0127pB0128i2>4__p1pB012>S2Lp-0Q10Q10Q17Q18Q24f0O2f2O2Q18Q14Q1Af1Q1>f2Q12Q13O1O2O2O2pB1000pB1127pB1128pB112>S2Mf0Q18fHQ16O2p,5hmaxffHf8O4pB212:p-0Q10Q10Q1_Q1`O1Q1aQ1`O1Q2DQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ2FQ1hQ10O1Q1iQ1jQ1jQ1kQ2IQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1rQ2GQ1oO4Q1zO7O7Q2JQ1jO1Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q2KQ2GQ1mQ10Q1oQ1rO3O4Q1zO7O8Q1{Q23pB2124pB2125pB2126pB0127pB0128pB012>p-0Q10Q10Q17f2Q18f1f0O2O2Q18Q14Q1Af1f2O2O2pB1000pB1127pB1128pB112>f0Q18Q1?fHO2fHQ16f8O4pB212:O4O6Q1<Q1[Q1CQ2BO3p,4HtotQ1<Q10Q1Up,2t2Q1?Q1CO3Q1VQ1@p,1MO1Q12Q13O1O2S2NO3Q1ZQ1[Q1CQ1[Q1<Q10Q1Up,2t2Q1?f0O3Q2NO3pB0123f0Q2AQ1@Q1AfIQ1?O2O1Q1@Q1AQ16fIO2O1O2S2Of1O6Q1<Q10Q1Up,2t2Q1?Q2OO3Q2NO3Q1ZQ10g00ZQS2PQ10g00[kS2Qg00]DS2Rp,3hp3f0O1p,5maxc1O2S2SO1S2TpB0121S2UQ1?Q2AQ1@Q1AfJQ1?O2O1S2VQ1@Q1AQ16fJO2O1S2WO2O3Q10Q1<Q10f0Q2NO3pB012;f0Q1>Q2PQ2UQ1?Q2VO3Q2PQ2UQ1>Q1?g00]aS2XQ2VO1O2Q2WO3O2S2Yg00^AS2ZQ2UQ1?Q2VQ2WO4O6Q1<Q10Q2YQ2NO3Q1ZQ10Q2XQ1@Q1AfKQ1?O2S2[O1S2\O1Q10Q1<Q10Q1>Q2PQ2UQ1?Q1@Q1AfLQ1?O2S2]O1S2^O3Q2PQ2UQ1>Q1?f0O2S2_Q1@Q1AQ16fLO2S2`O1S2aO3O2Q2NO3pB012;f0Q2[g00_aS2bQ2[g00`?S2cQ1<Q1[Q1CQ2AQ2\Q1@Q1AQ16fKO2S2dO1S2eO2S2fO3Q1<Q10g00`fS2gQ14Q1BO2S2hQ1>Q2gQ14Q2[O2Q2gQ14Q2dO2O2O3S2ig00aCS2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q1[Q1[g00ahQ1<Q10Q2Xf1O1Q2Xf0O1O3Q1<Q1[f1f0O3g00bEf1f0O2O3pB0122i2?1xpB012?S2kQ1CQ10Q2gQ14f0O2pB012?S2lQ1BO1S2mg00bhS2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lg00cMS2oQ1BQ1BQ1}Q10Q1BO2O<S2pQ2fQ1>Q2lQ2[O1S2qQ2lQ2dO1S2rO2g00d:S2sQ1[Q1[Q1[Q10Q10Q10g00d`S2tQ2XQ2XQ2XQ1>g00e@S2uQ2\Q2qQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ2[Q2[Q1}Q10Q2[O2O<Q2eQ2rQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ2dQ2dQ1}Q10Q2dO2O<OBO<f3O4Q2ig00ecS2vQ14Q2`O2g00fES2wQ17Q15Q14Q2`O2Q1<Q10Q2gQ14Q2`O2S2xQ2`O3O2Q17Q18Q2`Q14O2Q1<Q10Q2xQ14O3O2O2Q2gQ14Q1AQ16fMO2S2yO2S2zQ10Q2vQ14Q1AfNQ1?O2S2{O2Q2wQ17Q15Q14Q2{O2Q1<Q10Q2gQ14Q2{O2S2|Q2{O3O2Q17Q18Q2{Q14O2Q1<Q10Q2|Q14O3O2O2Q2gQ14Q1AfOQ1?O2S2}O2S2~Q10Q2vQ14Q1BO2S30Q2wQ17Q15Q14Q1BO2Q1<Q10Q2hQ1BO3O2Q17Q18Q1BQ14O2Q1<Q10Q2hQ14O3O2O2S31Q2hQ10Q2LQ2Mf0Q18fSQ16O2p,5hmaxffSfCO4pB212:i2@2z6pB212@i2A2H6pB212Ai2B2z5pB212Bi2C2H5pB212Ci2D2z4pB212Di2E2H4pB212Ei2F7Hsplit0pB212FO2O6Q1<Q10Q1>Q2PQ2UQ1?Q2\O3Q2PQ2UQ1>Q1?Q2[O2Q2eO3O2Q2NO3Q2cQ1<Q1[Q1CQ2AQ2^Q2aO2S32O3Q1<Q10Q2hQ1>Q2gQ14Q2]O2Q2xO2O3S33Q2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2mQ2pQ32Q1>Q2lQ2]O1S34Q2lQ2`O1S35O2Q2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ2^Q34Q2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ2]Q2]Q1}Q10Q2]O2O<Q2aQ35Q2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ2`Q2`Q1}Q10Q2`O2O<OBO<f4O4S36Q33Q2vQ14Q2yO2S37Q2wQ17Q15Q14Q2yO2Q1<Q10Q2zQ2yO3O2Q17Q18Q2yQ14O2Q1<Q10Q2zQ14O3O2O2S38Q2gQ14Q1AQ16fNO2S39O2S3:Q10Q2vQ14Q2}O2S3;Q2wQ17Q15Q14Q2}O2Q1<Q10Q2~Q2}O3O2Q17Q18Q2}Q14O2Q1<Q10Q2~Q14O3O2O2S3<Q2gQ14Q1AfPQ1?O2S3=O2S3>Q10Q30Q31Q2hQ10Q10Q10Q1_Q1`O1Q1aQ1`O1Q2DQ1fQ10O1Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1oQ1wQ1pQ10Q1uQ1vO3O4Q1zO7Q1{Q23pB2124pB2125pB2126pB0127pB0128Q10Q10Q1<Q10f0Q1>Q24Q25O2O3pB1127pB1128f0p,5hmaxffTO2pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FS3?Q1<Q10fLQ1>Q1?Q2]O2O3S3@g00f_S3AQ10Q1>Q1?Q1AfMQ1?O2S3BO2S3CQ10Q1<Q10Q1>Q2PQ2UQ1?Q1@Q2{O1S3DO3Q2PQ2Uf0Q1@Q39O1S3EO3O2Q2NO3pB012;f1fMf0O6Q1<Q10Q1>Q2PQ2UQ1?Q1@Q3BO1S3FO3Q2PQ2UfMQ1@Q2yO1S3GO3O2Q2NO3Q1ZQ1[Q1@g00g=Q1WO1S3HO1Q1[Q1<Q1[f0Q1@p,1MO1O3pB0123Q2cQ1<Q1[Q1CQ2AQ3DQ3EO2S3IO3Q1<Q10Q2hQ1>Q2|Q3:O2O3S3JQ2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2mQ2pQ3IQ1>Q2lQ2{O1S3KQ2lQ39O1S3LO2Q2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ3DQ3KQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ2{Q2{Q1}Q10Q2{O2O<Q3EQ3LQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ39Q39Q1}Q10Q39O2O<OBO<f6O4S3MQ3JQ2vQ14Q1AQ16fOO2S3NO2S3OQ2wQ17Q15Q14Q3NO2Q1<Q10Q2gQ14Q3NO2S3PQ3NO3O2Q17Q18Q3NQ14O2Q1<Q10Q3PQ14O3O2O2S3QQ2gQ14Q1AQ16fPO2S3RO2S3SQ10Q2vQ14Q1AfQQ1?O2S3TO2S3UQ2wQ17Q15Q14Q3TO2Q1<Q10Q2gQ14Q3TO2S3VQ3TO3O2Q17Q18Q3TQ14O2Q1<Q10Q3VQ14O3O2O2S3WQ2gQ14Q1AfRQ1?O2S3XO2S3YQ10Q30Q31Q2hQ10Q10Q1_Q1`O1Q1aQ1`O1Q1cQ10f1O2S3ZQ1fQ10O1Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1pQ10Q1mQ10Q1oQ1tO3S3[Q1tO3Q1wQ1oO4Q1zO7Q1{Q23pB2124pB2125pB2126pB0127Q10Q1<Q10Q1>Q1Af0Q12Q13O1O2Q12Q13O1O2f0O3pB1127f0p,1MO1pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FQ1<Q10Q3Hp,1MO3S3\Q3\Q27Q1[Q28g00g[Q29p,1MQ12Q13O1O2O1S3]O1S3^Q3^Q28p,1MO1Q2?Q10Q1[pB112;Q1[Q10Q1[pB112;f0Q3]O1pB012<Q28Q28Q2@O6Q2?Q10Q1[Q28Q3]p,1Mf0O6O6pB012=f0O1pB212=g00h<S3_Q1XO1S3`g00h[Q1WQ3MQ3JQ3OQ3QQ3SQ10Q3UQ3WQ3YQ10Q30Q31Q2hQ10p-0Q10Q1_Q1`O1Q1aQ1`O1Q3ZQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ2FQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1tQ2GQ1oO4Q1zO7S3aQ2HQ1hQ10O1Q1iQ1jQ1jQ1kf3O6S3bO7Q2JQ1jO1Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q2KQ2GQ3[O4Q1zO7O8Q1{Q23pB2124pB2125pB2126pB0127pB012>p-0Q10Q17Q19f1O2Q18Q14Q1Af1Q12Q13O1O2O2pB1000pB1127pB112>f0Q18p,1MQ12Q1xQ1xQ1xQ13O1O1S3cO1O1O2p,1Mp,2HMO3pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FO2O6Q1<Q1[Q3`Q1@p,1MO1O3Q1ZQ1[Q3`Q1[Q1<Q10Q1Vf0Q12Q13O1O2Q1>Q1RQ1YO2S3dO3pB0123Q1}Q10Q3dO2Q1<Q10Q1VQ3`Q12Q13O1O2Q3dO3eQ1@p,1MO1f0O6pB212=Q1<Q10Q2NQ3dO3Q2cQ1<Q1[Q1CQ2AQ1@Q2}O1S3eQ1@Q3NO1S3fO2S3gO3Q1<Q10Q2hQ1>Q2~Q3PO2O3S3hQ2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2mQ2pQ3gQ1>Q2lQ2}O1S3iQ2lQ3NO1S3jO2Q2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ3eQ3iQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ2}Q2}Q1}Q10Q2}O2O<S3kQ3fQ3jQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ3NQ3NQ1}Q10Q3NO2O<OBO<f7O4Q3hQ2vQ14Q3RO2Q2wQ17Q15Q14Q3RO2Q1<Q10Q3SQ3RO3O2Q17Q18Q3RQ14O2Q1<Q10Q3SQ14O3O2O2Q2gQ14Q1AQ16fQO2S3lO2S3mQ10Q2vQ14Q3XO2Q2wQ17Q15Q14Q3XO2Q1<Q10Q3YQ3XO3O2Q17Q18Q3XQ14O2Q1<Q10Q3YQ14O3O2O2Q2gQ14Q1AfSQ1?O2S3nO2S3oQ10Q30Q31Q2hQ10Q10Q10Q10Q10Q10Q10Q10Q10g00i?S3pQ1`g00i_S3qg00jKS3rQ10g00k4S3sQ10g00k]Q10g00l>Q13O1O2S3tg00l\S3uQ10Q3_Q3_Q3_g00mES3vO1O1S3wO1O2S3xO3Q3rQ10Q3sQ10Q3tQ3uQ10Q3wO2S3yO3Q3rQ10Q3uQ10Q3_Q3vO1O2S3zQ3uQ10Q3vO2S3{O3O3O3g00mdS3|O2Q3pQ1`Q3qQ3rQ10Q3xQ3rQ10Q3yQ3rQ10Q3sQ10Q3tQ3zO3Q3{O3O3O3Q3|O2Q1_Q1`O1O3O3Q1aQ1`O1Q1bQ10Q1bQ10Q1bQ10Q2CQ10O1f8Q1cQ10f6O2O4f8Q1bQ10Q1cQ10f4O2f3Q1cQ10f8O2O4O4f1Q1bQ10Q1bQ10Q2CQ10O1f2Q1cQ10f7O2O4f8Q1bQ10Q1cQ10f5O2f8Q2CQ10O1O4O4O4Q1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1nQ10Q1qQ1qQ1xQ13O1O1S3}O1O2Q1wQ1pQ10Q1nQ10Q1xQ3}O1O2Q1nQ10Q1qQ3cO1O2O3O4Q1zO7Q2JQ1jO1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1nQ10Q1xQ1qQ13O1O1S3~O2S40Q1wQ1pQ10Q1nQ10Q3}O2S41Q1nQ10Q1xQ3~O1O2S42O3O4Q1zO7Q2JQ1jO1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1pQ10Q1oQ1nQ10Q1qQ3~O1O2S43O3Q1wQ40O4Q1zO7Q2JQ1jO1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q43Q1wQ1pQ10Q42Q1mQ10Q41Q2KO3O3O4Q1zO7Q2JQ1jO1Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1oQ1wQ2KO4Q1zO7O8O8O8O8Q1{Q23pB2124pB2125pB2126pB0127pB0128pB0129i2G4__x4pB012Gi2H4__x5pB012Hi2I4__x6pB012Ii2J4__x7pB012Ji2K4__x8pB012KQ10Q10Q10Q10Q10Q10Q10Q10Q1<Q10f5Q1>f6f7O2O3Q1<Q10f2Q1>f3f5O2O3Q1<Q10Q1>f2f5O2f3O3Q1<Q10f6Q1>f7Q1Af5Q14O2O2O3Q1<Q10f4Q14O3pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112GpB112HpB112IpB112JpB112Kf0f5f3f1Q1YQ2PQ2UfWQ1@Q1AQ16fWO2O1O3Q1RQ2NQ2PQ2UQ1?Q1@Q1AfWQ1?O2S44O1O3f7f8f9fCO<pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212Fi2L3HbspB212Li2M2HtpB212MpB212=pB212MpB212MQ1<Q10Q1Up,2t2Q1?Q2VO3Q14O3epB212MpB212MQ1<Q10Q1Up,2t2Q1?Q1@Q26O1O3Q14O3Q10Q17Q1DQ15f0fJO2O2S45Q2Rp,3hp3f1O1p,5maxc1O2S46Q1~Q1}Q1~f0O2Q1<Q1~Q2Rp,3hp3f2O1p,5maxc1O2S47f0O3Q1~Q1<Q1~Q2Rp,3hp3f4O1p,5maxc1O2f0O3Q1<Q1~f1g00nPS48O3i2N1EpB112Nf1Q1<Q1~Q2Rp,3hp3f3O1p,5maxc1O2S49Q20O3g00o0Q1<Q1~Q20Q48O3g00oOQ10Q2Ti2O1qpB012OS4:Q1?Q3Df4O4Q10Q17Q1DQ15f0Q1>Q1?Q2XQ3eO1S4;O2S4<O2O2Q18Q14Q4:f1O1O2pB1000i2P1ipB112PQ17Q18Q1?f5O2Q15f5Q4<O2O2Q18Q4:f6O1Q2PQ4:Q1?Q1@Q3=O1S4=O3S4>O2pB1000pB1000Q1ZQ1~Q2Rp,3hp3f5O1p,5maxc1O2Q1~Q10Q17Q1DQ15f0Q1>Q1?Q2XQ1@Q3TO1S4?O1S4@O2S4AO2O2S4BQ18Q14Q2QQ46O1O2S4CpB1000pB112PS4DQ17Q18Q1?f7O2S4EQ15f7Q4AO2S4FO2S4GQ18Q2Qf2O1Q2PQ4:Q1?Q1@Q3XO1S4HO3S4IO2pB1000pB1000pB0120f0Q20f1O6Q10Q17Q1DQ15f0Q1>Q1?Q2XQ4=O1S4JO2S4KO2O2Q4CpB1000pB112PQ17Q18Q1?f6O2S4LQ15f6Q4KO2S4MO2S4NQ18Q2QQ20O1Q2PQ4:Q1?Q4?O3S4OO2pB1000pB1000f0Q10Q4BQ1~Q17Q18Q14Q2Qf0O1O2S4PQ18Q2Qf0O1Q12Q13O1O2Q18Q14Q2Qf1O1O2g0113f0O1f1n2001000000120000000pB0120Q1~Q4PpB1120f0Q47O1pB212=i2Q2_HpB012QpB012PQ3AQ10Q3=Q10Q17Q4EQ15f7Q2_O2O2pB012;Q2cQ4DQ4GQ18Q12Q13O1Q4IO2S4QpB1000S4RpB1000Q4DQ17Q4EQ15f7Q1>Q1?Q3VO2O2O2Q4QpB1000pB1000S4Sg012PS4TQ4DQ4NQ18Q12Q13O1Q4OO2S4UpB1000Q4Dp-0p-0f1f1pB1000pB0122pB012?S4VQ17Q4LQ15f6Q1>Q1?Q10f0pB012?Q2lQ3=O1S4WO1S4XO2S4YO2S4ZO2S4[Q18Q12Q13O1Q4>O2S4\O2g013:S4]Q4DO1Q4TQ4NQ4\Q4[Q4\g013XS4^Q4LQ4MQ4LQ4ZQ4]Q4LO1Q2jQ10Q10Q15Q10f0pB012?Q15Q10Q10Q4]Q15f1f0O2O1pB0122pB012?S4_f6f6Q1}Q10f6O2Q4KQ4YQ2sQ10Q10Q10Q10Q10Q10Q1>Q10f0pB012?Q10f0pB012?Q10f0pB012?Q1>Q10Q10Q1}Q10g014AQ10Q10g014dQ1>f1f0O2O4O2i2R1mpB012RpB0123S4`Q1?Q1?Q1}Q10Q1?O2S4aQ4JQ4XQ2nQ1[Q10Q10Q10Q2XQ2XQ10f0pB012?Q10f0pB012?Q1[Q1}Q10Q2Xf0O1O2pB012?S4bQ4=Q4WQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ3=Q3=Q1}Q10Q3=O2O<S4cO<OBO<O6g015HS4dQ4\Q4\Q1}p-0Q4\O2Q1<p-0Q4\Q4\O3eO3O6O6f0O4S4eQ4SQ2cQ1<Q1[Q1CQ2AQ4?Q1@Q3lO1S4fO2S4gO3S4hQ1<Q10Q2hQ1>Q3VQ3mO2S4iO3S4jQ2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2mQ2pQ4gQ1>Q2lQ3TO1S4kQ2lQ3lO1S4lO2Q2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ4?Q4kQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ3TQ3TQ1}Q10Q3TO2O<S4mQ4fQ4lQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ3lQ3lQ1}Q10Q3lO2O<S4nOBO<f9O4S4oQ4jQ2vQ14Q1AQ16fRO2S4pO2S4qQ2wQ17Q15Q14Q4pO2Q1<Q10Q2gQ14Q4pO2S4rQ4pO3O2Q17Q18Q4pQ14O2Q1<Q10Q4rQ14O3O2O2S4sQ2gQ14Q1AQ16fSO2S4tO2S4uQ10Q2vQ14Q1AfTQ1?O2S4vO2S4wQ2wQ17Q15Q14Q4vO2Q1<Q10Q2gQ14Q4vO2S4xQ4vO3O2Q17Q18Q4vQ14O2Q1<Q10Q4xQ14O3O2O2S4yQ2gQ14Q1AfUQ1?O2S4zO2S4{Q10Q30Q31Q2hQ10Q10Q10Q10Q1_Q1`O1Q1aQ1`O1Q1eQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ2FQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1pQ10Q1oQ1tO3S4|Q2GQ1rO4Q1zO7S4}Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1rg015nS4~Q1yO4Q1zO7S50O7S51Q2JQ1jO1Q2FQ1hQ10O1Q1iQ1jQ1jQ1kQ4}Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1rQ4~Q1pQ10Q4|Q1mQ10Q1yQ4|O3O3O4Q1zO7O7S52O8Q1{Q23pB2124pB2125pB2126pB0127pB0128pB0129Q10Q10Q10Q17Q18Q1>f0Q12Q13O1O2S53f1O2S54Q15f1f2O2O2S55Q17Q18Q24f2O2S56Q15f2Q1>Q24Q1Af3Q24O2O2O2O2pB1000pB1127pB1128pB1129f0fYf?p,5hmaxff>O4pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212Fi2S3HP0pB212SQ4JQ2bQ3=Q4eQ4SQ4oQ4jQ4qQ4sQ4uQ10Q4wQ4yQ4{Q10Q30Q31Q2hQ10Q2LQ2Mf0Q18fYQ16O2p,5hmaxffYfIO4pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212SO2O6O2Q4\Q2cQ10Q17Q1DQ15f0Q1>Q1?Q2XQ4HO1O2S57O2O2Q4CpB1000pB112PS58Q17Q18Q1?f8O2S59Q15f8Q57O2O2Q18Q12Q13O1Q2PQ4:Q1?Q1@Q3nO1S5:O3O2S5;pB1000pB1000Q58Q17Q59Q15f8Q1>Q1?Q3YO2O2O2Q5;pB1000pB1000S5<Q4TQ58Q4RQ58Q4VQ17Q4EQ15f7Q1>Q1?Q10f0pB012?Q4kO1S5=O2S5>O2S5?O2S5@Q4UO2Q4]Q58O1Q4TQ4GQ4UQ5@Q4UQ4^Q4EQ4FQ4EQ5?Q4]Q4EO1Q2jQ10Q10Q15Q10f0pB012?Q15Q4_f7f7Q1}Q10f7O2Q4AQ5>Q2sQ10Q10Q10Q10Q10Q10Q1>Q10f0pB012?Q10f0pB012?Q10f0pB012?Q1>Q4`Q1?Q1?Q4aQ4@Q5=Q2nQ1[Q10Q10Q10Q2XQ2XQ10f0pB012?Q10f0pB012?Q4bQ4?Q4kQ4mO<OBO<O6Q4dQ4UQ4UQ1}p-0Q4UO2Q1<p-0Q4UQ4UO3eO3O6O6f1O4Q5<Q2cQ1<Q1[Q1CQ2AQ4HQ1@Q4pO1S5AO2S5BO3Q1<Q10Q2hQ1>Q3YQ4rO2O3S5CQ2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2mQ2pQ5BQ1>Q2lQ3XO1S5DQ2lQ4pO1S5EO2Q2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ4HQ5DQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ3XQ3XQ1}Q10Q3XO2O<Q5AQ5EQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ4pQ4pQ1}Q10Q4pO2O<OBO<f:O4Q5CQ2vQ14Q4tO2Q2wQ17Q15Q14Q4tO2Q1<Q10Q4uQ4tO3O2Q17Q18Q4tQ14O2Q1<Q10Q4uQ14O3O2O2Q2gQ14Q1AQ16fTO2S5FO2S5GQ10Q2vQ14Q4zO2Q2wQ17Q15Q14Q4zO2Q1<Q10Q4{Q4zO3O2Q17Q18Q4zQ14O2Q1<Q10Q4{Q14O3O2O2Q2gQ14Q1AfVQ1?O2S5HO2S5IQ10Q30Q31Q2hQ10p-0Q10Q1_Q1`O1Q1aQ1`O1Q1bQ10Q2CQ10O1f1Q1bQ10Q2CQ10O1f1Q1bQ10Q3Zf1Q2CQ10O1O4O4O4Q1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1tQ2GQ42O4Q1zO7Q2JQ1jO1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q42Q1wQ2KO4Q1zO7Q2JQ1jO1Q3bO8O8Q1{Q23pB2124pB2125pB2126pB0127pB012>p-0Q10Q19Q1<Q10f1Q14O3f3pB1000pB1000pB1127pB112>f0g016US5JQ2PQ2UQ1?Q1@Q1AfZQ1?O2O1O3f9fAO4pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212SpB212=i2T2HPpB212TpB212TO2pB012NQ1<Q1~Q49Q48O3Q1}Q1~Q48O2pB012Nn0112000020100f0O1pB212NpB2120i2U2HppB012UpB0121Q10Q45Q1<Q1~Q46Q48O3pB1000pB1121g0172S5KQ10Q1;Q1<Q10Q1=fKf1Q1?Q1CO4p,4blc2f1O1O3S5LpB1000pB1120Q17Q10Q1FQ1GQ17Q18Q12Q13O1Q1HfLp,3hp3f2O1O2S5MO2Q18Q5Mp,1MO2O2pB1000pB1000pB1121S5NQ17Q10Q1KQ1LQ1<Q10Q5MQ1MO3pB1000pB1000pB1121S5OQ10Q1NQ1<Q10Q1OfKf1O2Q1PO3pB1000pB1122S5PO2S5QO2Q10Q1;Q3AQ1[Q32Q1[Q1<Q10Q2PQ10Q2Qg017MS5RQ2Sg017kS5SQ1HfMp,3hp3f0O1O2f3O2O2O1pB0121S5TQ1?f0O3p,4blc2f2O1O3pB0123Q3AQ10Q1>Q2PQ10Q2QQ5RQ2SQ5SQ1HfLp,3hp3f0O1O2f2O2O2O1pB0121S5UQ1?Q2^O3Q2PQ5UQ1>Q1?Q2XQ2^O1S5VO2Q2aO3O2Q10Q1<Q10f0p,4blc2f2O1O3pB012;Q3AQ10Q2]Q10Q1<Q10Q1>Q2PQ5TQ1?Q3FO3S5WQ2PQ5TQ2_Q3GO3O2p,4blc2f2O1O3pB012;Q3?Q3@Q1ZQ10fMQ10Q1<Q10Q1>Q2PQ10Q2QQ5RQ2SQ5SQ1HfNp,3hp3f0O1O2f4O2O2O1pB0121S5XQ1?Q3DO3S5YQ2PQ5Xf0Q3EO3O2p,4blc2f3O1O3pB012;Q27Q10Q5WQ2PQ10Q14pB0000Q1?Q3FO3Q14g018HQ5TQ10Q14pB0000Q1?Q3FQ10Q17Q1DQ15f0Q1>Q1?Q2XQ3DO1O2O2O2Q1ZQ10Q4;Q10Q17Q18Q1?f2O2Q15f2Q2_O2O2pB012;f0Q2}Q2bQ2}Q2cQ17Q18Q1?f1O2S5ZQ15f1Q4<O2S5[O2Q17Q5ZQ15f1Q1>Q1?Q2~O2O2O2S5\Q4^Q5ZQ5[Q5ZQ15f1Q1>Q1?Q10f0pB012?Q3iO1S5]O2S5^O2Q4]Q5ZO1Q2jQ10Q10Q15Q10f0pB012?Q15Q4_f1f1Q1}Q10f1O2Q4<Q5^Q2sQ10Q10Q10Q10Q10Q10Q1>Q10f0pB012?Q10f0pB012?Q10f0pB012?Q1>Q4`Q1?Q1?Q4aQ4;Q5]Q2nQ1[Q10Q10Q10Q2XQ2XQ10f0pB012?Q10f0pB012?Q4bQ3eQ3iQ3kO<OBO<O6f0O4Q5\Q2cQ1<Q1[Q1CQ2AQ4=Q1@Q3RO1S5_O2S5`O3S5aQ1<Q10Q2hQ1>Q3>Q3SO2S5bO3S5cQ2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2mQ2pQ5`Q1>Q4WQ2lQ3RO1S5dO2Q2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ4=Q4WQ4cQ5_Q5dQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ3RQ3RQ1}Q10Q3RO2O<S5eOBO<f8O4S5fQ5cQ2vQ14Q3lO2S5gQ2wQ17Q15Q14Q3lO2Q1<Q10Q3mQ3lO3O2Q17Q18Q3lQ14O2Q1<Q10Q3mQ14O3O2O2S5hQ4rQ10Q2vQ14Q3nO2S5iQ2wQ17Q15Q14Q3nO2Q1<Q10Q3oQ3nO3O2Q17Q18Q3nQ14O2Q1<Q10Q3oQ14O3O2O2S5jQ4xQ10Q30Q31Q2hQ10Q2LQ2Mf0Q18fXQ16O2p,5hmaxffXfHO4pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212Fi2V3Hp0pB212VO2O6Q17Q5ZQ15f1Q1>Q1?Q2}O2O2O2Q3AQ1~Q48Q1~Q1<Q10Q2QQ5Rf0Q5SQ1HfPp,3hp3f3O1O2f6O2O2O1Q14O3pB0120Q1}Q10Q14O2Q47f6f2Q2cQ5aQ5cQ2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2hQ2pQ5`Q5bQ2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ4=Q3>Q4cQ5_Q3SQ5eOBO<f8O4S5kQ5cQ5gQ5hQ4rQ10Q5iQ5jQ4xQ10Q30Q31Q2hQ10Q10Q10Q10Q1_Q1`O1Q1aQ1`O1Q1eQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ52Q2JQ1jO1Q51O8Q1{Q1|f0f2Q21Q22O4S5lpB2124pB2125pB2126pB0127pB0128pB0129Q10Q10Q10Q17Q54Q15f1Q1>Q53Q1Af2Q53O2O2O2O2Q17Q56Q15f2f3O2S5mO2S5npB1000pB1127pB1128pB1129f0fXf:p,5hmaxff8O4pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FO2O6pB212UpB012UpB0121O5g019fQ1?Q3FO2O6Q1<Q10Q5WQ14O3Q3AQ10Q14Q10Q1<Q10Q1>f0Q2PQ10Q2QQ5RQ2SQ5SQ1HfOp,3hp3f0O1O2f5O2O2O1pB0121fOQ3fO3O2p,4blc2f4O1O3pB012;g01;Hf3Q12Q13O1O2g01;hS5oQ1<Q10f3Q12Q13O1O3S5pg01<HS5qQ5pO1O2Q5oQ1<Q10f4Q12Q13O1O3S5rQ5qQ5rO1Q1<Q10Q1>Q14Q2PQ10Q2QQ5RQ2SQ5SQ1HfPp,3hp3f0O1O2f6O2O2O1pB0121fPQ5_O3O2p,4blc2f5O1O3f0Q1<Q10f5Q12Q13O1O3S5sQ3AQ10Q12Q13O1Q10Q1;Q1<Q10Q2PQ10Q2QQ5RQ2SQ5SQ1HfSp,3hp3f0O1O2S5tf2O2O2O1pB0121Q1?Q5:O3Q14O3Q1<Q10Q1>Q14Q2PQ10Q2QQ5RQ2SQ5SQ1HfTp,3hp3f0O1O2f3O2O2O1pB0121fTQ1@Q5FO1O3O2p,4blc2f2O1O3i2W5HlowzpB112Wi2X3HbrpB112XpB0120Q1QQ1<Q10Q2PQ10Q2QQ5RQ2SQ5SQ1HfRp,3hp3f0O1O2Q12Q13O1O2O2O1pB0121Q1?Q4HO3Q14O3Q3AQ10Q1SQ10Q1<Q10Q1>Q14f0O2S5uQ1RO3pB012;Q2cQ1<Q1[Q1CQ2AQ5:Q1@Q4tO1S5vO2S5wO3Q1<Q10Q2hQ1>Q3oQ4uO2O3S5xQ2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2mQ2pQ5wQ1>Q2lQ3nO1S5yQ2lQ4tO1S5zO2Q2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ5:Q5yQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ3nQ3nQ1}Q10Q3nO2O<Q5vQ5zQ2nQ10Q1[Q10Q10Q1@Q10f0pB012?Q2XQ2lQ2oQ4tQ4tQ1}Q10Q4tO2O<OBO<f;O4Q5xQ2vQ14Q5FO2Q2wQ17Q15Q14Q5FO2Q1<Q10Q5GQ5FO3O2Q17Q18Q5FQ14O2Q1<Q10Q5GQ14O3O2O2Q2gQ14Q1AQ16fUO2O2Q10Q2vQ14Q5HO2Q2wQ17Q15Q14Q5HO2Q1<Q10Q5IQ5HO3O2Q17Q18Q5HQ14O2Q1<Q10Q5IQ14O3O2O2Q2gQ14Q44O2Q10Q30Q31Q2hQ10Q10Q1_Q1`O1Q1aQ1`O1Q3ZQ1fQ10O1Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1pQ10Q2KQ1mQ10Q1oQ2KO3O3Q1wQ1oO4Q1zO7Q1{Q23pB2124pB2125pB2126pB0127Q10Q1<Q10Q1>Q14Q1Af0Q14O2O2f0O3pB1127f0Q1RO1pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FQ2PQ10Q2QQ5RQ2SQ5SQ5tQ12Q13O1O2O2O1pB0121fSQ5vO3fAO6pB012WpB012Xf6f0f5f3O8i2Y1epB012Yf0O1Q5qQ5sO1Q3AQ10p,4blc2f6O1Q10Q1<Q10Q5up,4blc2f7O1O3pB012;Q4oQ4jQ4qQ4sQ4uQ10Q4wQ4yQ4{Q10Q30Q31Q2hQ10Q10Q1_Q1`O1Q1aQ1`O1Q3ZQ1fQ10O1Q1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1pQ10Q2KQ1oO3Q1wQ1oO4Q1zO7Q1{Q23pB2124pB2125pB2126pB0127Q10Q1<Q10Q5uf0O3pB1127f0p,4blc2f>O1O1pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FQ2PQ10Q2QQ5RQ2SQ5SQ1HfQp,3hp3f0O1O2f7O2O2O1pB0121fQQ4fO3f@f6Q2cQ4hQ4jQ2jQ1[Q10Q1<Q1[O1Q2XQ1<Q10O1Q2kQ1CQ2hQ2pQ4gQ4iQ2sQ1[Q1[Q1[Q10Q10Q10Q2tQ2XQ2XQ2XQ1>Q2uQ4?Q3VQ4mQ4fQ3mQ4nOBO<f9O4Q4jQ4qQ4sQ4uQ10Q4wQ4yQ4{Q10Q30Q31Q2hQ10Q10Q10Q1_Q1`O1Q1aQ1`O1Q2DQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kg01<aQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1oQ1wQ1tO4Q1zO7O6Q2JQ1jO1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ2FQ1hQ10O1Q1iQ1jQ1jQ1kQ3aQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1oQ2GQ1rO4Q1zO7S5{O7S5|Q2JQ1jO1Q2FQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1tQ4~Q1oO4Q1zO7Q5{O7O8O8Q1{Q5lpB2124pB2125pB2126pB0127pB0128Q10Q10Q1<Q10f0Q12Q13O1O3Q5JpB1000Q17Q18Q12Q13O1f1O2Q18f1f2O2O2S5}Q17Q15Q12Q13O1f2O2Q18f2f3O2S5~O2pB1000pB1000pB1127pB1128f0p,1Mf>f8f=O4pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FO2O6i2Z3HnepB012Zf0O1i2[1sn200112[00021112Y11123pB212[Q5Yf0O6pB212WQ3Cf0O6pB212=Q5VQ2bQ2]Q36Q33Q37Q38Q3:Q10Q3;Q3<Q3>Q10Q30Q31Q2hQ10Q2LQ2Mf0Q18fTQ16O2p,5hmaxffTfDO4pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FO2O6Q2PQ5UQ1?Q32O3Q2ZQ5UQ1?Q2^Q2aO4O6Q1Cf4O6Q5LepB012XpB0120Q5KQ5NQ5QQ10Q1FQ1Gg01=EfMf2O2Q5oQ18fMf2O2g01=lS60fMf2O2O2Q5oQ18fNf3O2Q60fNf3O2Q17Q18Q12Q13O1Q1HfNp,3hp3f4O1O2S61O2Q18Q61p,1MO2O2f0Q18fOf4O2f=f5Q5fQ5cQ5gQ5hQ4rQ10Q5iQ5jQ4xQ10Q30Q31Q2hQ10p-0Q10Q10Q10Q1_Q1`O1Q1aQ1`O1Q1eQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ5{Q2JQ1jO1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ2FQ1hQ10O1Q1iQ1jQ1jQ1kQ2HQ1hQ10O1Q1iQ1jQ1jQ1kf5O6S62Q50O7Q2JQ1jO1Q2FQ1hQ10O1Q1iQ1jQ1jQ1kQ5{Q50O7S63O8O8Q1{Q23pB2124pB2125pB2126pB0127pB0128pB0129pB012>p-0Q10Q10Q10Q18f0f1O2S64Q17f4Q5mO2Q17Q5~Q15f3f4O2O2S65pB1000pB1000pB1127pB1128pB1129pB112>f0Q18Q1?f=O2Q16f=fXf8f<O6pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212Ff3O3Q17Q18Q12Q13O1Q1HfOp,3hp3f5O1O2S66O2Q18Q66p,1MO2O2Q4oQ4jQ4qQ4sQ4uQ10Q4wQ4yQ4{Q10Q30Q31Q2hQ10Q10Q10Q1_Q1`O1Q1aQ1`O1Q2DQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ5|Q2JQ1jO1Q5|O8Q1{Q23pB2124pB2125pB2126pB0127pB0128Q10Q10Q17Q19Q64O2Q5}pB1000pB1127pB1128f0p,1MQ1HfXp,3hp3f>O1O2f8O3pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212=i2\3HhppB012\f0O1Q60fOf4O2Q3AQ10Q1Hp,2t2p,3hp3f5O1O2Q10Q1;pB012;p,5Hrng2f5Q5fQ5cQ5gQ5hQ4rQ10Q5iQ5jQ4xQ10Q30Q31Q2hQ10Q10Q10Q10Q1_Q1`O1Q1aQ1`O1Q1eQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ51Q2JQ1jO1Q51O8Q1{Q23pB2124pB2125pB2126pB0127pB0128pB0129Q10Q10Q10Q55Q5npB1000pB1127pB1128pB1129f0Q16f=p,5hmaxff<O4pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FO2Q66f;f5Q5kQ5cQ5gQ5hQ4rQ10Q5iQ5jQ4xQ10Q30Q31Q2hQ10p-0Q10Q10Q10Q1_Q1`O1Q1aQ1`O1Q1eQ1fQ10O1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ1gQ1hQ10O1Q1iQ1jQ1jQ1kQ1lQ10Q1yg01>HQ1rO4Q1zO7Q2JQ1jO1Q2EQ1hQ10O1Q1iQ1jQ1jQ1kQ2FQ1hQ10O1Q1iQ1jQ1jQ1kQ4}Q62O7Q2JQ1jO1Q63O8O8Q1{Q5lpB2124pB2125pB2126pB0127pB0128pB0129pB012>p-0Q10Q10Q10Q60f2f1O2Q17Q56f4O2Q65pB1000pB1000pB1127pB1128pB1129pB112>f0Q15f=Q16O2fXf=p,5hmaxff8f<O6pB212:pB212@pB212ApB212BpB212CpB212DpB212EpB212FO2O6pB012\f0O1i2]1li2^1gn200112[00021112]1112^pB212[i2_2HlpB012_pB012UpB0121Q5KQ5OQ5Pf4f3O4O4O4i2`7HnoleafpB212`i2a5Hlow0pB212ai2b6HsplitpB212bi2c4HoutpB012ci2d4HintpB012di2e3HlopB012ei2f4HbalpB012fi2g4HrngpB012gi2h3HatpB012hi2i3HhipB012ii2j2HhpB012ji2k3HnrpB012ki2l2HbpB012lf9f8f7f6f5f4f3f2f1f0O:i2m7q2_bitsi2n4q2_ni2o4q2_hi2p5q2_hii2q5q2_ati2r6q2_rngi2s6q2_bali2t5q2_loi2u6q2_inti2v6q2_outn4000010000101:112m12n12o12p12q12r12s12t12u12vi2w4HwltpB212wi2x4HinvpB012xi2y1tpB012yi2z1hpB012zo").
Qed.

End Pass2.

Print Assumptions pass2_entry.
Print Assumptions pass2_walk.
Print Assumptions pass2_exit.
