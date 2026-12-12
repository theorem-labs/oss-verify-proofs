(* [comment removed for export]















 *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkXt CkMathCrc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_CkMathAdler () := KReplay.lz_vm "##MEI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3cks;CkMathAdler8adler_ok!t9,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!tp?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!va[7CkModel4lo16!skdBASE!skdhi!tXeE!x|$32_combine_model!wp<8ltb_spec!yS29Datatypes8BoolSpec!y\>3ltb!sg<4bool!{Q]!uO'3M32!sjc:!|9%comb!wsdcsub!v/=add!sC<4land!{BG!}3=3!tK@le!sC>mu!x|=6modulo!sF=shiftr!sF<>pow_pos_nonneg!#4?74True!yb>:pow!sf&K!yi<list01I4!sj&9micromega:ZM!s1';!t#%!xJ$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!#::=N02!wF<8B!ul&C!z7@CZ!sT$Checker_sou!~M/!{q-2eq01K!#66@1I!s`;0!tTA=!tT0C!{#<4find!#?nf@land_65535_range!s{g>mod_BASE!sym@!#8S+!s{&!#5E;leb_l!sF=7div_modC!wi73no!#AW=div!sC<=mod_pos_bound!sMAneg!sM25!xK$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#6vA2K!z7@!#6v/2!}kD5Psatz06!sOK2!tl<3nat!sEC1!u2N1!#8b?3!sD@2!#6dE8!#4XD4!sIE3!sIE!v2=6option!sH>!#44$2!|2Agt!ueF!twF5".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(* ========================================================================= *)
(** ** The mathematical Adler-32                                              *)
(* ========================================================================= *)

(** one byte, both sums reduced *)
Definition adler_stepm (ab : Z * Z) (x : Z) : Z * Z :=
  let a := (fst ab + x) mod BASE in (a, (snd ab + a) mod BASE).

Definition adler_sums (ab : Z * Z) (bs : list Z) : Z * Z := fold_left adler_stepm bs ab.

Lemma adler_sums_nil : forall ab, adler_sums ab [] = ab.
Proof. reflexivity. Qed.
Lemma adler_sums_cons : forall ab x r, adler_sums ab (x :: r) = adler_sums (adler_stepm ab x) r.
Proof. reflexivity. Qed.
Lemma adler_sums_app : forall ab xs ys, adler_sums ab (xs ++ ys) = adler_sums (adler_sums ab xs) ys.
Proof. intros. unfold adler_sums. apply fold_left_app. Qed.

(** a "valid" adler value: what [adler32] returns (both halves below BASE) *)
Definition adler_ok (adler : Z) : Prop :=
  0 <= adler < 2 ^ 32 /\ lo16 adler < BASE /\ hi16 adler < BASE.

Definition adler_spec (adler : Z) (bs : list Z) : Z :=
  let ab := adler_sums (lo16 adler, hi16 adler) bs in adler_comb (fst ab) (snd ab).

(* ------------------------------------------------------------------------- *)
(** *** small arithmetic facts                                                *)
(* ------------------------------------------------------------------------- *)

Lemma BASE_pos : 0 < BASE. Proof. unfold BASE. lia. Qed.

Lemma lo16_range : forall x, 0 <= lo16 x < 65536.
Proof.
  intros x. unfold lo16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  change (2 ^ 16) with 65536. apply Z.mod_pos_bound. lia.
Qed.

Lemma hi16_range : forall x, 0 <= hi16 x < 65536.
Proof.
  intros x. unfold hi16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  change (2 ^ 16) with 65536. apply Z.mod_pos_bound. lia.
Qed.

Lemma lo16_mod : forall x, lo16 x = x mod 65536.
Proof. intros x. unfold lo16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma hi16_div_mod : forall x, hi16 x = (x / 65536) mod 65536.
Proof.
  intros x. unfold hi16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

(** [adler_comb a b = a | b << 16] is [a + 65536 b] on half-words *)
Lemma adler_comb_add : forall a b, 0 <= a < 65536 -> 0 <= b -> adler_comb a b = a + 65536 * b.
Proof.
  intros a b Ha Hb. unfold adler_comb.
  rewrite <- Z.lxor_lor by (apply land_shiftl_disj; [change (2 ^ 16) with 65536; lia | lia | lia]).
  rewrite (lxor_shiftl_add a b 16) by (change (2 ^ 16) with 65536; lia).
  change (2 ^ 16) with 65536. reflexivity.
Qed.

Lemma adler_comb_range : forall a b, 0 <= a < 65536 -> 0 <= b < 65536 -> 0 <= adler_comb a b < 2 ^ 32.
Proof. intros a b Ha Hb. rewrite adler_comb_add by lia. lia. Qed.

Lemma lo16_comb : forall a b, 0 <= a < 65536 -> 0 <= b -> lo16 (adler_comb a b) = a.
Proof.
  intros a b Ha Hb. rewrite adler_comb_add, lo16_mod by lia.
  replace (a + 65536 * b) with (a + b * 65536) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma hi16_comb : forall a b, 0 <= a < 65536 -> 0 <= b < 65536 -> hi16 (adler_comb a b) = b.
Proof.
  intros a b Ha Hb. rewrite adler_comb_add, hi16_div_mod by lia.
  replace (a + 65536 * b) with (a + b * 65536) by lia.
  rewrite Z.div_add by lia. rewrite (Z.div_small a) by lia.
  apply Z.mod_small. lia.
Qed.

Lemma csub_mod : forall x, 0 <= x < 2 * BASE -> csub x = x mod BASE.
Proof.
  intros x Hx. unfold csub. destruct (Z.leb_spec BASE x).
  - apply (Z.mod_unique_pos x BASE 1); unfold BASE in *; lia.
  - symmetry. apply Z.mod_small. lia.
Qed.

Lemma csub_id : forall x, x < BASE -> csub x = x.
Proof. intros x Hx. unfold csub. destruct (Z.leb_spec BASE x); lia. Qed.

Lemma mod_BASE_sub : forall x, x - x / BASE * BASE = x mod BASE.
Proof. intros x. rewrite (Z.mod_eq x BASE) by (unfold BASE; lia). lia. Qed.

Lemma mod_BASE_range : forall x, 0 <= x mod BASE < BASE.
Proof. intros. apply Z.mod_pos_bound. apply BASE_pos. Qed.

(* ========================================================================= *)
(** ** deferred reduction = per-byte reduction                                *)
(* ========================================================================= *)

Lemma adler_stepm_mod : forall a b x,
  adler_stepm (a mod BASE, b mod BASE) x = adler_stepm (a, b) x.
Proof.
  intros a b x. unfold adler_stepm. cbn [fst snd]. pose proof BASE_pos.
  f_equal.
  - rewrite Z.add_mod_idemp_l by lia. reflexivity.
  - rewrite Z.add_mod_idemp_l by lia. rewrite (Z.add_mod_idemp_l a x) by lia.
    rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.

(** the plain running sums, reduced at the end, are the reduced running sums *)
Theorem adler_fold_sums : forall bs a b,
  adler_sums (a mod BASE, b mod BASE) bs
  = (fst (adler_fold (a, b) bs) mod BASE, snd (adler_fold (a, b) bs) mod BASE).
Proof.
  induction bs as [|x r IH]; intros a b; [reflexivity|].
  rewrite adler_sums_cons, adler_fold_cons, adler_stepm_mod.
  unfold adler_stepm. cbn [fst snd].
  rewrite Z.add_mod_idemp_r by (unfold BASE; lia). apply IH.
Qed.

Corollary adler_fold_sums_small : forall bs a b, 0 <= a < BASE -> 0 <= b < BASE ->
  adler_sums (a, b) bs
  = (fst (adler_fold (a, b) bs) mod BASE, snd (adler_fold (a, b) bs) mod BASE).
Proof.
  intros bs a b Ha Hb. rewrite <- adler_fold_sums.
  rewrite (Z.mod_small a BASE Ha), (Z.mod_small b BASE Hb). reflexivity.
Qed.

Lemma adler_sums_range : forall bs a b, 0 <= a < BASE -> 0 <= b < BASE ->
  0 <= fst (adler_sums (a, b) bs) < BASE /\ 0 <= snd (adler_sums (a, b) bs) < BASE.
Proof.
  intros bs a b Ha Hb. rewrite adler_fold_sums_small by assumption. cbn [fst snd].
  split; apply mod_BASE_range.
Qed.

(* ========================================================================= *)
(** ** ranges of the plain running sums (no overflow at any loop head)        *)
(* ========================================================================= *)

Lemma adler_fold_pair : forall bs ab, adler_fold ab bs = adler_fold (fst ab, snd ab) bs.
Proof. intros bs [a b]. reflexivity. Qed.

(** after the bytes [bs]: [a <= a' <= a + 255 |bs|] *)
Lemma adler_fold_fst_bound : forall bs a b, 0 <= a -> bytes bs ->
  a <= fst (adler_fold (a, b) bs) <= a + 255 * Zlen bs.
Proof.
  unfold Zlen. induction bs as [|x r IH]; intros a b Ha Hbs.
  - cbn. lia.
  - inversion Hbs as [|x' r' Hx Hr]; subst. rewrite adler_fold_cons.
    specialize (IH (a + x) (b + (a + x)) ltac:(lia) Hr). cbn [length]. lia.
Qed.

(** and [b <= b' <= b + |bs| a + 255 |bs| (|bs|+1) / 2], stated without division *)
Lemma adler_fold_snd_bound : forall bs a b, 0 <= a -> 0 <= b -> bytes bs ->
  b <= snd (adler_fold (a, b) bs) /\
  2 * snd (adler_fold (a, b) bs) <= 2 * b + 2 * Zlen bs * a + 255 * Zlen bs * (Zlen bs + 1).
Proof.
  unfold Zlen. induction bs as [|x r IH]; intros a b Ha Hb Hbs.
  - cbn. lia.
  - inversion Hbs as [|x' r' Hx Hr]; subst. rewrite adler_fold_cons.
    specialize (IH (a + x) (b + (a + x)) ltac:(lia) ltac:(lia) Hr). cbn [length].
    rewrite Nat2Z.inj_succ. nia.
Qed.

Lemma adler_fold_nonneg : forall bs a b, 0 <= a -> 0 <= b -> bytes bs ->
  0 <= fst (adler_fold (a, b) bs) /\ 0 <= snd (adler_fold (a, b) bs).
Proof.
  intros bs a b Ha Hb Hbs.
  pose proof (adler_fold_fst_bound bs a b Ha Hbs).
  pose proof (adler_fold_snd_bound bs a b Ha Hb Hbs). lia.
Qed.

(** the package the walkers use: from half-word-sized sums (anything below 2^17)
    and at most NMAX = 5552 bytes, the running sums stay far below 2^63:
    [a' < 2^21] and [b' < 2^34]. *)
Theorem adler_fold_bound_nmax : forall bs a b,
  0 <= a <= 2 ^ 17 -> 0 <= b <= 2 ^ 17 -> bytes bs -> Zlen bs <= NMAX ->
  0 <= fst (adler_fold (a, b) bs) < 2 ^ 21 /\ 0 <= snd (adler_fold (a, b) bs) < 2 ^ 34.
Proof.
  intros bs a b Ha Hb Hbs Hlen. unfold NMAX in Hlen.
  pose proof (adler_fold_fst_bound bs a b ltac:(lia) Hbs) as H1.
  pose proof (adler_fold_snd_bound bs a b ltac:(lia) ltac:(lia) Hbs) as H2.
  assert (0 <= Zlen bs) by (unfold Zlen; lia).
  set (n := Zlen bs) in *. set (a' := fst (adler_fold (a, b) bs)) in *.
  set (b' := snd (adler_fold (a, b) bs)) in *. clearbody n a' b'. clear Hbs bs.
  nia.
Qed.

(** prefixes of a byte list are byte lists of bounded length (for loop heads
    in the middle of a block) *)
Lemma Zlen_firstn_le : forall {A} n (l : list A), Zlen (firstn n l) <= Z.of_nat n.
Proof. intros. unfold Zlen. rewrite length_firstn. lia. Qed.

Lemma Zlen_firstn : forall {A} n (l : list A), (n <= length l)%nat -> Zlen (firstn n l) = Z.of_nat n.
Proof. intros. unfold Zlen. rewrite length_firstn. lia. Qed.

Lemma Zlen_skipn : forall {A} n (l : list A), Zlen (skipn n l) = Zlen l - Z.of_nat (Nat.min n (length l)).
Proof. intros. unfold Zlen. rewrite length_skipn. lia. Qed.

Lemma Zlen_app : forall {A} (xs ys : list A), Zlen (xs ++ ys) = Zlen xs + Zlen ys.
Proof. intros. unfold Zlen. rewrite length_app. lia. Qed.

Lemma Zlen_nonneg : forall {A} (l : list A), 0 <= Zlen l.
Proof. intros. unfold Zlen. lia. Qed.

(** one more byte at the END (the shape of every [add a4,a4,x; add a3,a3,a4] pair) *)
Lemma adler_fold_snoc : forall bs ab x,
  adler_fold ab (bs ++ [x])
  = (fst (adler_fold ab bs) + x, snd (adler_fold ab bs) + (fst (adler_fold ab bs) + x)).
Proof. intros. rewrite adler_fold_app. destruct (adler_fold ab bs) as [a b]. reflexivity. Qed.

(* ========================================================================= *)
(** ** the NMAX block loop                                                    *)
(* ========================================================================= *)

Lemma adler_blocks_0 : forall ab bs, adler_blocks 0 ab bs = ab.
Proof. reflexivity. Qed.

Lemma adler_blocks_S_front : forall n ab bs,
  adler_blocks (S n) ab bs
  = adler_blocks n (let ab1 := adler_fold ab (firstn (Z.to_nat NMAX) bs) in
                    (fst ab1 mod BASE, snd ab1 mod BASE)) (skipn (Z.to_nat NMAX) bs).
Proof. reflexivity. Qed.

(** the block-loop step as the walker sees it: one more block at the END *)
Lemma adler_blocks_S : forall n ab bs,
  adler_blocks (S n) ab bs
  = let ab1 := adler_blocks n ab bs in
    let ab2 := adler_fold ab1 (firstn (Z.to_nat NMAX) (skipn (n * Z.to_nat NMAX) bs)) in
    (fst ab2 mod BASE, snd ab2 mod BASE).
Proof.
  induction n as [|n IH]; intros ab bs.
  - reflexivity.
  - rewrite adler_blocks_S_front. rewrite (IH _ (skipn (Z.to_nat NMAX) bs)).
    rewrite <- adler_blocks_S_front. cbv zeta.
    rewrite skipn_skipn. replace (n * Z.to_nat NMAX + Z.to_nat NMAX)%nat with (S n * Z.to_nat NMAX)%nat by lia.
    reflexivity.
Qed.

(** the block loop computes the reduced sums of the bytes it consumed *)
Lemma adler_blocks_sums : forall n a b bs, 0 <= a < BASE -> 0 <= b < BASE ->
  adler_blocks n (a, b) bs = adler_sums (a, b) (firstn (n * Z.to_nat NMAX) bs).
Proof.
  induction n as [|n IH]; intros a b bs Ha Hb.
  - reflexivity.
  - rewrite adler_blocks_S_front. cbv zeta.
    pose proof (mod_BASE_range (fst (adler_fold (a, b) (firstn (Z.to_nat NMAX) bs)))) as H1.
    pose proof (mod_BASE_range (snd (adler_fold (a, b) (firstn (Z.to_nat NMAX) bs)))) as H2.
    rewrite (IH _ _ _ (conj (proj1 H1) (proj2 H1)) (conj (proj1 H2) (proj2 H2))).
    rewrite <- adler_fold_sums_small by assumption.
    rewrite <- adler_sums_app. f_equal.
    change (S n * Z.to_nat NMAX)%nat with (Z.to_nat NMAX + n * Z.to_nat NMAX)%nat.
    rewrite <- firstn_add_skipn. reflexivity.
Qed.

(** hence at every block-loop head both sums are below BASE *)
Corollary adler_blocks_ok : forall n a b bs, 0 <= a < BASE -> 0 <= b < BASE ->
  0 <= fst (adler_blocks n (a, b) bs) < BASE /\ 0 <= snd (adler_blocks n (a, b) bs) < BASE.
Proof. intros. rewrite adler_blocks_sums by assumption. apply adler_sums_range; assumption. Qed.

(* ========================================================================= *)
(** ** adler32_z_model = adler_spec                                           *)
(* ========================================================================= *)

Lemma bytes_hd : forall bs, bytes bs -> 0 <= hd 0 bs < 256.
Proof. intros [|x r] H; [cbn; lia|]. inversion H; subst. cbn. assumption. Qed.

Theorem adler32_z_model_spec : forall adler bs, adler_ok adler -> bytes bs ->
  adler32_z_model adler bs = adler_spec adler bs.
Proof.
  intros adler bs (Hr & Ha & Hb) Hbs. unfold adler32_z_model, adler_spec.
  pose proof (lo16_range adler) as Ha0. pose proof (hi16_range adler) as Hb0.
  set (a := lo16 adler) in *. set (b := hi16 adler) in *.
  pose proof BASE_pos as HB.
  destruct (Z.eqb_spec (Zlen bs) 1) as [H1|H1].
  - (* len == 1 *)
    destruct bs as [|x [|y r]]; unfold Zlen in H1; cbn [length] in H1; try lia.
    cbn [hd adler_sums fold_left]. unfold adler_stepm. cbn [fst snd].
    pose proof (bytes_hd [x] Hbs) as Hx. cbn [hd] in Hx.
    rewrite (csub_mod (a + x)) by (unfold BASE in *; lia).
    pose proof (mod_BASE_range (a + x)).
    rewrite csub_mod by (unfold BASE in *; lia). reflexivity.
  - destruct (Z.ltb_spec (Zlen bs) 16) as [H16|H16].
    + (* len < 16 *)
      rewrite adler_fold_sums_small by lia.
      pose proof (adler_fold_fst_bound bs a b ltac:(lia) Hbs) as Hf. cbn [fst snd].
      rewrite csub_mod by (unfold BASE in *; lia). reflexivity.
    + (* len >= 16: blocks, then the rest *)
      set (nblk := Zlen bs / NMAX).
      assert (Hn : 0 <= nblk) by (subst nblk; apply Z.div_pos; unfold NMAX; lia).
      rewrite adler_blocks_sums by lia.
      replace (Z.to_nat (NMAX * nblk)) with (Z.to_nat nblk * Z.to_nat NMAX)%nat by (unfold NMAX in *; lia).
      set (k := (Z.to_nat nblk * Z.to_nat NMAX)%nat).
      destruct (skipn k bs) as [|y r] eqn:Hrest.
      * (* nothing left: the blocks covered everything *)
        assert (Hall : firstn k bs = bs).
        { rewrite <- (firstn_skipn k bs) at 2. rewrite Hrest, app_nil_r. reflexivity. }
        rewrite Hall. reflexivity.
      * rewrite <- Hrest.
        pose proof (adler_sums_range (firstn k bs) a b ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
        destruct (adler_sums (a, b) (firstn k bs)) as [a1 b1] eqn:E1. cbn [fst snd] in Hs1, Hs2.
        replace (adler_sums (a, b) bs) with (adler_sums (a1, b1) (skipn k bs)).
        2:{ rewrite <- E1, <- adler_sums_app, firstn_skipn. reflexivity. }
        rewrite (adler_fold_sums_small (skipn k bs) a1 b1 Hs1 Hs2). reflexivity.
Qed.

(** the result is a 32-bit value for ANY 64-bit [adler] argument (each path
    ends in a conditional subtract or a full reduction of both halves) *)
Theorem adler32_z_model_range : forall adler bs, bytes bs ->
  0 <= adler32_z_model adler bs < 2 ^ 32.
Proof.
  intros adler bs Hbs. unfold adler32_z_model.
  pose proof (lo16_range adler) as Ha0. pose proof (hi16_range adler) as Hb0.
  set (a := lo16 adler) in *. set (b := hi16 adler) in *.
  pose proof BASE_pos as HB.
  destruct (Z.eqb_spec (Zlen bs) 1) as [H1|H1].
  - destruct bs as [|x [|y r]]; unfold Zlen in H1; cbn [length] in H1; try lia.
    cbn [hd]. pose proof (bytes_hd [x] Hbs) as Hx. cbn [hd] in Hx.
    apply adler_comb_range; unfold csub, BASE in *;
      repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
      repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                            | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H end; lia.
  - destruct (Z.ltb_spec (Zlen bs) 16) as [H16|H16].
    + pose proof (adler_fold_fst_bound bs a b ltac:(lia) Hbs) as Hf.
      pose proof (mod_BASE_range (snd (adler_fold (a, b) bs))).
      apply adler_comb_range; unfold csub, BASE in *;
        repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
        repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                              | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H end; lia.
    + set (n := Z.to_nat (Zlen bs / NMAX)).
      destruct (skipn (Z.to_nat (NMAX * (Zlen bs / NMAX))) bs) as [|y r] eqn:Hrest.
      * assert (Hn : (0 < n)%nat).
        { apply (f_equal (@length Z)) in Hrest. rewrite length_skipn in Hrest. cbn [length] in Hrest.
          unfold Zlen, NMAX in *. subst n.
          assert (0 <= Z.of_nat (length bs) / 5552) by (apply Z.div_pos; lia). nia. }
        destruct n as [|m] eqn:En; [lia|].
        rewrite adler_blocks_S. cbv zeta.
        pose proof (mod_BASE_range (fst (adler_fold (adler_blocks m (a, b) bs)
                      (firstn (Z.to_nat NMAX) (skipn (m * Z.to_nat NMAX) bs))))).
        pose proof (mod_BASE_range (snd (adler_fold (adler_blocks m (a, b) bs)
                      (firstn (Z.to_nat NMAX) (skipn (m * Z.to_nat NMAX) bs))))).
        cbn [fst snd]. apply adler_comb_range; unfold BASE in *; lia.
      * cbv zeta.
        pose proof (mod_BASE_range (fst (adler_fold (adler_blocks n (a, b) bs) (y :: r)))).
        pose proof (mod_BASE_range (snd (adler_fold (adler_blocks n (a, b) bs) (y :: r)))).
        apply adler_comb_range; unfold BASE in *; lia.
Qed.

(* ========================================================================= *)
(** ** validity is preserved; streaming                                       *)
(* ========================================================================= *)

Lemma adler_ok_1 : adler_ok 1.
Proof. unfold adler_ok, lo16, hi16, BASE. cbn. lia. Qed.

Lemma adler_ok_halves : forall adler, adler_ok adler ->
  0 <= lo16 adler < BASE /\ 0 <= hi16 adler < BASE.
Proof.
  intros adler (Hr & Ha & Hb). pose proof (lo16_range adler). pose proof (hi16_range adler). lia.
Qed.

Theorem adler_spec_ok : forall adler bs, adler_ok adler -> adler_ok (adler_spec adler bs).
Proof.
  intros adler bs Hok. pose proof (adler_ok_halves adler Hok) as [Ha Hb].
  unfold adler_spec.
  pose proof (adler_sums_range bs (lo16 adler) (hi16 adler) Ha Hb) as [H1 H2].
  set (ab := adler_sums (lo16 adler, hi16 adler) bs) in *.
  unfold adler_ok. rewrite lo16_comb, hi16_comb by (unfold BASE in *; lia).
  split; [apply adler_comb_range; unfold BASE in *; lia | lia].
Qed.

Theorem adler_spec_range : forall adler bs, adler_ok adler -> 0 <= adler_spec adler bs < 2 ^ 32.
Proof. intros adler bs H. exact (proj1 (adler_spec_ok adler bs H)). Qed.

Theorem adler_spec_nil : forall adler, adler_ok adler -> adler_spec adler [] = adler.
Proof.
  intros adler (Hr & Ha & Hb). unfold adler_spec. cbn [adler_sums fold_left fst snd].
  pose proof (lo16_range adler). pose proof (hi16_range adler).
  rewrite adler_comb_add by lia. rewrite lo16_mod, hi16_div_mod.
  rewrite (Z.mod_small (adler / 65536)) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (Z.div_mod adler 65536 ltac:(lia)). lia.
Qed.

Theorem adler_spec_app : forall adler xs ys, adler_ok adler ->
  adler_spec (adler_spec adler xs) ys = adler_spec adler (xs ++ ys).
Proof.
  intros adler xs ys Hok. pose proof (adler_ok_halves adler Hok) as [Ha Hb].
  unfold adler_spec. rewrite adler_sums_app.
  pose proof (adler_sums_range xs (lo16 adler) (hi16 adler) Ha Hb) as [H1 H2].
  set (ab := adler_sums (lo16 adler, hi16 adler) xs) in *.
  rewrite lo16_comb, hi16_comb by (unfold BASE in *; lia).
  rewrite <- (surjective_pairing ab). reflexivity.
Qed.

(** the model, chained: what the harness's adler loop maintains *)
Corollary adler32_z_model_app : forall adler xs ys, adler_ok adler -> bytes xs -> bytes ys ->
  adler32_z_model (adler32_z_model adler xs) ys = adler_spec adler (xs ++ ys).
Proof.
  intros adler xs ys Hok Hxs Hys.
  rewrite (adler32_z_model_spec adler xs Hok Hxs).
  rewrite (adler32_z_model_spec _ ys (adler_spec_ok adler xs Hok) Hys).
  apply adler_spec_app. exact Hok.
Qed.

Corollary adler32_z_model_ok : forall adler bs, adler_ok adler -> bytes bs ->
  adler_ok (adler32_z_model adler bs).
Proof. intros. rewrite adler32_z_model_spec by assumption. apply adler_spec_ok. assumption. Qed.

(* ========================================================================= *)
(** ** The compiled [% BASE]: reciprocal multiplication                       *)
(* ========================================================================= *)

(** (1) 64-bit operands (adler32_z: all three MOD sites; adler32_combine: len2).
    The code: [t = mulhu(x, AMAGIC); q = (((x - t) >> 1) + t) >> 15; x - q * 65521].
    [2^64 + AMAGIC = ceil (2^80 / 65521)], and the error term is small enough
    for every 64-bit [x]. *)

Lemma AMAGIC_val : AMAGIC = 4223091239536077.
Proof. reflexivity. Qed.

Lemma adler_magic_t_le : forall x, 0 <= x -> 0 <= x * AMAGIC / 2 ^ 64 <= x.
Proof.
  intros x Hx. rewrite AMAGIC_val. split; [apply Z.div_pos; lia|].
  apply Z.div_le_upper_bound; lia.
Qed.

Lemma half_sum_trick : forall x t, 0 <= t <= x -> (x - t) / 2 + t = (x + t) / 2.
Proof. intros x t Ht. rewrite <- (Z.div_add (x - t) t 2) by lia. f_equal. lia. Qed.

Theorem adler_magic_div_Z : forall x, 0 <= x < 2 ^ 64 ->
  ((x - x * AMAGIC / 2 ^ 64) / 2 + x * AMAGIC / 2 ^ 64) / 2 ^ 15 = x / BASE.
Proof.
  intros x Hx. pose proof (adler_magic_t_le x ltac:(lia)) as Ht.
  rewrite half_sum_trick by exact Ht.
  rewrite AMAGIC_val in *. unfold BASE.
  replace (x + x * 4223091239536077 / 2 ^ 64) with ((x * (2 ^ 64 + 4223091239536077)) / 2 ^ 64).
  2:{ rewrite Z.mul_add_distr_l, Z.div_add_l by lia. reflexivity. }
  rewrite !Z.div_div by lia.
  change (2 ^ 64 * 2 * 2 ^ 15) with (2 ^ 80).
  (* x = q*65521 + r;  x*K = q*2^80 + (q*26877 + r*K), 0 <= that < 2^80 *)
  set (K := 2 ^ 64 + 4223091239536077).
  assert (HK : K * 65521 = 2 ^ 80 + 26877) by reflexivity.
  pose proof (Z.div_mod x 65521 ltac:(lia)) as Hx1.
  pose proof (Z.mod_pos_bound x 65521 ltac:(lia)) as Hx2.
  set (q := x / 65521) in *. set (r := x mod 65521) in *.
  symmetry. apply (Z.div_unique_pos (x * K) (2 ^ 80) q (q * 26877 + r * K)); subst K; lia.
Qed.

(** the same in the shift form the Z-normal-form walk produces *)
Theorem adler_magic_div : forall x, 0 <= x < 2 ^ 64 ->
  Z.shiftr (Z.shiftr (x - x * AMAGIC / 2 ^ 64) 1 + x * AMAGIC / 2 ^ 64) 15 = x / BASE.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  apply adler_magic_div_Z. exact Hx.
Qed.

(** every intermediate of that sequence is a 64-bit value *)
Lemma adler_magic_ranges : forall x, 0 <= x < 2 ^ 64 ->
  let t := x * AMAGIC / 2 ^ 64 in
  0 <= t <= x /\ 0 <= x - t < 2 ^ 64 /\ 0 <= Z.shiftr (x - t) 1 + t < 2 ^ 64 /\
  0 <= x / BASE <= x /\ 0 <= x / BASE * BASE <= x /\ 0 <= x - x / BASE * BASE < BASE.
Proof.
  intros x Hx t. pose proof (adler_magic_t_le x ltac:(lia)) as Ht. subst t.
  set (t := x * AMAGIC / 2 ^ 64) in *.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  pose proof (Z.div_mod x BASE ltac:(unfold BASE; lia)).
  pose proof (mod_BASE_range x).
  assert (0 <= x / BASE) by (apply Z.div_pos; unfold BASE; lia).
  unfold BASE in *. lia.
Qed.

(** (2) 32-bit operand (adler32_combine's [rem * sum1]): [q = (x *           ) >> 47]. *)
Definition AMAGIC2 : Z := 2147975281.   (*            = ceil (2^47 / 65521) *)

Theorem adler_magic2_div_Z : forall x, 0 <= x < 2 ^ 32 -> x * AMAGIC2 / 2 ^ 47 = x / BASE.
Proof.
  intros x Hx. unfold AMAGIC2, BASE.
  pose proof (Z.div_mod x 65521 ltac:(lia)) as Hx1.
  pose proof (Z.mod_pos_bound x 65521 ltac:(lia)) as Hx2.
  set (q := x / 65521) in *. set (r := x mod 65521) in *.
  assert (HK : 2147975281 * 65521 = 2 ^ 47 + 31073) by reflexivity.
  symmetry. apply (Z.div_unique_pos (x * 2147975281) (2 ^ 47) q (q * 31073 + r * 2147975281)); lia.
Qed.

Theorem adler_magic2_div : forall x, 0 <= x < 2 ^ 32 -> Z.shiftr (x * AMAGIC2) 47 = x / BASE.
Proof. intros x Hx. rewrite Z.shiftr_div_pow2 by lia. apply adler_magic2_div_Z. exact Hx. Qed.

Lemma adler_magic2_ranges : forall x, 0 <= x < 2 ^ 32 ->
  0 <= x * AMAGIC2 < 2 ^ 64 /\ 0 <= x / BASE <= x /\ 0 <= x - x / BASE * BASE < BASE.
Proof.
  intros x Hx. unfold AMAGIC2.
  pose proof (Z.div_mod x BASE ltac:(unfold BASE; lia)).
  pose proof (mod_BASE_range x).
  assert (0 <= x / BASE) by (apply Z.div_pos; unfold BASE; lia).
  unfold BASE in *. lia.
Qed.

(* ========================================================================= *)
(** ** adler32_combine: ranges of the intermediates (assert #7 itself is      *)
(** equal arguments -> equal results once adler1 = adler2)                    *)
(* ========================================================================= *)

Lemma land_65535_range : forall x, 0 <= Z.land x 65535 < 65536.
Proof.
  intros x. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  change (2 ^ 16) with 65536. apply Z.mod_pos_bound. lia.
Qed.

(** NOTE: for INVALID arguments (a half >= BASE) the C function can return a
    value >= 2^32 (e.g. adler1 = adler2 = 0xffff gives sum1 =      ); the
    range fact therefore assumes valid adlers, which is all the harness has. *)
Lemma adler32_combine_model_range : forall a1 a2 len, adler_ok a1 -> adler_ok a2 ->
  0 <= adler32_combine_model a1 a2 len < 2 ^ 32.
Proof.
  ltac2:(KReplay.run1z (kr_t_CkMathAdler ()) [] "#%\Wp%1p%2p%3p%4p%5p'2g0000S10Q!s%$g000NS11f2O1g001[S12Q12g0026S13g002RS14f3O2g0030S15f3g003Lg003iS16g004GS17g004lS18O1O1S19Q16Q17!s%1!sB&:!s,%;O1S1<O1S1=O2S1>O2O2Q12Q15g005QS1?f3!tc$6VS1@O!s?&7[S1Af3O1Q1@!sX%1!s4%2Q13Q14g008`S1Bf5f4f3O3S1C!sa$Q1CQ!t2%pB1000f0!sY+f5O2S1DQ15f5Q!tV/Q1?f6!t8&!s5$A!s5+!sI/7!sI1!s5,1!s2%!t5&Q1Bf9f8f7O3S1E!sU&E!tc4!sy$9!sy1:!sy-:!sy&!u3';!sL$f;!u04;!sj1;!u01!t`'=f<f;O3S1F!sP&F!so&!v?/=!t2%=!t24>!t21>!v<6?!sI1!s5,!tS-Af@f?O3S1G!sN&G!tS-!sl$A!sl1B!s5&g00:6fBQ14!s2%XS1HQ15!s8&!u4&B!sB$;<S1I!s?&O3Q1IfC!s]';YS1JQ!s`%D!s`/D!tv0JQ10f1g00<9S1Kg00==S1Lg00>HS1MQ1Mg00?MS1Ng00?jS1OfHQ!|-$@HS1PQ!s%N!|7$!s$5S1Q!s1,RO1S1SO2S1Tg00@mS1UQ1NQ1OfGQ1SO2!vM&6!st%2O2O1O1Q1M!u>%g00AJS1Vg00AgS1WQ19!sW$S1XQ!u7$BDS1YQ1WQ1YfF!sA&ZQ1T!t#+!t<%NQ1Og00BdS1[!ue$Q!~6%\O2!tT&OQ1[fGQ!s8+!sg+ZO2O2S1]!ss&]Q1XO2Q1]n010!s#$20101O1O2!s8-001S1^!xv&^!y<'1Q15fE!x='CD!uD$!zs%!x$$9!x@'!s<0>!},'!s+%!sH'9O2S1_g00ClS1`g00DH!sv%f1O3pB0000i202HapB0120Q1_Q1`!sc'!sz/120g00DlS1ag00ELS1bO1g00F8S1cQ!s3'XS1dQ10!s3$G6S1e!s3+TS1fg00H8S1g!s;'HcS1hg00IBS1iQ1ig00IbS1jg00JBS1kQ!sQ&Q1hQ!sG$Q!sB%fS1l!xe%KQS1mQ10!vL$S1ng00L4S1oQ!s<&6Q!zjQPQ1R!zm9!s$/S1pO2S1qO4g00L[S1rO7Q!t}9Q!tx$Q1qg00M;S1sg00Mb!s9$!tp%!wg$tg00NEQ1<O1O3O4Q1rO7O7g00Nc!s{,jO2S1ug00OEf0f2g00P7S1vQ1Jg00PQS1w!yG$Q1S1x!s;%QKf0f!zb$wO3dg00R7!vJ%f!t5$S1yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!#3F,p!z9&p!#53'i247__arith!sT$4i256__sat3!s6$5i26!s6%4!s6$6!st-K!st&K!st&ei271H!zR$7f!ut$3Q14fE!uX$RVS1zfHO!#:+-T!sg&T!#=A6!s%5<!xI={!~$%|Q!t2'|Q1zQ1[fJ!~U$S1}O1S1~!tJ-OQ1}!~l$S20!tU%20Q!sn&21Q1~Q21g00SkS22fJ!u,0YfJ!#4=$23!s`&3!#9j&22!#4_%K!#3i%OfM!t4&4O2S25!so1Q25!sp&6!sp&6!sp&g00U>Q1M!s%$NQ1OfN!sn&7!#5O%24!#6^7S28!#6a'Q1VQ1X!sf$!#6G&L!t>&9Q27O!#6G4Q1[fN!#6$+S2:!s;&M!#6=-S2;!s`%29!s5%<!sl%2<!#6@$2<!#6@2S2=!t[$!~9%!x@+Q!x2-2>!u',2>!uX$!ua-2>!ua1S2?!tB&?!sB%2?!tB22!su$vQ1Jf0O2S2@Q!|p$!t,'!t911OfO!uh&A!tC'7!tC6B!tC&B!tC&B!tC3f0O3!t'$!t:@Q!t:&C!wB'OfP!s9&D!tD6EO2S2F!tG$E!tG&E!tG9!#>h1!t,$!tL4R!t9&G!u`'C!tB6HO2S2I!tB$H!tB&H!tB1S2J!s?&J!s?3!~x&2K!|`&i284HeqbpB1128f1!v=?2D!te'A!te6L!wG&L!tI&L!u~3S2MQ1wO3Q2FQ1JQ!xe+2If0O3S2N!wd4!v2$T!v2&O!wX,S!s9&P!tU6QO2S2R!sx%S!uD5!w@&!sm$U!sm&T!uM'O!sv6U!uE&U!uE5V!uE%!xI,!xA&f!}o+OfV!t2&W!t2'T!t26X!s:$S2YQ2X!ww3Z!sB&[!x#&[!x#&!ww%i295Heqb!#?9$9!x-3NQ2P!tG'G!tG4O2S2\!u:$S2]!s_1UQ2Q!sV$O2S2^!u^&!#O}$2!sP+f1!}v%_!sF&3f2f1!#@r&S2`Q13!sI%!sX,!sG$S2a!tD&b!#B<%2bQ13f3f!#L['g00VS!sc%f1n20!v3'12!s-%0i2:1mpB012:i2;1n!s1$;S2c!tu&2`!v0$:!s+$;S2df0Q2>Q2Yf1!ty$!s3%O2Q2cQ!sC'!wx%X!wx&e!x3,W!#F,$!x#5ff4O3S2g!sw'fO2g00W3S2h!#7|%W!s\&OfY!#F`&!x>%ig00WT!v8$!tK%!sp$jO1S2k!s<&!sh%X!sh+Z!#83'l!tg$WQ2>g00WmS2mQ2l!wv&Q1Y!s3,O3!wT'ng00XJS2o!sC'S2p!#Fk%!s4%q!#;E/!tJ%Y!tJ+[!tJ+r!sV&s!zO&s!t9&!t7'tg00Y1S2uQ!sQ+v!sO$!uZ$2S2w!#Of%2>!t7,Z!t7+\!t7+x!sd&yO!tf$2y!#N]$!t7+zg00YXS2{Q!sQ+|Q2j!vq'm!t%&[!t%+]!t%+}!s:&4!v>,~g00Z>S30Q!sD&S31!st,!tw+\!st+^!st'3!y0&3!w4,33Q2mQ!s?&S34!si0]!si+_!y%035!u-$hf^!s6&6Q!xy'f_!x_+Q2mf_!w9&Q1Y!s2+!tJ,7Q2o!s=&S38Q!xG1f`!s?&9!x,%39!sf&!sd':Q2u!sK+;Q!wt1fa!s?&<!wZ%3<!wZ13=Q2{!sK+>!wT/fb!w:43?Q30!s>&S3@!w4/fc!s<$fc!sS,AQ2m!s=&S3B!sM&d!s6&C!#4I&3Q14f7O2S3DQ15f!#>h$S3E!#7L0!~7'h!~7%!s6+g!~G:3F!sn&!#6C$S3H!v\&H!#74%fI!tI&9O2S3IQ15f:!sQ&J!tf,4O2S3KQ15f!}'&3L!tf9l!tf2k!tf;M!sn&N!s-&O!tf&O!tf'N!tI&6O2S3PQ!v#0OQ1[fn!#E&,3QO2S3R!sh$Q!sh$S3S!tp9p!tp2o!tp;!#;6$S3!#<6$S3V!tp&V!tp'S!t]0p!t]/WO2S3XQ15!sC&q!sC,!tl&Y!uE3s!sf/ZO2S3[!t=$Z!sW&\!uE9t!uE2s!uE;!}s%S3!}Z'_!uE&_!uE'X!t]0u!#Hk/3`!uB,v!uB4a!uB/fv!u:&bO2S3c!t2$b!sO&d!u:9x!sX&!#:W,w!u=;f!u5&g!s-&h!u=&h!u=']!t/&3eO2S3i!u-%fy!t~/j!t~0{!tL&kO2S3l!ss$k!sO&m!t~9|!w:/3k!tt6n!tl&o!s-&!#S'%3p!tt'b!tN,}!w'+q!t{&~!t{/r!#>V$g00ZdS3sQ1bg00[DS3tg00\0S3u!sD%\YS3v!s1%]BS3wQ3wg00]aS3xO1O1S3yO2Q!sS$Q!sN$Q3wQ!sA$2!s6'xO2O3O3S3zg00^@S3{O2Q1aQ1bO1O3S3|Q!#[#+^lS3}!t<%_JS3~Q10f!#]J%!#[>$O4S40Q!#[>+_hS41!#Xg8!#X~?m!#?L$O2S42Q1og00`LS43!tI%`oS44!s1%aRS45!sX$8O2S46Q!sJ$Q!sE$Q!s@&!#ks%2S47Q42O3!#[c,!x$%3O3S48!sB$S49!#Yv%g00b5S4:Q1iO1Q!u;W47Q1sQ42!sw&S4;Q!su`6!su2<!su+1f!w%VnQ1o!vM'9!us&=!t'&!tXB=Q1s!vd'{O2S4>!#]K'O8O8O8Q1uQ1y!#\D$!#\8$!#\/$i2<4__x1pB012<i2=4__x2!s4$=Q!#H~%3!#IG%1Nf0!s-&1!|z54!#T[$S4!#jf$f!#?z%4AQ4A!}u5f3!s-&!#UU54!#T0&!sf$!#po%4C!#K}+!#e''!#d;,<!s+$=f0Q1Op+01@!#3T$4D!s6&A!s6&EfYfmfvO5!#^Q&>3H2!uu%>i2?2H0!s2$?!#JY$n201100001012!#J`%i2@3H2!sM%@i2A2H!se%A!sY?B3H19!sM$Bi2C2H!w%%C!sY?D3H18!sM$Di2E2H3!s2$E!sY?F3H17!sM$Fi2G2H4!s2$G!sY+0!sY5H3H16!sM$Hi2I2H5!s2$I!sY?J2r0!v\$Ji2K2q!s2%Ki2L3H1!vu%Li2M3H1!#b5$Mi2N3H1!#bR$Ni2O3H1!z<%Oi2P3H1!zO%Pi2Q1r!s1$Qi2R1q!s1$Ri2S3H1!t2%Si2T2H9!s2$Ti2U2H8!s2$Ui2V2H7!s2$Vi2W2H6!s2$W!s+$9!s2-8!s2'0!s2$0129!#VB&\g00bWS4FO3S4G!s<'R!#Vo%!#OJ+2Xf1O3S4H!|#&2XO2S4I!|;'!#Qa&2_Q4FO3Q15f1!#QL+S4JQ15f0f1O!sO+a!sO$S4K!#R%%4K!|M$f3!#R%,c7!#R%@X1y!uD$Xi2Y1x!s1$YS4L!tc&4J!|'$X!s+$YS4MQ2gQ15Q2!#=[%4NQ2iQ2nQ2pQ2tQ2vQ2zQ2|Q2~Q31Q33Q!#KF$!#J}$36Q37Q38Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ!#G~$!#Gt'3D!#D_/3!#w$%3G!~'&S4OfIQ3IQ!#Fc$3KQ!#FO-3N!sU&N!sU+PfNQ!#E\'3RQ!#E4-3U!sU&U!sU+QfSQ3XQ!#Cl$3[Q!#CD-3!#rG%3^!sU+RfXQ3`Q!#B#$3cQ!#A_-3g!sU&g!sU+Sf]Q3iQ!#@V$3lQ!#@6-3o!sU&o!sU+TfbQ3qQ!#?0&!#=i&!#=d&Q!#=>+!#:,X2Q1oQ48!#:,'U!#:|`8!#:|1V!#:|f9!#:nH9!tJ$!#:c+S4W!#:d>!{W$<!s+$!#:T04?!wL%1N!#`E&f!#FK54!#Xp&!#:D-N!#_k&f3!sX4!|E&Y!#:9%Y!xQ+Z!#:6=4DQ4EfYfWO!#5n$!#7C$>!s+$!#9e=!sF$@!s+$A!sLBB!s+$C!sLBD!s+$E!sLBF!s+$!#91=!sF$!#rp$!#8|=!u`$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!#7|Gi2Z1bn0112Z01!#d8$!#vy$!sc-Z!sW%!#7-&M!#7W$!#h&'!#gu$!#g%'2V!#7w%!y;'2Z!xm%2Z!#@$+!tN$!#dv%!#d@'2^!t$&!#9;/2O3Q4IQ4LQ4M!#at%U!#78+[f3O3!ys$!#\l%!#7G~Q!#7+6!#6i6!#6N6!#636!#5p6!#5U~!#3:,!#4^&!#5RB!#5t-!#3bS5Q4@!~s&!#3m$XO2Q!~[FWfY!~[~!~[~!~[~!~[W8!s2-!~g+!#CY,!#CF-!}1$!|t$Q4H!}f$!#8<%!s:%2gQ!#A5~!#A50!$:d%3F!#V}&!#A2=M!sR&M!sR'!#A/=!$&K%3T!sR'!#A+=]!sR&]!sR'!#A%=f!sR&f!sR'!#@~=n!sR&n!sR'!~L1!#W\+!~GF!#?R,!#WSW!#?R$7!#@I'\!sug6!su+]!#A@f8!#A@H8!#A@1!#T}@!#4[9?!#4['14f2O2S4^Q4^!x',4B!#@X%B!#SkJ!#4~&6f2!#SQ&!#5$~!#5$~!#5$~!#5$K!#@]A!#@XH!sL3O1!sv-Z!x],28!#@H%8!x]&e!$'52!$BQ$!#?q$!#s@$!$3'+!s<%`!$3'$!yn%UQ1NQ2;!#6V%`!#G2$a!s@%4aQ4_O2Q4a!$1;6!$11:!tD2!#nd%4bQ2A!tD11N!#j,%O!#k~,4cQ2:!sN'4b!t^%d!t^&d!t^&d!$1VO!t_2!$'o$S4eQ2C!t_:Q!t_/f!s;&P!s;/g!tq+e!tq%hO2S4i!tt$h!tt&h!$2'T!ty2!$-b$S4jQ2G!ty:R!td/kQ4f!tg+j!tg%lO2S4m!tg$l!tg&l!$,>14!#k2$Q4n!s?3!#Rh%4o!#GN/!$2H:!u42!#tF%4pQ2D!u444gQ4c!tz+p!tz%q!xV&q!tw&q!$0F34r!#Zt$4i!zA04mf0O3S4s!xs0!t^2R!t^&tQ2O!vl:T!vl/u!s;&S!s;/v!u&+t!u&%w!xF%S4x!v35!$37+!tR'S!tR&yQ2T!tR:U!t=/zQ4u!t@+y!t@%{!v<&{!v<5|!$3\C!tW'!#wA%4}Q2W!tW:V!#tT,4z!tT+}!tT%~!tT$S50Q4~!yM25!#h2$S52!yU%52!#M}8!wo;!$3D$S53Q2P!yO5vQ4k!s<'53O!$4:$54!$2t$55!wL1UQ4w!tw$O2S56!#aH350!$21,50O!$21+!ta2V!ta&7Q2e!vM:X!#w{-!s8$W!#xO-!u#&7!tY%8f4O3S59Q13Q4_Q58O2!#FH~!#FH,1!#l5&8!u73h!u74g!u74f!#Ym$5:!xl&!#9/$S5<!xX&<!#GED!tO+<!tO3l!tO4k!tO55!tO%=!tO&>!tO&!#[t%5?!#HBD!tO+@!tO,3W!t@&o!t@5!$G4$5@!t@&!$@N$S5!#BW%5B!#I0D!t@+D!ui3t!ui-3Z!t@'=!t@%C!t@&!$Dk$S5!$`j%5E!#IvD!t@+H!t@3x!w'4w!ui5A!tO%F!tO&!$-x%5!$-x%5H!#JsD!tO+L!tO3|!tO4{!tO5E!tO%I!tO&!$Ei$S5!$EX%5K!#Kp1p-0p-!$hH%!s%&3sQ1bQ3t!#}G3!s%%yO1O1S5L!#}T$!sI-5LO2Q3zO3O3Q!#}U15M!#Lw'3}!sX$!s+%~Q10f4O2f2!#}Q+f1!s>&3O2O4S5N!#MOC!#LMY!#fg-5O!#LMf!#~$$:O2S5P!#}W+cWS5Q!sc7f6O6S5RO7O8!#ZXC!s=9!u,E!tH:7O6S5SQ4<!tKG!#kHF!$%#-!$%61!s+%7!v='!$d{%2S5TO3!$%A$5PO3O3S5Ug00d;!sL$t!#~J$5VO3S5W!#]vI!tw@5T!#^jP;!$$gk5W!uC&X!#R]G5X!#R]7!#RaJi2[4__x!s:%[i2\4__x!#Q_$\i2]4__p!#}R$]i2^4__p!#},$^!~h6!$@S$3Kf5!#R|&!s9%f7Q4A!s9+!$%b-!#=r+f3f4!#9p1Y!#4B%!#gj$f5!#4I%[Q5[!#5U55!sq,6f!#N5&f8!sq%\!#CP$!sg%!#Z|%5]!#Tw>!#U'7!s+$[!s+$\!s+$]!s+$^f!$hI%fP!ty%I!tK%I!#6u$!$&I%!#EB'5^!s>,A!s>/_fPfNfUfYflfuO;!wr$!#V1~!#V1~!#V1~!#V1k!#FA%54!$#E$5`!#FR/4wO2S5a!#FJ34~f1O3S5b!{1&4~O!#dX&59!yp$8!zx&c!#EA~!#EA05!$FH%5d!{D&d!#DOG5=!s]&e!s]&e!#C]G5!#lI$S5!#d+%5f!#BzG5!$^h$S5!#~f%5g!#B?G5!$IO%5!$A7%5h!#AMG5!}=%S5i!s]&i!#@[1!#4k/!#py2!#?/D!#;-E5U!#:%gUQ1sQ5V!sr3!#9_cU!#9_%j!#9_Hj!#9_5!#9YF!s+$[!s+$\!w:1!#8Y$!$;:'Q1N!$2$$!#6>$3!#7c$k!x,%!$$-+Q1N!$1r$!sM%4!sM%!#Yk%!xp0!$Xi$S5m!xp&m!#8A8!#8/7f0fIQ5^Q5_fPfYfWO!$5G$!#fB~!#fB~!#fB~!#fB~!#fB5!#\z&r!#tg%!#]9&!#]+$!#[f'4|!$#t151!xu&1!#Xu8!#Wz'56!$#t04_Q4~f2!#Wg$!s3$!#8@&!$#|'!#8B'n!$#|&5!#`{%!#8Q~!#8Q+5!%2d$Q5;!#8FD5>!sR&>!#8;D5A!sR&A!#80D5D!sR&D!#7}D5!$:E%5G!#7rD5J!sR&J!#7g~!#7g15W!#IvO!srAV!#8[8!#7g\!#LR+!u;G!#7Yn5!{T$k!#Gw+!{z&5l!#6{-!#I'%Q5Z!#6pZWfY!#6p~!#6p~!#6p~!#6pS!$+6B!#Fs'5a!$+6-5bQ15Q4~!xQ%!#F\'!#FQ~!#FQ/5:!yW&:!#4~E!%7y%5=!#4~E!%?%%5@!#4~E!$Rv%5C!#4~E!$-6%5F!#4~EI!sR&I!#4~1!#SZ5!#^I,!#]q[!#[=ER!#3NAP!#5c/!#\q~Q4]Q5S!#\Vc!#GZ$!#7eh!#6q%T!#[QJ\!#8/fU!#8/HU!#[C_!s+$!#85%!s+$]!s+$!#Z{;f5Q3L!#Z{0Q4^f7!#Z{+5!#HC&Q1D!s%$!{[+\!{[&\!#8`8!s+5!#YmG5!#}R%!t4%fIO2!#9:,!#YC$>f:!#YC~!#YC~!#YC~!#YCr!$0Nq!#7z%2!#7z&eO4!sD,1LQ28!sJ$S5!$%q%5o!%A=&!sq$I!s+$G!s+$E!s+$C!s+$A!s+$?!t[$7f0O1n200212Z!vd%2!wa$!s'$i2_2b!vl%_!tl31BfDfCfBO3S5!$oV%5!%C[&S5qeQ5qei2`2B!#d[$`i2a2A!s2%a!x$20!xN27i2b3_!$dQ%b!sSEc2B!#ev$ci2d2A!s2%d!s^Ee2_!ya%e!sREf3le!%13$fi2g2a!u@%gi2h2a!t?%ho").
Qed.
