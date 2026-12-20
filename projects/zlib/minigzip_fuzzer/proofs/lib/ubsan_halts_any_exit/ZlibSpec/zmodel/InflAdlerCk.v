(* pc-inflate 2026-10-30 (F2, ruled by              09:31Z / 09:38Z): cks' adler32_z_model (the C's adler32_z, its own
   structure: len 1, len < 16, NMAX blocks) equals the byte-exact model InflateState.iadler32_upd for EVERY adler value.
   Image-free; the canon-free adler32 callee contracts (D6U/CalleeAdlerAny6u, D6S/CalleeAdlerAny6) rest on it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZChecksum ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateState.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* ======================================================================== *)
(** ** adler32_z_model is the byte-exact model, for any adler value *)
(* ======================================================================== *)

Lemma fold_raw : forall bs u v, adler_fold (u, v) bs = adl_raw bs u v.
Proof. induction bs as [|x r IH]; intros u v; [reflexivity| cbn [adler_fold adl_raw fst snd]; apply IH]. Qed.

Lemma fold_raw2 : forall bs ab, adler_fold ab bs = adl_raw bs (fst ab) (snd ab).
Proof. intros bs [u v]. apply fold_raw. Qed.

Lemma raw_app : forall l1 l2 u v,
  adl_raw (l1 ++ l2) u v = adl_raw l2 (fst (adl_raw l1 u v)) (snd (adl_raw l1 u v)).
Proof. induction l1 as [|x r IH]; intros l2 u v; [reflexivity| cbn [app adl_raw]; apply IH]. Qed.

Lemma raw_cong : forall bs u v u' v', u mod BASE = u' mod BASE -> v mod BASE = v' mod BASE ->
  fst (adl_raw bs u v) mod BASE = fst (adl_raw bs u' v') mod BASE
  /\ snd (adl_raw bs u v) mod BASE = snd (adl_raw bs u' v') mod BASE.
Proof.
  induction bs as [|x r IH]; intros u v u' v' Hu Hv; cbn [adl_raw fst snd]; [split; assumption|].
  assert (E1 : (u + x) mod BASE = (u' + x) mod BASE)
    by (rewrite <- (Z.add_mod_idemp_l u x), Hu, Z.add_mod_idemp_l by (unfold BASE; lia); reflexivity).
  apply IH; [exact E1|].
  rewrite <- (Z.add_mod_idemp_l v), Hv, Z.add_mod_idemp_l by (unfold BASE; lia).
  rewrite <- (Z.add_mod_idemp_r v' (u + x)), E1, Z.add_mod_idemp_r by (unfold BASE; lia). reflexivity.
Qed.

Lemma raw_fst_bound : forall bs u v, Forall (fun x => 0 <= x < 256) bs ->
  u <= fst (adl_raw bs u v) <= u + 255 * Z.of_nat (length bs).
Proof.
  induction bs as [|x r IH]; intros u v H; cbn [adl_raw fst length]; [lia|].
  inversion H as [|x0 l0 Hx Hr]; subst. pose proof (IH (u + x) (v + (u + x)) Hr). lia.
Qed.

Lemma firstn_add' : forall {A} (k m : nat) (l : list A), firstn (k + m) l = firstn k l ++ firstn m (skipn k l).
Proof.
  intros A k. induction k as [|k IH]; intros m l; [reflexivity|].
  destruct l as [|x l]; [destruct m; reflexivity| cbn [Nat.add firstn skipn app]; rewrite IH; reflexivity].
Qed.

Lemma blocks_cong : forall n u v bs,
  fst (adler_blocks n (u, v) bs) mod BASE = fst (adl_raw (firstn (n * Z.to_nat CkModel.NMAX) bs) u v) mod BASE
  /\ snd (adler_blocks n (u, v) bs) mod BASE = snd (adl_raw (firstn (n * Z.to_nat CkModel.NMAX) bs) u v) mod BASE.
Proof.
  induction n as [|n IH]; intros u v bs; [split; reflexivity|].
  cbn [adler_blocks]. cbv zeta. rewrite fold_raw.
  set (l1 := firstn (Z.to_nat CkModel.NMAX) bs).
  destruct (IH (fst (adl_raw l1 u v) mod BASE) (snd (adl_raw l1 u v) mod BASE) (skipn (Z.to_nat CkModel.NMAX) bs)) as [I1 I2].
  destruct (raw_cong (firstn (n * Z.to_nat CkModel.NMAX) (skipn (Z.to_nat CkModel.NMAX) bs))
              (fst (adl_raw l1 u v) mod BASE) (snd (adl_raw l1 u v) mod BASE)
              (fst (adl_raw l1 u v)) (snd (adl_raw l1 u v))
              ltac:(apply Z.mod_mod; unfold BASE; lia) ltac:(apply Z.mod_mod; unfold BASE; lia)) as [C1 C2].
  replace (S n * Z.to_nat CkModel.NMAX)%nat with (Z.to_nat CkModel.NMAX + n * Z.to_nat CkModel.NMAX)%nat by lia.
  rewrite firstn_add', raw_app. fold l1.
  split; [rewrite I1; exact C1| rewrite I2; exact C2].
Qed.

Lemma blocks_red : forall n ab bs, 0 <= fst ab < BASE -> 0 <= snd ab < BASE ->
  0 <= fst (adler_blocks n ab bs) < BASE /\ 0 <= snd (adler_blocks n ab bs) < BASE.
Proof.
  induction n as [|n IH]; intros ab bs H1 H2; cbn [adler_blocks]; [split; assumption|].
  apply IH; cbn [fst snd]; apply Z.mod_pos_bound; unfold BASE; lia.
Qed.
Lemma blocks_red_S : forall n ab bs, (1 <= n)%nat ->
  0 <= fst (adler_blocks n ab bs) < BASE /\ 0 <= snd (adler_blocks n ab bs) < BASE.
Proof.
  intros [|n] ab bs Hn; [lia|]. cbn [adler_blocks]. apply blocks_red; cbn [fst snd]; apply Z.mod_pos_bound; unfold BASE; lia.
Qed.

Lemma csub_eq : forall v, CkModel.csub v = (if 65520 <? v then v - 65521 else v).
Proof. intros v. unfold CkModel.csub, BASE. destruct (Z.leb_spec 65521 v), (Z.ltb_spec 65520 v); lia. Qed.

Lemma comb_eq : forall a b, adler_comb a b = Z.lor (b * 2 ^ 16) a.
Proof. intros a b. unfold adler_comb. rewrite Z.lor_comm, Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

(** the byte-exact model off its len == 1 path *)
Lemma iadler_ns : forall adler bs, length bs <> 1%nat ->
  InflateState.iadler32_upd adler bs =
  (let (a, b) := adl_raw bs (adler mod 2 ^ 16) ((adler mod 2 ^ 32) / 2 ^ 16) in Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)).
Proof. intros adler bs H. destruct bs as [|x [|y r]]; [reflexivity| cbn in H; lia| reflexivity]. Qed.

Theorem adler32_z_model_exact : forall adler bs, 0 <= adler -> Forall (fun x => 0 <= x < 256) bs ->
  adler32_z_model adler bs = InflateState.iadler32_upd adler bs.
Proof.
  intros adler bs Ha HB.
  assert (H1 : Z.land adler 65535 = adler mod 2 ^ 16) by (change 65535 with (Z.ones 16); apply Z.land_ones; lia).
  assert (H2 : Z.land (Z.shiftr adler 16) 65535 = (adler mod 2 ^ 32) / 2 ^ 16).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. symmetry. apply mod32_div16. lia. }
  assert (Ha0 : 0 <= adler mod 2 ^ 16 < 2 ^ 16) by (apply Z.mod_pos_bound; lia).
  assert (Hb0 : 0 <= (adler mod 2 ^ 32) / 2 ^ 16 < 2 ^ 16)
    by (split; [apply Z.div_pos; [apply Z.mod_pos_bound|]| apply Z.div_lt_upper_bound;
                [| pose proof (Z.mod_pos_bound adler (2 ^ 32))]]; lia).
  destruct (Nat.eq_dec (length bs) 1) as [L1|L1].
  - destruct bs as [|x [|y r]]; cbn [length] in L1; try lia.
    unfold adler32_z_model, InflateState.iadler32_upd, CkModel.lo16, CkModel.hi16. rewrite H1, H2. cbv zeta. unfold Zlen.
    replace (Z.of_nat (length [x]) =? 1) with true by reflexivity.
    inversion HB as [|x0 l0 Hx _]; subst. cbn [hd]. rewrite (Z.mod_small x (2 ^ 8)) by lia.
    rewrite comb_eq, !csub_eq, (Z.add_comm ((adler mod 2 ^ 32) / 2 ^ 16)). reflexivity.
  - rewrite (iadler_ns adler bs L1). unfold adler32_z_model, CkModel.lo16, CkModel.hi16. rewrite H1, H2.
    set (a := adler mod 2 ^ 16) in *. set (b := (adler mod 2 ^ 32) / 2 ^ 16) in *.
    cbv zeta. unfold Zlen. replace (Z.of_nat (length bs) =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
    destruct (Z.ltb_spec (Z.of_nat (length bs)) 16) as [H16|H16].
    + rewrite fold_raw, comb_eq. destruct (adl_raw bs a b) as [u w] eqn:E. cbn [fst snd].
      pose proof (raw_fst_bound bs a b HB) as F. rewrite E in F. cbn [fst] in F.
      rewrite csub_eq. unfold ABASE.
      destruct (Z.ltb_spec 65520 u);
        [rewrite (Z.mod_unique u 65521 1 (u - 65521)) by lia | rewrite (Z.mod_small u 65521) by lia];
        unfold BASE; reflexivity.
    + set (n := Z.to_nat (Z.of_nat (length bs) / CkModel.NMAX)).
      replace (Z.to_nat (CkModel.NMAX * (Z.of_nat (length bs) / CkModel.NMAX))) with (n * Z.to_nat CkModel.NMAX)%nat
        by (unfold n, CkModel.NMAX; rewrite Z2Nat.inj_mul, Nat.mul_comm; [reflexivity| lia| apply Z.div_pos; lia]).
      destruct (blocks_cong n a b bs) as [B1 B2].
      assert (SPLIT : bs = firstn (n * Z.to_nat CkModel.NMAX) bs ++ skipn (n * Z.to_nat CkModel.NMAX) bs) by (symmetry; apply firstn_skipn).
      destruct (skipn (n * Z.to_nat CkModel.NMAX) bs) as [|y r] eqn:Hrest.
      * rewrite app_nil_r in SPLIT.
        assert (Hn : (1 <= n)%nat).
        { destruct (Nat.eq_dec n 0) as [E0|E0]; [| lia]. rewrite E0, Nat.mul_0_l in Hrest. change (skipn 0 bs) with bs in Hrest. rewrite Hrest in H16. cbn in H16. lia. }
        destruct (blocks_red_S n (a, b) bs Hn) as [R1 R2].
        rewrite <- SPLIT in B1, B2. rewrite comb_eq.
        destruct (adl_raw bs a b) as [u w]. cbn [fst snd] in B1, B2 |- *. unfold ABASE. fold BASE.
        rewrite <- B1, <- B2, !Z.mod_small by lia. reflexivity.
      * rewrite fold_raw2, comb_eq. rewrite <- Hrest.
        destruct (raw_cong (skipn (n * Z.to_nat CkModel.NMAX) bs)
                    (fst (adler_blocks n (a, b) bs)) (snd (adler_blocks n (a, b) bs))
                    (fst (adl_raw (firstn (n * Z.to_nat CkModel.NMAX) bs) a b)) (snd (adl_raw (firstn (n * Z.to_nat CkModel.NMAX) bs) a b))
                    B1 B2) as [C1 C2].
        rewrite <- raw_app, firstn_skipn in C1, C2. unfold ABASE. fold BASE. rewrite C1, C2. destruct (adl_raw bs a b). reflexivity.
Qed.
