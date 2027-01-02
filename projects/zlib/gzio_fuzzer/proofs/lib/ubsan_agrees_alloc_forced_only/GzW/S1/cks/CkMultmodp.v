(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/cks/CkMultmodp.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 69 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Btauto.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1.cks Require Import CkTables CkModel CkXt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_CkMultmodp () := KReplay.lz_vm "##^xI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00!t+25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!tS<6of_na!ts>add!vQ3Peano2le!vk:2eq00C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzW2S13cks7CkModel8x2n_loop!t1u:CkMultmodp3xpZ!v3=mulK!zd@1C4!sb&9micromega;ZifyClasses;rew_iff_rev!sQB5mkrelC!w077iff_sym!tw34Znat5Nat2Z7inj_iffK!wp;!txC7!tx&!t2>6inj_le!sH>9is_nonneg!vr<>pow_po!sN'!yp84True!}^>:pow!sf&!we<4list01I!ul5:ZM!uw,!t#$!yk$!{L4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!#5q/!u@3uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!tZI1!wJ<8B!up&C!z;@CZ!sT$Checker_sou!x#?bool00K!sFA1!t@A=!t@0C!zo<4find!#4878eq_ind_r!sD9!#5@$fl!#3rA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#6VDapp!#3-A!xb7!#3-:!y6E5Psatz06!sOK5!sOK2!#:+@!u<O1!#4|?3!~`F1!#?xF!~7J5!~7E!~ZF5!zr<transC5!t~+!tv&6IntDef!#A5$!sE?mul!sE?pow!#=O8f_equal!#:h;8eqb_spec!~W<7reflect!#;U=3eqb!#D#<shiftr!sc=odd!#CK}m!#BF%!t1u8CkTables3x2n!uu=modulo!#@B=8inj_succ!{w@1!xN83no!#Gy<7div_mod!wA=div!sC<=mod_pos_bound!sMAneg!sM25!u5$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!~`F7!sJF3!#Ch75False!#OK3!sC%6!#9[$!uj<4succ!#J4~p=!|C%1!vt%!u\F5!#9{'!yw+div8Zmod_odd!#8-J4!#5:=3Pol!#6r>1Z!#Oe=?!uG%_div_pow2!w>,7!#;m%9MorphismsNtrans_sym_co_inv_impl_m!sF&!sa5?Relation!s6'Equivalence_PER!sXE>eq_e!s[,!tl@Reflexive_partial_app!tl-!ux&;setoid_ring>Algebra_syntax8equality!sS86Ncring;eq_not!tt%!#8I4PosDef3Pos!#8j$!~A;su!#7A<3opp!t~9!tQ%_initial4Zops!v2?:respectful!uI?>!s{$plus_com!tIH2Zr!tG??eq_proper_proxy!tLEmult!tL%!v4;9pow_add_r!#<`=!#:t&!~c~p@!#:Z&_xpZ_xpZ!t<~dp7x2n_!#W3>9mod_small".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).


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



Lemma mm_loop_exit : forall i a b p, Z.testbit a (Z.of_nat i) = true ->
  a mod 2 ^ Z.of_nat i = 0 ->
  mm_loop i a b p = Z.lxor p b.
Proof.
  intros i a b p H Hm. destruct i as [|i]; cbn [mm_loop]; rewrite H, Hm; reflexivity.
Qed.

Definition mm_inv (i : nat) (a : Z) : Prop := a mod 2 ^ (Z.of_nat i + 1) <> 0.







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
  ltac2:(KReplay.run1z (kr_t_CkMultmodp ()) [] "#&;$p%1p%2p%3p%4p%5p%6p'2g0000S10g000OQ10Q!s1$10S11Q!s%$g001NS12g001iS13g002ES14f2O2S15g002cS16f2g003?S17g003\S18g004:S19g004_S1:O1O1S1;g005DS1<f3O1O2O!sl$=Q15Q!t%$5dS1>f3Q1<f5O1O2Q18Q19!s%1!sp&?O1!s$%S1@O2S1Ag006AS1Bf6f7O2Q13Q14f4O2S1Cg006[S1D!uF%75S1Ef9f7f6g008XS1F!t<$4Q1FQ1>f5g00:9S1Gf7Q17Q1;f6!tx%O1S1HO3pB1000!s+;i201EpB1120i211k!s1$1i221n!s1$2i231b!s1$3S1Ii241fpB0124!wE$!w=&Q!v3&AQ1B!tu$:VS1JO2Q!uC$;5S1KQ1DQ10f8Q1JO3S1L!s6$1Q1<f8O1Q14O3g00;`S1M!t#'DQ10O1Q1<!sQ%O1!x_+<E!sd,!s>$<f0O1O3!t2&1f0!st$<b!s1$2O3i251y!u,$5i261x!s1$6f8!tM&g00=ES1N!t_,O2S1OQ1JQ14Q!s>&!wb$PO<g00=_S1QQ1B!uD%!x'%!u>+2S1RQ!u<,B!u7$3g00>FS1S!tB+Q!t-,PO<f!x>$Rg00>hS1Tf9O1!y%%Q1<f9O1O2g00?MS1UQ1;Q1<f:!z-%6!sI$;O2S1V!sW,;!u7%W!sF'7!s[&<!s>%XO2S1Y!xt/!sa'!so$Zg00@5S1[g00@QS1\!sd&=O1f1O3pB0!yN$72Ha!vf$7Q1ZQ1[!sj'7!sU,O2S1]O2!t8+!sR$!{R'!t:$^Q16f;Q1XO2!xA,=!y#&f8!sQ&=O2S1_Q16f>!t-,?!}H%Q1Vf6f0f7O2i281!ta%8Q1V!us3A!t^%`!t^$!sI$1g00A5S1ag00AUS1b!xx$BAS1cQ!s3'aS1dQ11f!sb$eg00C?S1f!zM$g00C]S1gg00DAS1h!s;'DlS1ig00EKS1jQ1jg00EkS1kg00FKS1lQ!sQ&Q1iQ!sG$Q!sB%oS1m!tc%GZS1n!z3,og00H=S1pg00HdS1q!sA$:O2S1rO4g00IGS1sO7S1tg00IgS1uQ1jO1Q1g!t:7Q!tQ9Q!tL$Q1rQ1pQ1oO4Q1sO7Q!sr+!s[Ag00JIS1v!s`,S1wO8O8g00K0!sa,kO2S1xg00KRf0f2Q1Ng00LDS1yg00LdS1z!xx&yg00MDf0f!xR$zO3dg00N!|b%4f1O3O4S1{i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!y;$<!sr$!yw$0O2S1|Q13f!w:%!zJ%f2!zE$S1}!#66112<f0Q1<fBO1f8f9O3i2=7__arith!t8$=i2>6__sat1!s6$>i2?2H0!tF$?i2@1H!s1$@!#4O$n20010!s#$12!s/&i2A!sg%0!sg$A!sm'B4cstr!s4$Bi2C4Hbf!sH%CO4Q1Lg00NOS1~Q10Q1J!s+$!}#'9O2Q16f9!{y,0!{y$20!|V%3Q1>f9Q!#6R$O2Q1@O2Q1Bf2!#5;%!}U%EQ1Jf<f;Q1Ff:!#9},:Q1Gf<!#9x%;O2S2!}U$S22O1O3i2D3Hbf!vZ$Di2E3Hk!#9K$Ei2F2H!#9b$F!v2$3!u$,8!u$%8!u$+Q1J!u%%3!u%-8!s?,!u&'!uq$JO2S24Q1Q!sN&:!sg/5!sQ&!s@'4!sc&S26Q1M!#:t&3Q11f!w|%6!s4%!}W%Nm!yB$f0O2O!yc%5!sK%S27Q25!sz&!sa-4O1S28O2g00OKS29!t/'!s%/>!sX0!s19>!sS'N!tW%P!#A-+PTQ1>!tb&4O2i2G1m!s]$G!s+$2S2:f:f:!sa%f:O2!v,'Q28g00Q8S2;!#=j0<!s%$!tW90!#;]&!y\&!s>'!#:p'S2<OBQ1@!s%$!sQ%!v}$=!#;3%26Q1QQ24!#9,&4O2S2>!#<#4Q1S!s|+!#;w22>Q1UQ1;f<O2Q1VQ1_!#8C-f>O2S2?!#9v,000!#:J&\Q1;f?!#:n+!u6$!#:h5f?O2S2@!#:c:?!z`%?Q18!#Cq$!#3A&>Q1>f>Q1Gf@Q2@O2O2O3f!yZ%4fAO2S2AQ16fB!s_/!#:g$@!vk&!#:b2fCO2S2B!#:],!xi+Q]S2CQ1bg00R=S2Dg00RiS2E!sD%SRS2F!s1%T;S2G!s1&dS2HQ!s%%!{{$1S2IO1S2!|E$KQ!sN$!sC+2O3!s8&!|e%LO3g00UCS2MO2Q!tK$Q2DQ!tA$Q!t<$Q!sj,IO2S2NO3Q2LO3Q!sX$1aQ1bO1O3O3Q!#<\+UoS2O!t3$dQ11f2O2S2Pf!s5'3O2S2QO4S2RQ!#<q%!#;$;!#;?VoQ1pQ!#<f%;O2S2S!#;J3g!#=R9VM!s?7O5!#<+I!tH%q!w_%W1S2T!y&&S2U!#<<&2VO8O8Q!#=q_!#>w$9!t'+Wg00WVS2X!um'!zJ'S2Y!urI!uOG2W!u:+Z!#?5JQ1vg00X=S2[!s7%g00X`S2\!yg$WQ2UO3O3!s~&O8!v9%xQ1{!#>G$!#>;$!#>2$!|[$<i2H4__x!|i%Hi2I4__x3!s4$IQ!|Y'!~]'C!#3806f2!}]/!}y$!zK$]!~K&3Q!#Om$Gf4f5!~J%!#N-712<!s+$H!s+$If0!~8&DO2fEfCf6f2f3O6!#?$$!#>/$!tp$?!s+$!#>k=!#>a-!#>K$i2J4Hkb!s@%J!tv&9!#=x%Gf;!tH&:!#R3%2^!#MT%1f:Q22!~<$YCS2_!v4$Ff;O!s,-g00YaS2`f;g00Z@S2af=g00Z_S2b!#74%!s{%c!~4$[>S2d!w#%i2K1e!us$K!w;+!s5%f0f<!#<9%!#?8$F!#9+&!sG&Q1FO2S2eO6Q!st'!t`$Q2cf0O6O6!vB&0O!#BP$@!#@?/;f:Q1Ff9!#@?&2^O1S2fO3e!s]$D!s+$E!s+$Ff9f0f5f3f2O!y_%@i2L2H!sD%L!sV/i2M2Hk!s2$M!sb%!s+$!#9C$!uC%!z/%3Q10Q1I!#S9<Q2H!#Q,$!#S8$[[f7Q14O2g00\=S2g!wb&7!#S/&\`S2h!sJ&O2Q2hf8!#@R%yQ!sT+9!sT$!u~'yQ11f1!u|&Q1Ef>g00]=S2if;!{E/>f:!s5/y!#4D$]]S2jf;!x?$^:S2kg00_]S2lg00a<S2mf:Q1@O2O!t0'O2!s/&n!zl'20000O4!s61Q2fO3f1!z:+14O3S2nQ1~!u'$4!s+$2Q1|Q16f0Q1]!#D#$D!zV0Q1>f;Q1Gf1!{=&<O2S2o!#XS$!}B$!wa'2Q12Q2>Q1YO2Q!#Tr$=Q2H!#P[$!~9$!#Q5%>!#Pq%!#5j-pO2S2q!#@17f=!s`+!#AM&=!sy$!t&%!s9$>f0!st/r!t_$6S2s!#R+&1Q!#B`%!y<'2H!#Bc%2sg00a\S2tf?!tg+!t7'!#Rg$<O<f6O4Q2qQ1Tf>O!#V>,>!uS%TfA!s</!#Rn$2uQ!#VR'@!sN%VQ2u!#SC2B!sS%v!#B'<Q1<fC!#Ux-!uU$!#Ur9C!su%w!#B52UQ1;f@O2S2x!tV$A!#A7/BO2S2y!tQ1S2z!#CY/C!tO3S2{!tR0!#Ax%!tC+S2|!y&'!ui1DO1!z&,fBQ1>fBQ1G!sj'O2O3f7!s^6G!uR%}!#CX$8f0f:!#CX9Q1<fI!t4%!#CZ$S2~Q1Vf7f0fE!#D4:H!sU,!#3O&!#B&$!#A~&Q!#Ay$2Pf1g00b@S30Q11O1O4S31!#Ao+!#<nCQ!#<i&Q!#<d$1oQ2W!#<d,!#<^@!s+$H!tp'!va$0!{i&G!#To$!#;m&!#;['!#;U'IO2fHO2!#;M$i2N!#Rf$!s6%Ni2O!s6%4!s6$O!t7$!#;gH>!sh'P!sh%3!s6$P!sn%i2Q5cstr!sQ%Q!s+$B!#<:$!#4K+!#RE$!xq$!u7&!sB&;!#41&!sB$!#4$$3Q!#<,'<O!s,-Q2`f<Q2a!sQ$bQ1;f=!#;w%32O1!#:|'!#;m:=O1i2R2!#NI%R!#;s%!#;_3<Q32!#;_8!s6$Ff;f0f8O7!s4$Kf0O!yD$^S33Q2nO1!#V8/<O2Q16f<Q!#V%/<Q!#V%52H!#3_$!#<l'fBQ2i!#M70>f>!#9X2Q2jf?O1Q2kQ2lQ2mf>!#9D,!#6H$!s/%!#9D2!#8L%=Q1Gf?Q2?!#8B/D!s+$!#iU$Ff<!uG$!#bP%!#V@/;!#V@82H!#5i&Q!s8,!uT&!#4~$>!#6G%!#7~,34O2S35!#R#A!so%Q!#8J$A!#8JAQ2tfA!t8+!#8E&!tW$O<O<f0O4Q35!#X7+>!#X7,36!#X7->!#X7,37!#X7=27Q36!sX%28O2Q!#WX^2:f!tH$NQ11f>O!#Vv-Q!#U{,2=O<f2O4Q37Q1TfC!#:J-C!w;$2xQ2zQ2{Q2|g00c7S38fB!uU%3!#@u'@!#?%$39O!#3~&C!tw$GQ1@g00cXS3:fC!yt%2Q2m!s2+!#I&&g00d5S3;!s?&!#6{&!s1$!xg'2mfD!vd&!|&%Q3<!sm&!sk,\S3=!sM&!sk$@!wC&!s4'2mfE!sk&!v4$3Q3!wf%!sk-eCS3?!sM&Q39!u[&3:fF!s~&4!u,-eiS3@!s@'!sS+2mfG!s9$fG!sR'Q3:!s:&!sG&H!s3+!~R+JO2S3AQ16fJ!#X'2Q1EfNQ2ifK!~41J!~47K!~4'!#q`$F!#;8$!s/&!~+:IQ1GfK!#8\%J!#5s$O1O3f>!tk&LO2S3BQ16fM!#Y70=f0fK!#<%:N!#6c$C!#<+$p-!|y%!#<+7!#;z%f1Q1eO4!#VmAg00fOS3D!#S#T2UQ!#jQ-O6S3E!#Sx_2UQ2XQ!#TlK2V!sH'g00g3!sJ7f3O6!#SgHS4__p!#Ld$S!v{'!#>7&!#K|$gWS3F!#S\+!#65,Q15f4!#S:?Sf0!z<,SQ2ifP!#6t-GQ1>fO!z?7P!z?+6!z?%N!z?'N!z?<NQ1GfP!yM&OO2S3H!zB+PfEf2f3O5!#@-$!#?:&T2H!#g&$Ti2U2H4!s2$U!#lN>V1!#l5$Vi2W1q!s1$Wi2X2H!#?~$Xi2Y2H!#A+$Yi2Z2H!#=V$Z!s+$?!#=b&!#@f+!s+$!#@A$J!s+$C!tR$!#R:/!#=m&_Q16f=!#E]'Q2Hf0O1O!$$r%!#8|%=!s@&!$$H$!#;a+2Hf2O1Q2H!#J5$g00h4S3!#Y=$!sW$3O!y[$!#7g$>f@f0!sd&i2[1z!tX$[f1g00hPS3JQ!$&=%1S3KQ2t!s2$!#dX$>f?Q3K!tH'!t0/4!t0+!#4^&BO2!#e#%!w{$0!u@%!t:&3Q!t5%!s]$S3LQ2t!s2$6Q12!#K+$fA!v'&3L!s`%g00hnfBQ!$'b$!#>A%2H!s3$2HfEO!#>E&>!sI+!#5b,Q1<fE!s:/O2S3M!#>S8!s{'s!so&!#>JC5!t@+!#>J&5!t1$<!tg&!sq&E!sqFE!tw+!sq'!uO$O<!#<z$S3NQ3MQ1T!|J%!#<}&6!}&%OQ1TfG!s?/!#Lj$3P!#Pb&!u~$8!u~3QQ!$$;+!sH$9!sH/S3RO2!#M=0!sK$:!sK1SO2S3T!#Os13U!#QI0!s_$;!s_1V!#P033W!#Q\53VO2S3X!#P;13Y!z0,GO2S3ZQ16fGQ3TO2S3[!sC,H!zM%HQ3XO2O2f5!s>&IO2S3\!#<E%!uT-=!ts1]!vH%^!w|&!#:C2!#O/-!#}zX2X!#en,3_!#9kCt!#8w,jYS3`!sM;3_O7S3a!#9#D!s+$!#P0'6f0f!up$b!vG&!s3$c!vo$5Q1!#dH$2!x]1!#PK6Q2pO2S3dfLf1f2O!#P3$=!t:$!#P3O!s+$!#Ol0!{r0!{c,3PQ3QQ3UQ3WQ!y5%3ZQ3[Q1Wf5Q3\Q!x3_t!w^C!#?[WW!#?[3e!#>gC!#l$,tO8O8S3f!xOQ|Q1}Q!#><&S3gQ2]Q2]!#>1?Hf0fLQ!#]x$f8fAf2!#<c+!x>eO4!#IF,i!#w0-S3h!#40$3h!#ZG+5!#;c+~!#[W%1!#?w+GQ2ifD!si/iQ1>fC!s8/j!#?z+D!#?z'0O1Q1F!#<7$!s/&!#?z9BQ1GfD!#\j&1S3kO!#n~$[!#d[&FQ2yO1!tf23iQ!tH5f0!tCD!t,4!#MM$!v,%!uK,lO2!t?+fD!#N$&;!#>0$!tC/!sZ&Q1!#g#1!#N7$012[g00k=!#O^$!#L#&CQ1;!so/C!so>S3mO3!t<+y!s%$!sn'F!sn-!#e\+!si6n!#Zp'G!uB+!#MD%;!xk%!#je&!uE>i2\2Hm!{%$\!#F4'!#OT$;O2S3o!v_+3!#?>+9!#?>$!#M4%3Q3R!#8h%IO!#8h/pO2S3q!#?0;9!#>='9!#>=E9!#<l'!#>=&9!t4%r!#?3$I!st+I!stFI!t}+!st'!uD$S3s!#hl&S3tQ3qQ1T!#=d$!#>u&!uQ&uQ1TfK!s?/K!s?%v!#?6/<!v/1wO2S3x!#?9+3]!#>}7>!s\/!#9@2S3y!#>w/2p!#>c4z!#>c/3d!#>X2{!#jg+>!th%|!#@v,!#km%!#f}2@!sP%}!t]3~!#jy2A!#jy4S40!#@F0`!ta241Q38fM!z4%4!#Xs-;!#Xs$43!|{'fN!{U0N!{U'2m!s2+!#V;&S44Q3;!s=&S45!u[$!#Xg,O!s?&6!ud%46!sf&!sd'7Q3=!sK+8!v/$;!#Xh/;Q2mfP!sG&9!{t%49!#Xh/S4:Q3?!sK+;Q43!#Xi+Q!~K&!#Xi'S4<Q3@!s>&S4=!sT,2mfR!s<$fR!sS,>Q3:!s=&S4?!sM&S!s6&@!v^$!#9-,T!zJ-4AO2S4B!um$AQ2}O2S4!#gd&U!#5r+2O2S4!#8{-4EO3fA!sz,V!zh/S4FQ16Q2ifW!sY/G!y[,!#`x$4HO2S4I!#EY+XO2S4JQ16fX!{p0K!{p3S4!$Mt$1fY!ts,6O2S4L!t@/MO3fF!t&&ZO2S4NQ16f[!t&0N!t&5OQ1VfA!#o9-S4P!#op5PO!#op-4Q!#3j%!#3p%!$3$/g00k[S4R!s1%lD!s-&eS4S!t|+T!$40+2HQ2J!#Qz$S4UO3!$3m%!sf$Q4TQ2K!$3b%!$3d&!$4>14U!$4G&K!sM0!$43'S4VO3S4W!#q95!s1'!$4E,4O2S4Xf3!#\S&O4f4!s2,O4S4Y!$4NY!#D<WS!#D<1!$0qM!#s%%!$0d%SQ2WO3S4Z!$3/%2TQ1?!w;%[!$0z,S4\!$2se!t1,!$Xr&O2!#L=&4]!t/`4[!uQ$!#_&J!w;;wO6S4^!#MoL!w6M4ZQ2Y!$4l1!#N-J!s+$Ii2]4__x!#];$]Q!|x/43!#Ht'!~s&1Q1>Q4Df4!#8R-_Q!$4l'5!#@]-!s8$3!$,O$!#Id'4`Q1!#5^&5Q4MO!$\CA!#Iz-!s+$I!s+$]f0f:Q1<fQO1f;f^f@fFfHfSf3O9S4a!#J9&!#_v$^2H!#u2$^i2_2H!#u\$_!#JK>012T!s+$U!#JqAV!s+$W!s+$X!s+$Y!s+$!#`$@!#y^%!s+$!#KO/!tB$\!#:^&o!vZ&!#A_-!#AP+3vQ3xQ3yQ3zQ3{Q3|Q3~Q40Q41Q42Q44Q45Q47Q48Q4:Q4;Q4<Q4=Q4>Q!#:g$!#:]'4BQ!#:804D!#<O$3fAQ4FQ!#9>$4JQ!#8i04L!sL$S4bO3fFQ4NQ4OQ4PQ!#7T1!#5`,!#4zD!~mE!~-h!$W85!t<:!}j{1oO3S4c!}m^!}e7!}?14O3Q!||2b!||[Q!|a1!|[%!|U~!|Uhn0112300020101f1O1i2`2!$@V%`!s+$\Q2i!#TH/4dg00mC!s:,!#NT+6!#NT$FO!#fl/6O!#fl4F!s:/S4eO2S4f!#Ne;6!#Mo'6!#MoE6!tC+!#Mo&6O!#fo'F!sq+F!sqFF!tz+!sq'!uR$O<O<f3O4S4gQ4fQ1Tf7O!#NF,7!uK%hQ1TfH!s?/H!s?%i!#Lj%3RO2S4j!#NK,S!#Lb'!#dz/000S4k!#LS/3w!#LO4l!#eo6w!#N|/!sN$m!#N:+!$i2$4n!#N:/<O!#N:,]!tV3o!#N'2>!#N'6p!$:%8>!#F5'!t^-q!#JA/!#{^,S4rO2S4sQ16Q4r!tZ$S4t!sz'!sL,uf7!sf,L!#J,0v!#J,%!#{A,S4wQ3}O2S4x!#Iv+NO2S4yQ16fN!vY'4!sh%zQ4uf!zL%4fPO2S4{Q16fQ!#IA/!#ZS,!#IA&|Q1Vf:f0f>!#IA+}!#IA5FO!#IA/~!#d%4!#Fl$!$9DI!$Ol$!#Bn+!#6,8Q4u!$cP%=S50!#38&012Y!s+$Z!#4bA!#b+T!#48;O3O6!#6~%!$,R';Q4dO2Q3m!$8#$!#]<3fF!sP,2ifF!xJ-5!s'$2Q3n!$9#+Q1EfJQ2ifG!sO/3Q1>!sa14!#]G'2kQ1F!wi%fFO2S55O1Q1F!#tw&!s/$!#bX9EQ1GfGQ55O2S56O2S57O1S58O3i2a4Hodd!xX$a!#^&&fE!uB0E!z}059!s5-3!#cA+1!$qQ%fEO2S5:fDO2S5;O1S5!$k-$!ul,53Q54f0O4Q58!#d141>Q5;Q1GQ51!{5+!tQ/S5=O2S5>O2S5?O2S5@O1!t/+f0!sz-S5A!s}'GQ5:Q3lO2S5!#fv->!t<$5!u%%C!sM$3f0O2S5DO2Q57!tl,!xQ,5!$Ub,O3g00mlS5E!s{+O1g00ng!s61oY!s0$O3S5!sj%!t:&!s+$5!#YV%S5G!tC$!wx'!wJ,53O2S5H!uz/I!x<&JO2g010JS5!$>h15g011!#Sr$12!#fa$!#4O'!t$$!#?j+f!$M~'!s1'8g!}#,S5LO1S5MQ4SQ!s1%Ni2b2y'n011250003001012b!s'$!sn/5NQ5M!sM9i2c2x!si%6!sB,c!s'$!w:$!$jn&5Og013;S5Pg013XS5Q!vv,145S5RO9O2S5Sg014!#q`&5SQ5SO4S5TQ1>g01!wf&!uw05OQ5PQ!su,Q5Rg0160S5UO:S5VfEg016WS5W!{x$O2S5XQ56Q5Jg017CS5Y!szHQ5UfGQ5If0Q55!s%$W!tp$!x+$ZO@O;O7i2d5lemm!$zZ$df0!#J\U!$MQ$LO2S5[!#<%'fMO2S5\Q3!$]g/S5]!$MI/O!#;r35^!#dZ0HO2S5_!#;i/5`!#;i/!$10,S5aO2S5bQ16Q5aQ2vO2S5c!}%03HfNO2S5dQ1GQ3G!s+$H!{m+eO2!$1:&!{j,3GO2S5f!t5,Q!$1I%3!#;O&Q2ifQ!#4Y0g!#<X%R!tl/!#rr,E!sO'i!#<d+SO2S5jQ16fS!sO&4e!sK%k!u:0!#5C$!sT$lfRO2S5mQ1GQ4A!~3$l!uD+n!uD%R!uD04AO2S5!#m^+2Q5l!uD&!#a}%fUO2S5pQ16fV!#><&p!sx%qQ1Vf<!$m@-S5r!#=\5K!#=\/5sQ1Vf;f0fU!s],t!$;i2X!sX/u!#3+,!$;l2R!#>:H!#\O%!$PX'WO3S5v!#\`&U!$Pi&rQ2SO3!$l|$!#]+'W!sM'!#];1UO3Q2YO3Q1r!$QEQ!s+$!$fm-!x>,!$$M$Q1Gf!s'$0!#jS&!x'$1!xH$E!$3[%3!#N/4f0Q2ifZ!y}/w!#f4&fYO2S5xO!$7|$=!#?g,O!#@m=1!#@mG1!#@mDi2e!$RL$!#|i$ei2f!s6%!$h5$f!#A552Q5>g017nQ1;!#<i+!#4CV!#3$&4wO2S5yQ4xQ5\f:Q!~|%3GQ2!s?$z!}5,QO2S5{Q4|Q5{f?Q!}@%T!#FW/G!#FW35|Q4}Q2~!zh71e!$'+Nt!#T}BS5}!t4$|Q3c!#T,-S5~f0fV!~o$60!xY1!#FB~!#FB:!wtY!wi%4u!wi%!w^%!wT%4u!wT%!w1+!#Hq~!#HqE5S61!#Ht&Q5@Q1>fDQ1GfFQ5:!y&$6!#H:,!#BP-!y_$5!#M_$63!#Cm%!$ZH'Q2`!s%$bQ1;fGO2S64fFO2Q2ag018QS65f!#Bf,!sN%Q2`!#I=-!t$%6O2S67O1S68Q68!$[<%FQ2afHQ6!tL&9O1S6:!$[7B!ta0HO2fG!t^$Q65fI!tY7H!tY3;!%,{'!$[s:Q67Q69!$pU:EfIQ51Q5=Q5<O4fHf9!s5';!y|_!#>}-N!#68,6!$SX%6<Q1`O2O2!zK5!sa+5hO2Q5iO2!z[21!#:VF!#l}9!$;RM!sj<!$O'C!$N7+Q!$;r$!#b#P!uW,3bQ3!#B;%f4!#k}16=!#6S%5O2S6>!vU$CQ16!$zD&!#b/Lf0fWQ4HQ4Gf6f7fLf3O7!tj$!#5:~!#5:CS6?!z?`!#ZS$>!#Z#/6@!z/8!sQ'!#E7,S6A!z68!#9v_!#Y>E!#B&'YO3S6B!#h]'!yTA!s[$!u?-!#cs-6C!#^>/<Q!#:_~!#:_JS6D!xKc>Q6@Q!$dX&!$^A$!xH8>Q6A!#J,'!sN%!#3U7!$HSp!x7,!#Fm'!x@$EO3!%3O,@O2S6F!#oa3!t#E6BQ2W!sq%!sf+!$C8P3Q1>f0Q6C!v3&!vJ'C!%Gy$!%:r0!$HU,<fJO1fVfF!#Fq2!y]~!y]>GQ1KQ1Bf9fI!u:&!$;9%!$:=%!$}f8!$;`'3r!$:v+3sO<!zSc!$l4%<fQO1!zO;!$TA%<fU!sJ$!#:zk!yM@6B!yB$E!$%mJ!#;&N!#veC!%84,!#;R\13Q2r!zn%!#vB%3f3f4!#;/9!#;%61<fZ!w@%JO1f@fL!%6M1!#Fl~!#Fl>4S6H!z7V5[Q5]Q5^Q!#ZL$5bQ5c!#Ap&dO2f<Q5gQ!#XK$5jQ5k!sB'mO2fAQ5pQ5qQ5rQ5sQ5tQ!#Ue/1!$5z<N!$5z8!$5r2!$k,/2Q4XO4f1Q2QO4!%B{y2XQ!%Bp5!s[E1r!$4i+6I!$$X_!$4i-19Q!%C,&!$4i+!}'fZ!}Ml!t{$5v!$$~p!#\^&f1!}M'S6JQ1CQ6=!}h%Q14f6!#7O%4Q1>f5!%h^$!#F'=!~-8!s+$]!#:-$MO1fZfXQ5xf1fBfOfSf4!%=2%!#Z-J!~<qe!s+$!#Yr69O6!#rI%5:O1Q1F!%3N$g0193Q5:fD!~ek5_!~]<l!~]D!%38;!s1'Q!$@m-!~1E!|fE!$2b,3f!#8oZ6JQ2]!#8j&C!#LmN!y\+!yZ,4!#Lq2!yX~!yXN!#@-^3B!#[?5{!#[?2}Q5~f0fUfPO2!ux1!#Cg~!#Cg<KO4!#W]%a!#z^-5!$PA%!#zB/fDQ5?O2S6LO1Q!#xn'!#xc0fEQ!#xNA!s}%!#xD/Q5!#|Y%!#wl55H!$;|$6M!#rV$6NO2Q!#wW3Q5SQ5T!sV$VfEQ!#st$6NQ!#soO6M!#so+!#sd%!u9$!#s[X!#>~8!vE'NQ!#qa25f!$Tw$!#qQ,!#3h2!sc'RQ!#p$25o!sc%!#op,!#41N!#nOO!%?{'!#m{+U!#nA5!sM+4c!%V00!#n'^f0!%K0%Gf2!#m|/0!#s%-!#nL$4O2f!sF$!#n395xQ5wfX!#mrQ!#:j~!#:j-2Q5>Q!#e},6LQ!#el/fEQ!#eX7fFQ!#dn$OO1S6PQ6PQ!#dUGfGQ!#csGO!#csG!#<i%!#cw,fDQ6?Q6DQ6GQ6HQ6KO9!#4#&!$?]%1!$?]+!sw$!$?W$aQ2lfBO1g01:afBQ!$<R/!$<C+4iQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ!$9D$4sQ4tQ12Q!%6S'@O2O2f7Q4v!#d}%4yQ4z!s/&!$8D$!sI%<Q4!#7q$}Q4!#PN,4V!#Hb72Qf2!$WA,!#Hs'!#HgE!#FzK?O2S6Q!#FsJe!#HC_!#Y^16Q!$SC$!#Xh0!t0Dt!#HGM!${c<!#RfB2X!#ZK,!#HAW!xM,15Q3g!#Zd%2Q1>f!$?G,!#Zp&2]Q!#g>$6>Q16f!%u'$!#H:T!#AV$GO1fTfSf?fIfCfPf3O8!tt$!#>]~!#>]ERO2O6Q2m!%Cq%g01<F!s2$Q6RO3O6i2g2Hs!sT$g!s+$F!s+$!%5G$!%5S/!s+$3f0O1!~M$2!~M%11122f8f6f5O3i2h3Hn!u<%h!sP$10212312V01021112K!sW$!t2$!~}%V!#5g&EQ2Hf:O1f7f6Q!&6d+H!%bD&L!ta4!%alAi2i2I!y/%i!s+$4f0O!$[;$4o").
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
