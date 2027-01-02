(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/OverlayScan.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeE2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import OverlayBlock.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_OverlayScan () := KReplay.lz_vm "##s\I47Corelib4Init9Datatypes3nat00C!sE12WfFwell_founded_induction!sO25Peano2ltC46Stdlib5Arith6Wf_nat5lt_wf!tJ,7Numbers7BinNums1Z00!th25Logic2eq00C5!sz&6Z!s{%BinInt1Z6o!t+$!sF<3sub!sC=addK!t`?2!sD=8positive03!u,83and!u->2le!tH@1C!s{8not!s]@3!u#G1C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z;OverlayScan4Scan3TCsC9!t1o<RefDeflSafeZ4zsum!t-~4zind!yJ=eqbK!|P@2!sEA1!t%=mul!uNrDeflateState7REP_3_6C!tm;4negb!yWG2!ttr!yW&Huff14l!xLt!z_/2e0!t'~zr!x-~9REPZ_3_1!u8~3e17!u9~;!u9$11_138!u;~e18!#9{'!|s&:!s,%_dec;Z_lt_le_dec!#7a16Specif7sumbool!#7f?!#;-+9micromega;ZifyClasses;rew_iff_rev!sQB5mkrel!#8@77iff_sym!tW34Znat5Nat2Z7inj_iffK!#<+:1!sc>9is_nonneg!#4d;4list02I!u:5:ZM!uE,!t$$!x6$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1I!sFA!u`76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#=d<!ur%!yX=6option!{HF!tZ$5!sMI!usF4!sIE3!x_<8B!w,&!sH6!|T-CZ!sT$Checker_sou!y<?!#6K$K!sFA1!t@A=!t@0!sR6!|+&4find!#6J78eq_ind_!#=;q5Trees;tree_counts!v#=prod00!#HN~can2TC!t0~Scan6TC_end!#:uA7!#;H%!wS9!#;a$fl!#;bDapp!#:z73a!#3b9!{S25!#JK}6zsum_!x@~!x@$7max_run!#6FE5!sJF!#Qh82ex!zY~!zY%7run_any!#5BC!#=b%!#4y>3Pol!#9QG7!ue85False0!#Gs~RUN!#W_<to!#W_@max!#C>=6inj_!#EZ78ZifyInst@!#Xi$_!t7%_eq!t:<8max_sp!#G53!y-&or!#?VG!#Pg23Nat3ad!#3+B6!~?$2!tk+!#[|$8PeanoNa!sl,!#G#A!t7$!u466!#8C$!tSB3inj!vj?7Inj_Z_Z!va=eqb!va7!#8J+7reflec!#_H4!tv,sym!#;jA2!tO<7eqb_n!xS?eqb!#6o$!{W|6zr!#8e$!u::3app!x6>8inj_succ!tp}:zr_nonzero!vh=add_0_l!tx9Z2Nat2id!tr}8zr_zeros!zrB9and_morph!w7<7nat_!#]d>!ub&r!#Af;transC5!sD'!#[R&6IntDef!#dq$!sE>!#eu&!t,77f_equa!zN~2E1!t'~M!t'~;E1_M1_facts!t4}7e!t0&!#:C;eqb_eq!#>S~!{W$sum_run!#C-}:!t2$spli!#ZVB6eq_iff!tZ~;!tZ%ingle!t5~!vu%add!t2~!t2%ext".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition E1 (r : Z) : Z :=
  if r <=? 3 then r else if r <=? 6 then 1 else 1 + (let u := (r - 7) mod 6 in if u <? 3 then u else 0).
Definition M1 (r : Z) : Z :=
  if r <=? 3 then 0 else if r <=? 6 then 1 else 1 + (r - 7) / 6 + (let u := (r - 7) mod 6 in if 3 <=? u then 1 else 0).

Definition e0 (r : Z) : Z := let u := r mod 138 in if u <? 3 then u else 0.
Definition e17 (r : Z) : Z := let u := r mod 138 in if (3 <=? u) && (u <=? 10) then 1 else 0.
Definition e18 (r : Z) : Z := let u := r mod 138 in r / 138 + (if 11 <=? u then 1 else 0).

Definition RUN (v r x : Z) : Z :=
  if v =? 0 then e0 r * zind (x =? 0) + e17 r * zind (x =? REPZ_3_10) + e18 r * zind (x =? REPZ_11_138)
  else E1 r * zind (x =? v) + M1 r * zind (x =? REP_3_6).

Lemma E1_M1_facts : forall r, 1 <= r -> 0 <= E1 r <= r /\ 0 <= M1 r /\ E1 r + 3 * M1 r <= r /\ 4 * M1 r <= r.
Proof.
  intros r Hr. unfold E1, M1.
  destruct (Z.leb_spec r 3); [lia|]. destruct (Z.leb_spec r 6); [lia|].
  pose proof (Z.div_mod (r - 7) 6 ltac:(lia)). pose proof (Z.mod_pos_bound (r - 7) 6 ltac:(lia)).
  set (u := (r - 7) mod 6) in *. set (q := (r - 7) / 6) in *.
  destruct (Z.ltb_spec u 3); destruct (Z.leb_spec 3 u); lia.
Qed.

Lemma e_facts : forall r, 1 <= r -> 0 <= e0 r <= 2 /\ 0 <= e17 r <= 1 /\ 0 <= e18 r /\ e0 r + 3 * e17 r + 11 * e18 r <= r.
Proof.
  intros r Hr. unfold e0, e17, e18.
  pose proof (Z.div_mod r 138 ltac:(lia)). pose proof (Z.mod_pos_bound r 138 ltac:(lia)).
  set (u := r mod 138) in *. set (q := r / 138) in *.
  destruct (Z.ltb_spec u 3); destruct (Z.leb_spec 3 u); destruct (Z.leb_spec u 10); destruct (Z.leb_spec 11 u); cbn [andb]; lia.
Qed.

Lemma mod_div_138 : forall r, 1 <= r <= 276 ->
  (r < 138 /\ r mod 138 = r /\ r / 138 = 0) \/ (r = 138 /\ r mod 138 = 0 /\ r / 138 = 1)
  \/ (138 < r < 276 /\ r mod 138 = r - 138 /\ r / 138 = 1) \/ (r = 276 /\ r mod 138 = 0 /\ r / 138 = 2).
Proof.
  intros r Hr.
  destruct (Z_lt_le_dec r 138) as [A|A].
  - left. rewrite Z.mod_small, Z.div_small by lia. lia.
  - destruct (Z.eq_dec r 138) as [->|B]; [right; left; repeat split; reflexivity|].
    destruct (Z.eq_dec r 276) as [->|C]; [right; right; right; repeat split; reflexivity|].
    right; right; left. split; [lia|]. split.
    + symmetry. apply (Z.mod_unique_pos r 138 1); lia.
    + symmetry. apply (Z.div_unique_pos r 138 1 (r - 138)); lia.
Qed.

Lemma e0_is12 : forall r, 1 <= r <= 276 -> e0 r = is1 r + 2 * is2 r.
Proof.
  intros r Hr. unfold e0, is1, is2, rem138.
  destruct (mod_div_138 r Hr) as [(A & B & C)|[(A & B & C)|[(A & B & C)|(A & B & C)]]]; rewrite B;
    [replace (138 <? r) with false by (symmetry; apply Z.ltb_ge; lia) | subst r; reflexivity
    | replace (138 <? r) with true by (symmetry; apply Z.ltb_lt; lia) | subst r; reflexivity].
  - destruct (Z.ltb_spec r 3); destruct (Z.eqb_spec r 1); destruct (Z.eqb_spec r 2); lia.
  - destruct (Z.ltb_spec (r - 138) 3); destruct (Z.eqb_spec (r - 138) 1); destruct (Z.eqb_spec (r - 138) 2); lia.
Qed.

Lemma e17_isa : forall r, 1 <= r <= 276 -> e17 r = isa r.
Proof.
  intros r Hr. unfold e17, isa, rem138.
  destruct (mod_div_138 r Hr) as [(A & B & C)|[(A & B & C)|[(A & B & C)|(A & B & C)]]]; rewrite B;
    [replace (138 <? r) with false by (symmetry; apply Z.ltb_ge; lia) | subst r; reflexivity
    | replace (138 <? r) with true by (symmetry; apply Z.ltb_lt; lia) | subst r; reflexivity]; reflexivity.
Qed.

Lemma e18_isb : forall r, 1 <= r <= 276 -> e18 r = isb r + nlong r.
Proof.
  intros r Hr. unfold e18, isb, nlong, rem138.
  destruct (mod_div_138 r Hr) as [(A & B & C)|[(A & B & C)|[(A & B & C)|(A & B & C)]]]; rewrite B, C;
    [replace (138 <? r) with false by (symmetry; apply Z.ltb_ge; lia) | subst r; reflexivity
    | replace (138 <? r) with true by (symmetry; apply Z.ltb_lt; lia) | subst r; reflexivity].
  - destruct (Z.leb_spec 11 r); lia.
  - destruct (Z.leb_spec 11 (r - 138)); lia.
Qed.

Fixpoint zr (L : Z -> Z) (i : Z) (n : nat) (cur : Z) : list Z :=
  match n with
  | O => if cur =? 0 then [] else [cur]
  | S k => if L i =? 0 then zr L (i + 1) k (cur + 1)
           else (if cur =? 0 then [] else [cur]) ++ zr L (i + 1) k 0
  end.

Lemma zruns_go_lsum : forall f L n i cur acc, lsum f (zruns_go L i n cur acc) = lsum f acc + lsum f (zr L i n cur).
Proof.
  intros f L. induction n as [|n IH]; intros i cur acc; cbn [zruns_go zr].
  - destruct (cur =? 0); cbn; lia.
  - destruct (L i =? 0); [apply IH|]. rewrite IH, lsum_app. destruct (cur =? 0); cbn; lia.
Qed.

Lemma zruns_lsum : forall f L lo n, lsum f (zruns L lo n) = lsum f (zr L lo n 0).
Proof. intros. unfold zruns. rewrite zruns_go_lsum. cbn. lia. Qed.

Lemma zr_zeros : forall L c m i cur, (forall j, i <= j < i + Z.of_nat c -> L j = 0) ->
  zr L i (c + m) cur = zr L (i + Z.of_nat c) m (cur + Z.of_nat c).
Proof.
  intros L. induction c as [|c IH]; intros m i cur Hz.
  - cbn [Nat.add]. rewrite !Z.add_0_r. reflexivity.
  - cbn [Nat.add zr]. rewrite (proj2 (Z.eqb_eq _ _) (Hz i ltac:(lia))).
    rewrite (IH m (i + 1) (cur + 1)) by (intros; apply Hz; lia). f_equal; lia.
Qed.

Lemma zr_nonzero : forall L m i cur, L i <> 0 -> zr L i (S m) cur = (if cur =? 0 then [] else [cur]) ++ zr L (i + 1) m 0.
Proof. intros L m i cur H. cbn [zr]. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma zr_end : forall L i cur, zr L i 0 cur = (if cur =? 0 then [] else [cur]).
Proof. reflexivity. Qed.

Lemma zr_sum : forall L n i cur, 0 <= cur ->
  lsum (fun r => r) (zr L i n cur) = cur + zsum (fun j => zind (L j =? 0)) i n.
Proof.
  intros L. induction n as [|n IH]; intros i cur Hc; cbn [zr].
  - cbn [zsum]. destruct (Z.eqb_spec cur 0); cbn; lia.
  - rewrite zsum_shift. cbv beta. destruct (Z.eqb_spec (L i) 0); cbn [zind].
    + rewrite IH by lia. lia.
    + rewrite lsum_app, IH by lia. destruct (Z.eqb_spec cur 0); cbn; lia.
Qed.

Lemma zr_split : forall f L a b i cur, L (i + Z.of_nat a) <> 0 ->
  lsum f (zr L i (a + S b) cur) = lsum f (zr L i a cur) + lsum f (zr L (i + Z.of_nat a + 1) b 0).
Proof.
  intros f L. induction a as [|a IH]; intros b i cur Hnz.
  - cbn [Nat.add]. rewrite Z.add_0_r in Hnz |- *. rewrite zr_nonzero, lsum_app, zr_end by exact Hnz. reflexivity.
  - cbn [Nat.add zr]. destruct (L i =? 0).
    + rewrite (IH b (i + 1) (cur + 1)) by (replace (i + 1 + Z.of_nat a) with (i + Z.of_nat (S a)) by lia; exact Hnz).
      f_equal. f_equal. f_equal. lia.
    + rewrite !lsum_app, (IH b (i + 1) 0) by (replace (i + 1 + Z.of_nat a) with (i + Z.of_nat (S a)) by lia; exact Hnz).
      replace (i + 1 + Z.of_nat a + 1) with (i + Z.of_nat (S a) + 1) by lia. lia.
Qed.

Lemma zruns_sum : forall L lo n, lsum (fun r => r) (zruns L lo n) = zsum (fun j => zind (L j =? 0)) lo n.
Proof. intros. rewrite zruns_lsum, zr_sum by lia. lia. Qed.

Lemma zruns_pos : forall L lo n r, In r (zruns L lo n) -> 1 <= r <= Z.of_nat n.
Proof.
  intros L lo n r Hr. unfold zruns in Hr.
  assert (G : forall m i cur acc B, 0 <= cur -> cur + Z.of_nat m <= B -> (forall x, In x acc -> 1 <= x <= B) ->
             forall x, In x (zruns_go L i m cur acc) -> 1 <= x <= B).
  { induction m as [|m IH]; intros i cur acc B Hc HB Hacc x Hx; cbn [zruns_go] in Hx.
    - destruct (Z.eqb_spec cur 0); [exact (Hacc x Hx)|]. destruct Hx as [<-|Hx]; [lia | exact (Hacc x Hx)].
    - destruct (L i =? 0).
      + exact (IH (i + 1) (cur + 1) acc B ltac:(lia) ltac:(lia) Hacc x Hx).
      + apply (IH (i + 1) 0 (if cur =? 0 then acc else cur :: acc) B ltac:(lia) ltac:(lia)); [| exact Hx].
        intros y Hy. destruct (Z.eqb_spec cur 0); [exact (Hacc y Hy)|]. destruct Hy as [<-|Hy]; [lia | exact (Hacc y Hy)]. }
  exact (G n lo 0 [] (Z.of_nat n) ltac:(lia) ltac:(lia) ltac:(intros x Hx; destruct Hx) r Hr).
Qed.

Lemma zruns_split : forall f L lo a b, L (lo + Z.of_nat a) <> 0 ->
  lsum f (zruns L lo (a + S b)) = lsum f (zruns L lo a) + lsum f (zruns L (lo + Z.of_nat a + 1) b).
Proof. intros. rewrite !zruns_lsum. apply zr_split. exact H. Qed.

Section Scan.
Variable L : Z -> Z.
Variable mc : Z.
Hypothesis Hmc : 0 <= mc.
Hypothesis HL : forall i, 0 <= i <= mc -> 0 <= L i <= 15.
Hypothesis HG : 15 < L (mc + 1).

Definition TC (n p q k mx mn x : Z) : Z := td_cnt L mc (Z.to_nat (mc + 1 - n)) n p q k mx mn x.

Lemma TC_end : forall n p q k mx mn x, mc < n -> TC n p q k mx mn x = 0.
Proof. intros. unfold TC. replace (Z.to_nat (mc + 1 - n)) with 0%nat by lia. reflexivity. Qed.

Lemma TC_step : forall n p q k mx mn x, n <= mc ->
  TC n p q k mx mn x =
    (if (k + 1 <? mx) && (q =? L (n + 1)) then TC (n + 1) p (L (n + 1)) (k + 1) mx mn x
     else trip_cnt mn q p (k + 1) x + (let '(mx', mn') := tree_counts q (L (n + 1)) in TC (n + 1) q (L (n + 1)) 0 mx' mn' x)).
Proof.
  intros n p q k mx mn x Hn. unfold TC. replace (Z.to_nat (mc + 1 - n)) with (S (Z.to_nat (mc + 1 - (n + 1)))) by lia.
  cbn [td_cnt]. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia).
  destruct (_ && _); [reflexivity|]. destruct (tree_counts q (L (n + 1))); reflexivity.
Qed.

Lemma TDcnt_TC : forall x, TDcnt L mc x = (let '(mx, mn) := tree_counts (-1) (L 0) in TC 0 (-1) (L 0) 0 mx mn x).
Proof.
  intros x. unfold TDcnt, TC, cnts0, tree_counts. pose proof (HL 0 ltac:(lia)).
  replace (-1 =? L 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.sub_0_r. reflexivity.
Qed.

Definition TCs (n p x : Z) : Z := let '(mx, mn) := tree_counts p (L n) in TC n p (L n) 0 mx mn x.

Lemma chunk : forall (c : nat) n p v k mx mn x,
  (1 <= c)%nat -> n + Z.of_nat c - 1 <= mc -> (forall i, n <= i < n + Z.of_nat c -> L i = v) ->
  k + Z.of_nat c <= mx -> (k + Z.of_nat c = mx \/ L (n + Z.of_nat c) <> v) ->
  TC n p v k mx mn x = trip_cnt mn v p (k + Z.of_nat c) x + TCs (n + Z.of_nat c) v x.
Proof.
  induction c as [|c IH]; intros n p v k mx mn x Hc Hn Hv Hk Hstop; [lia|].
  rewrite TC_step by lia.
  destruct c as [|c'].
  - cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *. replace ((k + 1 <? mx) && (v =? L (n + 1))) with false.
    + unfold TCs. reflexivity.
    + symmetry. destruct Hstop as [E|N]; [apply andb_false_intro1; apply Z.ltb_ge; lia | apply andb_false_intro2; apply Z.eqb_neq; exact (fun H => N (eq_sym H))].
  - assert (E1' : L (n + 1) = v) by (apply Hv; lia).
    replace ((k + 1 <? mx) && (v =? L (n + 1))) with true by (symmetry; apply andb_true_intro; split; [apply Z.ltb_lt; lia | apply Z.eqb_eq; symmetry; exact E1']).
    rewrite E1'. rewrite (IH (n + 1) p v (k + 1) mx mn x ltac:(lia) ltac:(lia)); [| intros; apply Hv; lia | lia | ].
    + f_equal; [f_equal; lia | f_equal; lia].
    + destruct Hstop as [E|N]; [left; lia | right]. replace (n + 1 + Z.of_nat (S c')) with (n + Z.of_nat (S (S c'))) by lia. exact N.
Qed.

Lemma trip_short : forall mn q p k x, k < mn -> trip_cnt mn q p k x = k * zind (x =? q).
Proof. intros. unfold trip_cnt. replace (k <? mn) with true by (symmetry; apply Z.ltb_lt; lia). destruct (x =? q); cbn; lia. Qed.

Lemma trip_rep_new : forall mn q p k x, mn <= k -> q <> 0 -> q <> p -> trip_cnt mn q p k x = zind (x =? q) + zind (x =? REP_3_6).
Proof.
  intros. unfold trip_cnt. replace (k <? mn) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (q =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (q =? p) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Lemma trip_rep_same : forall mn q k x, mn <= k -> q <> 0 -> trip_cnt mn q q k x = zind (x =? REP_3_6).
Proof.
  intros. unfold trip_cnt. replace (k <? mn) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (q =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma trip_z : forall mn p k x, mn <= k -> trip_cnt mn 0 p k x = if k <=? 10 then zind (x =? REPZ_3_10) else zind (x =? REPZ_11_138).
Proof. intros. unfold trip_cnt. replace (k <? mn) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.

Lemma run_cont : forall (m : nat) t n v x, 1 <= t <= 6 * Z.of_nat m -> 1 <= v <= 15 ->
  n + t - 1 <= mc -> (forall i, n <= i < n + t -> L i = v) -> L (n + t) <> v -> L n = v ->
  TC n v v 0 6 3 x =
    (t / 6) * zind (x =? REP_3_6) + (let u := t mod 6 in if u =? 0 then 0 else if u <? 3 then u * zind (x =? v) else zind (x =? REP_3_6))
    + TCs (n + t) v x.
Proof.
  induction m as [|m IH]; intros t n v x Ht Hv Hn Hrun Hend Hn0; [lia|].
  destruct (Z_lt_le_dec t 6) as [T6|T6].
  - rewrite (chunk (Z.to_nat t) n v v 0 6 3 x ltac:(lia) ltac:(lia)); [| intros; apply Hrun; lia | lia | right; rewrite Z2Nat.id by lia; exact Hend].
    rewrite Z2Nat.id by lia. rewrite Z.div_small, Z.mod_small by lia. cbv zeta.
    replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    destruct (Z.ltb_spec t 3).
    + rewrite trip_short by lia. destruct (x =? v); destruct (x =? REP_3_6); cbn [zind]; lia.
    + rewrite trip_rep_same by lia. destruct (x =? v); destruct (x =? REP_3_6); cbn [zind]; lia.
  - rewrite (chunk 6 n v v 0 6 3 x ltac:(lia) ltac:(lia)); [| intros; apply Hrun; lia | lia | left; lia].
    change (Z.of_nat 6) with 6. rewrite trip_rep_same by lia. change (0 + 6) with 6.
    pose proof (Z.div_mod t 6 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound t 6 ltac:(lia)) as MB.
    assert (D6 : (t - 6) / 6 = t / 6 - 1) by (Z.to_euclidean_division_equations; lia).
    assert (M6 : (t - 6) mod 6 = t mod 6) by (Z.to_euclidean_division_equations; lia).
    destruct (Z.eq_dec t 6) as [->|N6].
    +
      unfold TCs. change (6 / 6) with 1. change (6 mod 6) with 0. cbn [Z.eqb Pos.eqb]. destruct (x =? REP_3_6); cbn [zind]; lia.
    +
      unfold TCs at 1. rewrite (Hrun (n + 6)) by lia. unfold tree_counts.
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.eqb_refl.
      rewrite (IH (t - 6) (n + 6) v x ltac:(lia) Hv ltac:(lia)); [| intros; apply Hrun; lia | replace (n + 6 + (t - 6)) with (n + t) by lia; exact Hend | apply Hrun; lia].
      rewrite D6, M6. replace (n + 6 + (t - 6)) with (n + t) by lia. cbv zeta.
      destruct (x =? REP_3_6); destruct (x =? v); destruct (t mod 6 =? 0); destruct (t mod 6 <? 3); cbn [zind]; lia.
Qed.

Lemma run_nz : forall r n p v x, 1 <= r -> 1 <= v <= 15 -> p <> v ->
  n + r - 1 <= mc -> (forall i, n <= i < n + r -> L i = v) -> L (n + r) <> v -> L n = v ->
  TCs n p x = E1 r * zind (x =? v) + M1 r * zind (x =? REP_3_6) + TCs (n + r) v x.
Proof.
  intros r n p v x Hr Hv Hpv Hn Hrun Hend Hn0.
  unfold TCs at 1. rewrite Hn0. unfold tree_counts.
  replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (p =? v) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold E1, M1.
  destruct (Z_lt_le_dec r 7) as [R7|R7].
  - rewrite (chunk (Z.to_nat r) n p v 0 7 4 x ltac:(lia) ltac:(lia)); [| intros; apply Hrun; lia | lia | right; rewrite Z2Nat.id by lia; exact Hend].
    rewrite Z2Nat.id by lia.
    destruct (Z.leb_spec r 3).
    + rewrite trip_short by lia. replace (r <=? 6) with true by (symmetry; apply Z.leb_le; lia).
      destruct (x =? v); destruct (x =? REP_3_6); cbn [zind]; lia.
    + rewrite trip_rep_new by lia. replace (r <=? 6) with true by (symmetry; apply Z.leb_le; lia).
      destruct (x =? v); destruct (x =? REP_3_6); cbn [zind]; lia.
  - rewrite (chunk 7 n p v 0 7 4 x ltac:(lia) ltac:(lia)); [| intros; apply Hrun; lia | lia | left; lia].
    change (Z.of_nat 7) with 7. rewrite trip_rep_new by lia.
    replace (r <=? 3) with false by (symmetry; apply Z.leb_gt; lia). replace (r <=? 6) with false by (symmetry; apply Z.leb_gt; lia).
    destruct (Z.eq_dec r 7) as [->|N7].
    + change ((7 - 7) / 6) with 0. change ((7 - 7) mod 6) with 0. cbv zeta. change (0 <? 3) with true. change (3 <=? 0) with false. cbv iota.
      destruct (x =? v); destruct (x =? REP_3_6); cbn [zind]; lia.
    + unfold TCs at 1. rewrite (Hrun (n + 7)) by lia. unfold tree_counts.
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.eqb_refl.
      rewrite (run_cont (Z.to_nat (r - 7)) (r - 7) (n + 7) v x ltac:(lia) Hv ltac:(lia)); [| intros; apply Hrun; lia | replace (n + 7 + (r - 7)) with (n + r) by lia; exact Hend | apply Hrun; lia].
      replace (n + 7 + (r - 7)) with (n + r) by lia. cbv zeta.
      pose proof (Z.mod_pos_bound (r - 7) 6 ltac:(lia)).
      destruct (Z.eqb_spec ((r - 7) mod 6) 0) as [E0|NE0].
      * rewrite E0. change (0 <? 3) with true. change (3 <=? 0) with false. cbv iota. destruct (x =? v); destruct (x =? REP_3_6); cbn [zind]; lia.
      * destruct (Z.ltb_spec ((r - 7) mod 6) 3).
        -- replace (3 <=? (r - 7) mod 6) with false by (symmetry; apply Z.leb_gt; lia). destruct (x =? v); destruct (x =? REP_3_6); cbn [zind]; lia.
        -- replace (3 <=? (r - 7) mod 6) with true by (symmetry; apply Z.leb_le; lia). destruct (x =? v); destruct (x =? REP_3_6); cbn [zind]; lia.
Qed.

Lemma run_z : forall (m : nat) r n p x, 1 <= r <= 138 * Z.of_nat m ->
  n + r - 1 <= mc -> (forall i, n <= i < n + r -> L i = 0) -> L (n + r) <> 0 -> L n = 0 ->
  TCs n p x = e0 r * zind (x =? 0) + e17 r * zind (x =? REPZ_3_10) + e18 r * zind (x =? REPZ_11_138) + TCs (n + r) 0 x.
Proof.
  induction m as [|m IH]; intros r n p x Hr Hn Hrun Hend Hn0; [lia|].
  unfold TCs at 1. rewrite Hn0. unfold tree_counts. cbn [Z.eqb Pos.eqb].
  unfold e0, e17, e18.
  destruct (Z_lt_le_dec r 138) as [R|R].
  - rewrite (chunk (Z.to_nat r) n p 0 0 138 3 x ltac:(lia) ltac:(lia)); [| intros; apply Hrun; lia | lia | right; rewrite Z2Nat.id by lia; exact Hend].
    rewrite Z2Nat.id by lia. rewrite Z.mod_small, Z.div_small by lia. cbv zeta. change (0 + r) with r.
    destruct (Z.ltb_spec r 3).
    + rewrite trip_short by lia. replace (3 <=? r) with false by (symmetry; apply Z.leb_gt; lia). replace (11 <=? r) with false by (symmetry; apply Z.leb_gt; lia).
      cbn [andb]. destruct (x =? 0); destruct (x =? REPZ_3_10); destruct (x =? REPZ_11_138); cbn [zind]; lia.
    + rewrite trip_z by lia. replace (3 <=? r) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
      destruct (Z.leb_spec r 10).
      * replace (11 <=? r) with false by (symmetry; apply Z.leb_gt; lia). destruct (x =? 0); destruct (x =? REPZ_3_10); destruct (x =? REPZ_11_138); cbn [zind]; lia.
      * replace (11 <=? r) with true by (symmetry; apply Z.leb_le; lia). destruct (x =? 0); destruct (x =? REPZ_3_10); destruct (x =? REPZ_11_138); cbn [zind]; lia.
  - rewrite (chunk 138 n p 0 0 138 3 x ltac:(lia) ltac:(lia)); [| intros; apply Hrun; lia | lia | left; lia].
    change (Z.of_nat 138) with 138. rewrite trip_z by lia. change (0 + 138 <=? 10) with false. cbv iota.
    pose proof (Z.mod_pos_bound r 138 ltac:(lia)) as MB.
    assert (D138 : (r - 138) / 138 = r / 138 - 1) by (Z.to_euclidean_division_equations; lia).
    assert (M138 : (r - 138) mod 138 = r mod 138) by (Z.to_euclidean_division_equations; lia).
    destruct (Z.eq_dec r 138) as [->|N].
    + change (138 mod 138) with 0. change (138 / 138) with 1. cbv zeta. change (0 <? 3) with true. change (3 <=? 0) with false. change (11 <=? 0) with false. cbn [andb].
      destruct (x =? 0); destruct (x =? REPZ_3_10); destruct (x =? REPZ_11_138); cbn [zind]; lia.
    + fold (TCs (n + 138) 0 x).
      rewrite (IH (r - 138) (n + 138) 0 x ltac:(lia) ltac:(lia)); [| intros; apply Hrun; lia | replace (n + 138 + (r - 138)) with (n + r) by lia; exact Hend | apply Hrun; lia].
      unfold e0, e17, e18. rewrite D138, M138. replace (n + 138 + (r - 138)) with (n + r) by lia. cbv zeta.
      destruct (r mod 138 <? 3); destruct ((3 <=? r mod 138) && (r mod 138 <=? 10)); destruct (11 <=? r mod 138);
        destruct (x =? 0); destruct (x =? REPZ_3_10); destruct (x =? REPZ_11_138); cbn [zind]; lia.
Qed.

Lemma run_any : forall r n p v x, 1 <= r -> 0 <= v <= 15 -> p <> v ->
  n + r - 1 <= mc -> (forall i, n <= i < n + r -> L i = v) -> L (n + r) <> v -> L n = v ->
  TCs n p x = RUN v r x + TCs (n + r) v x.
Proof.
  intros r n p v x Hr Hv Hpv Hn Hrun Hend Hn0. unfold RUN.
  destruct (Z.eqb_spec v 0) as [->|Nv].
  - apply (run_z (Z.to_nat r)); try assumption. lia.
  - apply run_nz; try assumption. lia.
Qed.

Fixpoint runlen (v i : Z) (f : nat) : Z :=
  match f with O => 0 | S f' => if L i =? v then 1 + runlen v (i + 1) f' else 0 end.

Lemma runlen_spec : forall f v i, 0 <= runlen v i f <= Z.of_nat f
  /\ (forall j, i <= j < i + runlen v i f -> L j = v)
  /\ (runlen v i f < Z.of_nat f -> L (i + runlen v i f) <> v).
Proof.
  induction f as [|f IH]; intros v i; cbn [runlen].
  - split; [lia|]. split; [intros; lia | intros; lia].
  - destruct (Z.eqb_spec (L i) v) as [E|N].
    + destruct (IH v (i + 1)) as (A & B & C). split; [lia|]. split.
      * intros j Hj. destruct (Z.eq_dec j i) as [->|Nj]; [exact E | apply B; lia].
      * intros Hlt. replace (i + (1 + runlen v (i + 1) f)) with (i + 1 + runlen v (i + 1) f) by lia. apply C. lia.
    + split; [lia|]. split; [intros; lia | intros _; rewrite Z.add_0_r; exact N].
Qed.

Lemma max_run : forall n, 0 <= n <= mc -> exists r, 1 <= r /\ n + r - 1 <= mc
  /\ (forall i, n <= i < n + r -> L i = L n) /\ L (n + r) <> L n.
Proof.
  intros n Hn. destruct (runlen_spec (Z.to_nat (mc + 2 - n)) (L n) n) as (A & B & C).
  set (r := runlen (L n) n (Z.to_nat (mc + 2 - n))) in *.
  assert (R1 : 1 <= r).
  { subst r. replace (Z.to_nat (mc + 2 - n)) with (S (Z.to_nat (mc + 1 - n))) by lia. cbn [runlen]. rewrite Z.eqb_refl.
    pose proof (runlen_spec (Z.to_nat (mc + 1 - n)) (L n) (n + 1)). lia. }
  assert (Rlt : r < Z.of_nat (Z.to_nat (mc + 2 - n))).
  { destruct (Z_lt_le_dec r (Z.of_nat (Z.to_nat (mc + 2 - n)))) as [|Ge]; [assumption|]. exfalso.
    pose proof (B (mc + 1) ltac:(lia)). pose proof (HL n ltac:(lia)). lia. }
  exists r. split; [exact R1|]. split; [lia|]. split; [exact B | exact (C Rlt)].
Qed.

Lemma zsum_run : forall (P : Z -> bool) n r v, 0 <= r -> (forall i, n <= i < n + r -> L i = v) ->
  zsum (fun i => zind (P (L i))) n (Z.to_nat r) = r * zind (P v).
Proof.
  intros P n r v Hr Hrun.
  rewrite (zsum_ext (fun i => zind (P (L i))) (fun _ => zind (P v))) by (intros i Hi; rewrite Hrun by lia; reflexivity).
  destruct (P v); cbn [zind].
  - rewrite zsum_const1. lia.
  - rewrite zsum_0 by (intros; reflexivity). lia.
Qed.

Lemma scan_from : forall (d : nat) n p, Z.of_nat d = mc + 1 - n -> 0 <= n <= mc + 1 -> (n <= mc -> p <> L n) -> -1 <= p <= 15 ->
  (forall j, 1 <= j <= 15 -> TCs n p j <= zsum (fun i => zind (L i =? j)) n d)
  /\ zsum (fun j => TCs n p j) 1 15 + 3 * TCs n p REP_3_6 <= zsum (fun i => zind (negb (L i =? 0))) n d
  /\ 4 * TCs n p REP_3_6 <= zsum (fun i => zind (negb (L i =? 0))) n d
  /\ TCs n p 0 = lsum e0 (zr L n d 0) /\ TCs n p REPZ_3_10 = lsum e17 (zr L n d 0) /\ TCs n p REPZ_11_138 = lsum e18 (zr L n d 0)
  /\ (forall x, 0 <= TCs n p x).
Proof.
  ltac2:(KReplay.run1z (kr_t_OverlayScan ()) [] "#4-Gp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3g0000S10g000OQ!s-$18S11g001P!s6&lS12Q12g002JS13!s1&dS14f2O1g003DS15g003aS16p,2mcg004>S17g004\S18O1O2S19f!s,$:O3g005AS1;g005\S1<g0068S1=f2O2S1>Q1<f2Q19O!s5$?Q1<f3!s~$O2g006VS1@Q!tW$f3p,1Lf4O1O3O1pB1!uD$AQ1;Q!s{%oS1BQ18O1f3O2!sn$Q!td$7MS1CQ!s%&8O1O1S1D!s,%EO2S1FO2S1G!sn$2!st%Q17!so%0O2S1HQ1<f0Q!sS%IO2S1J!t@%82S1Kf7f6f1O3S1Lg009US1M!vT%;5S1Ng00<US1O!u1$0O1f2O2O1i201ipB0120S1Pf7f8O3O2!uI%i211jpB1121!t['6Q!sz$Q1Kf6f5f0O3S1Q!se$1!tx'g00=2S1RQ!s%Lg00=QS1S!v#%TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1!s$,S1\O3S1]g00>0S1^!tV$!v},_Q1Kf5f4g00>MO3S1`!xM%a!u@'Ng00@0S1bQ!v:,Q1=O2O1O1!v8'cf5f6O3S1dO!w_+^!xB%@NS1eQ1e!t@+fO1S1gQ1`O2S1hQ!sY+3!vW&5f4Q1=O3S1ig00A3S1jg00BSS1kg00D0S1l!tV$5f6Q1=O4S1mO2O3!sj3g00E!uG$nQ!sg$G2S1oQ!sR<HPO3S1p!sR%J7S1q!sR+2!uE$=Q1QO2i221x!xb$2S1rO2!s$,!y&%!s+5i231p!sX$3i241n!s1$4i251d!v\$5Q10!s%$1f0!}@%s!tA$2!tp'4f3O1Q1:O3S1tQ1?Q1AQ!{k,J!tk$L!wt$Pf7f9!z^,!zY%S1u!wX'!xB%cf5f7O3S1v!wr,hQ!s4+!tC%iQ1jQ1kQ!w2+7!w2&wO2O3S1x!sR-n!sR$oQ1wO2S1y!v}0p!sB$q!sB&zO3Q!vT1S1{!vW;!vR%!vM%!vi'61y!s7$6!vA'!v/,g00KUp,2mcf5O2g00L<S1|g00L\S1}!s?+Q1<f5!#4d%O2Q1|Q!sC'6!sC%!#6%$!v'&!w#+Kf9f8f1O3!w/&9f;!w/3!~b68f7!~b%~!~b1Q1\O3!|0$!}5$7f6!s@$!|5%fO1S20!|:$21O3S2!vG$!x%&!xO$S23!|u0gQ22O2Q!s<+!{@'!s~$=O3!x:17f9!x:%24!{r4!tX'CQ!tP'5!se&oQ!sU>eQ1C!u/&6!s]%7!s]&q!s]+!|T+~!vU$12!xt-O2f0!wN+7!x+$M8S28!t8$0f:Q1SO3S29!{y,:!#43$3g00McS2:!|P$!|A%0O1Q14!sQ%O1!|l%g00NH!sd,1!sI$f0O!x?$!t2$1f0!st$Ne!s1$2O3!wy$6!s+$2S2;f:!tF&g00OHS2<!tX,O2Q1SQ1=Q!s;&=O2S2=O<g00ObS2>!t|%!ut%!sW&S2?!{%'2g00PGS2@g00PgS2Ag00QSS2Bg00R?S2C!sI%RhS2D!sW$TO2S2EQ!s?$Q!s:&RQ1S!s~%F!s9'SO2S2GO3S2HO3S2Ig00SQS2J!v}$T=S2KQ2AO1!ul$T]S2L!s5$g00U=S2!{$$2!#;f%U[S2NQ12f3O2S2Of2g00V9S2P!w$$O4f1Q!s2+g00VWS2Q!s5$g00W5S2Rg00WYS2S!s;'XDS2Tg00XcS2UQ2Ug00YCS2Vg00YcS2WQ!sQ&Q2TQ!sG$Q!sB$ZGS2X!ta%[2S2Y!w3,Zg00[US2[g00\<S2\!sA$8O2S2]!tb$\_S2^O7S2_g00]?S2`Q2UO1Q2R!t:7Q!tQ9Q!tL$Q!t+&!#:p%2S2ag00]aS2b!sA'fO2S2cO4Q2^O7Q!t:`]g00^HS2dg00^oS2e!uv%_RS2f!sG$aQ!v#&7!t^+gO3S2hQ2cO3!tR4!t;AQ2dQ2Z!s[&S2iO8O8O8g00`5!s^,VO2S2jg00`WS2kf0f2Q2<g00aIS2lg00aiS2mO2S2nQ13Q!s9$bIf0f2O2Q2mO3dg00c5!x'%f1O3S2oO4S2pi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x!#?j$:i2;4__x2!s4$;i2<4__x!}z%!}K%!s%%<Q1=f0O2S2qQ1}f!{9$!~v%f2Q15Q16f3!vi/rf!#4m%!sI$3!#@#$2s!#:L9:!s+$;!s+$<f0f:p,2mcQ14f<O1f1f2f8O6i2=7__arith!u?$=i2>4cstr!s4$>O4Q29g00cTS2tQ10Q1S!#>`&!#>W'!#>E1u!#9q,]!#9M+5f4Q!#98$u!#98$v!#9+2u!s</!#=i-!sc&5O3Q!#=g1!s@&7O3Q!#=e5!#=bFS2v!s;-6!#7<15Q19f;!#9`'!#<o,>f!yD&w!#<r%>f4!#<rE=f<f0O3S2x!#<r$S2y!#<u/S2z!vQ,<f;!vQ&{!#<c,<f2O3S2|!v]3{O2Q!s<+!v='<f;!y<&}!#<f0<f2!#<f%~!#<73!tF$5O3S30!#<\&!sK:7O3S31!#<J&~!#<J02x!#<J&S3!#<M/i2?2Hd!sA$?i2@2IH!s2$@!#EX,1f0Q1SO2Q!we:Q1S!wf+:!tE&g00d2f;!uU%O1O2g00eRS3!sY%2O2Q!s1'!sm&!s5,2f0g00f2f@f?!sf$@O1!~n$f0f4O7i2A2mxi2B2mnn200112200012012A12B!w%$f!#>2$2g00gTfAf@!so$A!so,5g00i:S34!u<8AO2S35!~;'Q1=Q3!wI$6Q2:!u+/O1!t}$!#>H$!s9-!tH%iaS37!~~&1!z$$38!#M/%!#>{&39!tH,!so-=O1S3:g00j?S3;!#@P&2!tw'4!sS0!s1-0!#?N&!#@P$2!t4'<!#?l&=O<S3=Q35Q35!sR&35O2O<f6O4Q3!#Gc&!#>?%Q!#>8%!#>,$Q!#>$$2O2S3>!#=o-S3?Q!#=m%!#:hYQ2bQ2a!#9S&3@!#:3'3@O8Q2jQ2!#87$7!#8=$!#84$!#8+$!#7|$!v;'}!#M@$Q1}f1f!#3|-!#7$'f0fC!#D|$;O3!#6d&C3Hd0!s3$CO8i2D2z!vq%Di2E1z!s1$E!#D'$!z0&3!z0$112E12Ei2F2p!se%F!}J0f0O!#8f%3Ae!wu+Q3A!}@%Q2t!sR$=!s+$!#5%0?f>!#Jr,?Q1S!#N|33B!#5&'f0!#4W+=f<!#4W$3C!#4W,=!#GO$3D!#4X13CO2Q!s<+!u2'=f<!#J=5=!y\%O4S3EO2S3F!#441!tH$!#J4+!sK%G!sK7!#Iz+!sK%H!#4Y-!#7w%0!ug&!{#$IO2S3JO2S3KO2S3L!#9J&012E!ve3!v6-!s;$^Q1_f0O2S3M!ub/!ux&!s@%N!s>%!t#UQ1=O!{x$O!sh$S3P!v}01=O2S3Q!sB&R!v$+f0Q!v]$3K!#;f+!tA=!s{%!se-Q1=!sf$S3S!sy0GO3Q3J!#8'+!s{K!sm-!t%$!w{/f0Q!wf$3IO2!t$3g00jdS3T!zy,2w!uj$!#<h53O!v+&U!s7'Q!s7&V!tK0!|>%W!te$!s+'3!w%$XO2S3YO2S3ZO2S3[O!~R%J!uV1<f0!tQ&!ur$!#809>O2S3\!#80/\O3S3]!#80G!#7],3:Q3=Q3\Q3\!#6O&\O2O<f3O4Q3]!#6I4!#64$!#6/+!#5p?ZQ2[!#HE+!#5`:!|G'=O!ty$212=S3^!#4~$Q2wf2f1O1O6pB0!w[$0121Q3TQ3UQ3[!v?;<O2S3_!v?0_O3S3`!v?Z_Q3_!v?'_!v?$1O4S3aQ3`!vBb!#L[$Zg00k?S3b!s4$!#Lf$_O2S3cQ2ZO3O3!vhI3U!v`'!v]&3TQ3VQ3ZQ!tyf!tk0gO2S3d!tk$!tiJV!ti6WQ3YQ2=!s2'X!s2-2Q2!{x$!|+/2q!{}%S3e!xg;!}I$f!xg0fO3S3g!xgZfQ3f!xg'f!xg$2O4Q3gQ!z`,xf1f0!z`&122O4!s$,!~y$!#3c-!#IV$!#;V5!#3m,!#Hi$!#;8%h!#8>'3QQ!s4+!#3t'!#HV/!#;#+i!#H21=!#:s&!s?9q!s?'!#H'0eQ31f0Q27O1O6Q30f0Q25!s2$2}!#4U$!s2${f0Q2!}Y$Q2zg00kbS3jQ!#KT/!t:$;Q1HQ1!s`$6!sB,4Q1\O1S3kO2S3lO2O2S3m!~R%!~P-0O4O6i2G2Z!y[%G!s<$?!s+$@f;f0f:f7O8i2H1H!sG$Hi2I3END!sH$I!#lJ$<f7!#r5+mDf8Q!#]Y%2?p-!#E{&!|13!#DLe[!#DL-n!#Y,Ag00nkS3o!sz9_g00oOS3p!sE7f4O6!#Xa,!sj<Q3nO7O8!#ErHi2J4__p!#Io$JS3q!vI,1<!#F-&!#>r$=f1O2S3rf!#f-&!#vX$f3O!#SH4!#VR0JS3sf0Q1<f:Q19O2!#Fa$:f2f7O5!#3<,>O2g0103S3t!tR'!yl%!tO%5Q16f9!#AJ$u!#X<+!#io1;!t6$f0!#H7$0Q16f:f1!{Y%!{~%!|]$1O1!s-$;O1O3!u--0Q!#x]&p,1LQ3u!sN&9!#xd$!sn%i2K1r!vQ$KO2Q!t|>!tV$S3v!t|A;!t|0;!t|><!t|Bv!sN&:!t|/!tw%!t@'!#I;&<!t7$!#I;&<f>!#W;E;!uG$3S3w!#=?%!#m/8:f9!#I\%xO!#I\+:f<O3S3y!#I[2xO2Q!s<+!#4f$!si%!#I[4:!#Iq$4S3z!#Ve3!tC$!#IW,!sH:!#IT,z!#W+03wO!#lP9!xH7<!xH%{!xHA=!xH0!|P&|!xK:>!xKB{!xs/!xK'!tc'!$#6%!}f-5Q3|!tlA>!tl0>f2!z6<?!tiB|!sN&=!ti,!z-3@f?!z--@fB!z-F?!tq$3S3}!z-@>f=!z-&~!z-->f@O3S40!z-3~O2Q!s<+!y2'>f=!z-6>f@!z-%41!yd4!tC$!z-,!sH;!z-,!sH'!z-+}!z-;!x=,3O2S42!z70@f4O2S43!xIAA!xI0Af5O2S44!xL:B!xLA43!sN&@!xL2!ta$44!tXAB!tX0Bf6!y{<C!tUB4!sN&A!tU'!yy3DfC!yy-DfF!yyFC!to$3S45!yy@BfA!yy%46!yy-BfDO3S47!yy246O2Q!s<+!x}'BfA!yy6BfD!yy&8!yW4!tC$!yy-!sH:!yy-8!yy145!yy>!yd$Cf!tu$!x/?E!x/0Ef9O2S49!x2:F!x2A16fDf8O2!sT&D!x83!t?$F!t?0Ff:!yH<G!yHB9!sN&E!t6%!yF3HfG!yF-HfJ!yFFG!tm$3S4:!yF@FfE!yF&;!yF-FfHO3S4<!yF3;O2Q!s<+!xJ'FfE!yF6FfH!yF&=!x|4!tC$!yF-!sH:!yF-=!yF2:!#;I@<fH!wb0Hf<O2S4>!we:I!weB>!sN&H!we%p,2HLfIQ2>fKO!$#`,K!y8$3qQ!#Dt&K!#Dt,KfCfH!#Dt2!v|'=!tU+2Q1<!s3'Q1EO2O!ty%JO!#j1'10Mf@fLfKf1f0f<f2!#P#$!sM$L!si%3Q12f1!s8+3S4?eS4@Q4?Q2>fO!u'/OO1O2S4A!t+%!s%&2@Q2AQ2B!$%;&Fg0124S4B!tO%2]!sN$!$>b$O2S4CQ2GO3S4DO3Q2JO!#L,'O3!#it2!s+%!#UF$f!#j+&4O2S4EO4S4Ff1Q2OO4S4G!#L^`!$#&'!$<9'4HO2S4IQ2[!sD'C!u6+J!#M-&4K!$#5C!s=9!s_,g013>S4L!#NcXd!#Nc,4MO6S4NO8S4O!te+4N!#MIJ!s+$<i2L4__x4!s4$L!xT01<f3f2O2S4PQ1<f4!#=\$Q!yU&2f3O3S4Rg013bS4S!|-%S4T!s/%Q!s/'!|F-!#}6/!s+$Lf0fO!{g%4fNfGfKO6!{i/i2M5heq_v!s5$Mf8f4f3Q!zh0!zYA!zQ$Q4CQ2EO3!zD$!z?;!yhca!wc$]!wc+U!y@C!yb-4M!w{Q!ws638Q4QQ4R!w;R!~b$OO1f2fG!wA1!w8%O!t:%!t4%!#6|&LfK!#q+$6g014?S4Vf1f@!s9%KQ16fLf@O2S4W!#w8$O2O!$#b$2Q1<Q4W!#=3%S4X!ya'p!#<B%MfAO2S4Y!#4B$Zf5!#_>$!sE'NfBO2S4[O1S4\!t`+!sD'OfCO2S4]O!tC$i2N1v!u2$N!#^W%4\O2f3f0O6O1i2O1E!sD$OQ1@Q4ZO1S4^ei2P2_H!s>$PQ4XQ4^!vg%fNg015]S4_!#`N$Q4YO2O1S4`!#6Z,M!#6Z,!s8,3S4aeS4bQ4aQ28Q11Q!sk,[O2S4cO1S4dfPO2Q1}g016=S4eQ1=Q4!vB$fQ14fP!t%$!$;m+!#]#$!sT$ZQ4dQ4fQ3!#>Q$!#XC&4_!#ao/4!s:$e!$0L%!s<%S4gg017<S4hQ4cQ4c!vF'!tF$iO<S4jfP!tM&!#{:+!tZ$O<Q2>!s>$!#8w'!s>$S4kg017iS4l!s=$!u^%]O2S4mO2S4ng018KS4oQ1;Q1}!u]$m!vT'!to%!s7$S4pQ4mO!$A^+4mQ1=!sO,pQ1=!yo$2S4q!s^&!t;%16fPfDO2S4rO2S4sO2S4!yZ$-!#}v-!#37<!$<l%YO2S4u!s:1VO2S4v!s:1UO2S4w!#3s3F!#3s%S4xO3S4y!#j:$JO2S4z!t@&!s/>!#4l+uQ4y!s`+{!sN'{!#4m+!s$,!#<88!$#:,6O2S4|f7!$#:,4}f!#<\'!$>F$!s\47O2S4~f4!sM-3!sA&5O2S50O4O4!#68Ag018eS51!#5]7!#a6:!#qiBbQ2e!s2$f!vH$JQ2gO3S5!#nj'!#=Z'!$Qq'53O2S54!sA&20O2S55O3S56O3S57!#m1'!#<rD!sS+O7!u6;!#d&99O6S58Q2i!sb$!#?2X!to@56Q2[Q!#@@'!#9Y+!#?WV!vb%DO2S59Q2d!vX'6O2S5:!uy'6O8!#;1C!tKV5:!w0$9!t5+S5;!$Bj`e!v>'g!#rl$!vC5!s}XgQ2[Q55!srg54!tfn!#?w$!uk%2Q54!$D|43@!$DO$!s$'!#?gRi2Q4__x!#Vp$Qi2R4__x!#sf$Ri2S4__x7!s4$S!s+$J!#7&;!#8^-!#T~$!$G7-5<Q16f3f5O2O2S5!#8U'f0Q5=!#8r%f!$7j&0!$$j$5!#O2%!sa$4f!zp$?!$D\,6f8O3Q!#F4&!#F1%!sA%8f6!sA-!#Va+6f8O2S5@!th,!$W7%!#]|'9O2S5AQ1<f8f7O2S5B!sy&7!si&8!sb-9!#Qi$}f7f8!#n63!s+A!#C[7!s+$Q!s+$R!s+$S!s+$J!#Xt+9Q16fRfFO2S5CO2S5D!$'J$,1LQ5CO1S5EfFf7fR!$Fu'T!$Fu%5f9f>fBfJfPO?!#DS,Di2T2H!#uB$T!#De$O4!#Dg$Q4Yf2Q!#A-+!#Dj$4Q4dO1S5FQ4cO!#{D&4f!s4%!#{AI5F!#@~&!$<`I3<!#AZ%4jO<!#@y%4i!#@Q+4kQ4nQ4qQ4t!z]9!#>a8XO2S5G!#>93!sC%WO2S5H!#>D&5I!#=[&5J!st35H!s}'E!sS$!sP+K!sP&!sY+!s8+!#>^+vQ!t%-L!sN3!s/,L!s`,5I!sU&M!sC'M!#?56!#?=E50!#>U/!#?0<4|f6!#?\,5Nf3!s5,O4S5O!#N9B!#>zzh!#>},cO3S5PO3S5Q!#>IN!sS'S5R!#>L<!#8D@Q!$,r1!#>[|P!#}}/!#>[_55!uu$!#>E~!#>E,5!#>E,S!#>EfP!#>E'!v,5!s}W4J!sr95R!#<N\!#<F$!#<>$Q1!#;|E1!#;|-TQ16!$$e&S5U!#;|-U!#Mp,5U!#Mp$!#;x/3f4O2f2!#;u,7!#;u:7!#;u/S5V!#;x+5!#<f$W!#;<,4!t1$f6!#J[$!#UW&5!#<Q&!u6/YQ16!#;c$!#V?%!#;[af0Q5Ef7fF!#;#%!#:x,JO;!#:t-!#:n8!#:i$!#9%&!#@Z5!#7C2wQ2H!#7C'Z!#6l&Z!#6l-!#6\@5!#63-[!#6_8!#dY%3Q4E!#NHE!~H_!#HX+!}6f!#Nc%]Q2aO3S5\!#Hcw!#dY+5]!sua]!tiP!$4A=!#O|87O6S5!tv$_!#Hk+!#:zY[Q5\!um+`!xHB\!sV$2!xH'7!#4Zg!#I^7!~F$4f3!#H%71!#3q$!#3+'3O2Q4!#hO%5O2S5a!#op'f4!#Gb$!s7+Q5W!#4e$5WQ16f7!#3I-bO2!#H%E!#3@B!#Gi$fP!#qd%1LQ4rO1!$y}%fDfPf7f<f@fHfM!#3N/!#dq%f0!#3B2!v5,!$Zb8!$ZX$!~>%O!#Ab2c!~AC!z<=!{JF!$Fv%EO2S5d!y]+eO7S5f!#R9e!}H-g!{Pa!tv%!#si&!t&$!#kB&Q5e!$>7L!{&%!zg-;Q2qQ1IO2Q4!$U}'!%4\%!#;f$f2!#vw&!y]@f0fP!y8%5f6!#x%2!y0%O8Q!#}`0Q4]f4!#}a+Q4]Q4_Q4mO1!#}hDQ4[f3f0O3S5h!uK$!#}i9!#NW$21O3S5i!#}j+Q4YQ4`O3S5jO!#}l05iO2Q!s<+3!t<'Y!$j-$!#}m0!sl%!#}o$5k!#}M2!tI&!#}p+!sI<!#}q+!sI'!#}q&5h!#}q6!vf4rf5!vf/r!vf$s!vfI]f4!vf%l!vfA[f3!vf&m!vf/[Q4dO3S5n!vf3mO2Q!s<+3!w|-!vf7[Q4d!vf&o!vC5!tI$!vf-!sI;!vf-o!vf2l!vf5!vd2fQfP!$,-,QfS!$,-EPfO!v[%p!v[?fOfN!vZ&q!vZ,fOfQO3S5r!vX3qO2Q!s<+!uX&!si$!$,-4OfQ!vU&s!$+d3!tC$!vT-!sH:!vS-s!vS2p!$,-=!z:'5Cf7!z:-5CQ4_Q5DO1S5t!z=F!se$!v`$u!z=@16fQfEO2S5vf6!vj&w!zF-5v!#sp+5vO2O1S5xO3S5!$EO25wO2Q5!$EO1Q!s|$!zV55vQ5x!w#&!$E03!s[%!w$/!sI;!w%-!$ET15u!zV:!vD116fSfGO2f8!vJ%{!vJ@5Cf7!vA&|!vA/CQ5tO3S5}!v13|O2Q!s<+3!w`-!v17CQ5t!v1&!$xD3!tI&!v1-!sI;!v1-!$xe15{!v13!}_3UfT!}_-UfW!}_FTfS!vY$60!}_@SfR!vX%61!}_-SfUO3S62!vV261O2Q!s<+!|c'SfR!}_6SfU!vS%63!}=4!tC$!vR,!sH;!vQ,!sH'!vQ'60O!$>/<!y]1UfIO2S64!$O9$!}%CTfHO2S65!$O@%!yc-65!|~,65O2!#9b$!v=01KQ64f:!s`&!s^'4!s^-4!}^$66O!%=b1!s^%!z:564Q6!%G,%67!yo4!t;%!vf-!sI;!vg-7!vg1!ul%VfJO2S68!$v+$!zL8!uZ/8!%&e%!uZ,8!uZ-8!uZ%9!uZ58!%&Z%!uZ28Q6!%@A%6:!u758!%&Z%!uZ'!sI;!uZ-:!uZ7WfKO2!%,C$!uW1!|{3YfX!|{-Yf[!|{FXfW!|{%;!|{@WfV!|{&<!|{-WfYO3S6=!|{3<O2Q!s<+!|#'WfV!|{6WfY!v`&>!|Y4!tC$!v_-!sH:!v^->!|{2;!|{>!y''16fXfLO2S6?!$Q\%!y4,?!y4-?!|H03!}^,YfMO2S6@f>!y:7@!si-@O2O1!ue&A!x|5@f>!uf0!sI;!ug-A!yG7ZfNO2S6Bf?!yJ:!su+Bf?!u&7B!u&-B!u&-C!t_5Bf?!u&0!sI;!u&-C!u&7[fOO2!$6i$!u#/!{I3]f\!{I-]f_!{IF\f[!{I%D!{I@[fZ!{I&E!{I-[f]O3S6F!{I3EO2Q!s<+!zM'[fZ!{I6[f]!v^&G!{#4!tC$!v]-!sH:!v\-G!{I2D!{I;!z`-\fPO2S6H!$R>6Q6H!x\-H!x\+!x6416f]fQO2S6IfB!u'/!sn'I!sn-I!yL-J!y%5!sh$!uK-J!y%7^fRO2S6KfC!y+8!ss+KfC!t]7K!t]-K!t]-L!t]5!sh$!t]-L!t]7_fSO2fD!tZ1!z^3af`!z^-afc!z^F`f_!z^%M!z^@_f^!z^&N!z^-_faO3S6O!z^3NO2Q!s<+!yb'_f^!z^6_fa!v9&P!z<4!tC$!z^-!sH:!vZ-P!z^2M!z^F`fTO2S6Q!$R|0!x7'Q!x7-Q!z^@afUO2S6RfF!ta/!sn'R!sn-R!sn2!xY1bfVO2S6SfG!x\6!yL+SfG!t57S!t5-S!t5@cfWO2fH!t2/!yf3efd!yf-efg!yfFdfc!yf%T!yf@cfb!yf&U!yf-cfeO3S6V!yf3UO2Q!s<+!xj'cfb!yf6cfe!yf&W!yD4!tC$!yf-!sH:!yf-W!yf2T!yfFdfXO2S6XfI!wg7X!wg-X!wg@ffZO2S6Y!$J4$!wj+!$G@+f!$G@,K!s8+3S6ZeQ6Z!$,5&0g019IS6[Q4_f[O!$GO,16fgf[O2S6\O2S6]O1S6^O2S6_fiO!%%z'6!$F_%!sO$`!$DC%6]O2S6aO2S6bQ14fi!$OZ$!%\_=2;Q6_Q6bg019`S6c!%N|&!#j1+g01:F!$-0&4!$Lt$:f!u+'6`!$HZC4gQ4hf[f[!vB%f[O2O<Q6^Q6a!sbIQ6]Q6]!$Hb%6]O2O<OBfi!uW&!$Hz+i!$Hz+iO!$Hz,!s>$Q!$Hr-16fhf!v|$dO2S6eO!#z=0!s7$!w-%!vv&eO2S6fQ6e!#Cr'<Q6!{8$!sO'6f!{\$!|D$!$Hp1if!w]$gO2S6hO!u_%lQ1=f^!tF1!s6$!tE-f!xd$if^!tC,!#7R$!tB+i!tB2f_!t,$p-0!$9s;1!$V3=!$2'$!yh$jO3S6k!sH34uO3S6lQ2HO3S6m!#x}&6n!sz36j!$IJ,x!$2E+6o!sP&!sY+!s8+!sb,!tE'5GQ6m!sb-p!t4?!$3%'!t=%!s[+q!t6'!s/+p!s83!tH5!v$&!~G$r!tS1s!sv4s!$3W>!#{}A4|!$3[-S6tf!$KV08O2S6u!#|I-!$3u4~f8!$Ku0!sQ,!$3op!#x]9:O6S6v!$3DG!$0M'!$3AY:!$3A0!t_:;O6S6w!$3\F!$Nc~Q2c!$Nc$6x!$6u&IQ5:O3S6yO3S6z!#}5'!s}@aQ2dQ!sS+!vWZ6z!$6r1!tAE!%e/+6{!$7Gz6y!te$!%hJ3!$'}\!$i`'53O1S6|O2S6}!vZ'!$7Zy6}!$7Z26~!$,Je6y!$7Z+!%kdh!$Ny$:!srg!$mP%!tfh4J!$Ny+6xQ4I!%lwQ5\Q2d!$-m+!$OK0!$9}`!s+$Si2U4__x8!s4$U!s+$Ji2V4__p!$b;$V!#<_A4oQ1;f!$J5%f0f!#d_+<!#nu$!$M6$!$;&6!%',,S70Q16f5f7O2S7!s7$2!#E?'2Q72!#@&,72!#>f,!#{A%S7!#g#%<Q5@!$O3$!sD$8f:!$;4::!$PF/Q1!$/$&8f:O!$/$-7!s}%!s7&f;!s5$f:f9O2S7!#EC%f9!sc&:!s_-!%jZ%!#FQ%f8f9O2f:!$;FE!s+5!$P5NU!s+$J!s+$V!#JF&f!%};$S75!#Bm%aO!$k4'mfaO2S76O1fafRfm!$PB'oO1f3f1f2f4fPfTfYf]fefkOB!$%v$i2W2z!z5%Wi2X2H!s2%Xi2Y2z!$n?$Yi2Z2H!s2%Z!$&N$!$<t'13Q10Q!#JB$Z!#JB-6YO2!v_$hO3g01;IS77!sQ$_Q10!#P>2jfif1O3S78!#PA%jf2!#PAEifhf0O3S79!#PA?hfg!#PA$7:O2O2S7;!#PD%!sd&!%%m27:O2S7=Q7!%%p2hfg!wG&>!#PJ0h!$X5$4S7?!#P$3!tL$5O3S7@!#PM%!sK;7O3S7A!#O]%!sK'!#OA&79!#O/&S7B!#PS-!uq$!$qO%!v<'cfg!#Lm%!#T3%cQ16fgQ14!s='1S7CO2S7DQ6!#I3%!#Ts0!wP,!xK&^!#Og1jf^O2S7EO2O1S7FO2S7G!wy3S7!%@&&7!%Dy%!s3%=f!%;,/!vl4!tA&\!tA%6eO1S7IO2!w%&!#`#1!vu,!s?3!vi+!s?%!vU'S7K!vX-!%`w%f[!ux&!u%-!vl,h!t]&O3S7L!vo,h!u>$7IO3O2S7M!uW-Q!s4$!t73!#T/'g!#T/,L!s8+3S7NeS7OQ7N!$ZA+6d!t8$!x%&\!x%%PO2S7Q!#4F'!sJ'!#Mx$\O2S7RO2S7SO!$ZcK6dQ6d!#Qw&dO2Q7QQ7SQ6cQ1!#8~46Q!$Zw8!s1/!%o|'<!#TP$;e!s7%g01<HQ16!&25%4O2i2[1m!s]$[!s+$4S7Tfhfh!#T;%hO2Q7PQ7R!$\QR!yW%!s^&!#UUD\f!%bj%f\O2O<O<OB!#TX$j!#TX-j!#;-$U!#R~%]!#R~1]O!#R~0]O2S7Vf]!#<=,]!#R~-7V!#R~+6i!#Rw>!#Rq:4vO!%%~,S7W!sP&7W!$LF7!$Zyr!#LO98O6S7X!#B4Ga!#JW`2a!#JW058!#MmG!$WZC!$Khg!#EU'S7Y!#DYN!$NL'4JO3S7Z!#Dg1!#D_cJ!s+$!#DC<!#D=$!&$;%f2!#=2$[!{%+!&K7$f7O!#Cd+6f5!$Vt-7\!$JN'6!{S+16f4f5O2S7]Q5?!#Ay?!#AaH!#AU+!#AH'`!#AH+lf`O2S7^O1fQ!$V_&`flf2fSf\fdO<!$D/,Y!#@k;2Q6\Q7DO3!#<P&^f\Q1NQ1bQ1OfM!v$$O1!#7v$!#i~3kfj!#i~,k!#:v%_!#<91kf_O2!#Ad$!#A'Ejfi!#@E$_!x3$!#A':ifh!#A'%`!wm%6f0!#:X%6gQ4_Q6hO1S7a!#:Z$b!#A92`O2Q!s<+!#@4&ifhQ!#jW4i!uM&]O1Q7a!#=='cO2S7d!#@v1!td$!#jg+!sK%e!sK7!#iw+!sK%f!#AC/_!#jm6!v-$E!{%%!vc%g01<lS7g!$@$$2g01=NS7h!zr&!$@=&!$@G%2S7iO2Q1Of!%vs%7jQ2lQ!sU+P!sU&!tV%jf4!uw'm!uw&a!xF/76!#AP$k!v/+l!wL$Q2lQ12f1f4!sV$1=n010!s#$20000!t#/Q76Q7kQ!#lU%2O3f1!tY&Q!#E]%mQ2tQ2L!#=o%l!#J&'!#>l%a!#>l$nO2!sn$6!vY$nO2O4!s[,!uD'5!#Br$6f5fbO1!s8$!sx-nfbO2S7o!uV-o!uV%p!tn+S7qO3i2\1!$Hu$\!#B7%a!t/$!t5+!s{00O2Q7p!th%f0O2S7rO4O2Q7q!$8H%E!skA7oQ7pf0!sZ37k!&1L&0!uL%3Q10!sP%!s0$!s6%!}9/pfdO2S7s!uJ%t!sO%!$Dr,16fsfgO2S7u!$3t-Q7uf3!}j5!$:r0!sY$!$:iErffO2S7vfW!}o&!$Dl-7v!#M$$!}Y,!t$&!sR&x!sP,!ta&!|^+Q16ftfhO2S7y!$3}$!}w1Q7y!&[%$!&B9,!s]&ufiO2S7z!$'u0!s]'zf5!s]9vfjO2S7{f[!#tw57{!&[o%!s]/jf>!y/-wfkO2S7|f7fk!xJ$16f>fk!zU%!sO+7|!&XT%!|'%i2]3I4c!wJ$]i2^3I4b!s3$^i2_3I4a!s3$_i2`2I!%@M$`i2a2I!#3O$ai2b2I1!s2$bi2c2Em!s2$c!}&&!yE1ofcO2S7}!yE%~Q1S!yF27vfW!y=/v!%vz7!y>2v!$:3$!y>CqfeO2S80!$::%!y;-80!t5&!#7o,w!yY-!sD+3!zY-!y#7u!%wz&!xI1!yV$!xw6y!sU:z!$1{0!yN+!sU0!#4p,2l!#4F+Ofj!#7+$81Q2K!sF&@Q12fj!s6'O3!#6:1!#5'3>f0O2S8!yW<!tW-!&V`&\!t_<Q1!&+\$S83!t`1Q1=!ta,S84!td1S85!tg6!ub2k!t$&6!ub2k!t#/7!t#1O2S88!uP,8!u:3lQ2mQ2l!tC&!sQ/!tO2f0!tD+!u359!|l'd1b!t'$dg01>1S8:Q2lQ81g01>MS8!#A-$!#>m&2lQ1O!#OH$S8<Q8;O3Q1@Q7[O1S8=!{k%Q1@Q3!{G$!sV'2f1O2S8>!sV$!#Dw%8?Q8=!sI,!%Qv$8@!sI-g01>m!t:%f0n20!u6'1!u7$!||$!&D&,8!%Pl&8?!}<$6!#?,$S8Bf0!wL$!#TT,w!#TT,\!s8+3S8CeS8DQ8C!&+<&!~{1xflO2S8EO2S8FO1S8G!~~&!wN$!#|h$8F!#>U$3S8H!$%4B8GQ4gQ8FO1!$#sI8FQ8F!#Tz%8FO2O!&E`-f8O4S8IQ8HQ2>f{O!#R:,{O!wF$J!$#o2zfnO2S8KO2S8LO2S8M!#g,/8LO!#RS/!s7$S8NQ8L!#fn,8LQ!#RV,8!#BZ$O!x<$O!$#u2{fo!s@%PO2S8Q!yq'!#Rf$!$kh1!$kFD!#n1E!%U=+8R!#P#Cg!#rdCiO6S8SO8S8T!#NkNS8U!ua-HQ4PQ7!#Mj,8V!#M;@S8Wf0f!&f4%qfmfu!$iZ/!#LQ/i2e3Em!%87$e!#L\$O!&Hg$HO4!|}&8;Q81O3Q77!s4&!#3R'1jf?!#3F8!#4d$l!#4d-X!#4d2Q16f?fl!#46$?!sQ+!#4m+dQ!|l%!zd08JQ8MQ8OQ!x~+!$qb3NQ1!#3I%Y!&:dO]Q2ZO3S8ZQ2dQ8!&8aB!w~%Q1!#R4,!&A2$S8[Q8[!%Xi%:f0fDfq!&w;$!wJ9!wC/!#8h-87!#A$3!vB0eQ86f0!%Z{%HQ83g01?NS8\Q!&51%!#BG'!#:}&g01@0S8]!s=+=O3!sN2fjO4Q!sH+fjO3!&8g%]!s+$^!s+$!#Q$$`!s+$a!s+$!#8a$c!#G{580O2O1S8^Q1R!&lH&!#AW-yfY!#AW-yQ1Rf3!$l~6!#A[1yfY!#A[@7!&'b,Q7uQ1Rf!$Qx'!#Gb-yfY!$RU0!tR0Q!#@T0!#AZ5zQ1Rf4O1!#A/6{f[!#A^6{Q1Rf5!sY9|f\!#Ab6|Q1Rf6!sY/!#@,+g01AQS8_!{'$!#?5/l!zO&`!#=o+!}=2!#H<+Q8E!#u~-!t7$S8a!#aj$1!#@D/@!#=g$bQ16f@fm!z\%@!#I/,yfmO2S8cQ1Rf8!u',!#B:7!u-%85Q!t::Q!uO7!%[|$S8d!#3x1m!#3x-e!ua=c!ua-8!ua&f!x^%!uI'8b!t~-!#@t%`Q8;Q8AQ8Bf0!tR$!#>d,y!#>d,^!s8+3S8geS8hQ8g!#>d/8LO1S8iQ1R!&6x$!#;V,6Q14f9O!{;+O2O3S8j!#>]CiQ4g!s~$!#>]JLQ8L!#>]&L!#>]$!t\$Q!#4|'!#}g'8k!sd%S8l!tl&!t5&!$Aw-R!#kQ%8lg01AnS8mf9!uB'!$@I'9!uG$<!#?g&nQ8j!&@V+Q2>f~!#?q-~!tL%o!#?q2}fqO2S8pO2S8!s0$r!#?q0q!#?q2!sK$sQ8q!#?q-q!#?q/s!#?q,t!#?q2~f!&jo%S8u!sT$UQ8Wf0p+01A!#<X$tfpfx!#<X6i2f5cstr!#<T$f!#8C4!#<`7`!#<`:A!{w4!#<f3n!{l/v!{l=K!{l-!$fH%8w!{l'Afn!~7%A!}Y-!sD$!#=7,!#J~4!sW/vQ!su?9!su5!|6%!y':8oQ8rQ8tQ!wH%1!#>;7!&Fn-!#j~D!%6P'!&cmN!#>+'!#?J$xQ8x!#>'&!#Be$f0Q1jfG!w0-16!y?$ftO!$,b-?!#5n%fGftO1O2!yQ5!yH;!#5u48eQ!#4o2!#6;-!#8L&f!w7'eQ83Q!#>i+8d!#?0,!u-&8EQ1Rf7!#7e%g01BRS8yp,1Lf7!sC$=Q77Q12f!%~T$!&%p-8cO1S8zf0!'>g$012Ef_Q1=f;O6S8{O5!#?\+!t4+flO4Q!t--flQ!sP%!sf$!#?eG!s+$[f0O1n0112401020111124f0fNfJfFfBf>f:O!xS%ci2g2n!}N%g!#b\%aO2g01D7fa!v7$7ng01DXS8|fa!#8;,m!#8;,R!s8+3S8}eQ8}Q2>fp!#4u-pO!#m-&!#L&Y!#KUO2_!#r{PS8~!tj,!#K6$1>!#K&A90f0fp!#5P$df`fh!%5^72O6Q7lg01E6!x[$!#j;%7k!#<'$1!#sO&n!&1+/n!#i,%bO1O1S91O2S92O2O!&YD%fT!}w$>!yn%S93!%w<%1O1fWf1!wl-o!wl-T!s8+3S94eQ94Q3!&X/$<fpf2O2S95Q1}f!|O$p!tP&d!tP%6O2S97O2S98!#93$!sQ0!#}x$d!#8m$O2S99g01FYS9:Q95Q98!sT1!#<x,4gfdO1S9;O1S9<O2S9=O2Q37Q95O1!$'7,}!#=U/}!s=&37!&pw$0O2!&u-19>f2!&2<&!uP%?Q97Q9=!$'M_7Tfpfp!s|&pO2Q96Q9<!$&kTdO1Q9;!$&kIdf!$,c%!v~$!$&k%O6f1O4Q99Q2>fs!|v/sO!$XN'ff!$&q1f!#>Q0ffO2S9@ff!#>O+ff!#>N-9@Q!$Vq1gO2S9A!$VtA!$&~1!%b#+v!%ai$9B!$'%&9C!sS&9CQ!%PIK4!$Rj+7!$S1/!%PS64}!%E;19D!$'|p58!#S_A!$Kk&6|O!}}$E!$F?0!$'qX!%Z1%!#TO'6vO7O7S9F!#5zB!$-::n!$,1Db!#U{+9E!$I,'O7S9G!$,:d!#]0E!%QZK!$,7,!ue`!$,C+!$,E%S9H!$K'h!s+$!$,PB!$,S'!%r^&6f2O3S9I!}c+!$In$!%\5$S9J!s<&!%IC%!#6m%1!$,r$O2S9KQ!%]X%!$I0%5O2S9LQ1<f4f!&LN'!%]p%9MQ1}f6Q71O!%Pvf!%qm/!s+$!$-%/iO!&BR%Q7zO1fZ!#<C$if7fuf2f4f\fefmO>!#<M,!#\,4T!#<_+!&so-O6O6i2h2V!s6%h!&go$@Q7mO1!$k_$GB!#O&0!vc&0O2S9N!#=$'1Q!'Qe$O2S9OO!w$$!#Cu,!'80$=O3O1S9P!#ZT0!#U$,l!sR%Q6[!#l,$Q1=O!$$q'9O!'6E%O!&Gw/!s+$[S9Qi2i1!#Cf$i!t|0!ts2Q!'GU%9R!tt$!t\2!#>}$!#R>$!tg4!'>E%!$'T'0!s6&O!$#h'<!uB4!u&'!z'%Q!$,2%Gc!&xA$!ut:Q1S!uu5R!uu+ei2j3Hn!'-w$j!s+$!x+%[Q10Q9Q!uuARf4!$3L$S9S!uy:!#Yo3!tR&5TQ6[f4!#>p$T!#Ou$9UO3S9V!#Z5-!#Q'+!#[6+!#>6$Rf5!#Af$WO2S9X!v^1\S9Y!$,|7Q5TQ14!u,$!$Tn%4Q9!&vU$W!$'B%!#_n&0f3f3O3!#Ch,u!#Ch,Z!s8+3S9ZeS9[Q9Z!%zB,6Q70Q14f7!v=%\Q!$Vs$4!#KF%O1S9]O2S9^!#Z+'!sJ+6!s^&!#X`,9_O2S9`!$G@L9\Q9!'$4&9\O2Q9^Q9`!#Bqb4f4!#AW%4O2S9aQ9]Q9_!#BtQ!#OM%!s^,!#Zq5Q8mf7!u}'!#Zl'!vj$!#Bv$S9b!$Ff$7!#Bp-!w3&cQ2>fy!s?/y!s?%d!t8&!#TvZ!#=+%!#l/'gO3S9eQ2aO3!$A7/2hO3S9f!#UE\Q8k!&hK$6f0Q5TO2!#UJ44f:O1f7!#Tw/!#Tk%!$>I116Q2rQ14f6!z~%6f3!zG&6!}t%!{K'!$9x'p,1!#v]+!s;/!s?$3S9gQ9g!t+,5Y!#_R'Q!%q6$4!#bI&1!#h?'0f8f8O3Q3Wg01HDS9h!}T2g01HbS9iQ9if9!{b,g01IAS9j!'DJ$S9k!%FA$!#4{+if9Q9jQ1R!sH$!sJ$l!sJ&S9mQ9mg01IcS9n!wc$!tA%i2k3cur!vl$kS9o!tY+9o!#pf$1i2l!zt'l!t9+kf:O3S9p!s7+l!s7%qQ9hQ9oQ9pQ9q!s%$nQ10Q9o!t/$4S9r!sD$rf0f;!#MU%!s{-O2S9s!sy,O2S9t!sw$rQ9s!s%$t!sw$2Q9!u$%0S9u!sD$uf0Q!vO%!$a3,Q9jf=!w?$!t81!w/+!|a%9u!s5+O2O6!t0+!sK,9kQ9lf2O6O6!sF&0!u=$tf:f:!#6'%:O!sF/!v~+Q9q!}0$=Q2=!#>U$m2H!$@y$mi2n2H!ti%n!s+$!%/a$Hf0!#td%!s0BQ9Uf3f2Q5!'9B$;Q1<Q5<!#U&-Q5<Q14f5!uP$2O2f2f1Q!#7G+;!#Bf$2O2S9v!#CD$9^O2S9w!#Bx$!s;+`O2S9xO2Q9:Q9vQ9w!s+$xQ37Q9vO!#S;>!#Rs%9?!#6v%9bO<O6!#4^&!#4O+9d!#OA<!%lC7!#N%%E!#N@=!#Np&!%xF-9y!#NP$z!%leZ!#5l>9e!%k[/!#LML9eQ4J!#LM,!#K4B!&+$\!#N}'!%ymD!%v0]:!$T}-!uCw!&Jm'53O1S9{O2S9|!$~@06S9}!#Oh_59!$UZ09~!#OIh!#;c'52!xa-!$sVn!s+$!&Ce<!#q=%k!'O\'!#<V%!#_0%!#C^%!%c5%!$-~':!$le$<Q1=f7O2S:1!%y-$!sS$9!$q~/S:2Q5BQ1;Q!#O9&16f5Q!%y6$!#O@rf0!%3}%EO2Q8zf^fy!$pK':O1f5f7f4f<f_f`fqO=!#>c<O2!#O&/3!#Jh09V!#:7'S!'\i&:3O3e!#K&+1RQ9T!#NR$!#jq&Q9Tf1Q1=f0!#dP/!#^o$!vY%X!s8+3S:4eQ:4!#7B+!#a~$:!#cO%9XO2S:6!#7B$:!#cd+!#F7$4!$$i$!#GP':!wk$8O2S:9!#7`$:5Q:6!s+$9Q37Q:!#cu@!#7`,XQ:8!#GXb!sr'WQ:7!#GNT5O1!s^-!#GN95!u{'!#GN'5!#GN+!#9m&5!#G4-!sF$Q2>fw!s</wO1O!&]79!#:&>!#ac'!&B;,f2Q6t!#:7$OO4S::!$;4`Z!%~30:;!#8ww5!#8w1S:<!#8z}!%-U&S:=Q7X!#8}D!%-zD!&l8,!tfX]!$?:/!sSEbQ!#LP'!#7no!#7h93r!#3@%5!#7H0!#7E+6!#`/$!sM&8!&>k/S:>Q1<f7f6O2S:?!#_g'5!#8Z$!&>g$Q5Y!#7Qo!#7K%\Q1E!$f_%7|O1f\fw!#7Q'8O1f5f2f:f]f^fo!$f]/!#7O3!#zh$!#[,9Rf4!&,3&=O4Q:3O3!'b#$!#Zt/i2o3IH!#]r$o!s+$if0O!&vv$i!#[9$!u1$i!#Y459!$^5$=O!$_o56!$_o%Q1=!s5$!sZ'7}Q7~!#]M%O2S:@!$6S-12fb!sf$!sl+!#ZG+fo!$_N$!sc'Q!sa+!$z1-n!#9H,S!s8+3S:AeS:BQ:AQ2>fq!#5<-q!#8t$!%D}$!#5,1!$B`K]!#UD,ZQ2]O3S:D!#UDG!ue+f0Q7r!$BU+Q1jf8!ut'80Q8^!vS'!$Bh-!#{0%Q91Q8|fbQ!uY0:CQ8~Q90f0fq!#fT$efafi!#{q;!yT&n!$g-%bO1Q7pO2S:E!tI$f0!s<,fn!u-$!|B$o!#|+/oQ!#zZ$c!#UB%!#{~+!$J4$@Q5>!$&s'!+Bp$1O1fX!#>V/p!x4-U!s8+3S:FeQ:F!#|$+q!#>V$G!#>A'q!tL&eO1O1S:HO2S:IO2S:J!#>l%!sQ/!#vU$eO!#|$&:KQ9:Q:GQ:J!sO1!#<u,4gfeO1S:LO1S:MO2S:N!#{{$:GO!#?+H:IQ:N!#?+bqfq!#_^%qO2Q:HQ:M!#{QTeO1Q:L!#{QIefe!t@&e!#{Q3:KQ2>ft!|d/tO!#{Q+g!#{Q1g!xJ'Q9A!%^R$!x=&!'ij$!sB+Q!#{G1!%TA$!#qj$!#{GJ6r!#{P,!&]],:O!sP&:O!#{D7!#zID!#x>D!#wBD!#?7[:=Q6w!#>b,!#us$!#uwti2p4__p!#6f$p!wAB9JQ9KQ!#M6$:1f<O2Q:!%?U/7O2S:PQ1<f6!&GR+!&SR$Q1}f8Q16f7!%B@$!#<aE!#M@[!s+$V!s+$p!#=#$[!#ML$!#uj'j!#uj+{O1f[!#6<$jf7fvf2f4f9f\f]fffnOA!#6J,!#unL4O6i2q1G!sE$!'e,$hf0O1i2r1en10212d12K01021112r1!+ED$212di2s2!$Bj%si2t1f!sd$!&gH%!#A7&!#<,&0Q7c!#<t$2lQ12Q7if0f]O!$wV8!#p`'6gQ7!%mk%:QO2!#h:'tQ!%<L'!su'Q1k!sv;Q1kQ!se%!sZ$!%#80lfk!%#8,l!#9h%`!$yp/^O2O1S:RO!%#53S:S!#Ck&!%#8,kfjf0O3S:!%jX@jfi!$ss$:!%jX%6Q1^f^!%%C%7j!%%<&!$SS$EQ7FO3O2S:VO2S:W!tF'^Q1gQ:UO2Q!s?%X!s?$!w>%!t2%1=O3S:Y!$w&$!sB225O3S:Z!$S^/fjQ7G!w<&[O2!s\77O3S:\!$Sa%!sK'!%#3&:!%jz'S:]O2S:^!#:w&O!'wr1!x,/o!x,=o!x,1!w:%!ux%!ue/:Y!sx-jQ1kf^!y#=!#D3&EQ7F!ub&!%+c$3S:`!sz-Z!vU$!u9Iq!u9=q!u9C!tC1!u?1o!u?=oQ!u,'!se-\!u&%]!u&,!%'R-!#T:$!t+,6!z7%!vN+NQ1O!#n$$2S:aO1S:bO2!sG$o!sG025!{}%!+P7%^Q1q!sF17!sF%dO!{C+g01J@S:e!sN/fO!%0x$!sE%K]S:f!sm11!sm%gO2O2!$p[1:h!uO&!vv%!ut$4VfOf^!ux%h!#36%2g01M:f^!#C_,j!#C_,O!s8+3S:ieQ:iQ2>!$Iq$!#?+&!$E~%!#=r'!$EO~1Q8R!$EOQ:j!tj,!$EO%!#;3+2O2S:k!#:F@S:lf0!%Q[%faf]fe!#Hk8!y|$!#R4%Q!x7%O!~V$!s2%f!|6$!sH-f!sH'!#5{&!xk'^Q1_!sE+O2!%o/$!#4}'!s>&f!},+!tF3_!tF-_O1!%7W$!tF0_!tF4_!tF/_!tF&_!tF2!s>$!%8N%!#8{3nfm!#8{,nQ:EO!%8nDmfl!#8\$m!#8\?lfk!#8\%n!|?,f`!%:y+!+,?%:o!#8f0^Q:R!#8f$p!uf,!uD%nO2Q!s<+!#7f&l!${b$3!#3i+:oQ1kf`!#6&D^Q:R!#6&%qO2!#8h3!u8$5!t$3o!t$=oQ!sn=7!sn3q!sn=q!sn-!#9{'mO!%:05f0!y\0a!y\-aO1fa!y\4b!y\4b!y\/b!y\&b!y\2!s>$fb!y\-!sw'c!sw4c!sw/c!sw&c!sw2!s>$fc!zS7rfq!zS-r!#@P%f!#@P/v!%@\Kqfp!zl%r!zl@pfo!zl&s!zl-d!zl,!&v3$S:t!zl1sQ7t!zl%u!zl3sO2Q!s<+!xz'pfo!zl3tQ1kfd!zlEsQ7!&Q+%:v!y|6!u8$5!t$3o!t$=oQ!sn=7!sn3q!sn=q!sn-!zl+r!zl;!yN'e!yN4f!yN/f!yN&f!yN2!s>$ff!zE/!sc$g!sc/g!sc&g!sc2!s>$!s<%!z11vfu!z1-v!z1&j!z10{!z1Luft!z1%!'x{@tfs!z1&x!z1-h!z1,Y!z1&y!z11y!tc-y!#?2$z!zA%{!zA3xO2Q!s<+!xO'tfs!zA3yQ1kfh!zAEyQ:z!zA&|!yQ6!uH$5!t$3o!t$=oQ!sn=7!sn3q!sn=q!sn-!zA+w!zA>!yJ$i!yJ/!&/`$2fi!yJ2j!yJ$jO2g01N`fk!%#a%2>fzO!#B-,z!wh$:jQ:lf0fz!#?^$nfjfr!#?^E1kfk!xP%<!s2&!yI$!'KN':}O!#>q21o!sY-o!sY+!$rt$!#7H,1q!sN-!#G@$!t/&!zE%!sm&O!#Fo$7Q9{O1S:~!s^+O2fk!vZ'!u&3l!u&-lO1Q!tu9!sL,!s2$!tu<l!tu4l!tu/l!tu,!tm%!s7&fl!tk-!~1-{fz!~1-{!~1&o!~1%8!'W:$!~%Ezfy!~%$;0!~%@yfx!~%%;!ts&!~%$m!~%,!&3z$S;2!~%08c!%%E,c!~%$;3!~%$;4O!~%1;1O2Q!s<+!|7'yfx!~%2;2Q1k!#Ia$!~%@8cQ;!$HU$S;5O!}95!uH$5!t$3o!t$=oQ!sn=7!sn3q!sn=q!sn-!~%';0!#A2B1k!#n^&<!s2&!zL:o!zL-o!zL>o!zL4o!zL/o!zL3!s7&!%9N$!tE5p!tE-p!tE>p!tE4p!tE/p!tE3!s7&fpO!{i5p+01@f~!{l,!s7$!{o&s!%[i0!sR%s!u3$!|$I~f}!|$%6!|$@}f|!|$&!%`[%!|$$q!|$,b!|$&8!|$1p!}]$qO1S;9!{x%:!{x37O2Q!s<+!z-'}f|!{x38Q1k!#tG$!{xApQ;!${2%;;O!{05!u@$5!t$3o!t$=oQ!sn=7!sn3q!sn=q!sn-!{x+6!{xDofr!z3-r!z3>s!z34s!z3/s!z33!s7&!yE%!sp0t!sp4t!sp/t!sp3!s7&!${E$!z{4Dp+01C!z~1D!z~&w!z~5Dfw!z~M!t%$p+01!+/'$;<!{+?!sN$p+01!+/1%;=!{2-u!{2,!$m=$S;>!{20!tl%BfuO2S;!&d$,;?!#8@$@!{F%A!{F3=O2Q!s<+3!u,,!tX&!{L2>Q1kfu!{LD;?Q;!+7A%;B!z\5!u`/5!t-3o!t-=oQ!stC7!st3q!st=q!st-!{X+<!#Jp?1qfv!z;4w!z;/w!z;3!s7&fwO!#^A$tQ!#a}'81!sk'^Q1kfyO1Q!#ak,!s5$!#a\-!s7$!#aM,Q:e!$Wz$!#aH%j!#aH'Q:f!sT%!#a45Q3eQ8!%Ui$!tS$!#n36!x4%p+01I!{o&|!{o5If|O2S;C!yu%DO2S;!$#N$O2S;F!wL+f1f0!se$!wJ6!#nq+;CQ;D!sd+GO!#nq+1!#c$,n!#8\&H!t&&2!v_0}!v_1}!v_3}!v_+S;I!vb,}!vb-n!vb0}!vb+S;J!u41O!'y1,1=!t]<!s~%4!}h$!t#'!ti&!sA'25O2S;K!yN,!tx&!sF+7O2S;LO1S;M!xk1!sL-!u/6!sf+1O2S;N!t-%!u;22i2u4RUNv!uC$ui2v2Z!#vi$vf0!y4EH!y4&{!y45Hf{O2S;O!y4%PO!$hx&S;QQ16f0!%Ta$!xp/OQ;P!#39%RO2S;S!xs:mf|!xs%T!w40|!xk1|!xk3|!xk+!x%,O!$gJ$2S;U!{w'!~E%!s~-~!vi$!+ui$!t&&~!v|+5!#l=%!t6-!sC0!x%$V!sF%O2f0Q;K!t7;p+01@!sb%2m!t;,!s=,!tQ%S;W!t9'!sX-1O!'-|$!tY$S;X!t<'V!t<?A!t</S;Y!t?,!s@2Z!t@/A!t[0[!t8&1Of6fpO2S;\!tA?B!t#1]!tA,!s@2^O2S;_!tD,!sE2!,J+$;a!tH%7!{J&b!tI?C!sh1c!tI,!s@2dO2S;e!tI,!sE2f!uh&!#oz'p+01!|l$!za%fr!s;/3S;geS;hQ;gQ2>p+01QO!#T~+!s6&O2S;i!%'[NH!%'[,!s/%w!$/C%S;j!$/H&;k!s^&;k!$/H8z!$HRe!+99+;l!$/1Z;Q58O7S;m!$H'Z_Q6vO7S;!+`kBQ!$XWD!$X&,!$KHF!$ll,!+kf%!$lr%;o!s7'a!s7&pO3S;q!s<&!'~U&;r!$XH+8!$1xx!&L`?>Q1;Q1>f8O2S;s!s3&:!$1n$5B!|W2f5!#IR+S;tQ1^!'^W/;uO2Q1^!'RH/;vO!%$P|1<!~9&E!#T6%S;w!s;$o!s;'!tW-xp!$Dt$!}%$!sF%2S;yO1S;zfu!s<%!$HQ$q!sd+!sn,!t5'f=fAfEfwp+01I!%%J/!$Bg&;aeS;{Q;{n0112d0002010!$C9$dS;|Q;|!s@7Q!#664!#5U58;!uC%}!#5U$~f0Q!#5K4!#4j5!s^&<0!#8f&!#4>1!#4+I;j!#3`$<1!s:&<1!#3`-S<2!#3cM!~ME!~-~!~-@!}\0ZO3S<3!}\4!}Z~!}Z3;Q3rf7O2S<4!s3&9O2Q:>Q:?!}W3!&W&-<5Q;tO2S<6!}_&=O2S<7!}FB!}@Y;wQ;xQ!|WP!|U-=!|U7~eS<8Q<8!|U8<9Q<9!s@7!|i9!#A<6!#@}5!|4':O2Q!#@g'!#@^7!#@G5!sc';O2S<<Q!#@0%<=!}Y816Q!#?g5!si'>O2S<?Q!#?P'!}d8!yC9!}8Ql!#<_\58O7S<@!#<_~!#<_B!#<Q/!}]$AO3S<BQ!#<C5!$ma~!$ma$>!}R&8!}R8<5!#<-%!};$CO2Q;u!}@o!}:&!#:hP!}7+<!}76<=eS<DQ<D!}79EQ<E!#:fI<<Q!#:O%<F!{t8<?Q!#:8@!w99!$8[2!{WE!zn~!zn@<BQ<3O3S<G!zU0!$u6~!$u6&2qf7O2Q5VQ5X!#8|2!+na,!#93%!z\$HO2S<IQ<CO2S<J!zb:!z\~!z\$!zZ+!'nw5Q<FeS<KQ<K!zZ9LQ<L!#8kJ!{&9!#TSF!#7T$Q;WO2Q!#SwP!#86&MQ;Z!#9aC!#SA2!sc'NQ;^O2S<O!#9a'P!#9a:!#Ra2!si'QQ;dO2S<R!#9a~!#9aJ!#D=D!#N{~!#N{+ZO3S<SQ;pO3S<T!#9B~!#9B>;s!#9;6HQ;t!#91w!#CBQ=fA!#91?PeS<UQ<U!}U9VQ<V!#91JO!#91'W!#918R!#91~!#91,!z]~!z]@<T!#91%X!#91~!#914<4!#9&;=O2S<YQ<5O2S<Z!#8v%[!#8vj!#JeS!#8v>WeS<\Q<\!zG9]Q<]!#Jc`<MQ!#JLE<NQ!#J5$^!#7R'_!#7R:<QQ!#Iv$`!#7;>!{<ll!#6s~!#6sB<SQ!#I%$aQ;rO3S<b!{Jr!vE91>!{A6<YQ!#A/$c!#S<%d!{7af0!#6QR!{-&:!{-7_eS<eQ<e!{-9fQ<f!#6OJ^!#6O'g!#6O8`!#6O>!z&=!%1j$!+2?$OO4S<h!$|#I!#5B-a!#5B%i!$|#G!xp/!xL-!#4^0!$_7$Q1^!%]u%S<jO2S<kQ1^!%eX%O2S<!+#Z&!xI0f0!wzAO3!wq7geS<mQ<m!wq9nQ<n!#Eq^!s:7!ux$!'}&$v!u{%!zk%!#v0%;Q!v%$=Q!#vO8!#vD%^Q:e!#}<$!#{O%m!#yF/|!#{O'!#v;'!#v15!sk$!#uV,fo!sk0!#up/1O2S<oO1S<pO!#us=^Q:ep!#HC+;\!sv,p!#uU21!#w0&!#HY:!ss'A!s\+7fq!tq/!sC-;bO1S<q!su,\!su<!#Hh$!#xp+!sn%B!t3+8!ud&r!tl/b!su<!#sv/!sv,C!t4-S<s!#A'Q!#H|,!%<&D!%;UD!#[_<7XO7S<t!sgC!%9sO!#3HE;q!#Htr!%9'<!#AR1<6!#H[e!+cU%!xp%EO1!s,%2S<u!#9>2!x|%EO1!sS,fNfR!#A>>!zq;!#zr&<v!zu4!s@'wO2O2e!y}L!#8e2!z&E!yA~!yA:<B!#?Mp!#Gk:;Q2qf6O2Q7\!%>X$4O2S<x!yL'I!#?G_Jf0Q!y2IR!#?@>!#>6+!xq5!#U}&y!xq$!#?G8!#4tC!sk'zQ!#4a=!y_h!#4cD!y_tT!y_l!ux63rQ7\Q!yF,Z!yF[!#Ea4!#3I8!y=&9!#3GN!xM'{Q!#30<!x@:!%p0K!w2%a!#DBM!vc'!vW%k!#Cc0f0!uv7O2!|+@{Q!{m>!#Cq8|Q<!#~$7S<}Q<}!s@9~Q<~!#CiB!sF&1!sF%fMfL!u2&dQ4Vfj!$[P%=0fK!,o=-!v-,=!$WL'Q!&,{$5>Q4o!$4&%0!$Gv%!s3'7!%<-$S=1!%&W+4Vflf{f1O3S=2Q1KQ;Ofl!s5%3O!t7%!se&!$Go'8d!#H`'!$<Y&!#AQ$!#HQ$S=4O1S=5O!$<k-!sG'25O2S=6O1S=!$TJ%!$<}'!sI+!%%%$=8!sF%!$DV3KQ;Cfmf2O3S=9O2S=:!%Io+!$Gu-`!tt0{!t0+!#JY%=;O1S=<!tt+!sG/!%&t%==!tq-!sF0!tq&>!vm%?!#GV+!sL-fl!#GV/!sf0!#F['!uS3!%L['6f0Q=9O2Q!uU-7g!&^B&=@!'18+!s9$3Q8`O2S=AQ8dQ!'1V-n!sD$S=B!|U%!#Jk/!$CF1M!$CF$p!#G]%!$CI1M!s>%2S=!$IZ$=DO!$CL'=E!y4+f2!&VF%O!$IZA=CQ=!$IZ'=F!#L<+S=G!u~,4Vfrp+!$S8&=!$I`&3!xJ/!#4p&!$Cv+!s8+!$Cy,!s:+!$Ii$=I!#5X61Of0fr!#Jc2B!$Io+=!$Io9S=K!x$+!tr?!#Ko%Q!$Ix0!sD3!$Du2!sF4!$Cb%O2S=L!u>:7frO2S=M!uA5!#Lv$!|e5!xV%N!sM%2S=Nfrf7O3S=OO!uM0=L!xH5=O!x/+u!s+$v!'7='!$yr$S=P!z@6!yO$!yG,!xu1Q!xu,=HQ=I!w2,R!%cR&6Q=L!tJ%2!#6T-!s+$!&8n'=PO1S=S!tM;Q1=!tG2T!tG1J!tG,U!&dj%=M!&dj-8fs!$D/0OO!$D/+s!s;/3S=VeS=WQ=V!#<D%RO!$D/0RO1O2S=X!#H`9!%L=1l!$D2,!%L=,=Y!sP&!s/G!st0!,'-'=!+ri&!s/,Y!%Md;4uQ4D!tM-[!sY'!s/8!$8r+O!'vtD!,X[$!%gj$Nf3Q!,BiG!%f_:6{O6S=\!#DgB!&JU92i!s@<!%[TEY!s2$5O2S=!&}-'=^!saN7O2S=_!sa+`O7O7S=a!#U3Y:;!tIBaQ2[Q!+j|'!%|k~!'RK+6S=b!#ILN!uhP!'T$B!%zw$!+mf+=cO!'v<Z!,XC-!v5W9!v52O!'uW+!,^8$!s$,!#ROz75!%j:+=dQ4o!s8$!#E0&1!#E0-1!#E0,e!$ka'f3O2S=fQ1F!#5a'8f4!%k_-:?Q1;f;Q1<f9!+r'$=!%/c$f9f8O2S=!#@R&;!,@U<7!sA6!s+J!#ZiO!+pk%p+01Q!'SS'p+01Rp+01FO2S=iO1S=j!sH$!s?%,2mcfvf;f6f:fwfxp+01Jp!#B%&N!$JO6O!&pK5=M!&pK86!#>7/DO1!#b/+=k!#>0+D!#>P'9!#c@$=lO1S=!+l{%!#>4&!$oN$O2S=nftf9O3S=o!#>4$1=Q=oO2S=pO!&o?':Q2lQ<r!#;J-9Q21!#;K0P!#;K,t!s;/3S=qeS=rQ=q!#;K%S!#;K1!&Le$=s!zY6!#9=$!'`_/!s/:!,>~-!,kZ'S=t!#:$&t!$Kt/=u!#9w9!+{,-!%zi&!&\v,f5!,-R%S=v!#:4Y!~jG!%ym,=w!#4DB!#8c[!#TiE!,0/'S=xQ5!&ZaE!,R-D!'92E!#;kK!yN$y!vK-zO8O8S={!#6+c!#5~62s!#5{,|Q!#5T-5O2S=}!$<]-!{o$5Q21!#4_9S=~!#4VW!%y<%w!%y<+!~1%Sp+01GO2S>0O1S>1!#[Y$S!#4E$<f7f;fxfyp+01K!#h66!#496<r!#49FEO!#\<->!#KD,E!#4S->3!#4/$;yfuf:O3S>4!#3x'>4O!&|6+!#302=s!wH-!#\v1!#zHK!#zB&4JO3S>5!%wW/!&>s,!#zSW!v3'<kf!$qX&=f!#vl+!#z63KQ>0fwf<O3!vF&G!#]c'G!#z89!#8R=!$?r&!#8P2!wV'6O2Q=oO2Q=pO3eQ=l!&{s-Of8fsO2!s9,!uS$!#Mm3!%hc:fPfO!#]W&!s+$sQ=2fM!&\0&Kp+01H!uN$f1O3S>7fk!sB%i2w2H!-oc$!%EW$!vh$=!&#$&>7!#Q7'Q8`Q=?!#Q853!w#&!|D'2Q!-[T-!tJ%I!tO$!tJ%8!%'g+IQ;EO3S>9!#el,!%'H;!u6&0O3S>!xp%1S>;!%'K/S>!%&/$!%'N&Gp+01F!%'N$>!%'N-zQ1NQ1bQ86!%'D5GfzO2S>>!#Z$+>>O2O1S>?O3O2S>@O2S>A!%'G/>=O2Q!s?%B!%%L2!tT&1=O3S>C!vo-6Q1k!%DH$!%'M?>>Q>!''l$S>DO!{6$S>E!t4:25O3S>F!t41o!t4=oQ!sz,G!sz;7O3S>H!sz1q!sz=q!sz-I!st$<Q1=Q>!-/^'S>JO2S>KO2S>LO2S>MO2S>NO!}}%J!#dT/mf|!%24$!#b^%!x:$O!sQ&!}}$!y:%N!/?%,f3O!&S+&0S>!z%$J!${k%}!#_H4Jf}O2S>Q!xR%RO2S>!'^]%!%ib0!zu-!%&j$O3S>T!s=%!%&l&!&%/%|O1O1S>UO2Q;DO!#fO&<!uI&nf}f!v;$VQ1KQ>Qfn!'d}$S>Wf0!tF1f|!s`&>W!tQ&!uE'!uB%!%5E$>!tN'Jf0O2Q>R!#J5$!u71^f|!#Eg%mf!#d6%!t&/!vh%>PQ>Q!sg2fg!&l:$!sQ$!-YR$P!%+Y$!uP$!#f{-1O!#d#$2S>X!#5|+!%&d%!#hi,!s5$!#hW-!s7$8O!%&792!%&7;!#?a$O1S>YO!#fU8<!uR&!#H@&Kf~O2S>Zfo!'hh&!~p$~!sw&o!yR%!~q&!yn34!yn,Q>Z!#3#,Z!tS%[!w?07g!v+&Q7hQ=BQ>XO!vA$o!s;%!#gU-!,yi$!t?$!#gR?O!#gR+C!{05O!s>%2S>\!t^%]O!#gR'>^Q!#gR2CO!#gRA>\Q>]!sg+_!%+99tp+01D!#7?$`Q!#e[9D!#gO3D!#gO5D!#gO+>aQ!#<R51Of0ft!#gO2D!#gO+>b!%2@:!#:u,!#54$Rp+01Q!#3W$c!v;,5!u13FO1Q!#no+!s8+=!u11!s:$!#nW$>d!#pM7=ifv!t<%e!#;y3!~z%!tO%4!tO3E!#PY,!#i74!sD/!#i76!sF0!#i7'!v{0!sI-fu!v{3EO1Q!#Qm$!#rp5yfu!/J4$!sv%!sV$!sq&uf9!|X>:!|X-;!%]<,;!%]<$>!'>b%i2x2S4!vC$!/M0$!#i\2q!#<F%g!|J6!{Y$!{Q,!{#9>`Q>a!y<8!y'%>dQ!wv6!#T9$1Ofu!#5E%hQ2m!tQ%!#<3%2lQ8<Q2mO3Q7[!te&38!s@'>!s@$!#KG%>iQ7[!s@'@!s@-g01PB!'gtC!+9_%!tL&>i!tq$[!s+$4f0fvQ1=f4O3S>jpB212T!#Jx'2mQ>hO3!uC,:!uC&k!#V`-;Q!'Pp-p!#U}&!wF&w!s;/3S>leS>mQ>l!#JV%VO!#V`0V!#G2$n!#O;6!#Jq1!#U-D!#ST98R!#S#R8T!#Q[bS>o!#`^6;Q1H!+Oa,5!#_o/S>pQ4QQ=|!#Q5XS>q!#Q8$>!#Q82Vp+01JO2S>rO1S>sfz!s<%,2mcf>f=f|p+01N!$,{6!#Lc%T!#Q4->k!#Q42!%G]'!#4S,H!#Pr,!#4K+H!#3`'<!#kK$>t!#4N2!sI0!#4N,!#=G&T!sK%2S>ufxf<O3S>v!#3v-H!sd&xf<O2S>w!#3y;=!#=S-u!#=S,u!#3y$x!#Bb$y!#=V%d!{~,wf;O2S>z!{}/xf<!{|1T!{|-x!s;/3S>{eS>|Q>{!{|&W!{|2W!{|%}!#_^;!#_:-!%8z'4DO3S>~!#_H&?0!sS&?0!%8x7!#r64[!'=/1?1!%9BCi!#]xY5]!}JH!#o3]!#r;&!&lx,4OO8S?2!#\ou5>Q1;Q:kf6O2Q9I!~1,?3!#\b+4!+?+/!s+>!#\XI?!~F3Wp+01KO2S?4O1S?5!s:%!~D$?f{f9f>f}p+01O!$?\6!~H8z!~HGIO!#X=1!~I%I!}~+=!~I%?6!~I3!sI07O2S?7!~L3U!sN%2S?8fyf=!#?A0I!#3h,!~?6>!~?-?!,DC,?8O2O1!#Hi,!~9'>t!~0/=Q25!~11U!~1-y!s;/3S?9eQ?9!~-&X!~-2X!~-$?:!~-?>~!}m&;!}m';!#j7/?<!#;Pd5^Q5eO7S?=!#gT~!#gT&=^O6O8O8S?>!}#t1;f5Q!y-%?Q!#;~$!w]%!,]@%!#fW7?@!|qR!#\;&f@!|v0Xp+01LO2S?AO1S?B!#<-$X!|x%@f?f~p+01P!#<>Kt!|tGJ!|t/S?C!|w,J!#<X,!|l/J!|l+>!|l&D!|l,>rfzf>O3S?E!|`/J!~$/!|a6?!#;z-r!#;z,r!|a'S?F!|d2?7!|d/>Q27!|d1V!|d-z!s;/3S?GeS?HQ?G!|g&Y!|g2Y!v'%I!y86!|>P!{w~!{w/`!{w'J!{wt!{m57!{m<K!{m[A!{m0Yp+01MO2S?LO1S?M!#9S$Y!{m%Af@p+01!s'$Q!{pK?7!{pGK!#9f8!s=0!{n/K!|-2KQ?4f{f?O3S?N!{c/K!{cB@!#9F-!,Y?,?4!{c%S?!$:`+dQ!zv3?I!wz3!s%2!$l+8!s+0!-&^%4!++}%9O2S?PO4S?Q!,-7'6u!&wH-!-S-4!si&5!si&:O2O4S?Rf3Q4~!#C|$S!#C|C!#r0?cQ2[Q4I!#qo'!#Cht!'/E'4H!~^%TQ2!,#b,!s<'U!#yu+?V!tVC!t?@6}!#|a0?W!su,!#u4Ei!-=E$?X!$pd+!%-Y$54!/C3$4IO3S?YO!$W_j!s+$!%#3$Ui2y4__x!s^%yi2z5__x1!#V$$zQ!zPA5a!#3U%:f9!#Q_-?ZQ=h!}S,<cQ<CO!-ZR$?[!|^%!$GB%S?\f8O2S?]O!%#qd!+y,$!/}'$zf0Q!#3y0!}i8B!}i/L!}i-LO2O1S?^O3S?_p+01M!~w$Lf}fAO3S?`!#3C%MO!$sm&!s0$k!s0&f?!#54,=!#544!#4h/!#=C4!#4T5!s?3?EO2Q?FO2eQ?D!#xV'TQ?!+5u+TQ>w!s3-1O!,cX$!#y++T!s+'01!/h`%!$H#7>gO!-w6%!w]%Q!#^m,Q1=!#^g=b!#^g=1=!#^g<>h!#>Q'Q!#\u38;Q>hO3S?a!#\x-2!~2$b!#\x021Q!#\L2>n!%S~8=u!#>NM!$1RD!#>pD!#HR9=x!'+60!$/9gB!%Vn<=|!+id%<f!-|r$S?!/,B%=}f8O2Q!$-mZ!s+$!%`@$fz!t$&d!#>l->O2Q!#\[38f=f{!#\_&!%9^5!#>U7b!#>U;!#i$&!#[{,fxO2S?!&IY%!#i'&H!#>B0>vO2Q!#Zx,7gf;fw!#qO$!#5H$;fwO3!|a$!&+H$Q?eQ!#qW-=fyO3!tW6!#?S%1!tM1!#@&2!#?^51Of{f?O2S?!,Q7$!#?2$!#iN'>fzO3S?g!#xU%{!xL$!+?V&?Lf}!+?V,?LQ?!,%-%!tn4N!tX%!$zf2N!to1S?h!#T1+Z!sG%2S?if~!+`7&!u2'N!u2&~f2!#lL+>PQ?i!#6k,i!#6k$j!#Sy&112Hi2{2H!0?x$!,|=';!yU/{!u6$f{!yq&k!uE&KQ?Af|f|!ud&!#8?2}!#8?-A!tR-A!tR%l!#zB&2!+2@'!vB$!ug%!uX$~!uX5!#Vc<p+01!#DF/iQ!u^,!+3T$!#LZ-YO!#LZ+}!s;/3S?meQ?m!#4x%\!#LW1\O!'<c$!$u+9!s%'!#aT15HQ!'x$+?!,Nq&?n!#VW0o!#EH7?Qf2Q4|!#Do,9y!'PE'6uf9!'PE,?p!#Dh$q!$Apv!'L$$!$Ap-?r!#CT_!'wP$54!#CT's!#7qY6wQ7Y!#FaD!$C'\9|!tr+t!,#s:<O6S?u!#H7x?UQ2d!tT,O6S?v!wA`!,Oh$!#J;'S?w!#GoOBQ4JO3!#Gl2!,Ng%Q54O3S?x!#Gl/!#Grp!s+$y!#<bD!s%0!~J$!-1A%!#Gh+yQ5a!$S='2!-mD$!$EL+:O2S?zf!,D1+<f;!se0{Q1<f;!sN%|!#85+;uQ?\!'@m&6Q1^!'dP-!sT%}O!%/>>!#Hif!#>X-p!&>m$E!#7c%=!#9|%PO1!#VI/\!s;%2S?~!#6Q$A!s<%!#IN:p!$iR$!#6t+~!#88,~!#T<$!sy$Q1KQ?~!sx+A!$By'P!$By'PO1f>f3f]!s{$p!&Bz&T!'+3/!#IM4!#<?&M!#<?8M!#<?-S@0O2!#=?'}!#9V0M!se/!#:p5~!#L10!#=p$O2eQ1O!ss$2Q8\f}!$yK'!$Cp${f?f0f>f=O!,Le$r!#Ib&?gO1!#_~&f!#Gs-|f@!#:I0X!#:I,|!s;/3S@1eS@2Q@1!#:L%[!#:L1[!uk%3!#tnD5H!#te$@4!#:C$@5!sH&@5!#:C/@6!#:C'!#tDD!#5A94U!'`dD8!,5QD!-XC+!#sQ$!#`Ys38!$_B+=d!~s$>!++<$!#3Q$!-W=0:?!s>&5!-ca/!#3/%@7!~?^J!}y+@!#sq2[p+01OO2S@8O1S@9!s:%,2mcf!|L$@f4f=p!},'!|d$S!$QT=!#Ie0f!#IeC!|l0Q!|l$?`!|c3!#C;%?_!#Bk,!zt3@3Q1!#7b<!#_x2!#@oD!#?2D!#<0D!#;[J>5!#;P6ZO3S@:!/%x-!#;Jv!vT?1<f!-jY$!&35+6Q<!0Ww%6Q<7f!&$><!#9jUf0Q!z>%@!zC,!#6G7D!#6G,@!#x],@8!#9#+OQ1KQ@8!{%%C!#8|'O!#8|'OO1f!{:/<!#8sGLO!#i%1!s}%L!#O}1!#LK&@!#8p0LQ!#hf@A!#Lb0!#LR$!#8p%|f@!#[W-i2|3Nj!#[F$|f!$UX=!sU$!$UR&1O!-AZ$!#\HO!$VZ;RfQf5!~W&!t0'>VfOf2!#:c$212HQ>Tg01PbS@!%8F$O!0NQ$!t+$!$M0$f|fm!#:O0I!#:O,m!s;/3S@<eQ@<!~V&L!#:L1!/U}$!'Rr%!s7$!yZ$!xr%{p+01D!&pV6S@=fpO6O6Q>UQ8|f|Q@=O2O6Q>9g01RJS@>!$OF1Q;DO4O6Q>8fl!$X}$!uF$!#R]&3TQ>AQ>N!$Mw&!xX%!%7A'0O3S@?Q!%7A&0O3O2S@!0G<$1S@A!&\,1!$Kq,!$Wh,!$XC$Q!,0%+6Q1^f{!yg$bQ8`!$We/;OQ;P!t5%B!$KK&S@C!$Qx/4VfkfzO2S@D!tO2MQ1KQ>>fkO2S@E!sC0O2Q!sm/!sj%!$YM$@F!s]'!ts&S@G!uC+!tB,l!#Uu$!t?5;Ofl!s@2O2Q3MO2Q!u;,Q7g!,,k&@H!#Zr+!'1B%86O2S@IQ8`!#[8/m!$DH$@J!#5=$!#<m%!#cx$!$Ml1L!$Ml+@!$Ml4!sI$@O2S@KO2O1S@LO!$Ml'@MQ!$Ml2!0K2$!$Ml=@KQ@L!sg$S@NO2S@!%1:+tS@!%0}$!tt$4Vfqp+01A!yb%QQ!$Mr9A!$Mr3A!$Mr5A!$Mr+@R!#5D/AO!#_s&0!%Z$8!$Mr%@S!%6C9@TQ!$Mu4Op+01Nf!y;$UQ!$Mu<C!$Mu3C!$Mu5C!$Mu+@V!$Mu7>\fs!t<%W!#i<2S@!$7:%!}[&4Vfs!s{$f!+wc'S@Y!$b%0@ZQ!$NM'!#Lu&BO1!ux8!$Ka2!%=L7!yA$!y9,!xd1[!xd,@QQ@R!vy,\!vy0!vh%@VQ!u[7]Q3jQ!u>0Q12Q3m!~_-!w>-D!w>4D!w>6D!w>-^Q9!$JK&=;!#KR-2!$JA3Q!#8&,u!s;/3S@_eS@`Q@_!'a7%42Q1}f3Q3lO2S@aO2!s;/1!04T,EO2S@b!tY%cQ9:Q42Q@a!sQ8!'^8,EO1S@dO2S@eO2g01T0S@fQ42Q42Q2<p-0Q4!ug$3!s1%Q42O3eO3!'a;@3f!+;a%f3O2Q3lQ@e!'aBa!u2,!s-&!$o@%!#Uc&S@gQ3kQ@d!'ydR\Q1!'jx%!-s_$<S@hOBS@iO<O6f2O4Q@c!#<W%U!#<W1!$;E$>oQ!$K0$}f6Q@bO2S@jp,1LQ?8O1!$tw$!0uq%6f2!#<n$M!$+o0i2}3Hj!'X<$}!#<{$O!%&O6;!$u<@!$Z++!$K-4F!#4q'3!$?c$@!'-%-q!sI47O2S@!'+U'=O!%&A0=6!{D/3!$>V3R!{D-v!s;/3S@meS@nQ@m!'iU'!#j?'4O2S@oQ1}f4!{S&!'E5%!s;'!{C'qQ9:Q@oQ@p!sA,eO2Q@f!s<$o!zv&@o!zv+!s=$!zvF4f4Q9a!zo&!xq&3O4S@rQ@q!#w;2!{23!$?xi!%#;C!+2r'gQ5d!#M+'S@sO7S@!%c/+!$?L{}f0!{N&uO2S@vQ!$?-Q:P!#vE27f2!$Sz<!{x?6!{xGGO!#]Q/w!{|,GO1!$>h7GO1Q!&nE&!{b3@l!{b/4Q27!#}I%!{6%9L!'|F$!{#%x!{#%!s;'!{#'yQ9:Q9LQ@x!sA,!{#&9LQ9L!{#&9L!{#+!s=$!{#F5f!}A&f5!#6w'!{-&4O4S@zQ@y!$Sk,!$SY7!{-P!z//!$=\t@vQ!$=4\8O2Q?5!#6p$!$O]%8f2!$OY&!z#P@l!z#GHO!#Rt1!$[&/!$/I4!#}[1!z%-!yh%!wt5!v8,!%,7Z<i!#t+/!%+v\<!%Z>$!w]5f0!$?N-!$?q+!$@:&O3!w@;!vt0!}^5!v`6!s?4=O3eQ;L!%+i,@k!s3-=4!%,'-!#D`$!-[u$e!$q`,1O3f3!#R/4!++]%!$3?==BO1S@!$$Z$!#F[5Q1=!#FU1|!vn,@QQ@S!#FU+!xY$!#FU11=!#FU7~!#F>%!%\B+rO3SA0!t&+f0!#Hn%!0::%012ESA!%d[,1!%Y]4r!%[u8!sC&!%`x,QA1!$4E+r!#Q;$A2!#5z-sQ1=Q!%Ur2!%U`4!$CuD4E!/WYDO!sI/O4SA3!#4pB!#jAD!&#-<!#zb96!0RB/!#z_m!+<[%!$`Z+SA4!t6+!$kl$!#7&YJSA5!wX35>!#wH+A6Q!&[A$!$kt-2!#wj-A7Q<x!sA&4!#xm0!s+>!#7z<JSA8!$6L$v!#LJ$A9Q!%KN$!%KI'7!%KE'!$Mh=!#7o/A2O3Q!,:n56Q!%Jz8t!$<V$A:!{S&!$|['!#>T11O!'V?$2SA!#O`/tQ21!%>#5!#sO;!#s6-@6O!,#P:5[f2Q4E!{_15!-S1N!#rwE!/DaC!z:-!sj;g!|jZ!#G-B!-I#$!%W{+A<!%W{[!%Hua4I!}I2!%W{,!%Ht$!$'<e!#AR6!}H'Q?cO2SA=Q?3!}7$;f9Q1<f7!|C&>O2!#vR+9!#vR5!sA&6!%I8<!}uX!#Bq0!%Ve+RO2Q>!s0%p!%I-+wf8!%I+'p!%kt&O!$AG=!~41!#Rx<!%'I1!$#~%>3!~&+E!~&-!%H`;!%~UZ<B!y30!xpG!xO'!u8,f!,Nb,Q<jO2f0!#BV0!%~k'!%H-0!%~k7!v74D!v716!#5;0eQA:!%Gn0sfs!$'%$s!#oD,A0f1frO1O6Q@Zg01TV!#_N0fr!&&Q&8!#UK1sO2SA?Q1}fs!#MJ$A@!#MJ$!s;'@bO2SAA!+W:$A?QA@!s+$AQ@f!s/$?!#MC%A!-G%$!#M4?s!%o7&!u:$3lQ@b!#],r!#\u$1EQ@h!+VD'p!&2b8!yk3!#@9f!#7[q!%+p<@s!&?l\!u|0A6QA=Q!#>{$@q!#3qRf0Q;zp!&2S'fuf6fv!&2C&8!{g/!+x'+2Q3m!,/A'f1ftO3O!#G36!%7\+2!%7\8!%AJ$!#fs+!$Tt,!%2v%Q!#^%$!#\,4QA5QA8f0Q?dQ>sp!#XY+zf;!$Ov+!#QZF!$Ul-3fvO2SAB!#WH/fw!#P];!#Sx6!$3_ON!ybC!%tCD!%q~<!%%GF!%pf,4O!#<Wy!#MZ%f1O3SAC!$3p+8VQ1;Q=f!$4:/!%lx/!$3tc?kQ!%$E/{f8f6f<f|!#Wl&;!y8F!#;m+B!#;mC!%3l2!$V++!&Qx$!#^N4;N!z+/5Q21Q!%1A$!#f^36O2SAD!#jF$!#89$E!#89%DQ@jO2SAFQ9:QADQAEQ!sO'!#^V&ADQAD!#89&D!#^V'!s=$!#^VE6f6!#8H%6!#^V25O4SAGQAF!|%&XO1Q?:!-MqJ6rQ@4!$Pa&AH!sE&!s/>!-x<-!%l,+AI!sN'!s/8!&#A8!%4%<!s7&|!%l@/6!&#KI!%y^<@s!$o#y!-vM$!/tRL!$bnD!$bL<!%{FF!$z|O!tPQ58Q!#Ks~!#KsF!w/-!#Ks;O!%|rhB!$O{@;f6Q@u!#6='1!%7x/!+S&'Q!#L3$!#L6$;f=Q=gO2Q!%|5,<!#LC:8!#LCW!#7LN!%|<%!s+$V!#L[3WO2Q5AQ!%/9&Wp!%/>+9f2f7f=f}!%/D%p!%oA&TO@!#7{N;N!#7{C!%9G3!#7|$I!#hM<|Q>{Q!#5k4!#5Y&!#L|Za!#hJS!y?'!uJ$<k!#hA3!#Li'L!#Li'L!#Li7!#h14!$jI1!v<3H!#h%7<o!#L|04fw!%ml0!s?$4V!&Q@$Ef2O3f4!$=_&012|!s+$!#gw&6!s<&!$>pROfNf2O!$>p0!uO&MQ12Q@!19'$!'pP12!%h&'=Q:efz!$0{4!&JG3=!&I2%!%a-9!%c]'1!%5Z$Qfnf!-'58SAJ!#k~%_Q!%hF'!}S%!%hG%!$;5$A!-i{%!#RX%!%e$$bQ8d!$<w0!%dK&SALO!%e]0!u2,!#qR+!&K&+Q2!&LT$O1SAM!t_&o!sE1!&LR%AN!#n$+!sG2!&LS$AO!tv,!&LP/Q2!&LQ;!se$1!se%PO!%[801!vv1!u?'d!wK&|!wK4!vp0f0Q!vY+!v2-=@Q!&Li-=BQ=GQ=KQ!$9D4Pp+01O!#Fb$QQ!$9D,@^!%_S8nft!sT%R!%_S4!zI->`!x|8SQ!$8K3C!zN6!v+1f5!sT,D!zS5!zE';yfu!zE<T!zE/2!$;x8DO1Q!y5,!s8+N!#t&0!s:$!xs$SAUQ!#YI5!xy%tO2SAV!#3b0!sa$PO2SAW!xr5!vz%!{u&X!{u/!sa$!{x%!,T3$!{w+=n!$B3+=!%l:$3SAYO2O2i2~2S!#:D$~!s+$!$<;3PQ=QQ=R!y'0!xr%@^Q!xM<AS!#lR$!&$T>!s%;!#rID6u!#rI2!sC%!%6l%6!%6l%;O2!%7:/?R!$qI'?P!,jZ0!#FvD!$k8E2]!$VX%3c!$VP$3!%4w/!#GBw!0zK'D!x_$2dQ?T!#GOK!t%@9|Q!0]S8!v#E:D!v#,!'-l-!$nW%AQ<3O3Q@:!$nE%!vH'!$Z;-4I!%7S$59!$Z8~!$n\$zi305__x11pB013!#Eb7!s%2!$P;-f4O2!%76$!#EI'!/3&-Q74!$NN,!&Ch$AZ!#3m+!s%%<HQ<CO2Q<7!-ot&!#;,'8Q1!/5K'!#E\]!$n94zpB1130f0Q!&5>0!#3=%>!-Ba,>0!$[<+GQ!&12%!#=8%!$&J+!$&m+!$5q+!#>='ufx!#6v9fm!&6P&>!#Bx3!$[f-=Q!#7G0AUQ!#5Y;!#i%$1SA[O2Q!#5B$!,1/$!26n$!$',:=SQ=TQ=UQ!#5E41=!#5E?!$%z,!#XJ%AV!#XJ,Q21fuQ!$HH$!#5e$TO!$Cv0TO1O2SA\!#L{/!#5b2!0=y[!$#r95O6Q5e!#RQE!#Ph`=y!#u]3!~$TJSA]!#P70;f3!0<|+!wN$21!$#\/!|6FJSA^!#NW%=fxO2!wP$!#NB$!#sx%L!#I5%!#snDV!$kP:!y2%F!{u00fw!{u:!{I/!#>w-!$HJ2!#>l$F!#>l%O!s}$=ifv!#>[%_!|$3F!#GU&;!|$%`!#>_+!%3E,=i!#>_&aO!$lx,!zw2!ze2!s%8!%/Q,!%LTD!%&O\!,VDM!#=ZQ4J!#=Z'4!#=ZI!t0Ga!#;c,c!t0'!%O%K!%/F\!%Na'Q!%/$F!%O'D!%NVP5\!#>R8<SQ;rO3!v%&!#>G454!%--$!/LX,!#\to!#>M5!#3u$!{GE!#\4&!$4</!#>Z%!+?u%!0_I$!0rk'6f!+EA%!%-A$!-#\+Q1=f;O2!%-B,=!#]N/Q1<f<!/JI%!~v%f6!sd%!#30,<7!#>m%!#~N&!#>t&!#?1'!/Jl2!%-[~!#?H'!%pP&x!${]+>uO1!$6Z$T!#?X/uQ>x!#?K$H!#>r&!#?K$!#Yl,!#6@&?8!&}~$!#6@5!#ZZ+f8fMfnfy!$Ow$L!%,|@!#x#,!t3'=ifv!#7MH!&Np2!#7:+;yfu!#7:%b!#7:2EQ!#7,,;yQ>fO3SAcO!$t?%Q21fu!&Jw3!#@Q?!&K'>f3f2O!$t[0!$m4$!tm$fMQ!1o'%!uu%;!,1z6!tY+~Q>=fj!sX$SAd!s[+!$pq%0!s[0g01V=Q@DQ!$o@04O6Q><g01WaQ>;Q!$qK/!~_$m!$rX$!1ol/5O6Q3TQ>BQ>M!#Zt%!$oZ'3N!$nu-!#[9/6!#<<+!&I,%!#[%,z!#To1!s7%!#Za1zO!#Tf,k!#Za/z!x^+!#ZQ8!-a_$!&@W%;OflQ!$sY'!t~-@HQ!$pV-@JQ@PQ@TQ@X!sk/!#Xi+!#W=0B!#W=3B!#W=5B!#W=,eQ!#?D-B!uU/rO2SAfO!$Ho3!u[9KQ=N!$I+$3SAg!{G1B!#W8%4!#W80N!#?W,N!#^1$hO3SAi!#4C%!$lD7@[Q@\Q@]!'ZlK!s%+!%,q3!%eL`!#:g%dQ2c!#=TQ!#<Dl!tR+?X!tR%!%cXy!s+$!#;_%!w+B!zd'f3!#;9%!%c@+!z{$?[O2Q!%bzw!'=31Ac!#6Z%b!{]&EO!'[y8g!+/f>!}'/AeQ!{@5!#Pj$!zq$!#Pj$!#Pd:@{Q@|Q@}Q@~!#P&&f!#P&1s!$Qz5QA]Q!#Kd,v!#Kd$!$Kf'!u1$J!#KdK!%866!uU'!$Kh$AWO2!#SX%!u],D!#:@$!#SI$!uJ$d!$SuE!s%2!#J%-!%7|D!%Q#`!}S,aO!/m#m!s}+!%M'&!#J2K!#I$9?t!,PM0!v+;!%:`k!v7,!#HG$T!#LO,!%O/~!%O/0!y?By!#3L+2!0~R'!s7&4!#_L&;Q?zf<O2Q?{Q!%NO%!{0-<7Q;v!-IM&Q!%NA~!%NA&f0QA9Q=jfv!}W,QAap+01FQA_!#TX,!#Tx'f7fJfh!$V`+@!#4/A16Q<z!#<{+C!#E8/>\!,,7%!}q1C!#E3->\Q>]!%:I+Q21!&i%5!#yaf@FfL!#Dw&>=QAd!#C7%EQ>L!$A>+!#Bu;1NQ83O1SAj!#B}/!#@%$1=!#w$'kO!#C50!sG,!#w$%l!sG%!%-&6>!%4'%O!z5%3Q1!'H90`!#xe'!&fY8;RO!&nW%012EQ8!s_$!sb%!%4Y@JQ>!/=|&!t=+f1f0!&^R$!&Zk?QQ>!,?h$O!&oz+tSAm!u8+Q4Vfof~f0!#}c&!+d91~!%3n/!s5%!+`'-~O!+iQ4!'h=+0!'hW5!+iQ6!th&2SAnQ!#y>4Mp+01L!%j[$!#FH;A!%/A3A!%/A5A!%/A'!#yx8C!,>Z$!$iG3A!'0\%!tO,!%783@O1Q!z=,!s8+k!tO1!s:$!y{=@K!&aM%O!t91!t0+!yr:@N!xO-!#G'00!yw6;F!+fI$|O1Q!+kz-SAp!y0,;HQ;!'CO+Aq!w`6!z]$K!#}J$r!v/'!v22!w[1@!w[6@!w[-!uy%!sx%s!wM5t!%'[0!1to$!}A%o!s;/3SAueSAvQAu!#?X%NO!#jW0N!#jW$wQ1!#9N<!$AT1!/i%+wO!/i%-Ax!$AM&x!%X_/Ay!#z+74E!%k|2!s>&~f5Q?PO4f3Q!%kt%A!+`xacQ2d!%jd,A{!#>TB!#e#WT!%hP2A|!#?dj!#?[%G!#MJ%!-Mn,!%SC~!%SCB!z-$3f4O3SA}!%SI&!~}'<J!#?U$6f3f7!{$0!#>taf0p,1LQ=NO1SA~!$vV$N!#^G%!&y2-=NQAhQ1=O4SB0O2SB1!#Ss'1=O3SB2!#U,,!#UK+!#Ug'f`!$yk$F!%S?8!u^'!#8t2!#<i,~!#5O1!s7%!#5L%KQ>Z!'Pw&B!%SJ&!+qd%!&{I/ZQ>[!u=&4O2SB5O2!-%>&!#?X/!w\%!#564Q1=!#530B6!x++Q;HQ;!'P;+B7Q!#wa/!#4z$=Q!#415B8Q!#3]2!#3K7!~[-!'jaD4M!|?C!'jal:D!|V-ZQ2a!|VnSB9!v%7C!'jo&!v|%Z!v|%!2{P$!|+YSB:f0Q!{l2B1QB2!z|,9!z|@=Q!z;+=Q!yr<!'fr1NfMf!%+[&dQ>Cf0Q!%G+2GO1O2SB!'&3%fk!s>/3SB!%X/&J!#:,1J!s]%=!$464!$35$!yX+!'R5WZ!$Fc0!sj]=!-8bI!sS%!'R`&!'QJ$jQ!3'c&nQ2oO4SB>!y|5Q4oQ3W!'L+'!#I2%3!s4-!'L-%f0!xM5O2!#JT%GQ>K!#JTH1OQ25!$B^&B?O!#J\42!+~i&SB@O!#J\625!#J\&BA!#C_41!#J\,25!#J\?o!#J\<o!#J\;AmQAnQ!#EvI!uW,!s8+@!#Bj4!u=>@Kfp!u=+!t9-!sv+!u4:!#Ev?ApQAqQAt!#6WH1!#6`5!#A^D!#A1D!#@CsX!#@C2a!#@C~!#@CB!#@75[!#@7&4!#@7rQ!#@-5oQ!#?t$B!#li+5O3SBC!#?tA\!#?tW!~%-~!{M2!s7%A!#?t/!tY%D!#8_%o!#?t'oQ!#?b$E!#?b:B6QB7Q!#>S8B9Q!#:E7BQBC!uM,!#:ECD!#:E+E!#:EWFf0Q25QB;Q!#9u/!#9cy=]!#9cd!sj%!#9cI!sS&!#9c2!#9T:!vz%2!-JY&!s7-!#9_,!#7z$!#9_DIQ>J!#9_L!'sR&SBF!#9_6!'sS&SBG!#9_8!'sT&SBH!#9_A7!#9_?q!#9_<q!#9_iF!#9_3G!#9_5H!#9_A7!#9_3q!#9_?q!#9_~!#9_~!#9__b!#9_14J!#9_~!#9_Ud!+<<$1!#9Y~!xm%!#9Y$I!#9Y+7O3SBJ!#9YAX!#9YXF!#9Y0G!#9Y2H!#9Y0!tY$K!#7s%q!#9Y'q!#9Y%L!#9YnIQBJ!uM,!#9YCK!#9Y+L!#9YWHf0Q27!#9Y~!#9Y/_!#9Ye_!#9YN_!#9YV7!#9Y27!#9Y/7!#9YD1!'MA&@@Q3ef2!%TC$<Q1=Q@?O2fR!/:`$!s7$>OO2!#QA0J!#dL,n!s;/3SBMeQBM!wp&MO!#QB0!+,^%!s%4!+QAq2_!#XCo5`!#yxf!um63rQ3r!+PG/7]!#xl?!#4~C!#`X&CO1!%~+$M!#4r%!#n@%5O3!%~G,5O3f3f4!%z]$E!'1N6!s+$!&1e$HQ>:fkf!+?#,O!3/>,!sI$xi312NNpB2131i322G4pB0132i332G3!s2$3!3EN,00001012!#<\%!s|$Hi342G2!sR$4!sRE52G!$]|$5!sR?2!sR$62F!t^%6i372F!t^%7!t2E82F!t^%8!sRE92F!t^%9!t^C!s+$uQ7ff0Q1q!/_@$ef0Q1o!s2%df0Q1k!%De'vQ7LQ!&4~%bQ:a!&7Z%6fhf\fM!}U,fh!}R-M!s8+3SBNeQBNQ2!/|&%!}L&!,|R%!-`b&k!$1C$_f[fc!&4e6fP!$wm$!x~$7CQ8|f[Q!0_=%!0Zm$7U!ss+j!ss%^fZfb!-aW<M!0e&$6_O3Q@>!0e7-Q6^O4O6fi!#~T+i3:2I5!w#$!|}%]!wYC!s+$^!sLH_!sL+1!sL>`!sLHa!sL'1!sL?b!sr=i3;1a!|X$;i3<3Hp'!s3$<i3=2RA!s2$!vk%Ni3>2Rv!s8$>i3?4Hend!v@$?i3@4Hrun!s4$@!z{EA3Hnr!sS$A!sSEB2H!sR%B!v{HK!ua7!3X9$!u=$ri3C2GO!sx$Cf0O1i3D1s!3QU$3D!$'n&\!s'$!ub$DQ1{ei3E2Rp!s[$Ei3F2H!s2%Fi3G2H!un%!38g-!#KA$!%hh$!3[X%!yr%0125o").
Qed.

End Scan.

Theorem scan_facts : forall (L : Z -> Z) (mc : Z),
  0 <= mc -> (forall i, 0 <= i <= mc -> 0 <= L i <= 15) -> 15 < L (mc + 1) ->
  let cnt j := zsum (fun i => zind (L i =? j)) 0 (Z.to_nat (mc + 1)) in
  let nz := zsum (fun i => zind (negb (L i =? 0))) 0 (Z.to_nat (mc + 1)) in
  let runs := zruns L 0 (Z.to_nat (mc + 1)) in
  (forall j, 1 <= j <= 15 -> TDcnt L mc j <= cnt j)
  /\ zsum (TDcnt L mc) 1 15 + 3 * TDcnt L mc REP_3_6 <= nz
  /\ 4 * TDcnt L mc REP_3_6 <= nz
  /\ TDcnt L mc 0 = lsum e0 runs
  /\ TDcnt L mc REPZ_3_10 = lsum e17 runs
  /\ TDcnt L mc REPZ_11_138 = lsum e18 runs
  /\ (forall x, 0 <= TDcnt L mc x).
Proof.
  intros L mc Hmc HL HG. cbv zeta.
  assert (E : forall x, TDcnt L mc x = TCs L mc 0 (-1) x) by (intros x; rewrite (TDcnt_TC L mc Hmc HL x); reflexivity).
  pose proof (HL 0 ltac:(lia)).
  destruct (scan_from L mc HL HG (Z.to_nat (mc + 1)) 0 (-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
  rewrite !zruns_lsum.
  split; [intros j Hj; rewrite E; apply A1; exact Hj|].
  split; [rewrite (zsum_ext (TDcnt L mc) (fun j => TCs L mc 0 (-1) j)) by (intros; apply E); rewrite E; exact A2|].
  split; [rewrite E; exact A3|]. split; [rewrite E; exact A4|]. split; [rewrite E; exact A5|]. split; [rewrite E; exact A6|].
  intros x. rewrite E. apply A7.
Qed.

Corollary scan_total : forall (L : Z -> Z) (mc : Z),
  0 <= mc -> (forall i, 0 <= i <= mc -> 0 <= L i <= 15) -> 15 < L (mc + 1) ->
  zsum (TDcnt L mc) 0 19 <= mc + 1.
Proof.
  intros L mc Hmc HL HG.
  destruct (scan_facts L mc Hmc HL HG) as (_ & A2 & _ & A4 & A5 & A6 & A7).
  pose proof (A7 REP_3_6) as P16.
  assert (Z3 : TDcnt L mc 0 + TDcnt L mc REPZ_3_10 + TDcnt L mc REPZ_11_138 <= zsum (fun j => zind (L j =? 0)) 0 (Z.to_nat (mc + 1))).
  { rewrite A4, A5, A6, <- zruns_sum, <- !lsum_add. apply lsum_le. intros r Hr.
    pose proof (zruns_pos L 0 _ r Hr). pose proof (e_facts r ltac:(lia)). lia. }
  assert (TOT : zsum (fun j => zind (L j =? 0)) 0 (Z.to_nat (mc + 1)) + zsum (fun i => zind (negb (L i =? 0))) 0 (Z.to_nat (mc + 1)) = mc + 1).
  { rewrite <- zsum_add. rewrite (zsum_ext _ (fun _ => 1)) by (intros; destruct (L i =? 0); reflexivity). rewrite zsum_const1. lia. }
  change 19%nat with (S (15 + 3))%nat. rewrite zsum_shift, zsum_split.
  change (0 + 1 + Z.of_nat 15) with 16. change (0 + 1) with 1.
  change (zsum (TDcnt L mc) 16 3) with (0 + TDcnt L mc (16 + 0) + TDcnt L mc (16 + 1) + TDcnt L mc (16 + 2)).
  change (16 + 0) with REP_3_6. change (16 + 1) with REPZ_3_10. change (16 + 2) with REPZ_11_138. lia.
Qed.
