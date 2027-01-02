(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ZIface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 534 lines of code are new or changed and 204 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import FMapPositive.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZIface () := KReplay.lz_vm "##T~I47Corelib4Init9Datatypes4list00C!sF;8list_indC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only5zspec6zmodel6ZIface4parr!tp,7Numbers7BinNums1Z00!u625Logic2eq00!tf~7arr_get!t1~!t1$upd!wf=bool!wf>4andbC56Stdlib6ZArith6BinInt1Z3le!sC?t!sC>ad!xa~e7zlength!vy~!vy$inb!vY,5Lists7ListDef3nth!uu<6to_nat!v==subC!zR78eq_ind_rK!{6?1K!}FA1!tG<8leb_spec!yH<8BoolSpec00!sl<2le!sB>!{W~!{W%lenK!{WA!uw?t!uw'!sH&9micromega:ZM!s1';!s]%!u3$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKin!#3K=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!|3=8positive!sKI3!tfD3Op205!tbE3!sIE!}t>!w/$!sF=6option!yk8!t}63!wXF3!y'<8B!sJ&!sH6!|8-CZ!sT$Checker_soundK!#<]:1!srA=!sr0C!|&<4fi!t34!~a32!#44};!#9u%_nil!#7O?2!#5a~arr_set!#8ZA2!#9{<eq!#=W34Znat5Nat2Z9is_nonneg!#>|;6!#<t%!#;M;of!#;M?8eq!#:+A7reflec!#4+8!#7V:!|,E5Psatz06!sOK4!~4>3Pol!}j/!xu63!t6K2!x;<3nat!sEC1!vBN1!#3IH1!#6<F1!#@Y73not!}y6;ZifyClasses;rew_iff_revI!uQ@!#?r<3max!t5B5mkrel!ts87iff_sym!{n>7inj_iff!t3Eapp!sn>8inj_succ!so68ZifyInst@!|@%_!#Dn$_eq!|J=max!|J7!#6k%or!#Ld93and!#?@G6!sJF!#;WE4!smF7!tx85False!#L'3!sC%6!#GO$!#83~!#N}%_s!#O%~!t5%len!t5~face<!#:Q&cons".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Definition two31 : Z := 2147483648.
Definition two32 : Z := 4294967296.
Definition two63 : Z := 9223372036854775808.
Definition two64 : Z := 18446744073709551616.

Definition wrap8  (z : Z) : Z := Z.land z 255.
Definition wrap16 (z : Z) : Z := Z.land z 65535.
Definition wrap32 (z : Z) : Z := Z.land z 4294967295.
Definition wrap64 (z : Z) : Z := Z.land z 18446744073709551615.

Lemma wrap8_mod  : forall z, wrap8 z = z mod 2^8.
Proof. intro z. unfold wrap8. rewrite <- Z.land_ones by lia. reflexivity. Qed.
Lemma wrap16_mod : forall z, wrap16 z = z mod 2^16.
Proof. intro z. unfold wrap16. rewrite <- Z.land_ones by lia. reflexivity. Qed.
Lemma wrap32_mod : forall z, wrap32 z = z mod 2^32.
Proof. intro z. unfold wrap32. rewrite <- Z.land_ones by lia. reflexivity. Qed.
Lemma wrap64_mod : forall z, wrap64 z = z mod 2^64.
Proof. intro z. unfold wrap64. rewrite <- Z.land_ones by lia. reflexivity. Qed.

Lemma wrap32_range : forall z, 0 <= wrap32 z < 2^32.
Proof. intro z. rewrite wrap32_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma wrap64_range : forall z, 0 <= wrap64 z < 2^64.
Proof. intro z. rewrite wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma wrap8_range : forall z, 0 <= wrap8 z < 2^8.
Proof. intro z. rewrite wrap8_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma wrap16_range : forall z, 0 <= wrap16 z < 2^16.
Proof. intro z. rewrite wrap16_mod. apply Z.mod_pos_bound. lia. Qed.

Lemma wrap32_id : forall z, 0 <= z < 2^32 -> wrap32 z = z.
Proof. intros z H. rewrite wrap32_mod. apply Z.mod_small. exact H. Qed.
Lemma wrap64_id : forall z, 0 <= z < 2^64 -> wrap64 z = z.
Proof. intros z H. rewrite wrap64_mod. apply Z.mod_small. exact H. Qed.
Lemma wrap8_id : forall z, 0 <= z < 2^8 -> wrap8 z = z.
Proof. intros z H. rewrite wrap8_mod. apply Z.mod_small. exact H. Qed.
Lemma wrap16_id : forall z, 0 <= z < 2^16 -> wrap16 z = z.
Proof. intros z H. rewrite wrap16_mod. apply Z.mod_small. exact H. Qed.

Definition swrap32 (z : Z) : Z := wrap32 (z + two31) - two31.
Definition swrap64 (z : Z) : Z := wrap64 (z + two63) - two63.

Lemma swrap32_range : forall z, - 2^31 <= swrap32 z < 2^31.
Proof. intro z. unfold swrap32, two31. pose proof (wrap32_range (z + 2147483648)). lia. Qed.
Lemma swrap32_id : forall z, - 2^31 <= z < 2^31 -> swrap32 z = z.
Proof. intros z H. unfold swrap32, two31. rewrite wrap32_id; lia. Qed.

Definition u64_of_s (z : Z) : Z := wrap64 z.

Definition shl32 (x n : Z) : Z := wrap32 (Z.shiftl x n).
Definition shl64 (x n : Z) : Z := wrap64 (Z.shiftl x n).
Definition not64 (x : Z) : Z := wrap64 (Z.lnot x).
Definition nz (z : Z) : bool := negb (z =? 0).

Definition mul32 (a b : Z) : Z := wrap32 (a * b).
Definition add64 (a b : Z) : Z := wrap64 (a + b).
Definition sub64 (a b : Z) : Z := wrap64 (a - b).
Definition mul64 (a b : Z) : Z := wrap64 (a * b).
Definition znth {A} (d : A) (l : list A) (i : Z) : A :=
  if i <? 0 then d else nth (Z.to_nat i) l d.
Definition zlength {A} (l : list A) : Z := Z.of_nat (length l).
Definition zfirstn {A} (n : Z) (l : list A) : list A := firstn (Z.to_nat n) l.
Definition zskipn {A} (n : Z) (l : list A) : list A := skipn (Z.to_nat n) l.
Definition zrepeat {A} (v : A) (n : Z) : list A := repeat v (Z.to_nat n).

Lemma zlength_app : forall {A} (a b : list A), zlength (a ++ b) = zlength a + zlength b.
Proof. intros A a b. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_nil : forall {A}, zlength (@nil A) = 0.
Proof. reflexivity. Qed.
Lemma zlength_cons : forall {A} (x : A) l, zlength (x :: l) = 1 + zlength l.
Proof. intros A x l. unfold zlength. cbn [length]. lia. Qed.
Lemma zlength_nonneg : forall {A} (l : list A), 0 <= zlength l.
Proof. intros A l. unfold zlength. lia. Qed.


Definition zbyte (b : byte) : Z := bv_unsigned b.
Definition zbytes (l : list byte) : list Z := map zbyte l.

Lemma zbytes_length : forall l, length (zbytes l) = length l.
Proof. intro l. apply length_map. Qed.




Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && zlist_eqb a' b'
  | _, _ => false
  end.



Definition parr (A : Type) : Type := (Z * (Z -> A) * PositiveMap.t A)%type.
Definition arr : Type := parr Z.

Definition arr_key (i : Z) : positive := Z.to_pos (i + 1).

Definition arr_init {A : Type} (n : Z) (f : Z -> A) : parr A := (n, f, PositiveMap.empty A).
Definition arr_len {A : Type} (a : parr A) : Z := fst (fst a).
Definition arr_dflt {A : Type} (a : parr A) : Z -> A := snd (fst a).
Definition arr_get {A : Type} (a : parr A) (i : Z) : A :=
  match a with (n, d, m) =>
    if (0 <=? i) && (i <? n) then
      match PositiveMap.find (arr_key i) m with Some v => v | None => d i end
    else d i
  end.
Definition arr_set {A : Type} (a : parr A) (i : Z) (v : A) : parr A :=
  match a with (n, d, m) =>
    if (0 <=? i) && (i <? n) then (n, d, PositiveMap.add (arr_key i) v m) else a
  end.

Definition arr_make {A : Type} (n : Z) (v : A) : parr A := arr_init n (fun _ => v).
Definition arr_inb {A : Type} (a : parr A) (i : Z) : bool := (0 <=? i) && (i <? arr_len a).

Lemma arr_key_inj : forall i j, 0 <= i -> 0 <= j -> arr_key i = arr_key j -> i = j.
Proof. intros i j Hi Hj H. unfold arr_key in H. apply (f_equal Z.pos) in H. rewrite !Z2Pos.id in H by lia. lia. Qed.

Lemma arr_len_init : forall {A} n (f : Z -> A), arr_len (arr_init n f) = n.
Proof. reflexivity. Qed.
Lemma arr_dflt_init : forall {A} n (f : Z -> A), arr_dflt (arr_init n f) = f.
Proof. reflexivity. Qed.
Lemma arr_get_init : forall {A} n (f : Z -> A) i, arr_get (arr_init n f) i = f i.
Proof. intros A n f i. cbn. rewrite PositiveMap.gempty. destruct (_ && _); reflexivity. Qed.
Lemma arr_len_make : forall {A} n (v : A), arr_len (arr_make n v) = n.
Proof. reflexivity. Qed.
Lemma arr_get_make : forall {A} n (v : A) i, arr_get (arr_make n v) i = v.
Proof. intros. unfold arr_make. apply arr_get_init. Qed.
Lemma arr_len_set : forall {A} (a : parr A) i v, arr_len (arr_set a i v) = arr_len a.
Proof. intros A [[n d] m] i v. cbn. destruct (_ && _); reflexivity. Qed.
Lemma arr_dflt_set : forall {A} (a : parr A) i v, arr_dflt (arr_set a i v) = arr_dflt a.
Proof. intros A [[n d] m] i v. cbn. destruct (_ && _); reflexivity. Qed.

Lemma arr_inb_spec : forall {A} (a : parr A) i,
  arr_inb a i = true <-> 0 <= i < arr_len a.
Proof. intros A a i. unfold arr_inb. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

Lemma arr_get_oob : forall {A} (a : parr A) i,
  ~ (0 <= i < arr_len a) -> arr_get a i = arr_dflt a i.
Proof.
  intros A [[n d] m] i H. cbn in *.
  destruct ((0 <=? i) && (i <? n)) eqn:E; [|reflexivity].
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in E. lia.
Qed.

Lemma arr_set_oob : forall {A} (a : parr A) i v,
  ~ (0 <= i < arr_len a) -> arr_set a i v = a.
Proof.
  intros A [[n d] m] i v H. cbn in *.
  destruct ((0 <=? i) && (i <? n)) eqn:E; [|reflexivity].
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in E. lia.
Qed.

Lemma arr_get_set_same : forall {A} (a : parr A) i v,
  0 <= i < arr_len a -> arr_get (arr_set a i v) i = v.
Proof.
  intros A [[n d] m] i v H. cbn in *.
  destruct ((0 <=? i) && (i <? n)) eqn:E.
  - cbn. rewrite E. rewrite PositiveMap.gss. reflexivity.
  - rewrite Bool.andb_false_iff, Z.leb_gt, Z.ltb_ge in E. lia.
Qed.

Lemma arr_get_set_other : forall {A} (a : parr A) i j v,
  i <> j -> arr_get (arr_set a i v) j = arr_get a j.
Proof.
  intros A [[n d] m] i j v Hij. cbn.
  destruct ((0 <=? i) && (i <? n)) eqn:Ei; [|reflexivity].
  cbn. destruct ((0 <=? j) && (j <? n)) eqn:Ej; [|reflexivity].
  rewrite PositiveMap.gso; [reflexivity|].
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in Ei, Ej.
  intro E. apply Hij. symmetry. apply arr_key_inj; [lia|lia|exact E].
Qed.

Lemma arr_get_set : forall {A} (a : parr A) i j v,
  arr_get (arr_set a i v) j =
  if (i =? j) && arr_inb a i then v else arr_get a j.
Proof.
  intros A a i j v. destruct (Z.eqb_spec i j) as [<-|Hij]; cbn [andb].
  - destruct (arr_inb a i) eqn:E.
    + apply arr_get_set_same. apply arr_inb_spec. exact E.
    + rewrite arr_set_oob; [reflexivity|]. rewrite <- arr_inb_spec, E. discriminate.
  - apply arr_get_set_other. exact Hij.
Qed.


Fixpoint arr_fill_nat {A} (a : parr A) (ofs : Z) (n : nat) (v : A) : parr A :=
  match n with
  | O => a
  | S k => arr_fill_nat (arr_set a ofs v) (ofs + 1) k v
  end.
Definition arr_fill {A} (a : parr A) (ofs n : Z) (v : A) : parr A :=
  arr_fill_nat a ofs (Z.to_nat n) v.

Fixpoint arr_upd {A} (a : parr A) (ofs : Z) (l : list A) : parr A :=
  match l with
  | [] => a
  | x :: r => arr_upd (arr_set a ofs x) (ofs + 1) r
  end.

Fixpoint arr_slice_nat {A} (a : parr A) (ofs : Z) (n : nat) : list A :=
  match n with
  | O => []
  | S k => arr_get a ofs :: arr_slice_nat a (ofs + 1) k
  end.
Definition arr_slice {A} (a : parr A) (ofs n : Z) : list A :=
  arr_slice_nat a ofs (Z.to_nat n).

Definition arr_to_list {A} (a : parr A) : list A := arr_slice a 0 (arr_len a).
Definition parr_of_list {A} (d : A) (l : list A) : parr A :=
  arr_upd (arr_make (zlength l) d) 0 l.
Definition arr_of_list (l : list Z) : arr := parr_of_list 0 l.

Fixpoint arr_blit_nat {A} (dst : parr A) (dofs : Z) (src : parr A) (sofs : Z) (n : nat) : parr A :=
  match n with
  | O => dst
  | S k => arr_blit_nat (arr_set dst dofs (arr_get src sofs)) (dofs + 1) src (sofs + 1) k
  end.
Definition arr_blit {A} (dst : parr A) (dofs : Z) (src : parr A) (sofs n : Z) : parr A :=
  arr_blit_nat dst dofs src sofs (Z.to_nat n).

Lemma arr_len_fill_nat : forall {A} n (a : parr A) ofs v,
  arr_len (arr_fill_nat a ofs n v) = arr_len a.
Proof. induction n as [|n IH]; intros; cbn -[arr_len arr_set]; [reflexivity|]. rewrite IH. apply arr_len_set. Qed.
Lemma arr_len_fill : forall {A} (a : parr A) ofs n v,
  arr_len (arr_fill a ofs n v) = arr_len a.
Proof. intros. apply arr_len_fill_nat. Qed.
Lemma arr_len_upd : forall {A} l (a : parr A) ofs,
  arr_len (arr_upd a ofs l) = arr_len a.
Proof. induction l as [|x l IH]; intros; cbn -[arr_len arr_set]; [reflexivity|]. rewrite IH. apply arr_len_set. Qed.
Lemma arr_len_blit_nat : forall {A} n (dst : parr A) dofs src sofs,
  arr_len (arr_blit_nat dst dofs src sofs n) = arr_len dst.
Proof. induction n as [|n IH]; intros; cbn -[arr_len arr_set arr_get]; [reflexivity|]. rewrite IH. apply arr_len_set. Qed.
Lemma arr_len_blit : forall {A} (dst : parr A) dofs src sofs n,
  arr_len (arr_blit dst dofs src sofs n) = arr_len dst.
Proof. intros. apply arr_len_blit_nat. Qed.
Lemma arr_len_parr_of_list : forall {A} (d : A) l, arr_len (parr_of_list d l) = zlength l.
Proof. intros. unfold parr_of_list. rewrite arr_len_upd. reflexivity. Qed.
Lemma arr_len_of_list : forall l, arr_len (arr_of_list l) = zlength l.
Proof. intros. apply arr_len_parr_of_list. Qed.

Lemma arr_slice_nat_length : forall {A} n (a : parr A) ofs, length (arr_slice_nat a ofs n) = n.
Proof. induction n as [|n IH]; intros; cbn -[arr_get]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma arr_slice_length : forall {A} (a : parr A) ofs n,
  zlength (arr_slice a ofs n) = Z.max 0 n.
Proof. intros. unfold zlength, arr_slice. rewrite arr_slice_nat_length. lia. Qed.

Lemma arr_slice_nat_nth : forall {A} n (a : parr A) ofs k (d : A),
  (k < n)%nat -> nth k (arr_slice_nat a ofs n) d = arr_get a (ofs + Z.of_nat k).
Proof.
  induction n as [|n IH]; intros a ofs k d Hk; [lia|].
  cbn [arr_slice_nat]. destruct k as [|k].
  - cbn [nth]. rewrite Z.add_0_r. reflexivity.
  - cbn [nth]. rewrite IH by lia. f_equal. lia.
Qed.

Local Ltac bcase :=
  repeat match goal with
  | |- context [?x <=? ?y] => destruct (Z.leb_spec x y)
  | |- context [?x <? ?y] => destruct (Z.ltb_spec x y)
  | |- context [?x =? ?y] => destruct (Z.eqb_spec x y)
  end; cbn [andb]; try reflexivity; try lia.

Lemma arr_get_upd : forall {A} l (a : parr A) ofs j (d : A),
  arr_get (arr_upd a ofs l) j =
  if (ofs <=? j) && (j <? ofs + zlength l) && arr_inb a j
  then nth (Z.to_nat (j - ofs)) l d else arr_get a j.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_ZIface ()) [] "#2Tep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p200g0000S10f0O1g000Pf1Q10f1!s4$12S11f2!s2$2RS12Q12f5g0030S13f6g003JS14!s0$4mS15f6f3f2f4O4f1O3g006PS16f7g0070S17Q1!s1$NS18f2f1O2S19g007kS1:f1g008HS1;f2g008eS1<f6f4O2!s$%g00:HS1=!t2$1O3!s8$;kS1>!tN$<GS1?g00<gS1@f1f2O2O1S1Af4f0O4Q14!s^'n010!s#$20000O3i201dpB1120i211j!s1$1i223ofs!s3$2i231a!s1$3i241lpB0124Q11f1O1Q!v6%4g00=DS1BQ12g00=bS1C!sA$3f6!tL%4f2O3S1DQ16f7Q!v'$Q18f3f2O2S1EQ1:f2Q1;f3f0!uh%S1FQ!uf$!s`$O2Q1>f6Q1?Q1@f2f3!uW%Gg00>@S1Hf6O1f1O4Q1D!uY551z!u'$5g00>`S1I!wE%g00?BS1Jg00?fS1K!w['Lg00@BS1M!vg%S1NQ19O3Q1EQ16Q1JQ1Kf4f!ta$Mf3f4O2S1OQ13f9Q14f9f7f5O3S1PQ16f:!ua%f1Q1:f5Q1;f6Q1C!uX%!uy%Q1Cf5O2S1Q!sI$g00@^S1Rf9f7!xk'Q1>f9!uq&5f6O2O1Q1Hf9O1f4O4Q1P!ui3f1Q1Kf5f4O2Q1I!t0+S!u3%!s6&Q1Mf5!t[$Q1QO3S1T!t\&6O2S1U!ub+Q1Cf7O2S1VQ1Mf7!sX$S1WQ13f=Q14f=f;f9O3S1XQ16f>Q!{O'BAS1YQ1:f9Q1;f:!s^&ZO2S1[!us$!v3%9Q1Rf=f;!xd'\!uf%=!uf&9f:!uf'=O1f8O4S1]Q1X!ui8Q1Cf8O2S1^g00BaS1_f9Q!tA%`!uC$M!s6&!sR$Zf9O2Q1[O3S1aQ1:f:Q1;f;!wf&S1b!uy'Mf;Q1;f<!u9&cO2S1d!si$cf;O2S1eQ13fAQ14fAf?f=O3S1fQ16fB!{O'Y!yp%g!s3%Q1:f=Q1RfAf?O2S1hO2S1iO2S1j!us%A!us&=f>!us'AO1f<O4S1kQ1f!us7Mf<Q1;f=!ts&lO2S1mQ1_f=Q!t/%n!uB&!s6%!u5$hf=O2Q1iO3S1oQ1:f>Q1RfBf@!uw%p!uw,?Q1RfCfAO2S1qO2S1r!sg$q!u7%sQ13fEQ14fE!sK$3S1tQ16fF!uv+Q1YO2S1uQ1gO2S1vQ1>fE!u\&AfB!u\'EO1f@O4S1wQ1t!u\9@Q1RfDfBO2S1xO2S1yp-0!#45$Q1Hg00CCS1zO1Q10Q1zO1g00CoS1{!#4H$DMS1|Q12!~7%}f1g00DkS1~Q12O1O4g00EIS20!s5$g00EgS21g00FKS22!s;'G6S23g00GUS24Q24g00H5S25g00HUS26Q!sQ&Q23Q!sG$Q!sB$I9S27!tU%IdS28!s1%JGS29g00JlS2:O1O2S2;g00KQS2<g00L8S2=Q12Q!sV$Q2:O2S2>g00L[S2?!uk$CO2S2@O3!u4$M>S2AO7g00M^S2BQ24O1Q21!ta7Q!tx9Q!ts$Q!t3$N@S2CQ2;O4Q2AO7Q!sw&g00NgS2D!se7f4O6S2EO8O8g00OK!sJ,5O2S2Fg00Omf0f2g00P_S2G!y{$YO2Q13Q16g00Q9f0f2O2Q1YO3dg00Qe!u^%f1O3O4S2Hi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x2!s4$:i2;4__p!sB%;!ya-Mf1Q1;f0!~m&Q1K!#8]$f4pB1000!s++129!s+$:!s+$!sX$3fFQ14fF!zf$3Q1>fF!{R&BfCO2O1S2IQ1HfFO1fAO4O3fBfCf5f=O5i2<7__arith!u3$<!|i&!|^-uQ1uO2S2JQ!|58ei2=2H!uU%=f0O!#5o$xf@O2S2KQ2G!su$O2S2L!t&87Q1Yg00RDS2MO2S2NO2S2O!t::!t4,i2>1bn200212>!sK&1100!sX%i2?2b0!uH$?!s+$>i2@2H!w=%@!tt+lf<O2S2PQ1nQ1oQ!#40+rQ!#3k'!t|,2N!#3U$2QQ!#37;yQ!u]62N!va&R!uMDQ2K!sh:!v7%S!shD!v230!v2'!v+/!u~,!va81!sU2i2A2H0!s[$A!v[%Mf8!~h&TQ1`Q1aQ!#:^+dQ!#:@'!#:5,g!u>$MQ1iO2S2UO2Q!#9R;m!wVI!yT%2Mf1O2S2VO2S2W!w`R!si'!#8~$2XO2S2Y!wk[!ss+!{/%ZO2S2[!wvsQ!zlN!v2%\!zlU!v#%]!zl_!ut$^!zl~!zl=!zf,!{CJB1H!sZ$B!{B'4!#F/$SQ1TQ!#Eq+VQ!#E]'!#ER-!yU$[O2Q!#Dz$!#D\:^!|6I2VQ!#Bu$!|'b2X!#4[%_!xmSX!#4[%`!xm\X!#4[%a!{c~!{cBZ!ut&b!utSZ!ut&c!ut\Z!ut&d!{c~!{cGQ!#7AJ2VQ!#76g2X!#3x%e!z1U!#3x$f!z1_ZO2S2g!z1~!z1D!ut%h!z1U!ut%i!z1_!ut$j!#6n~!#6nj!#6i+!sUHQ13f5Q14f5!#\A$S2kQ16f6!#6{%19Q1:!#Gb$2!#X9,=!sU,l!#RC$5Q1AQ1Hf5O1f0O4S2mQ2k!vH4Q1<f5!sM&O2S2ng00Rd!s4$6!tX,Q15!t-$2!sP'4f1O3!te<2n!te&!tZ$!tG9!v4$!#BA$!#E|$!#Gx$!yM$0f2O1Q11f3!#^@'!t[$7Q14f7Q15f7!#aA-Q16f8!v=8<f7!#`r+Q1=!s^$1!#^,&7Q!#`P-7!#`P8!#`K$!#`F$!#`?$!#`:$Q11f4!tm+7Q1Bf8Q16f9!tW'8Q!#bK%TKS2oQ!#Q3&pf1O2!tr'Q2pQ1<f8f5O2S2q!#ZB%2rQ1=f8g00TiS2sf8!uc$6O4S2t!u4,8!#La%1Q2pO2O1f5!xU%uQ14f8Q!sQ%S2v!uG1S2wf8Q13f9f0Q!#_#+Q!#aY-Q1<f9g00VLS2xf9f7f6O3S2y!vg/9!#bP%2zO!#^~&GQ2yf1O4S2{!#`7$!sH&|!vq50!v_$B!v[$;Q!v<&Q2qO2S2}!#c_%9!tm0!vl$3Q!vg-~f2O2S30!u-'Q2~!u/$f6O2S31!vj&3!t|%Q2s!t_$3f7O4S33!#cz+!#a/&2Q2~!ve$6!u:$3!y&$9Q!sQ%S35!u;1!tj,FQ!uy$2{Q!u_:5!u_'Rf8f3O2S36!uX43!#c3,!u+$7!uL$!#f&&Q34Q!tP=!x'3!vo,!u|'O!t,$!s{&Q1Rf9!{|'S38!u39S39!u6-!{A,g00VlS3:!#fK$!zf$f!vl&!#hY$8!#45%3;!sw3<!z7&!ul/!tM$34f0!uS2!tL+3g00WIg00WnS3=!|8&3>!#R-%Cg00XNS3?Q3>O!t^$2Q1HQ!#]6-Q!#\~$1O2S3@Q!#\h%!#ZPX@Q2CQ2>!#ZK%S3A!#ZN&Q3AO8Q2FQ2HpB2126!s+$7!s+$8!u=$9!th$KQ1Cf0O!s0'!tb$B!#X7-f0Q3?Q3=f:f7!zK$1O2!sl$<i2C4cstr!s4$C!sg%!|?%3CeQ3CQ1IQ!{y%!#g|%!s3'M!{@&S3DQ30O3!|Y&4!|Y-3E!#k4$!#h_';f5!sE/F!#i_$Mf4Q3FO!zy$=Q!#J-+f1Q1:f6Q1;Q1;f7!s`/GQ1<f=f:O2S3H!zH,1U!sX&Rf=f8O2S3I!zK%JO!#hk/6Q3G!u}$:f5O4!tA+3:f7f6O!|B-7O2S3KQ1:f7Q!sr%O2f;!#j\$8f6O3S3L!yx1!|[5!#LL&18!t+'!uK%f7!|a0H!|a+!t|4!wz%Q2xf=f;f:O3!u+$!tH3!#jj';f6!vJ/M!#NB$I!#m9&3N!wU'!s6$Q1M!#oB%Q1UO3S3OQ3K!wz'^Q2T!#Fe%!#j4-!#k;&!#k>$!t:-PQ1<fAf>O2S3Q!wA%RO!#mJ+:!#j[$<O2S3S!sE%TO!#jX/:Q3P!w`$>f9O4S3U!tG+3:!ur$!wc-;O2S3VQ1:f;Q!su%O2f?!#l<$<f:O3S3W!#322X!wf5!uM+8!t/'!#mh+!wf-Q!wf,!u&3f;!wf'Af?f>O3f9O4Q!tK5Y!#oU,9O2S3Z!w]&!u@$[!w],;!w]%!#o9$Q3VO3S3\!ul&!v[$]!|c-Cf=O2S3^!#m:%CO2S3_!#FY%!#YG&!w{'>!w{&?!w{/`Q1<fEfBO2S3a!w\%bO2S3c!s^0RfEf@O2S3dO2S3eO2S3f!u~%!#l~&>Q3`!x&$Bf=O4S3g!tN+3:!v6$!xw,?Q3d!ww&C!#n=$@f>O3S3h!vR3i!ww5!uI+8!s|%S3j!uR'f?!wz0a!wz'S3kQ!t}4f?!w}'EfCfBO3!u,%lQ!tT5m!x$-!t@$nQ1I!tL'o!wP%!uY'M!t$%Q3jO3S3pQ18f@f?O2S3q!w|+fA!vj%rQ1Mf@fAO2S3sQ13fIQ16fJ!wz0B!wz&C!wz/tQ1<fIfFO2S3uO2S3vO2S3wO2S3x!sa0RfIfDO2S3yO2S3zO2S3{O2S3|Q1>fI!#iT&Q3t!x$$FfAO4S3}!tT+3:!v9$2S3~!s},CQ!st$40!x/$GQ14fI!#jQ$S41!vY242!x/5!uV&!xy%B!uR%!w}/u!w}+43Q3{!w}%IQ2IQ2xfIfGfFO3!tw$44Q!t?55!wr&fB!vv$46Q1_fBQ!v@$47!wF$M!s6&Q1KQ3vfBO2Q3wO3S48!uU%!w7%D!w7,Q1<fJfG!td'9!x7'MfD!sS&E!sS1KfH!sQ%:O2S4;Q1KQ4:!wO$4<Q13fMQ16fN!u~$!#yS,FQ1RfMfHO2S4=O2S4>O2S4?O2S4@Q1>fM!wv&FQ1;fG!t@,!x&$JfEO4S4A!t$+3:!vI$2S4B!t1,GQ!t$%C!x&$KQ14fMfHfFO3S4!$&a1S4E!s73F!u,,!u&-;fG!x-/1<fMfJ!x2,GO2S4HQ4?!x7%!u;+!vn$!}6$MfKfJO3!u7%IQ!tW5J!#y<&E!w5&F!w51Lf!#>#$4KO2S4LQ1_fF!u_&M!wo&!s6%!wO$=fFO2Q4>O3S4N!v3%1RfN!sj'O!xL,HQ1RfOfJO2S4PO2S4Q!sg$P!wi%RQ13fQQ16fRQ!#{a$Q!uR&JQ1;fK!wg2NfIO4S4S!sW&!wg$K!t&%T!vn,KQ1RfQfLO2S4UO2S4V!wp$OQ14fQfLfJO3S4!#9Q24!#:v1S4Y!t4+!t$+!tc&!wp1QfN!wp,ZO2S4[Q1g!wp%!uD+fK!wp'QfOfNO3!u@%\Q!tW5]!wp'IQ1RfPf!wW$^O2S4_Q1_fKQ!uK%!$']&!s6%!vs$UfKO2Q4VO3S4aQ1:fLQ1RfRfM!tj%!$'\,MQ1RfSfNO2S4cO2S4d!sg$cfMO2S4eQ13fUQ16fVQ2JQ1>fU!u>&NQ1;fO!w\2RfMO4S4f!sW%!w\%O!t&%g!v$$fSQ14fUfPfNO3S4!#8j24!#:@1S4j!sq+!wA+!tH&!wA1UfR!w?'kO2S4lO2S4mQ1u!wD%!u++fO!wD'UfSfRO3!u$%nQ!tZ5o!wD'NQ1RfTfOO2S4pO2S4qQ1_fNQ!t8%r!vg&!s6%!v[$kfNO2Q4lO3S4sQ1:!t|$fP!u%2VfS!yD,t!wX,PQ1;fQ!sS2WfT!sQ'uO2S4v!t7$uf!|W$wQ13f!zc$Z!wl&Y!uf&RQ1;fS!wl2VfQO4S4x!sW%!wl%SfRO2S4y!vP$fWQ14fYfTfRO3S4z!v83{!s73|!sq+1g!w:+!tR+!u^$!w:$YfWfVO3!tN%}Q!t$5~!w:'QQ1;!u4$!u{/XfU!u{&50O2S51g00Xn!u2&52g00YPS53Q13Q12!xM%Q4yO2S54Q3:fTfSO2S55Q16Q!sL+UfTO3S56Q13f]Q16f^!va&]!u5&VQ1;fW!va/S57O1S58fZfUO4S59!s]%!#<s$uO2f[Q14f]fXfVO3S5:!u[25!#S{25<!tF8fWO2S5=O1S5>Q2xf]f[fZO3!tB%?Q!s~5@!v[%!uM$VfUO3S5A!$'S+2xQ1zg00Z3S5Bg00Z_S5C!$0M$[HS5D!s1%\1!s-&R!#AU&5Eg00]0S5F!s@%]YS5Gg00^8S5H!sH%IO3Q!sE$Q5HO2S5JO3g00^WS5KO!#UB'O3S5L!#UG+{Q12Q3@f2Q1}O4S5M!#UM`;g00_CS5NQ!$2r&_jS5O!u;+P!#Ug&5QQ!$20_!$3N$;Q!$3>$!#Dt+5RO3S5SQ2CQ!t;-T!t;,EO8S5U!#W%B!s+$:!s+$;S5V!$0Z,!xE$0f!vf$W!#QR%1!tO,!$0e-S5X!$0h:S5Y!$0k$^Q1>f^!z&&WQ1;fX!#3,0S5Zf[fVO4S5[!sR0fXO2S5\O1S5]Q2xf^f\f[O3S5^!sT%_O3S5`fWfXf1fQO5!#Xj$S5a!|q1!|E,Q1Y!|F'!{;5b!s73cQ5@O3ei2D1!#hn$Df!$KA$`OQ5AO1S5dg00`hS5eQ13g00aSS5fQ5GQ58O1S5gQ5>O3S5h!vq%Q1;g00b2S5iQ1CQ57O2S5j!xG/kQ!sA&=O2S5l!{B$bOS5mQ5f!w`&5fO1Q3?!sx%O1Q5fQ5fg00c4!t3&3?f1!sI$f0O1O3!sZ%f1f0!st$cQ!s1$2O3i2E1y!uL$Ei2F1x!s1$FS5nQ5gQ5kg00d4S5o!t/%!y0&5GQ3?!tL$2Q1;f0!u2/p!sg%g00dYQ58Q5jQ5o!s[$!sd'1?!yn$!sN%!sl&!uf$f0O2!tM'qg00e=S5rQ57Q57Q2G!sM$7O2O<O<Q5>Q5l!t#D5qQ5rQ5=Q5=!sg'=!sg%g00ejS5s!w+'g00fLS5tg00ffS5uQ1M!sA'!vn&5lQ5=O3O2Q5uQ1KQ5!#T[$!sD,1CO3O2O!uB&Q5\O!vJ%!t2$1@fXQ1;fY!vI/vO2S5wO2Q5tQ!tA,w!s{,i!s7'S5xQ5w!tL/w!tL0x!tL31@fYQ1;fZ!|p02Q12p-0!~A-!#7N+Q5BQ5C!st$!#6V$G!s%1HO1O1S5yO1S5z!s2%{O2S5|!s\'I!s/'D!s+$E!sn'zO2S5}O3Q5JO3S5~O3O3Q5KO!tF>{O1O2!su4|O3!s:'}!ss$O3S60!ss460!t+9|Q5~!sS'!#8o'!s$%!#8r1!s+&|Q12f3O2S61f2Q!$EB'f1!sG04O2f4!sD,O4!#9LAg00gAS62!sB;eS63!#8\8!$C>86O6!$D@BQ5Ng00hIS64Q!$Ei'5OQ29!y1%1O2S65Q!$F//9!sD16Q5RO3S67O3S68!#9c%O7Q!tz;!t_?68Q2CQ2@!$Et'!u4D!sS,S69!tF$!#<?A!v}9!t|X2@Q2<Q!vX%65Q66O3S6:!u2I;Q5NQ!sS+!vM[:!vM2!xv97O6!v8Fg00hlS6;!tUV6!uC$5!uC'6!#@c_67Q2C!st,!sr,!#A@E>!zJ$!y,$!$LP&O8!s$%!#@xFi2G4__x!#sN$Gi2H4__x4!s4$!$:]$;i2I4__p!#:&$I!#6/55tQ5uf!#<X%f0Q1@f3Q2pO2S6<!#7K,6<!#7K,!$KY$3S6=!#7M$!#8A,1@!$]/$S6>!sT+2Q6>!sq/>!sq$f6!#7l$!sI$4f5O3g00iPS6?!#B\$Q1KQ3F!#m-$!#>D$Ef5O3!$Li1!s+/!#C30G!s+$H!#C?$!s+$If0!t=&3!u6$!u%,[Q1;f\!#9V0f[f\f3f1f!tl$fUO:!#tU&J2z9!s2$Ji2K2H!s2%Ki2L2z8!s2$Li2M2H!s2%MO4Q5hg00imS6@Q!#B&%ZO1S6AQ5fQ13f_Q1>f_Q1?Q5wO1f\fWO4!s9$f0Q2xf_f]f\O3fWO4O3i2N1n!x;$NQ2G!#E^&6AQ!#Dn$O2Q5]f0O!yH%MS6B!#De;2M!#De;6C!s73D!#De$!tG%f0O1i2O1rn10212>12O01021112D1112N!tK$>!s+$Oi2P2H7!s_$Pf!$M{%50fQO2S6EQ52Q54Q!#Pc'!#PW&!#O:'RQ!#Nj66FO3f1Q!#N^-1!#{\5!#:x$}f1Q61O4S6G!#M;`!#L&'!s/$5RQ2>O3S6HO3S6I!#L$/!#3U_5PQ2<!t3'S!t3&J!t$4!#6885O6S6K!#3EJ!#3=$!#3/$S6L!vl1!#M9%!#VB+f0O2S6MO2S6N!#|g&!$&j$pf1O2S6OO2f5!}JF;S6P!#M]&5[Q14f^fYfWO3S6QO3S6RfWfXQ1<f^f[O2S6Sf5fA!{9&<S6T!y:&cQ6F!zR'D!yq$5dQ!sD'6D!sD-!zp$!zkG!ze,!$9~-1!$JE<Q2H6!s[$Q!{B'4pfNO2S6UQ4rQ4sQ!#]2'4vQ!#\Y2!#\3,4yQ2NO2fW!#Zu46V!s73WQ!#[1%51!|P;!~O5f1!t0%!~N7!#f226YQ!#X^%5AQ!#Q1@!sz<Z!s73[!#3J,!wv'!z10!#Fd2J!#Gs0yO2S6\Q5I!#HD+!#Fz'!#Ft761f1!#Fj,3!#Xz$6]!~eC!#?995Q!#>gb6Q!$cQ-S6^!#3/e66!su+_!suC!#YG,!#3'$!#3/V!wy05WQ!#=F,f3!$5H$OQ!$0l$4O2f7!#=GQ;f0Q5`Q1Rf^fYO2S6!#XZ&9f=fQO8!~d'a!#:w>!zS<!#X^26c!#:w2!#3,PQ!#:b<6YQ!#:F'!#4E+[!#4c?c!#4c~!#4c%!#4]+!#5:IR2H5!s[$R!#5:'^fIO2S6dQ4`Q4aQ!#ox'4dQ!#o[0OQ4fQ!#nV36eQ!#nV&4m!ws$Q!#mZ66f!v]$4q!#6ICOQ4xQ!#jw36gQ!#jw,!t5%!#jU56h!#6JGOQ59Q!#hL36i!sE,!#@86j!#6D'VQ!#as'f\Q!#;0$k!#`v36l!tB5!zs4mQ6j!y[42Gf]Q5:O2S6n!sj4!#CX4o!sj-!{_r!v1'S!v19p!{{+LQ6Pf0Q!u}%Q!#=~&S6q!v''r!sx&mQ6p!|D5!u]&6o!sD-!|D~!|D&Q!#=qE!zN$!#=N4sQ!z&O!#=+4tQ!yf,!xS7!#<a3u!y?7!s`7!yy4v!y5}tQ!xq-!x2'u!xP@v!xP~!xP5!sUMR!#6EMS2H!#TH$S!#6E'KfEO2S6wQ4MQ4NQ!$'u'4QQ!$'X/2QQ4SQ!$&836xQ!$$s%4_!#70CR!#708yQ!#}@%!#6dER!#6d8z!#EdJR!#6@8{!#EB+!#O6?!#N~a!#Ae%I!#Nbf6J!#OV8!#N9Z|!uo1Mf2Q6NO2Q1KQ6Of3!#MnL}!#9X+5_O3S6~!#6Y/!tV$<!wZ5!~]370!#Hz5Q6|Q!t/+Q6Q!t0%71!t06S72!t34!#9y373!#BZ|{!#BZ-!#<A%70!#BZ7!#3j%73!#BZ~!#BZ3!#9<FR!#9<774!|~P!#9<375!#OB,!wn7!#9<276!x{7!s`7!y]47!xP|75!xP/!x2'6!xP@7!#H+~!#H+X!sU$!#G~$!#GtES!#7j778Q!#GPLS!#7j779!#@$JS!#7j77:!#@$-|Q6}Q!#CK'7;!sf5!y?4<!#@7DS!#3K8=!#@7{7:!#@7-!#3K&<!#@7>7=!#Ea~!#EaWS!#3K8>!x_P!#3K4?!#Ea;S!#3K8@!xPK!y24A!xP}?!#Ea57@!xP@A!#Ea~!#Ea~!#Ea'!sU$S!sULi2T2H!#sh$T!v+$1M!%Fn$S7BQ47Q48Q!$PT'4;Q!$O{&!$Mw02MQ4GO2S7C!$MS$!$M167D!#4s$L!#G5=!$J'02MQ4ZO2S7E!$I_$!$I=67F!#GHD!$Ff02MQ4lO2S7G!$B'$!#WA67H!#6oD!$Bv,2V!sq&!#V}57I!}>B!#os'`!#SV77J!#Gc4!#G`1!$=ua!#nP%!%Gi2Q!$<>Q7K!%Er0f0O2Q!$;r=7Lf0Q!#l{$fE!#Xq,7M!v6&cQ7J!#?~4!sD&6D!sD-!#3=p!wW+c!wW9N!#B<'!tx-N!tx@N!#9'~!#9'N6WQ!zOD6YQ!z3+!u<,[!wT@c!wT|6YQ!w856[!w8@c!w8~!w85!#D8o!#dj,7G!#dj<7O!#4OD!#dN,2V!#dN<7P!x~C!#a#&a!{v9Q!wd+KQ!~3%k!~35R!sr&mQ7Q!#<l;6o!sD-!#c<yd!u;9S!u;+!tx-S!tx@S!~3~!~3QsQ!x3EtQ!wo,!#_},!wT?v!wT}tQ!w8,!t\/S!t\@S!#Bx~!#Bx~!#Bx2Q!#aK?6xQ!#@eF6yQ!#@6F6z!#8AE{!#8A-!{h&70!#8A6!#YG,!#8A{{!#8A-!t\-N!t\@!#<S~!#<SO74!w8E75!w8-!#X/,!w8?7!w8|75!w8-!t\/N!t\@!#<S~!#<S~78Q!#</F79!#6VD7:!#6V,!zj+<!#6V>7=!#6V{7:Q!#:h47<!#6V>7=!#:h~!#:hQ7>!w8F?!#:h57@!w8@A!w8}?!#:h57@!w8@A!#:h~!#:h~!#:h5!sUMT!sUQ!%m/%Mf!$J,$S7TQ3oQ3pQ!%,s'3rQ!%,a/3|Q!%+>-~!#UC&!%+'&!%&_37U!s71Q!%&p%46!#XG=16fNQ4@Q!%$M,!%$D$2MQ!%$:'!#XK4!#`03WQ!$~j%!#X_?!$}H&!$|z,!$|q$2MQ!$|^'!#Xc4!#`^3Y!#yAMJQ!$yZ,4gQ2VO2fS!#KJ5!#a;3[!#ydM!$@m3X!$@m87\!s73]!$@mZX!$8D87^!s73_!$@mL!sz;`!s73a!#vq7!$N>?!t'<!#dr3!$:E|7_!$:E57a!$:E>7c!#vi~!#viW!z'4Z!z':d!s73e!z'[Z!x&:!%d]1S7g!z'M!sz;!}P4i!z'8!$AJ@!t';j!s73k!z'}g!z'7i!z'@k!#xD~!#xD~!#xD&OQ4fQ!#6J4lQ!$@nQ!#6#4m!$9FO!#5]4n!$9F@!#5:4o!$9FI!#4o4p!#rc|n!#rc6o!#rc?p!$>p~!$>p\!#4L4q!xPQ!#4&3r!xPB!#3_3s!xPK!#3<3t!xP}r!xP7s!xP@t!#x5~!#x5~!#x55Q!$>`J!#DE4u!$>`R!#4V4v!$>`R!#4V4w!$4`O!#4V4x!$4`@!#4V4y!$4`I!#4V4z!#;B|x!$4`6y!$4`?z!$:2~!$:2\!#4V4{!xPQ!#4V3|!xPB!#4V3}!xPK!#4V3~!xP}|!xP7}!xP@~!$:2~!$:2~!$:2/!#3<380!$:2R!#3<381!$4QO!#3<382!$4Q@!#3<383!$4QI!#3<384!#;B{82!#;B583!#;B>84!$9{~!$9{\!#3<385!xPQ!#3<286!xPB!#3<287!xPK!#3<288!xP}6!xP77!xP@8!$9{~!$9{~!$9{Z!sU$!$9u$!$9l?7WQ!$9=F7Y!#w#G7[!#w#G7]!#rmE_!$0B57a!$0B>7!$0B|7_!$0B57a!$0B>7c!#w#~!#w#Re!w8Fg!w87i!w8@k!w8}g!w87i!w8@k!#w#~!#w#~UQ7l!#w#Hm!#rmEn!#rm6o!#rm?p!#rm|n!#rm6o!#rm?p!#w#~!#w#Rq!w8Fr!w87s!w8@t!w8}r!w87s!w8@t!$2i~!$2i~!$2iS7u!#:hHv!#:hHw!#6VEx!$-W6y!$-W?z!#6V|x!$-W6y!$-W?z!#:h~!#:hR{!w8F|!w87}!w8@~!w8}|!w87}!w8@~!#:h~!#:h~UQ80!#:hG81!#6VD82!#6V583!#6V>84!#6V{82!#6V583!#6V>84!#:h~!#:hQ85!w8F6!w877!w8@8!w8}6!w877!w8@8!$2i~!$2i~!$2i~!$2i7!sUM!&wS%Mf9!$3@$89Q3[Q3\Q!&?3'3^Q!&>w2!&>B$2MQ3eO2S8:O2Q3gQ!&=';3kQ!sJ%!&<258;!xs$3n!$4_B17Q!&:b$2MQ3zO2S8<O2S8=Q3}Q!&9D;43Q8<O2Q!&8`68>!#4x$!$4nC1!&v\,4>O2S8?O2S8@Q4AQ!&5b38!$5@,HQ8!$f^:8B!tK%!$4}C2W!%-m78CQ!$59'[Q2V!$fo98!#UV%!#oWDY!$vM78!xb$!%?C'X!$YW98F!#8cD!#^;$Y!$vq78GQ!$--&1g!t5&!$Ys58H!#59A!#]L$YQ!$w=68I!sE,!$Wz58!#?;+l!ss5!#ck3KQ8!#?W<!s`-!$wJ38L!s`-!#6Qq!uX']!uX9M!uX+!%>I%8KQ8M!#6m<L!sD-!#;#~!#;#F!yT-!$wf38NQ!y0O!$wf38OQ8!#E%3!sW/!#l?3P!xlK!yN4Q!xl}OQ!xP-!x2'P!xP@Q!xP~!xP5!#Eao!#4d$[!#4d8R!#4d/Z!#4d:S!#4dJ[!#4d8T!#4d/Z!#4d:U!zZH[!#4d8V!sE,!~27W!#4d8[!#4d8XQ8W!zvB[!#4d8Y!s`-!zvr!uX'^!uX9Z!#4d3XQ8Z!{:=Y!sD-!#4d~!#4dL[!#4d8[Q!y0O!#4d4\Q!xl-!x26!#4d3]!xlK!yN4^!xl}\Q!xP-!x2']!xP@^!xP~!xP5!#I}~O!$4=G\!#D08_Q!#CdL]!#5~8`Q!#C@L]!#5Z8a!#<jJ]!#568b!#<j,!%:|0]!#4r8c!#<jD]!#4r8d!#<j|b!#<j-!#70%8c!#<j?d!#B<~!#B<W]!#4V8e!xPP!#4V4f!#B<;]!#4V8g!xPK!y24h!xP}f!#B<6g!xP@h!#B<~!#B<~!#B<&^!#3<8iQ!#ApL^!#3<8j!#;BJ^!#3<8k!#;B,!#3<0^!#3<8l!#;BD^!#3<8m!#;B|k!#;B-!#3<&l!#;B?m!#@l~!#@lW^!#3<8n!xPP!#3<4o!#@l;^!#3<8p!xPK!y24q!xP}o!#@l6p!xP@q!#@l~!#@l~!#@l5!sUM!$4=E!#_@,7C!#_@=r!#4J$!#_@>!#^|,7E!#^|=s!#B>D!#^`,7G!#^`=t!#60D!#^D,2V!#^D=u!|fB!#[N'f!#Mh8v!#68'!${:%8KQ8v!zP=L!sD-!#]Hyi!tx9w!tx7w!tx@w!#5t~!#5tN8NQ!wpEOQ!wT,!u<+P!wT@Q!wT}OQ!w8,!t\/w!t\@w!#@r~!#@r}!#[l,7G!#[l=x!}pFT!}p0!#[P;y!x~C!#XZ&g!{v9z!{v4XQ8z!wd=Y!sD-!#ZTyj!tx9{!tx7{!tx@{!}p~!}pQ[Q!wpE\Q!wT,!u<+]!wT@^!wT}\Q!w8,!t\/{!t\@{!#?N~!#?N~!#?N2!#Y<@8_Q!#=`G`Q!#=<Ga!#7~EbQ!#<T5c!#7~?d!#7~|bQ!#<85c!#7~?d!#<8~!#<8Re!w8Ff!#<86g!w8@h!w8}f!#<86g!w8@h!#<8~!#<8~UQ8iQ!#;lGj!#6VEkQ!#;+5l!#6V?m!#6V|kQ!#:h5l!#6V?m!#:h~!#:hRn!w8Fo!#:h6p!w8@q!w8}o!#:h6p!w8@q!#:h~!#:h~!#:h5!#S8Q!sUM!%Ch$!%C^D!$5g$!%C33!$5CK!$5,$!%B`38|Q!$4aQ!$|n38}Q!$4=Q!$pX4~Q!$3qQ!$pX390!$,CO!$pX391!$,C@!$pX392!$,CI!$pX393!#j,{91!#j,592!#j,>93!$2m~!$2m\!$pX394!xPQ!$pX295!xPB!#Pp296!xPK!$pX297!xP}5!xP76!xP@7!$2m~!$2m~!$2m/!#3<398Q!$2IQ!#3<49!$'sO!#3<4:!$'s@!#3<4;!$'sI!#3<4<!#j,{9:!#j,59;!#j,>9<!$1E~!$1E\!#3<4=!xPQ!#3<3>!xPB!#3<3?!xPK!#3<3@!xP}>!xP7?!xP@@!$1E~!$1E~!$1E^!#@l39A!$1ER!#4V4B!$1ER!#4V4C!$'sO!#4V4D!$'s@!#4V4E!$'sI!#4V4F!#;B|D!#;B6E!#;B?F!$1E~!$1E\!#4V4G!xPQ!#4V3H!xPB!#4V3I!xPK!#4V3J!xP}H!xP7I!xP@J!$1E~!$1E~!$1E/!#3<4K!$1ER!#3<4L!$'sO!#3<4M!$'s@!#3<4N!$'sI!#3<4O!#;B|M!#;B6N!#;B?O!$1E~!$1E\!#3<4P!xPQ!#3<3Q!xPB!#3<3R!xPK!#3<3S!xP}Q!xP7R!xP@S!$1E~!$1E~!$1E~3fMQ8|Q!$0yG}!#qsH~!#qsG90!#maD91!#ma592!#ma>93!#ma{91!#ma592!#ma>93!#qs~!#qsQ94!w8F5!w876!w8@7!w8}5!w876!w8@7!#qs~!#qs~UQ98!#qsG99!#maD9:!#ma59;!#ma>9<!#ma{9:!#ma59;!#ma>9<!#qs~!#qsQ9=!w8F>!w87?!w8@@!w8}>!w87?!w8@@!$,]~!$,]~!$,]S9A!#:hG9B!#:hHC!#6VED!#6V6E!#6V?F!#6V|D!#6V6E!#6V?F!#:h~!#:hRG!w8FH!w87I!w8@J!w8}H!w87I!w8@J!#:h~!#:h~UQ9K!#:hHL!#6VEM!#6V6N!#6V?O!#6V|M!#6V6N!#6V?O!#:h~!#:hRP!w8FQ!w87R!w8@S!w8}Q!w87R!w8@S!$,]~!$,]~!$,]~!$,]7!sUM@!sUQ!,4''5Q3MO2Q3NQ!+[~D2MQ3R!+Y6&3UQ!+Z'3!+Xo%3Z!%@$E!sv&bO2S9T!+U2$!%@$6!+Th%!%?\G!sy&wO2S9UQ3{O2S9V!%?\7!&M$K!$Pv$4?O2S9W!%?,79X!&L`L2_!$yW79!&L5N`!$mA79Z!&-nM`!$mA79[!&%DJ`Q!$mA69\!&%D,1BQ12fV!&{{%WQ5pO2Q3BQ1Kf2fY!'jd$ZQ!+qR'af^!+-]&Mf4Q1Rfbf]!s6'\Q1;f5!+Bu1cf`!sX%O2Q13fdfbQ1>fd!+8~%]!,Ss%2xfdfbfaO3S9]f\O4!+w]%P!s+$Q!s+$S!s+$T!s+$=!s+$A!|1$!tJ$VQ1;fV!'uy-Q!+\3$W!s0$fXfX!ts%YQ1;Q5vQ1<f`!u1%!u[+Rfaf\!s6'[Q1;!s'$!uC/bf_!uC+5e!+7O$Q5H!uC&\f\O2S9^O1S9_O3S9`!+9<&C!+2J%9^O2S9aO3Q!+8o?n!sz$C!+5_%1CO2Q9_Q9a!+6DI9^Q9^!sc&9^!+7,&s!tO'!'{W/!s7$!tt%9aQ9^!'{O,9^!+4g-9a!+4g5]f]O2S9bO2!+4]2!+CT3!'i_%f1Q1}O!+10B!+,+z5PQ5PO3!',@'E!++W<6KQ!+/#2!t4B5N!+sa+!'-8N!s+$!+%20!+$A11f!{8$f!wB$uf3Q!+$h%!yt'f1!+#_,!'-f1!s+$If0!{u$@f_f_O2S9c!+%e-1Q9cO3f_f1f2!&{x&!s+$L!s+$MO4Q9`Q!'~\%H!'~T%efcQ1>fe!'~C$efcfbO3f]!}p%0!'~>%d!~J%5HQ!~4&!zr$9bO1!'~C+!#>n$!#>E$!#=E$!#<t$!#<K$!#;K%Wf0fPfHfDf@f8f4O<!#5=4!#o~3d!&7&5!'43^!+1AV5P!+/c/S9e!'q[a5PQ!,V-6!'~qX;!'}a,P!+9,$9f!t$4E!'q?Q;!+K^21f0O3S9g!'qB,LQ3D!'V33!z~8f0Q71fXfWf1fEfQ!'Tq'9h!xq4!%$839i!&<;{9\!&<;+!'[]~!wd+6HO3S9j!'wI09k!xol9f!+'R$9l!'[|h!+'452Q6MO2S9m!'w,$M!,1k&f1O2S9n!'\5J!'1X$XfW!'kY+9o!y+'p!we&d!&@e>9i!&F7~!&F7W`!%+b79q!#CqO!%+b39r!#Cq+!+$Z>6\!+J9,JO3S9s!+$R3S9t!{;,!+$3C9e!+#re!+3xh!{L%!+#o'!+#J3!{@`9g!+#?$!#Dd%!+K'$6!+#5O71Q6`!#58%9f=O7!{2'u!xO5!$-i3v!&K/6!#5r6!#;e3w!#5r|r!&K/59v!}H@w!&K/~!&K/~!&K/&a!#OU8x!&K/Ma!#OU8y!&E]Ja!#OU8z!&E]+!+4>?!+Tl&6\O3Q!~_8{!~_p!+2/D!+3H,!}clM!-$j$!-#I$2!}cT6k!}c:|!wP5!}%4}!&IVDa!#@W8~!&IV{9z!&IV,!#<,'}!&IV>9~!&O$~!&O$Wa!#<,7:0!|IP!#<,3:1!&O$;a!#757:2!xPK!y23:3!xP|:1!&O$5:2!xP?:3!&hn~!&hn~!&hnYb!#`~7:4!#`~Mc!#8O7:5!#`~Mc!#8O7:6!#D3Jc!#8O7:7!#D39!#Kqr;Q2<Q9j!#C:f9l!#RE8!+$PY:8!+$P21Q9m!#aZ$9nf2!+$PK:9f0Q6~!#KD/!tJ$<!wN5!~A4:!#C26:8Q!s{$!#RC$!+$72:;!s~4!#8k3:<!#CP{:7!#RD9!#>I-G!#>Id!#Q~D!,Sq,!#>Ig!+`I%!,as$KQ!,Y-1!#_V,!#gl$2O2S:=!#>jS!xA'1f5fU!#>j':>!v|&:!#G9>:<!#Q[~!#Q[Wc!#<T8?!#4NO!#<T4@!#nN,!{W7!#<T3A!|W8!s`6!}94B!|9}@!#Lc5:A!xP@B!#Lc~!#Lc~!#Lc&d!#;:8C!#LcMd!#;:8D!#C@Jd!#;:8E!#C@,:8Q:9Q!#[j':F!sf5!y?4G!#CODd!#748H!#CO|E!#Hy-!#K7%:G!#CO?H!#Hy~!#HyWd!#3K8I!x_P!#3K4J!#Hy;d!#3K8K!xPK!y24L!xP}J!#Hy6K!xP@L!&p{~!&p{~!&p{~3fMQ9X!&p{G9!&p{H9Z!&]9G9[!&Y#D9\!&Y#+!#t?^!#e:a!#H~$!#e:5E!#rMZ9gQ1N!-HME!#AO$f1fE!'v_':!&ml%9d!&[~>9i!&[~{9\!&[~,!#m],!&[~=9i!&`8~!&`8Q9q!z7Fr!&`859v!w8@w!w8}r!&`859v!w8@w!&`8~!&`8~UQ9x!&`8G9y!&[~D9z!&[~,!|H+}!&[~>9~!&[~{9z!&[~,!#ax,!&[~=9~!&`8~!&`8Q:0!w8E:1!&`85:2!w8?:3!w8|:1!&`85:2!w8?:3!&sz~!&sz~!&szS:4!#=gG:5!#=gG:6!#6VD:7!#6V,!#J}&::!#6V>:<!#6V{:7!#6V,!~|'::!#6V>:<!#:h~!#:hQ:?!w8F@!#:h5:A!w8@B!w8}@!#:h5:A!w8@B!#:h~!#:h~UQ:C!#:hG:D!#6VEE!#:h-!|H'G!#6V?H!#6V|E!#6V,!|H+G!#6V?H!#:h~!#:hRI!w8FJ!#:h6K!w8@L!w8}J!#:h6K!w8@L!&sz~!&sz~!&sz~!&sz7!%b{E!$Y-$!+#0\!$X{$!%b{3:N!$X{R!%I53:O!$X{R!%<w3:P!$X{R!%<w3:Q!$<0O!%<w3:R!#v{6!#pM,!#U=~!+X,-@!$;Qg@!$J\9!$IZ]!$0c%!&{2$:SQ:=!$IOTIfM!#w-6!wY%!%@y2:T!$;:I!%@y3:U!#mU|R!#mU6T!#mU?U!$E\~!$E\\!%@y3:V!|RQ!%@y2:W!#s#,!$@d5!%@y3:X!xPK!%@y2:Y!xP}W!xP7X!xP@Y!$@d~!$@d~!$@d/!#7>4Z!$@dR!#7>4[!$7AO!#7>4\!$7A@!#3<4]!$7AI!#3<4^!#mF|\!#mF6]!#mF?^!$<k~!$<k\!#3<4_!xPQ!#3<3`!xPB!#3<3a!xPK!#3<3b!xP}`!xP7a!xP@b!$<k~!$<k~!$<k^!#Dn4c!$<kR!#4V4d!$<kR!#4V4e!$/CO!#4V4f!$/C@!#4V4g!$/CI!#4V4h!#;B|f!#;B6g!#;B?h!$4m~!$4m\!#4V4i!xPQ!#4V3j!xPB!#4V3k!xPK!#4V3l!xP}j!xP7k!xP@l!$4m~!$4m~!$4m/!#3<4m!$4mR!#3<4n!$/4O!#3<4o!$/4@!#3<4p!$/4I!#3<4q!#;B|o!#;B6p!#;B?q!$4^~!$4^\!#3<4r!xPQ!#3<3s!xPB!#3<3t!xPK!#3<3u!xP}s!xP7t!xP@u!$4^~!$4^~!$4^~3fMQ:N!$4^G:O!#uuHP!#uuHQ!#qcER!#qc6T!#qc?U!#qc|R!#qc6T!#qc?U!#uu~!#uuRV!w8FW!w87X!w8@Y!w8}W!w87X!w8@Y!#uu~!#uu~UQ:Z!#uuH[!#qcE\!#qc6]!#qc?^!#qc|\!#qc6]!#qc?^!#uu~!#uuR_!w8F`!w87a!w8@b!w8}`!w87a!w8@b!$1_~!$1_~!$1_Tc!#:hHd!#:hH!+63E:f!#6V6g!#6V?h!#6V|f!#6V6g!#6V?h!#:h~!#:hRi!w8Fj!w87k!w8@l!w8}j!w87k!w8@l!#:h~!#:h~UQ:m!#:hHn!#6VEo!#6V6p!#6V?q!#6V|o!#6V6p!#6V?q!#:h~!#:hRr!w8Fs!w87t!w8@u!w8}s!w87t!w8@u!$1_~!$1_~!$1_~!$1_7!sUM!'~[$!'~QG9TQ!'~F;!'}zN9UQ8<O2S:v!%e97!'}KN2VQ8?O2S:w!%e97:x!&o9Me!%'98y!&UKMf!$n}8z!&UKMf!$n}8{!&OyJfQ!$n}7|!&Oy+!$08,t!$aS~!$aS1@!%Ggr!$405!$3<`:=Q:S!$32K!$bR'!$329!wO%!#dL3}!&SqD!s`$!$rf4~!&Sq{:|!&Sq,!$Yg&:}!&Sq>:~!&YC~!&YCWf!$rf7;0!|HP!$rf3;!&x[<!sW%!#l\2;2!xPK!y23;!&x[|;!&x[6;!&x[?;3!&YC~!&YC~!&YC&g!#747;4!&YCMg!#747;5!&SqJg!#747;6!&Sq,!%Hw0g!#3<7;7!&SqDg!#3<7;8!&Sq{;6!&Sq,!#3<&;7!&Sq>;8!&YC~!&YCWg!#3<89!xPP!#3<4!&x[<g!#3<8;!xPK!y24!&x[|;!&x[6;!&x[?;<!&s1~!&s1~!&s1Yh!#Dd7;=!#DdMi!#4V8>!#DdMi!#4V8?!#;BJi!#4V8@!#;B,!%4T0i!#4V8A!#;BDi!#4V8B!#;B|@!#;B,!%@y&;A!#;B?B!#@l~!#@lWi!#4V8C!xPP!#4V4!&x[<i!#4V8E!xPK!y24!&x[|;!&x[6;!&x[?;F!#@l~!#@l~!#@l&j!#3<8G!#@lMj!#3<8H!#;BJj!#3<8I!#;B,!#3<0j!#3<8J!#;BDj!#3<8K!#;B|I!#@l-!#C&%;J!#;B?K!#@l~!#@lWj!#3<8L!xPP!#3<4!&x[<j!#3<8N!xPK!y24!&x[|;!&x[6;!&x[?;O!&s1~!&s1~!&s1~3fMQ:x!&s1G:y!&_GG:z!&_GG:{!&[5D:|!&[5,!$w%'}!&[5>:~!&[5{:|!&[5,!#Y`-w!t\@!&_G~!&_GO;!&wCE;!&wC6;!&wC?;!&wC|;!&wC6;!&wC?;3!&_G~!&_G~UQ;4!&_GG;5!&[5D;6!&[5,!|H';7!&[5>;8!&[5{;6!&[5,!#Vl-{!t\@!&_G~!&_GO;!&wCE;!&wC6;!&wC?;!&wC|;!&wC6;!&wC?;<!&s1~!&s1~!&s1S;=!#:hG;>!#:hG;?!#6VE@!#:h-!#G~%;A!#6V?B!#6V|@!#6V,!~|+A!#6V?B!#:h~!#:hR!&wCE;!&wC6;!&wC?;!&wC|;!&wC6;!&wC?;F!#:h~!#:h~UQ;G!#:hHH!#6VEI!#:h-!|H'J!#6V?K!#6V|I!#6V,!|H+J!#6V?K!#:h~!#:hR!&wCE;!&wC6;!&wC?;!&wC|;!&wC6;!&wC?;O!&s1~!&s1~!&s1~!&s17!%=kE!$1`$!'yh\!$1U$!%=k3;P!$1UR!$w{3;Q!$1UR!$ke3;R!$1UR!$ke3;S!$$3O!$ke3;T!$$3@!$ke3;U!$$3I!$ke3;V!#fE|T!#fE6U!#fE?V!$,]~!$,]\!$ke3;W!xPQ!$ke2;X!xPB!$ke2;Y!xPK!$ke2;Z!xP}X!xP7Y!xP@Z!$,]~!$,]~!$,]/!#3<4[!$,]R!#3<4\!$$3O!#3<4]!$$3@!#3<4^!$$3I!#3<4_!#fE|]!#fE6^!#fE?_!$,]~!$,]\!#3<4`!xPQ!#3<3a!xPB!#3<3b!xPK!#3<3c!xP}a!xP7b!xP@c!$,]~!$,]~!$,]^!#@l4d!$,]R!#4V4e!$,]R!#4V4f!$$3O!#4V4g!$$3@!#4V4h!$$3I!#4V4i!#;B|g!#;B6h!#;B?i!$,]~!$,]\!#4V4j!xPQ!#4V3k!xPB!#4V3l!xPK!#4V3m!xP}k!xP7l!xP@m!$,]~!$,]~!$,]/!#3<4n!$,]R!#3<4o!$$3O!#3<4p!$$3@!#3<4q!$$3I!#3<4r!#;B|p!#;B6q!#;B?r!$,]~!$,]\!#3<4s!xPQ!#3<3t!xPB!#3<3u!xPK!#3<3v!xP}t!xP7u!xP@v!$,]~!$,]~!$,]~3fMQ;P!$,]G;Q!#qsHR!#qsHS!#maET!#ma6U!#ma?V!#ma|T!#ma6U!#ma?V!#qs~!#qsRW!w8FX!w87Y!w8@Z!w8}X!w87Y!w8@Z!#qs~!#qs~UQ;[!#qsH\!#maE]!#ma6^!#ma?_!#ma|]!#ma6^!#ma?_!#qs~!#qsR`!w8Fa!w87b!w8@c!w8}a!w87b!w8@c!$,]~!$,]~!$,]Td!#:hHe!#:hHf!#6VEg!#6V6h!#6V?i!#6V|g!#6V6h!#6V?i!#:h~!#:hRj!w8Fk!w87l!w8@m!w8}k!w87l!w8@m!#:h~!#:h~UQ;n!#:hHo!#6VEp!#6V6q!#6V?r!#6V|p!#6V6q!#6V?r!#:h~!#:hRs!w8Ft!w87u!w8@v!w8}t!w87u!w8@v!$,]~!$,]~!$,]~!$,]7!sUM!'yhV!sUJ212BQ13!1in,2rQ1!1UM&!1i]'36O2O2S;wO2Q2uQ3<!#Vm0Q!1jS-!1m\/}!'pz$S;xQ!sc$!1ik$AQ2xf8f6f5O3S;yf0O4S;zQ!1bN2O3eQ2vg00jI!1j_%1f6O5O6Q1Rf8Q2tO2g00l0!1j|+!1oW$8Q2w!ta+;x!1ch&1O3S;{O2Q!t9:1<f8Q;yO2S;|g00mW!tq'O!1dD$Q15!tD$Q2pf5!1nu$f4!s6&1f0!tL,!sS+f3f2Q;y!1oI+!vC8;|!'t?%!tk>!xG$!1py5i2U2I!0pY$U!s+$!0CI$Ff0O!0Rr$4i2V1!'ve$Vo").
Qed.

Lemma arr_get_fill_nat : forall {A} n (a : parr A) ofs v j,
  arr_get (arr_fill_nat a ofs n v) j =
  if (ofs <=? j) && (j <? ofs + Z.of_nat n) && arr_inb a j then v else arr_get a j.
Proof.
  induction n as [|n IH]; intros a ofs v j.
  - cbn [arr_fill_nat]. unfold arr_inb. cbn [Z.of_nat]. bcase.
  - cbn [arr_fill_nat]. rewrite IH. unfold arr_inb. rewrite arr_len_set, arr_get_set. unfold arr_inb.
    rewrite Nat2Z.inj_succ. bcase.
Qed.
Lemma arr_get_fill : forall {A} (a : parr A) ofs n v j,
  arr_get (arr_fill a ofs n v) j =
  if (ofs <=? j) && (j <? ofs + Z.max 0 n) && arr_inb a j then v else arr_get a j.
Proof. intros. unfold arr_fill. rewrite arr_get_fill_nat. rewrite ZifyInst.of_nat_to_nat_eq. reflexivity. Qed.

Lemma arr_get_blit_nat : forall {A} n (dst : parr A) dofs (src : parr A) sofs j,
  arr_get (arr_blit_nat dst dofs src sofs n) j =
  if (dofs <=? j) && (j <? dofs + Z.of_nat n) && arr_inb dst j
  then arr_get src (sofs + (j - dofs)) else arr_get dst j.
Proof.
  induction n as [|n IH]; intros dst dofs src sofs j.
  - cbn [arr_blit_nat]. unfold arr_inb. cbn [Z.of_nat]. bcase.
  - cbn [arr_blit_nat]. rewrite IH. unfold arr_inb. rewrite arr_len_set, arr_get_set. unfold arr_inb.
    rewrite Nat2Z.inj_succ. bcase.
    all: try (f_equal; lia).
    all: subst; f_equal; lia.
Qed.
Lemma arr_get_blit : forall {A} (dst : parr A) dofs (src : parr A) sofs n j,
  arr_get (arr_blit dst dofs src sofs n) j =
  if (dofs <=? j) && (j <? dofs + Z.max 0 n) && arr_inb dst j
  then arr_get src (sofs + (j - dofs)) else arr_get dst j.
Proof. intros. unfold arr_blit. rewrite arr_get_blit_nat. rewrite ZifyInst.of_nat_to_nat_eq. reflexivity. Qed.


Definition SM (St A : Type) : Type := St -> M (A * St).

Section SMOps.
  Context {St : Type}.

  Definition sret {A} (a : A) : SM St A := fun s => MRet (a, s).
  Definition sbind {A B} (m : SM St A) (f : A -> SM St B) : SM St B :=
    fun s => mbind (m s) (fun p => f (fst p) (snd p)).
End SMOps.

Declare Scope sm_scope.
Delimit Scope sm_scope with sm.
Notation "'do' x <- m ; k" := (sbind m (fun x => k))
  (at level 200, x name, m at level 100, k at level 200) : sm_scope.
Notation "'let*' x ':=' m 'in' k" := (sbind m (fun x => k))
  (at level 200, x pattern, m at level 100, k at level 200) : sm_scope.
Notation "m ;; k" := (sbind m (fun _ => k))
  (at level 100, right associativity) : sm_scope.
Local Open Scope sm_scope.

Lemma sbind_ret_l : forall {St A B} (a : A) (f : A -> SM St B), sbind (sret a) f = f a.
Proof. reflexivity. Qed.


Lemma mbind_assoc' : forall {A B C} (m : M A) (f : A -> M B) (g : B -> M C),
  mbind (mbind m f) g = mbind m (fun a => mbind (f a) g).
Proof.
  intros A B C m f g. apply mbind_assoc. intros h1 h2 H. f_equal. extensionality b. apply H.
Qed.


Lemma sbind_assoc : forall {St A B C} (m : SM St A) (f : A -> SM St B) (g : B -> SM St C),
  sbind (sbind m f) g = sbind m (fun a => sbind (f a) g).
Proof.
  intros St A B C m f g. extensionality s. unfold sbind. rewrite mbind_assoc'. reflexivity.
Qed.




Fixpoint iterK_nat {A B : Type} (n : nat) (step : A -> A + B) (a : A) : A + B :=
  match n with
  | O => inl a
  | S k => match step a with inl a' => iterK_nat k step a' | inr b => inr b end
  end.
Fixpoint iterK_pos {A B : Type} (p : positive) (step : A -> A + B) (a : A) : A + B :=
  match p with
  | xH => step a
  | xO q => match iterK_pos q step a with inl a' => iterK_pos q step a' | inr b => inr b end
  | xI q => match step a with
            | inl a' => match iterK_pos q step a' with inl a'' => iterK_pos q step a'' | inr b => inr b end
            | inr b => inr b
            end
  end.
Lemma iterK_nat_add : forall {A B} m n (step : A -> A + B) a,
  iterK_nat (m + n) step a = match iterK_nat m step a with inl a' => iterK_nat n step a' | inr b => inr b end.
Proof. induction m as [|m IH]; intros; cbn; [reflexivity|]. destruct (step a); [apply IH|reflexivity]. Qed.
Lemma iterK_pos_nat : forall {A B} p (step : A -> A + B) a,
  iterK_pos p step a = iterK_nat (Pos.to_nat p) step a.
Proof.
  induction p as [q IH|q IH|]; intros step a.
  - cbn [iterK_pos]. rewrite Pos2Nat.inj_xI. cbn [iterK_nat]. destruct (step a) as [a'|b]; [|reflexivity].
    replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    rewrite iterK_nat_add, IH. destruct (iterK_nat _ _ _); [apply IH|reflexivity].
  - cbn [iterK_pos]. rewrite Pos2Nat.inj_xO.
    replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    rewrite iterK_nat_add, IH. destruct (iterK_nat _ _ _); [apply IH|reflexivity].
  - cbn [iterK_pos]. change (Pos.to_nat 1) with 1%nat. cbn [iterK_nat]. destruct (step a); reflexivity.
Qed.

Definition iterZ {A B : Type} (n : Z) (step : A -> A + B) (dflt : A -> B) (a : A) : B :=
  match n with
  | Zpos p => match iterK_pos p step a with inl a' => dflt a' | inr b => b end
  | _ => dflt a
  end.

Lemma iterZ_nat : forall {A B} n (step : A -> A + B) dflt a,
  iterZ n step dflt a = match iterK_nat (Z.to_nat n) step a with inl a' => dflt a' | inr b => b end.
Proof. intros A B n step dflt a. destruct n; cbn [iterZ Z.to_nat iterK_nat]; try reflexivity. rewrite iterK_pos_nat. reflexivity. Qed.
Lemma iterZ_le0 : forall {A B} n (step : A -> A + B) dflt a,
  n <= 0 -> iterZ n step dflt a = dflt a.
Proof. intros A B n step dflt a H. destruct n; cbn [iterZ]; try reflexivity. lia. Qed.
Lemma iterZ_step : forall {A B} n (step : A -> A + B) dflt a,
  0 < n -> iterZ n step dflt a = match step a with
                                 | inl a' => iterZ (n - 1) step dflt a'
                                 | inr b => b
                                 end.
Proof.
  intros A B n step dflt a H. rewrite iterZ_nat.
  replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia. cbn [iterK_nat].
  destruct (step a) as [a'|b]; [|reflexivity]. rewrite iterZ_nat. reflexivity.
Qed.

Definition loopZ {A : Type} (n : Z) (step : A -> bool * A) (a : A) : A :=
  iterZ n (fun a => let '(c, a') := step a in if c then inl a' else inr a') (fun a => a) a.

Lemma loopZ_le0 : forall {A} n (step : A -> bool * A) a, n <= 0 -> loopZ n step a = a.
Proof. intros. unfold loopZ. apply iterZ_le0. assumption. Qed.
Lemma loopZ_step : forall {A} n (step : A -> bool * A) a,
  0 < n -> loopZ n step a = (let '(c, a') := step a in if c then loopZ (n - 1) step a' else a').
Proof.
  intros A n step a H. unfold loopZ at 1. rewrite iterZ_step by exact H.
  destruct (step a) as [c a']. destruct c; reflexivity.
Qed.

Definition forZ {A : Type} (lo hi : Z) (body : Z -> A -> A) (a : A) : A :=
  snd (loopZ (hi - lo)
         (fun ia : Z * A => let '(i, a) := ia in
            if i <? hi then (true, (i + 1, body i a)) else (false, (i, a)))
         (lo, a)).

Section SLoops.
  Context {St : Type}.

  Definition kcont {A B : Type} (k : A -> SM St (A + B)) (r : A + B) : SM St (A + B) :=
    match r with inl a' => k a' | inr b => sret (inr b) end.

  Fixpoint siterK_nat {A B : Type} (n : nat) (step : A -> SM St (A + B)) (a : A) : SM St (A + B) :=
    match n with
    | O => sret (inl a)
    | S k => do r <- step a ; kcont (siterK_nat k step) r
    end.

  Fixpoint siterK_pos {A B : Type} (p : positive) (step : A -> SM St (A + B)) (a : A) : SM St (A + B) :=
    match p with
    | xH => step a
    | xO q => do r <- siterK_pos q step a ; kcont (siterK_pos q step) r
    | xI q => do r <- step a ;
              kcont (fun a' => do r' <- siterK_pos q step a' ; kcont (siterK_pos q step) r') r
    end.



  Definition siterZ {A B : Type} (n : Z) (step : A -> SM St (A + B)) (dflt : A -> B) (a : A) : SM St B :=
    match n with
    | Zpos p => do r <- siterK_pos p step a ; sret (match r with inl a' => dflt a' | inr b => b end)
    | _ => sret (dflt a)
    end.




  Definition sloopZ {A : Type} (n : Z) (step : A -> SM St (bool * A)) (a : A) : SM St A :=
    siterZ n (fun a => do r <- step a ; sret (if fst r then inl (snd r) else inr (snd r)))
           (fun a => a) a.


  Fixpoint sfor_each {A B : Type} (l : list B) (body : B -> A -> SM St A) (a : A) : SM St A :=
    match l with
    | [] => sret a
    | x :: r => do a' <- body x a ; sfor_each r body a'
    end.
End SLoops.


Section RawMalloc.
  Variable MM : MallocModel.
  Context {St : Type}.
  Variable get_mm : St -> mm_state MM.
  Variable set_mm : mm_state MM -> St -> St.

  Definition smalloc (n : Z) : SM St (option blk) :=
    fun s => mbind (malloc_M MM (get_mm s) n) (fun r => MRet (snd r, set_mm (fst r) s)).

  Definition sfree (b : blk) : SM St unit :=
    fun s => MRet (tt, set_mm (mm_free MM (get_mm s) b) s).

  Definition sfree_opt (b : option blk) : SM St unit :=
    match b with None => sret tt | Some b => sfree b end.
End RawMalloc.

Arguments smalloc MM {St} get_mm set_mm n.
Arguments sfree MM {St} get_mm set_mm b.
Arguments sfree_opt MM {St} get_mm set_mm b.


Definition Z_OK            : Z := 0.
Definition Z_STREAM_END    : Z := 1.
Definition Z_NEED_DICT     : Z := 2.
Definition Z_ERRNO         : Z := -1.
Definition Z_STREAM_ERROR  : Z := -2.
Definition Z_DATA_ERROR    : Z := -3.
Definition Z_MEM_ERROR     : Z := -4.
Definition Z_BUF_ERROR     : Z := -5.
Definition Z_NO_FLUSH      : Z := 0.
Definition Z_PARTIAL_FLUSH : Z := 1.
Definition Z_SYNC_FLUSH    : Z := 2.
Definition Z_FULL_FLUSH    : Z := 3.
Definition Z_FINISH        : Z := 4.
Definition Z_BLOCK         : Z := 5.
Definition Z_TREES         : Z := 6.

Definition Z_NO_COMPRESSION      : Z := 0.
Definition Z_BEST_SPEED          : Z := 1.
Definition Z_BEST_COMPRESSION    : Z := 9.
Definition Z_DEFAULT_COMPRESSION : Z := -1.

Definition Z_FILTERED         : Z := 1.
Definition Z_HUFFMAN_ONLY     : Z := 2.
Definition Z_RLE              : Z := 3.
Definition Z_FIXED            : Z := 4.
Definition Z_DEFAULT_STRATEGY : Z := 0.

Definition Z_BINARY  : Z := 0.
Definition Z_TEXT    : Z := 1.
Definition Z_UNKNOWN : Z := 2.

Definition Z_DEFLATED : Z := 8.
Definition MAX_WBITS : Z := 15.
Definition DEF_MEM_LEVEL : Z := 8.
Definition MAX_MEM_LEVEL : Z := 9.

Definition MSG_NULL : Z := -1.
Definition MSG_ERR (err : Z) : Z := if (err <? -6) || (2 <? err) then 9 else 2 - err.
Definition MSG_incorrect_header_check      : Z := 10.
Definition MSG_unknown_compression_method  : Z := 11.
Definition MSG_invalid_window_size         : Z := 12.
Definition MSG_unknown_header_flags_set    : Z := 13.
Definition MSG_header_crc_mismatch         : Z := 14.
Definition MSG_invalid_block_type          : Z := 15.
Definition MSG_invalid_stored_block_lengths : Z := 16.
Definition MSG_too_many_length_or_distance_symbols : Z := 17.
Definition MSG_invalid_code_lengths_set    : Z := 18.
Definition MSG_invalid_bit_length_repeat   : Z := 19.
Definition MSG_invalid_code_missing_end_of_block : Z := 20.
Definition MSG_invalid_literal_lengths_set : Z := 21.
Definition MSG_invalid_distances_set       : Z := 22.
Definition MSG_invalid_literal_length_code : Z := 23.
Definition MSG_invalid_distance_code       : Z := 24.
Definition MSG_invalid_distance_too_far_back : Z := 25.
Definition MSG_incorrect_data_check        : Z := 26.
Definition MSG_incorrect_length_check      : Z := 27.


Record zstrm : Type := mkZS {
  zs_total_in : Z;
  zs_total_out : Z;
  zs_adler : Z;
  zs_data_type : Z;
  zs_msg : Z
}.
Definition zstrm0 : zstrm := mkZS 0 0 0 0 MSG_NULL.

Definition zs_set_total_in (v : Z) (z : zstrm) : zstrm :=
  mkZS v (zs_total_out z) (zs_adler z) (zs_data_type z) (zs_msg z).
Definition zs_set_total_out (v : Z) (z : zstrm) : zstrm :=
  mkZS (zs_total_in z) v (zs_adler z) (zs_data_type z) (zs_msg z).
Definition zs_set_adler (v : Z) (z : zstrm) : zstrm :=
  mkZS (zs_total_in z) (zs_total_out z) v (zs_data_type z) (zs_msg z).
Definition zs_set_msg (v : Z) (z : zstrm) : zstrm :=
  mkZS (zs_total_in z) (zs_total_out z) (zs_adler z) (zs_data_type z) v.

Record ZCall : Type := mkZCall {
  zc_input : list Z;
  zc_avail_out : Z;
  zc_strm : zstrm
}.

Record ZRet : Type := mkZRet {
  zr_consumed : Z;
  zr_output : list Z;
  zr_strm : zstrm;
  zr_rc : Z
}.

Definition zret0 (z : zstrm) (rc : Z) : ZRet := mkZRet 0 [] z rc.


Record zhooks (St : Type) : Type := mkHooks {
  zalloc : Z -> Z -> SM St (option (blk * (Z -> Z)));
  zfree : blk -> SM St unit
}.
Arguments mkHooks {St} _ _.
Arguments zalloc {St} _ _ _.
Arguments zfree {St} _ _.

Definition init_u8 (init : Z -> Z) (base i : Z) : Z := wrap8 (init (base + i)).
Definition init_u16 (init : Z -> Z) (base i : Z) : Z :=
  wrap8 (init (base + 2 * i)) + 256 * wrap8 (init (base + 2 * i + 1)).
Definition init_u32 (init : Z -> Z) (base i : Z) : Z :=
  init_u16 init base (2 * i) + 65536 * init_u16 init base (2 * i + 1).
Definition init_u64 (init : Z -> Z) (base i : Z) : Z :=
  init_u32 init base (2 * i) + 4294967296 * init_u32 init base (2 * i + 1).


Record deflate_api (DS : Type) : Type := mkDeflateApi {
  da_deflateInit2 : forall St : Type, zhooks St -> ZCall ->
      Z -> Z -> Z -> Z -> Z -> SM St (option DS * ZRet);
  da_deflateSetDictionary : DS -> ZCall -> list Z -> DS * ZRet;
  da_deflateBound : DS -> Z -> Z;
  da_deflate : DS -> ZCall -> Z -> DS * ZRet;
  da_deflateEnd : forall St : Type, zhooks St -> DS -> ZCall -> SM St ZRet;
  da_compressBound : Z -> Z;
  da_compress2 : forall St : Type, zhooks St -> Z -> list Z -> Z -> SM St (Z * list Z * Z)
}.
Arguments mkDeflateApi {DS} _ _ _ _ _ _ _.
Arguments da_deflateInit2 {DS} _ {St} _ _ _ _ _ _ _.
Arguments da_deflateSetDictionary {DS} _ _ _ _.
Arguments da_deflateBound {DS} _ _ _.
Arguments da_deflate {DS} _ _ _ _.
Arguments da_deflateEnd {DS} _ {St} _ _ _.
Arguments da_compressBound {DS} _ _.
Arguments da_compress2 {DS} _ {St} _ _ _ _.

Record inflate_api (IS : Type) : Type := mkInflateApi {
  ia_inflateInit2 : forall St : Type, zhooks St -> ZCall -> Z -> SM St (option IS * ZRet);
  ia_inflate : forall St : Type, zhooks St -> IS -> ZCall -> Z -> SM St (IS * ZRet);
  ia_inflateSetDictionary : forall St : Type, zhooks St -> IS -> ZCall -> list Z ->
      SM St (IS * ZRet);
  ia_inflateEnd : forall St : Type, zhooks St -> IS -> ZCall -> SM St ZRet;
  ia_uncompress2 : forall St : Type, zhooks St -> Z -> list Z -> Z ->
      SM St (Z * list Z * Z * Z)
}.
Arguments mkInflateApi {IS} _ _ _ _ _.
Arguments ia_inflateInit2 {IS} _ {St} _ _ _.
Arguments ia_inflate {IS} _ {St} _ _ _ _.
Arguments ia_inflateSetDictionary {IS} _ {St} _ _ _ _.
Arguments ia_inflateEnd {IS} _ {St} _ _ _.
Arguments ia_uncompress2 {IS} _ {St} _ _ _ _.
