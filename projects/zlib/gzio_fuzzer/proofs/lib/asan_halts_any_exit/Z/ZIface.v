(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ZIface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import FMapPositive.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZIface () := KReplay.lz_vm "##M%I47Corelib4Init9Datatypes3nat00C!sE;7nat_indC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z6ZIface4parr!tX,7Numbers7BinNums1Z00!tv25Logic2eq00!tPh7arr_get!ssh<arr_blit_nat!w#<4bool!w$>4andbC56Stdlib6ZArith6BinInt1Z3le!sC?t!sC>add!sC<6of_nat!vrmin!tX>su!sC=8leb_spec!v_<8BoolSpec00!sl<2le!sB>tK!{d@1K!zQ?1!vCmlenK!y=A1!vF>t!vF%C4!sH&9micromega;ZifyClasses7rew_iff!sMB5mkrelC!||78iff_reflK!}B;1!t'B6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@Eapp!vv=list01I!sk5:ZM!sv,!w3$!xK$!#423!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!}}=8positive!sKI3!tfD3Op205!tbE3!sIE1K!w/A!sF=6option!yk8!t}63!wXF3!y'<8B!sJ&!sH6!|X-CZ!sT$Checker_sound!sXA=!sX0C!{h<4find!#6=A2!#5#8eq_ind_r!#86?2!#86lse!#9hA2!#;r<eq!#;r<4succ!#8p<eq!#<8A7reflect!#<744Znat5Nat2Z9is_nonneg!#6RA!z57!#6R:!zaE5Psatz06!sOK4!|h>3Pol!#=lA3!t6K!u\O1!}?I1!zd83notC35stdpp7tactics<f_equal_help!#3QD4!#53F!#7?F7!#HU75False!yS@8inj_!zd$!|[g;!#H|%_s!#I$i;!#Bd%_set".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition two8  : Z := 256.
Definition two16 : Z := 65536.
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

Definition swrap8  (z : Z) : Z := wrap8  (z + 128) - 128.
Definition swrap16 (z : Z) : Z := wrap16 (z + 32768) - 32768.
Definition swrap32 (z : Z) : Z := wrap32 (z + two31) - two31.
Definition swrap64 (z : Z) : Z := wrap64 (z + two63) - two63.

Lemma swrap32_id : forall z, - 2^31 <= z < 2^31 -> swrap32 z = z.
Proof. intros z H. unfold swrap32, two31. rewrite wrap32_id; lia. Qed.

Definition u32_of_s (z : Z) : Z := wrap32 z.
Definition u64_of_s (z : Z) : Z := wrap64 z.
Definition s32_of_u (z : Z) : Z := swrap32 z.
Definition s64_of_u (z : Z) : Z := swrap64 z.

Definition cdiv (a b : Z) : Z := Z.quot a b.
Definition crem (a b : Z) : Z := Z.rem a b.

Definition shl32 (x n : Z) : Z := wrap32 (Z.shiftl x n).
Definition shl64 (x n : Z) : Z := wrap64 (Z.shiftl x n).
Definition shl16 (x n : Z) : Z := wrap16 (Z.shiftl x n).
Definition shr (x n : Z) : Z := Z.shiftr x n.

Definition not32 (x : Z) : Z := wrap32 (Z.lnot x).
Definition not64 (x : Z) : Z := wrap64 (Z.lnot x).
Definition not16 (x : Z) : Z := wrap16 (Z.lnot x).
Definition not8  (x : Z) : Z := wrap8 (Z.lnot x).

Definition cbool (b : bool) : Z := if b then 1 else 0.
Definition nz (z : Z) : bool := negb (z =? 0).

Definition add32 (a b : Z) : Z := wrap32 (a + b).
Definition sub32 (a b : Z) : Z := wrap32 (a - b).
Definition mul32 (a b : Z) : Z := wrap32 (a * b).
Definition add64 (a b : Z) : Z := wrap64 (a + b).
Definition sub64 (a b : Z) : Z := wrap64 (a - b).
Definition mul64 (a b : Z) : Z := wrap64 (a * b).
Definition add16 (a b : Z) : Z := wrap16 (a + b).
Definition sub16 (a b : Z) : Z := wrap16 (a - b).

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
Definition bytez (z : Z) : byte := Z_to_bv 8 z.
Definition zbytes (l : list byte) : list Z := map zbyte l.
Definition bytesz (l : list Z) : list byte := map bytez l.

Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && zlist_eqb a' b'
  | _, _ => false
  end.

Lemma zlist_eqb_eq : forall a b, zlist_eqb a b = true <-> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b]; cbn.
  - split; reflexivity.
  - split; [discriminate|discriminate].
  - split; [discriminate|discriminate].
  - rewrite Bool.andb_true_iff, Z.eqb_eq, IH. split; [intros [-> ->]; reflexivity | intros H; injection H; auto].
Qed.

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
  induction l as [|x l IH]; intros a ofs j d.
  - cbn [arr_upd]. rewrite zlength_nil. unfold arr_inb. bcase.
  - cbn [arr_upd]. rewrite IH with (d := d). rewrite zlength_cons.
    unfold arr_inb. rewrite arr_len_set. rewrite arr_get_set. unfold arr_inb.
    assert (0 <= zlength l) by (unfold zlength; lia).
    bcase.
    all: try (replace (Z.to_nat (j - ofs)) with (S (Z.to_nat (j - (ofs + 1)))) by lia; reflexivity).
    all: try (subst; replace (Z.to_nat (?[u] - ?u)) with O by lia; reflexivity).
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
  ltac2:(KReplay.run1z_chk (kr_t_ZIface ()) [] "#26&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p200g0000S1!s-$OQ!s-$10S11f2O1g002:S12Q11f4O1Q12Q12g002XS13f7g0032S14!s0$4?S15f7f4f3f2f1f5O6f0O3g005QS16f8g0061S17Q17g006OS18f3f0O2S19g006lS1:f0g007IS1;f3g007fS1<f5O1O2O2O2g008FS1=!t4$0O3O2Q14f7f2Q1;f1g009SS1>f0f3O2O2S1?O3!sG%!sT$n010!s#$20000O3i201jpB1120i214sofs!s4$1i223src!s3$2i234d!sA'3i243dst!s3$4S1@i251npB0125Q11f1!vB&1f3!vL-:0S1A!ua%g00:RS1Bg00;6S1C!s<+;RS1D!u0%Q19O3Q18f4f1O2S1EQ16Q1BQ1Cf5f2O2Q1Df2f5O2Q13f:Q14f:f8f4O3S1FQ16f;Q!w&$f1Q1:f4Q1;f7Q1<g00;nS1G!vj'!sK$8g00<MS1Hf4O2S1I!sX$g00<kS1Jf:f8!sR%!w-%:f6Q1;f5Q1>f4f7!w%%KO3Q1F!vy3f1Q1Cf6!uD%AQ!t-'L!u=%!s6&Q1Df4Q1HO2Q1IO3S1MQ18Q1Hf5O2S1N!ul+Q1Hf6O2S1OQ1Df6!sX$S1PQ13f>Q14f>f<f8O3S1QQ16f?Q!yx'>8S1RQ1:f8Q1;f;Q1<Q!uu%S1SO2S1T!u{$!vE%8Q1Jf>f<!ud%S1U!ui%>f:Q1;f9Q1>f8f;!sB%VO3S1WQ1Q!ul8Q1Hf7O2S1Xg00>XS1Yf8Q!t?%Z!uF$D!s6&!sR$Sf8O2Q1TO3S1[Q1:f9Q1;f<!tz,O2S1\!v%'D!t]%=!uA/]O2S1^!ss$]f:O2S1_Q13fBQ14fBf@f<O3S1`Q16fC!v8%Q1R!yn%a!s3%Q1:f<Q1JfBf@O2S1bO2S1cO2S1d!u{%Bf>!tD&>f<f?!tb%eO3S1fQ1`!u{7Df;Q1;f>!tv/gO2S1hQ1Yf<Q!t2%i!uJ&!s6%!u8$bf<O2Q1cO3S1jQ1:f=Q1JfCfA!tC%k!v#,>Q1JfDfBO2S1lO2S1m!sg$lf>O2S1nQ13fFQ14fFfDf@O3S1oQ16fG!uy+Q1RO2S1pQ1aO2S1q!sR%BQ1;fAQ1>f@fC!tB%rO3S1sQ1o!u_9?Q1JfEfCO2S1tO2S1ug00?:Q1Df@Q1;fC!uz/v!{[%!s?'H!t0%wg00?a!#34$Q1DQ12f0i261xpB0126!s9%!#3P$@FQ1Df1!#63$xO1i271y!sM$7!sS%f@f@g00@dS1yQ12f@O2Q1v!t>&2f0!sy'HO1S1zO2g00A>!tI'!s%/;!sU0!s19;!sS'y!tl%Ad!tw+BGQ1;!tw%O4O2i281m!s]$8!#6'$fCfC!s^%fCO2!vB'Q1zg00BkQ10!tY-!{t%!tQ90!sk%Q1<f0O1O2!s>'GQ1H!sA'HO2O<OBO<f4O4Q1wp-0!tv+CPS1{g00D0S1|O1g00D\S1}Q!s3&E<S1~!sP%EZS20Q12f2O2S21f1g00F8S22Q12O1O4S23g00FVS24!s8$g00G4S25g00GXS!u,$!s;$HCS27g00HbS28Q28g00IBS29g00IbS2:Q!sQ&Q27Q!sG$Q!sB$JFS2;!tX%K1S2<!s1&TS2=g00L9S2>!yz$2?g00L^S2@g00MES2AQ12Q!sV$Q2>O2S2Bg00MhS2C!v;'S2DO3O4g00NKS2EO7g00NkS2FQ28O1Q25!ta7Q!tx9Q!ts$Q!t3$OMS2GQ2?O4Q2EO7Q!sw&g00P4S2H!se7f4O6S2IO8O8g00PX!sJ,9O2S2Jg00Q:f0f!z2%6!}{$Q13Q16g00Qlf0!#;f$RO3dg00RX!uY%f1O3O4S2Ki294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!yk$<i2=4__x!yy%=i2>4__p!sB%>!yi+!}U$Q1;f0!~=&Q1Cf1f2O2f4pB1000!s++12<!s+$=!s+$>f0Q13fHQ14fHfFfB!#@I$HfD!}s&>fBfEO2O2O3O3fBfEf1f>O5i2?7__arith!u'$?i2@2H3!s2$@!#5\%!#5Q,pQ1pO2S2LQ!#5&7ei2A2H!uY%Af0O!#:o$tf?O2S2MQ1y!su$O2S2N!t&87Q1Rg00S7S2OO2S2PO2S2Q!t::!t4,i2B1bn200212B!sK&1100!sX%i2C2b0!uH$C!s+$Bi2D2H!wA%D!tt+gf;O2S2RQ1iQ1jQ!#8{+mQ!#8^'!t|,2P!#8H$2SQ!#8+;uQ!u]62P!va&T!uMDQ2M!sh:!v7%U!shD!v230!v2'!v+/!u~,!va81!sU2i2E2H!#6?$E!v[%Df7!~g&VQ1ZQ1[Q!#?Y+^Q!#?6'!#?',a!u>$OQ1cO2S2WO2Q!#>J;h!wVI!yT%2Of1O2S2XO2S2Y!w`R!si'!#=q$2ZO2S2[!wk[!ss+!{/%\O2S2]!wvsQ!zlN!v2%^!zlU!v#%_!zl_!ut$`!zl~!zl=!zf,!{CJF1H!sZ$F!{B'3f6O2Q1LQ1MQ!#Jt+OQ!#J`'!#JU-!yU$TO2Q!#Ix$!#I\:X!|6I2XQ!#Gk$!|'b2Z!#4[%a!xmSZ!#4[%b!xm\Z!#4[%c!{c~!{cB\!ut&d!utS\!ut&e!ut\\!ut&f!{c~!{cGQ!#7AJ2XQ!#76g2Z!#3x%g!z1U!#3x$h!z1_\O2S2i!z1~!z1D!ut%j!z1U!ut%k!z1_!ut$l!#6n~!#6nj!#6i+!sUHQ13f6Q14f6!#_y$S2mQ16f!#TB$7Q19Q1:f0Q1;f3!#XQ-O2S2n!sG$8Q1Hf0O2S2o!sQ&Jf6f4!#]=-6f2Q1?O3S2pQ2m!v]4!tQ%!tF-2nQ1=!t_'O2Q!s]6S2q!s`+14f6Q15!sW$3f2f1Q1G!#cp$Q!sL$!v0$!#B=$!#Ex$!#Gt$3!s+$4Q10Q1@!#aW-1f5!#aa,SWS2rf8Q16f9!v3'8Q!#d<%T5S2sQ!#OO&t!u~%u!vQ'Q2tQ1<f6!vQ,vQ1=f8g00TSS2wf8f4f3Q14f8f2f1O3S2xO4S2y!#dx+8f!#UP$;f1Q!t8-zQ1>f0Q2t!#KE$S2{!sS$Q!sa%S2|!vL3}f8Q13f9f0Q16f:!u?'EQ1:!#M4$4!#bo$U`S2~f7O1!u&+30Q1=f9f5f1!tc'9f3Q1;f2Q1>f1!xY&3S31!sB%!sO$S32!xV3i2G1a!w:$GQ2r!v~$Jf8f4O2S33!s5$3f9!tl0!w,$4!un-3!#eV$35!u,'Q34Q1<!t~$!t|&6!zS,!sQ$7!sQ$f0!zL,!u4%!u7%!t%-8!uD$Q3!uE+9!sS$Q2w!uJ$4!sa&f!sB$:O4f1!#i62!u2+30!s+$!tI%Q1Jf9f5O2S3!#c4$3<O2Q31Q!v@3S3=O3i2H1z!vC$HQ!z5/g00V?S3>!#hl$!y\$f4f3!|,%x!y@%!}v%3?!s}3@!xj&!tn,6Q3<O2S3AQ39f0!u<23=O3!wm/g00V\S3B!{1'1!wr1!sk$!t%,>!#jB$!wL$!#i3$Q!un%O2Q3:!uk4!v`:!zZ2!x,+!vZ;!u$&HQ1AQ!}=%!#hw%!s3'D!|<&Q2uO3Q35!#iA,;f5!xv/C!#l?'Q3CO!u`$<Q16f=!tf%f!#l2'Q1;f7!s`/DQ1<f:O!#l<-!ux&1Jf<f8O2S3E!xq%F!zI%<f6!{'$CQ1>f4Q3D!z:%!t=+3>f7!#k^$!{:'7O2Q1:f7Q!sp%!sm+f5!#WD$<!#n6%3G!w-C=!|t+!t2'!#nY'!xZ%:!~c,Q!u#0KO3Q!t-3!#k1';f6!v2/H!#n/$!#Ia9@Q16fA!tW'!#m0'Q1;f;!sl/IQ1<f!s2$O2S3JO!#m<1@f!{4$K!sE%L!ty%@f:!sq&9!sq,Q1>f8Q3I!~B'M!tO+3>f;!#lh$!w1';O2S3NQ1:f;Q!t&%!t#+f9!w4%@!#oN%3O!}&3P!w75!u^+8!t8'!#on'!w7%>!w7/!u</VO3Q!t15Q!#Lg'A!t}+R!{;'!s6$!#le%HO2Q3NO3S3S!uQ&!vM$T!{j-Hf=O2S3UQ1Df=!#Vx$3VQ13fDQ16fE!wh0<!vu&?!wh/WQ1<fB!wh'XO2S3Y!sY0JfDf@O2S3ZO2S3[O2S3\!uY%Df>!sx&=!wo1<Q3W!wo']!tV+3>f?!#nR$!xq&?Q3Z!wd,Df>f=!wd%D!#pz%3^!vY3_!wd5!uZ+8!t,%S3`!uc'f?!wg&B!#;]-aQ!u70eO3S3bQ!t:5c!#t4,>O2S3dQ1A!t2'e!wG%!uH'D!#r+$Q3`O3S3fQ18f@!w`%g!ws+fA!sm%hQ1Df>fAO2S3iQ!#c/$6fI!wq0@!vw&C!wq/jQ1<fF!s2%kO2S3lO2S3m!s\0JfHfDO2S3nO2S3oO2S3pO2S3qQ14fHfB!s~&A!ww1@Q3j!ww'r!t\+3>fC!xi%s!t2,CQ!t%%t!w~'HfBfAO3S3u!s4%!#s&$3v!vm3w!x%5!uj&!x|%!#r$%!ww%F!ww/xQ3p!t:+Q1rO3S3yQ!t05z!ww&fBf?O2S3{Q1Yf@Q!vJ%|!wK$D!s6&Q1CQ3kf@O2Q3lO3S3}Q1:fA!v<&D!v</<f!#y3&3~!x:'D!vg+E!wg-40Q1<fH!s2%!s'$!t6$41fBO2S43Q13fLQ16fM!un$!#y&,DQ1JfLfHO2S44O2S45O2S46O2S47Q14fLfFQ1;Q40Q1>!#i<$G!tF,!x#&48!t%+3>fG!xt$49!t2,GQ!t%%:!x#'LfFfEO3S4;!s4%HfDO3S4<!vu24=!s73>!u:,!u7-;fG!x'&J!x''S4?O2S4@Q46!tA+!vS%1>fDfG!u0'AQ!tD5B!#xd&C!w0&F!w[1I!w,%CO2S4DQ1YfD!uV&E!wh&!s6%!wG$4fDO2Q45O3S4FQ1:fEQ1JfMfI!ts%G!xE,FQ1JfNfJO2S4!wT$I!sg$HfFO2S4JQ13fPQ16fQQ!#{,$PfJ!tm&I!|`1HQ1;fK!wk5K!sd&!wk$K!x`%L!vf,KQ1JfPfLO2S4MO2S4N!wt'PfJfIO3S4O!s4%LfHO3S4!#:M1S4!#_J1S4R!t@+!t4+!tk&!wt%N!wt,SO2S4TQ1a!tA+!uP%1>fHfK!u9'UQ!tD5V!wt'GQ1JfOfKO2S4WO2S4XQ1YfKQ!uD%Y!w,&!s6%!vy$MfKO2Q4NO3S4ZQ1:fLQ1JfQfM!ta%[!wb,MQ1JfRfNO2S4\O2S4]!sg$\f!t%$^Q13fTQ16fUQ2LQ14fTfN!wb&M!wb1LQ1;fO!wb5_!sd%!wb%O!wK%`!v++TfNfMO3S4a!s4%PfLO3S4b!v%3c!s73d!s}+!wG+!tP&!wG%R!wG%S4eO2S4fO2S4gQ1p!tD+!u8%1>fLfO!ty'hQ!tG5i!wJ'NQ1JfSfOO2S4jO2S4kQ1YfLQ!t/%l!vm&!s6%!va$efLO2Q4fO3S4mQ1:fMQ1;fP!tn&S!y7,n!wT,!te$Q!sI&T!u9'oO2S4p!s{$o!wp%qQ13fXQ16fY!w^&XfR!w^&Q!w^1PQ1;fS!w^5r!sd%!w^%SfPO2S4s!v@+XfRfQO3S4t!s4%TfPO3S4u!v=3!#8}24w!s}+1a!st/!th%1>fPfS!tQ'xQ!sw5y!w6'OQ1;fR!v%&U!v%'zO2S4{g00W:!u''|g00W\S4}Q13Q12!s=$3Q4sO2S4~Q3>fTfQO2S50Q16Q!sL+UfRO3S51Q13f\Q16f]!vg&\fV!vg&U!vg1TQ1;fW!#:8,5!#<8$53O3S54!sj%!#<f$!um&\fVfUO3S55!s4%XfTO3S56!uj257!s738!t_5fU!tR$fW!tB%9O3S5:Q!sr5;!v^%!uZ$VfSO3S5<g00X?S5=fZ!#z$%HQ1<fZ!u;%>!$,D-XdS5?Q1|g00YDS5@g00Z0S5A!sD%ZYS5B!s1%[!s-'c!v++Cg00\AS5DQ12Q2~!$2r&5EO3Q!s;%1GO2S5FO3S5Gg00\jS5HO2Q1{Q1|O1O3Q!$-V%Q23Q!$,{%!$'c\]VS5I!$'c+S5JQ!$+__!$,}$BQ!$,m$!xt-KO3S5LQ!$+x-S5M!t;,IO8S5NO8Q2JQ2KpB2129!s+$:!s+$;pB012<!s+$=!s+$>S5O!$'6,!x9$0f1O3S5PQ1CQ2z!$'5-S5Q!$'8:S5R!$';$^Q14f^fXQ1;Q5!{3$!yi$Y!~t45S!sP,fW!sO$fY!sB'!z{$UfVfYf2fRO5!u5$?i2I4cstr!s4$IS5V!|`1!|#,Q1R!|$%55!zv6W!s73XQ5;O3ei2J1!#c9$Jf0O1g00^=Q5<O1S5Yg00^VS5ZQ12f\!|9&O2S5[Q5[Q53Q59!$7$%]!v@%Q5[O2S5\Q!{q&5!$8g-!zC%!zA+1~!xU$1f1Q!$5l$3O2S5]O4S5^!z[,!yHE5Lg00_3S5_!s:$?Q!$4^,g00_V!y^+`Q!ya%aO3O3Q5I!z1,!sb+5`O3O3S5b!$3x'!yiEi2K4__x!#[X$K!ug-!#bC$;Q1;f0!#5@01Q38!#AX$;f0!s7$f!y7&!yz4Kf0fYfVfWO!$1H$?!xu%O8S5c!xw<2O!xw>d!s73e!xw'L2n!#i,$Lf0O1i2M1rn10212B12M01021112J11125!#lj&212Mi2N2H6!s_$Nf!$0Z%4zfOO2S5fQ4|Q4~Q!#8k'!#8_&!#7%'TQ!#6e7gO3f1Q5<!ya,!}h-!yd5!yJ/!#4'^5aO3S5hQ!$9m6!t$Y?Q2@!zi+!yw$S5i!t$4!$:j85O6S5jO8!#52MK!#58&k!vN1C!z&%38O2S5l!#da$D!#l[$2z!}2%mO2f5!$9Y?K!#5M&n!#5M&!#4~&ZfVO3S5oO3S5pQ1<f\O1fVfYf6fBO6!zx/S5q!xp&XQ5g!#p=&J!yO$5YQ!sD+e!sD-!zN$!zIG!zC,!#t;-1!$+Z<O2H5!s[$O!zx+jfNO2S5rQ4lQ4mQ!#Dl'4pQ!#DE2!#Cj,4sQ2PO2Q4t!#BR45s!s73tQ!#Bf%4{!|/;!~55f1!t1%!~48!tB4vQ!#@9%5<Q!#9&@!s{=!#XK1S5x!#31$!wy2!}X85?Q1|Q5@Q5!{b%F!s/'!#@M&!#@P&1O2S5yQ5E!#7=$!#@?8!#8|$!s+%5]f2Q!$G\'f1!s2,S5z!~eBg00`;S5{!}h85JO6!~Ka!$GK$=!s%$>!uR'|Q2GQ2B!#@I'}!#3We5|!su+~!suC!#Ab,!#3S$!#3WV!xJ1Pg00`_S6!#3/%Q1Cf3!#3Z&3!#lL$CQ2tf4O2f7!#3Y1!#3eCf0Q5UQ1Jf^fZO2S6!#3O$2f:f>fRO8!#3S/62!#;K>!{@<6!#vI1S64!{@-!#3uUQ!#;0=vQ!#:l,!#55&x!#5S>64!#5S~!#5S%!#5M+!#6&IP2H4!s[$P!#6&'WfGO2S65Q4YQ4ZQ!#XF'4]Q!#X%0QQ4_Q!#Vc366Q!#Vc&4g!#6>%!#Uz567!#6&$k!#79CQQ4rQ!#S:368Q!#S:,!t5%!#Ry569!#79GQQ54Q!#Pa36:!sE,!#@^56;!#@^3Q5OQ!#J^2fWO3S6<Q5oO3S6=!#J%2!{['>!t^5!#IU26?Q6!#7Q41yf\Q56O2S6@!sj5!#DH26A!sj-!{{q!vM+U!vM9B!vM6kQ5nf0Q6=!#?F3S6C!v?1D!t4&?Q6B!u{4!uq'6A!sD-!|t~!|t&Q!#?9E!z~$!#>m36EQ!zZP!{?4FQ!z>,!xg7!#=~26G!yS7!s`6!#6F4H!yI}FQ!y,,!x2+G!xP@H!xP~!xP5!sUMP!sUQ@!#6o'CfCO2S6IQ4EQ4FQ!#ls'4IQ!#lV/2SQ4KQ!#ju36JQ!#ik%4X!#7ZCT!#7Z8KQ!#f2%!#76ET!#768L!#F}JT!#6j8M!#FZ-!#P-~!#P-'!#BS$h!#Oxf5i!#Pl8!#OOY6N!uo1Df1Q5l!#B`$5mf2!#O;K6O!#:&&6<Q5TO3S6P!#O0?!wo5!#9{3Q!#JN?Q6NQ!tD,5o!tD&R!#PN@6S!tG5!#:X3T!#CU{6M!#CU,!#<x&6Q!#CU6!#45'T!#CU~!#CU3!#9_FT!#9_8U!}OQ!#9_3V!}O-!wn7!#9_3W!y77!s`6!#9_4X!xP}V!xP/!x2'W!xP@X!#I#~!#I#X!sU$!#Hy$!#HoEU!#8;8YQ!#HKLU!#8;8Z!#@KJU!#8;8[Q!#Gc66NQ6OQ!#C~2\!sv5!#4B3]!#@jDU!#3[8^!#@j|[!#@j-!#3[&]!#@j?^!#F<~!#F<WU!#3[8_!xoQ!#3[3`!#F<;U!#3[8a!xPJ!#3[4b!xP}`!#F<6a!xP@b!#F<~!#F<~!#F<5!sUM!$y+%Df?fBO2S6cQ3|Q3}Q!$9~'42Q!$9L&!$7;02OQ4?O2S6d!$6y$!$6`66e!zI%D!#Gh=!$3C02OQ4SO2S6f!$/{$!$2h66g!#G{D!$/x02OQ4fO2S6h!#qa$!#XF7!#H6E!$+>,2X!sq&!#X&6j!}8B!#qF'b!#T?8k!#H>>!#H;1!$#Db!#pA$B!#GG3!#}zP6l!tp-xQ!#}\=6mf0Q5pfVfYfF!#Yd4n!v@&XQ6k!}c5!sD'e!sD-!#awq!wa'e!wa9o!#3]'!tx-o!tx@o!#9/~!#9/N5tQ!zYEvQ!z=,!u<+x!wT?64!wT}vQ!w86x!w8?64!w8~!w85!#DLo!#ey,6h!#ey=p!#4YD!#e],2X!#e]=q!x~B!#ar'c!{v9r!#D\5lQ!~C$!#e%%!~C6s!t&&?Q6r!#=$<A!sD-!#d?yf!uK9t!z1+!tx-t!tx@t!~C~!~CP6EQ!xCEFQ!x#,!#`l-!wT>H!wT}FQ!w8-!t\-t!t\@t!#C4~!#C4~!#C42Q!#b@?6JQ!#A#F6KQ!#@PF6L!#8QD6M!#8Q-!{h'Q!#8Q7!#Yk+!#8Qz6M!#8Q-!t\-o!t\@!#<c~!#<cO6U!w8FV!w8/!#XS+!w8?X!w8}V!w8/!t\-o!t\@!#<c~!#<c~6YQ!#<?GZ!#6VE[!#6V-!zj']!#6V?^!#6V|[Q!#:h5]!#6V?^!#:h~!#:hR_!w8F`!#:h6a!w8@b!w8}`!#:h6a!w8@b!#:h~!#:h~!#:h5!#VvQ!sUM!%O]%Df>!$t-$6uQ3eQ3fQ!$ob'3hQ!$oP/3qQ!$m}-s!#U]%!$mj%3u!$lJ46!s72Q!$l[%3{!#Xb=16fMQ47Q!$j8,!$j/$2OQ!$i}%4;!#Xg5!#_,3xQ!$h]%!#X{?!$g=&!$fb,!$fY$2OQ!$fF%4O!#Y$5y!s73z!#z9MLQ!$c=,4`Q2XO2Q4a!#K^5{!s73|!#z]M!$C$3Z!$C$96}!s73~!$C$ZZ!$9i97!%%J1S71!$C$L!s{<!%1J273!#wX7!$P9?!t+=4!s735!#qk{71!$;l573!$;l>75!#w=~!#w=W!z/4\!z/:7!w247!z/[\!x+;8!s739!z/M!s{<:!s73;!#xP7!$Bu@!t+<!#5'27=!z/}9!z/7;!z/@=!#xt~!#xt~!#xt&QQ4_Q!#6R37>Q!$BAQ!#6-37?!$:AO!#5c4@!$:A@!#5?4A!$:AI!#4s4B!#s'{7@!#s'57A!#s'>7B!$?k~!$?k\!#4O4C!xPQ!#4+3D!xPB!#3`3E!xPK!#3<3F!xP}D!xP7E!xP@F!$?k~!$?k~!$?k6!$?aJ!#DN37G!$?aR!#4V4H!$?aR!#4V4I!$58O!#4V4J!$58@!#4V4K!$58I!#4V4L!#;B|J!$5857K!$58>7L!$:b~!$:b\!#4V4M!xPQ!#4V3N!xPB!#4V3O!xPK!#4V3P!xP}N!xP7O!xP@P!$:b~!$:b~!$:b/!#3<4Q!$:bR!#3<4R!$4qO!#3<4S!$4q@!#3<4T!$4qI!#3<4U!#;B|S!#;B6T!#;B?U!$:C~!$:C\!#3<4V!xPQ!#3<3W!xPB!#3<3X!xPK!#3<3Y!xP}W!xP7X!xP@Y!$:C~!$:C~!$:Ce!$::?6xQ!$9cF6z!#w3H|!#w3H~!#ryD71!$0^573!$0^>75!#ry{71!$0^573!$0^>75!#w3~!#w3Q77!w8F9!w87;!w8@=!w8}9!w87;!w8@=!#w3~!#w3~TQ7>!#w3G7?!#ryD7@!#ry57A!#ry>7B!#ry{7@!#ry57A!#ry>7B!#w3~!#w3Q7C!w8FD!w87E!w8@F!w8}D!w87E!w8@F!$2u~!$2u~!$2uS7G!#:hG7H!#:hG7I!#6VEJ!$-c57K!$-c>7L!#6V|J!$-c57K!$-c>7L!#:h~!#:hRM!w8FN!w87O!w8@P!w8}N!w87O!w8@P!#:h~!#:h~TQ7Q!#:hHR!#6VES!#6V6T!#6V?U!#6V|S!#6V6T!#6V?U!#:h~!#:hRV!w8FW!w87X!w8@Y!w8}W!w87X!w8@Y!$2u~!$2u~!$2u~!$2u7!sUM!&H%'3RQ3SQ!&$s'3UQ!&$_2!&$/$2OQ3[O2S7ZO2Q3]Q!%~Z;3aQ!sJ%!%}{57[!xi$3d!$4aB17Q!%|X$2OQ3oO2S7\O2S7]Q3rQ!%zy;3xQ7\O2Q!%zL67^!tH%!$4oC1!&[&,45O2S7_O2S7`Q48Q!%wB37a!s[+4@Q7_!$fz97b!}Z%!$4}C2Y!%/d77cQ!$59'T!$3z%!$g357d!t5%!#oMD[!$vs77eQ!%@d-Z!$Yi97f!#8YD!#^1$[!$w?77gQ!$-$&1a!t5&!$Z,57h!#5/A!#]B$[Q!$wc67i!sE,!$W|57j!#41'>!ss5!$w`27kQ7j!#4M;!s`/!$w`27l!s`-!#6Gq!uX'_!uX9m!uX+!%?:%7kQ7m!#6c<l!sD-!#:u~!#:uF!yT-!$w|37nQ!y0P!ym4oQ!xl-!x26!$?u27p!xlJ!$w|37q!xl}oQ!xP-!x2'p!xP@q!xP~!xP5!#EWo!#4d$]!#4d8r!#4d/\!#4d:s!#4dJ]!#4d8t!#4d/\!#4d:u!zZH]!#4d8v!sE,!~27w!#4d8]!#4d8xQ7w!zvB]!#4d8y!s`-!zvr!uX'`!uX9z!#4d3xQ7z!{:=y!sD-!#4d~!#4dL]!#4d8{Q!y0P!ym4|Q!xl-!x26!#4d3}!xlJ!#4d4~!xl}|Q!xP-!x2'}!xP@~!xP~!xP5!#Is~!$43H^!#D0780Q!#CdL_!#5~781Q!#C@L_!#5Z782!#<jJ_!#56783!#<j-\!sW5!#4r284!#<jD_!#4r785!#<j{83!#<j-!#70%84!#<j>85!#B<~!#B<W_!#4V786!xPQ!#4V287!#B<;_!#4V788!xPJ!#4V389!xP}7!#B<588!xP@9!#B<~!#B<~!#B<&`!#3<8:Q!#ApL`!#3<8;!#;BJ`!#3<8<!#;B-\!sW5!#3<3=!#;BD`!#3<8>!#;B{8<!#;B-!#3<&=!#;B>8>!#@l~!#@lW`!#3<8?!xPQ!#3<3@!#@l;`!#3<8A!xPJ!#3<4B!xP}@!#@l58A!xP@B!#@l~!#@l~!#@l5!sUM!$43E!#_@,6d!#_@<8C!z5%!#_@>!#^|,6f!#^|<8D!#B>D!#^`,6h!#^`<8E!#60D!#^D,2X!#^D<8F!|fB!#[N'h!#Mh78G!zP+!${<%7kQ8G!zP<7l!sD-!#]Hyk!tx9H!tx7H!tx@H!#5t~!#5tN7nQ!wpEoQ!wT-!u<'p!wT@q!wT}oQ!w8-!t\-H!t\@H!#@r~!#@r}!#[l,6h!#[l<8I!}pFt!}p0!#[P:8J!x~C!#XZ&i!{v9K!{v4xQ8K!wd=y!sD-!#ZTyl!tx9L!tx7L!tx@L!}p~!}pQ{Q!wpE|Q!wT-!u<'}!wT@~!wT}|Q!w8-!t\-L!t\@L!#?N~!#?N~!#?N2!#Y<@80Q!#=`F81Q!#=<F82!#7~D83Q!#<T484!#7~>85!#7~{83Q!#<8484!#7~>85!#<8~!#<8Q86!w8F7!#<8588!w8@9!w8}7!#<8588!w8@9!#<8~!#<8~TQ8:Q!#;lF8;!#6VD8<Q!#;+48=!#6V>8>!#6V{8<Q!#:h48=!#6V>8>!#:h~!#:hQ8?!w8F@!#:h58A!w8@B!w8}@!#:h58A!w8@B!#:h~!#:h~!#:h5!#S8Q!sUM!%Cj$!%C`D!$5g$!%C43!$5CK!$5,$!%B`38MQ!$4aQ!$|d38NQ!$4=Q!$pN38OQ!$3qQ!$pN38P!$,CO!$pN38Q!$,C@!$pN38R!$,CI!$pN38S!#j,|Q!#j,6R!#j,?S!$2m~!$2m\!$pN38T!xPQ!$pN28U!xPB!$pN28V!xPK!#^&3W!xP}U!xP7V!xP@W!$2m~!$2m~!$2m/!#3<4XQ!$2IQ!#3<4Y!$'sO!#3<4Z!$'s@!#3<4[!$'sI!#3<4\!#j,|Z!#j,6[!#j,?\!$1E~!$1E\!#3<4]!xPQ!#3<3^!xPB!#3<3_!xPK!#3<3`!xP}^!xP7_!xP@`!$1E~!$1E~!$1E^!#@l4a!$1ER!#4V4b!$1ER!#4V4c!$'sO!#4V4d!$'s@!#4V4e!$'sI!#4V4f!#;B|d!#;B6e!#;B?f!$1E~!$1E\!#4V4g!xPQ!#4V3h!xPB!#4V3i!xPK!#4V3j!xP}h!xP7i!xP@j!$1E~!$1E~!$1E/!#3<4k!$1ER!#3<4l!$'sO!#3<4m!$'s@!#3<4n!$'sI!#3<4o!#;B|m!#;B6n!#;B?o!$1E~!$1E\!#3<4p!xPQ!#3<3q!xPB!#3<3r!xPK!#3<3s!xP}q!xP7r!xP@s!$1E~!$1E~!$1E~3fLQ8MQ!$0yF8N!#qsHO!#qsHP!#maEQ!#ma6R!#ma?S!#ma|Q!#ma6R!#ma?S!#qs~!#qsRT!w8FU!w87V!w8@W!w8}U!w87V!w8@W!#qs~!#qs~TQ8X!#qsHY!#maEZ!#ma6[!#ma?\!#ma|Z!#ma6[!#ma?\!#qs~!#qsR]!w8F^!w87_!w8@`!w8}^!w87_!w8@`!$,]~!$,]~!$,]Ta!#:hHb!#:hHc!#6VEd!#6V6e!#6V?f!#6V|d!#6V6e!#6V?f!#:h~!#:hRg!w8Fh!w87i!w8@j!w8}h!w87i!w8@j!#:h~!#:h~TQ8k!#:hHl!#6VEm!#6V6n!#6V?o!#6V|m!#6V6n!#6V?o!#:h~!#:hRp!w8Fq!w87r!w8@s!w8}q!w87r!w8@s!$,]~!$,]~!$,]~!$,]7!sUME!sUQ!+h5+Q3HO!+ESI2OQ3J!+BV&3MQ!+CG3!+BM+!%@$D!sv&XO2S8t!+>e$!%@$6!+>Y%!%?\G!sy&lO2S8uQ3pO2S8v!%?\7!&M%K!$Pv$46O2S8w!%?,78!&L`M2a!$yW8y!&-dMb!$mA8z!&-dMb!$mA8{!&%:JbQ!$mA7|!&Cp-!'we%5[Q5[fUQ59Q!'wHH!'GZa5`!'pTr5a!sr4!+$4@Q5IQ!'wr'!'H+P!v5-Cf2f1O2S8}!'pA$2tO2S8~!'~w%2Q!+\I&3!+\I&!'H=@!'ww&!&tt4O8!xI5!$r3290!&OG7!''[f!'j49!w_C5I!'iS,91!'jab?!'jL/!sraB!'vz+2?!'~<$92!t$4I!'j0Q>!++j21f0O3S93Q!'j-'8}Q8~!'N63!x}7>f0Q6R!y$$2!y$$!'L[094!y%5!$wT29!&TD|8|!&M;-!'|x~!'|x1?!'|x$96!'pJ09!y#m92!'|{$98!'T7h!'|]5!+'m$S99!+`b&!+g%$8f3O2S9:!'THJ!'cz/YfV!'cz%9;!y@1<!wy%90!&83>9!&Y&~!&Y&Xb!$|:79=!#;IP!$hE29>!#;I-!'z@Gy!s/'EQ5FO3S9?!'z-3S9@!{O,!'ybBQ91!'[o`|!#</mB!'y+/!'x_3!{T`93!'xO$!+hW&f4O2f6!'x?O6RQ6!{C%2f:f>O7!{B1A!x_5!$N'29B!#;_6!#6>5!%%B39C!#6>{9>!&Be59B!}X@C!&Be~!&Be~!&Be&c!#G=79D!&BeMc!#G=79!'onKc!#G=79!'on-!~rIB!s+$CQ5yO3Q!~o8G!~op!+'TE}!}suDf2!+o^$Cf4f2!}sU=!}s@H!w`5!#FT3I!&ADDc!#A38J!&AD{9!'sw-!#<M'I!&AD>9J!&Fn~!&FnWc!#<M8K!|YQ!#<M3L!&Fn;c!#7E8M!xPJ!#7E4N!xP}L!&Fn59M!xP@N!&`\~!&`\~!&`\Yd!#Xv79O!#XvMe!#8_8P!#XvMe!#8_8Q!#DSJe!#8_8R!#DSC!#LMrBQ2@Q96!#CZf98!#S18!'y?Y9S!'y?20Q99!'y?$9:f1!'y?K9Tf0Q!'y2+!#Kx'!tN$!'y25e!#8a8U!#X7?Q9SQ!t7%R!t7@S9V!t:5!#9;3W!#D0|R!#SHC!#KN5G!+FH<!z?cDQ2GQ5`!z?J!#@@D9!#Jkq!,#`$2O2S9X!#_I&f!uw$CQ1;f3Q34O2!#@3X!y>-1f2f6!#@72Y!wy&U!#Hn?W!#SH~!#SHWe!#=y8Z!#5sP!#=y3[!#5s,!|T7!#=y3\!#N@7!s`5!#=y4]!}6}[!#N@6\!xP@]!#N@~!#N@~!#N@&f!#<_8^!#N@Mf!#<_8!'wrKf!#<_8`!#N@6!#7r$Q!#]g2a!sv5!#8s3b!#E+Df!#8A8c!#E+|!'x9-!#3['b!#E+?c!#JV~!#JVWf!#3[8d!xoQ!#3[3e!#JV;f!#3[8f!xPJ!#3[4g!xP}e!#JV6f!xP@g!&jF~!&jF~!&jF~3fLQ8!&jFH8y!&V\G8z!&V\G8{!&RJD8|!&RJ,!#v`g!#g7a!#n}%?!#tp8!#tnV!#[C$!,~\J6=!#tV&!'pL19h!{K&0!&U_>9!&m[|8|!&U_,!#op,!&U_=9!&m[~!&m[R9=!zME9>!&Yq59B!w8@C!w8|9>!&Yq59B!w8@C!&Yq~!&Yq~TQ9D!&YqG9!'u@E9!'u@-!|H+I!&U_>9J!&U_{9!'u@-!#ck-t!t\@!&Yq~!&YqO9K!w8FL!&Yq59M!w8@N!w8}L!&Yq59M!w8@N!&m[~!&m[~!&m[S9O!#=}G9P!#=}G9Q!#6VER!#6V,!#K;&9U!#6V?W!#6V|R!#:h-h!t\,o!t\@!#:h~!#:hPZ!w8F[!#:h6\!w8@]!w8}[!#:h6\!w8@]!#:h~!#:h~TQ9^!#:hH!'u@E9!'u@-!|H+b!#6V?c!#6V|!'u@-!|H+b!#6V?c!#:h~!#:hRd!w8Fe!#:h6f!w8@g!w8}e!#:h6f!w8@g!&m[~!&m[~!&m[~!&m[7!%\fE!$Rq$!'xt\!$Rf$!%\f39i!$RfR!%Bx39j!$RfR!%6b39k!$RfR!%6b39l!$>CO!%6b39m!#xn@!$1s,!#US~!#US$!+R4$D!$=dgD!$M;9!$L9]!$2f%!+%C$9nQ9X!$L-TJfN!#xu<!wi%!%:t29o!$=MI!%:t39p!#n3|m!#n36o!#n3?p!$H#~!$H#\!%:t39q!|bQ!%:t29r!#s]-!$Bw4!%:t39s!xPK!%:t29t!xP}r!xP7s!xP@t!$Bw~!$Bw~!$Bw/!#7N4u!$BwR!#7N4v!$9DO!#7N4w!$9D@!#3<4x!$9DI!#3<4y!#ml|w!#ml6x!#ml?y!$>n~!$>n\!#3<4z!xPQ!#3<3{!xPB!#3<3|!xPK!#3<3}!xP}{!xP7|!xP@}!$>n~!$>n~!$>n^!#D~4~!$>nR!#4V3:0!$>nR!#4V3:1!$/yO!#4V3:2!$/y@!#4V3:3!$/yI!#4V3:!,P_|:2!#;B5:3!#;B>:4!$5K~!$5K\!#4V3:5!xPQ!#4V2:6!xPB!#4V2:7!xPK!#4V2:8!xP}6!xP77!xP@8!$5K~!$5K~!$5K/!#3<49!$5KR!#3<4:!$/ZO!#3<4;!$/Z@!#3<4<!$/ZI!#3<4=!#;B{:;!#;B5:<!#;B>:=!$5+~!$5+\!#3<4>!xPQ!#3<3?!xPB!#3<3@!xPK!#3<3!,YJ|:?!xP7@!xP@A!$5+~!$5+~!$5+~3fLQ9i!$5+G9j!#v,Hk!#v,Hl!#qsEm!#qs6o!#qs?p!#qs|m!#qs6o!#qs?p!#v,~!#v,Rq!w8Fr!w87s!w8@t!w8}r!w87s!w8@t!#v,~!#v,~TQ9u!#v,Hv!#qsEw!#qs6x!#qs?y!#qs|w!#qs6x!#qs?y!#v,~!#v,Rz!w8F{!w87|!w8@}!w8}{!w87|!w8@}!$1o~!$1o~!$1oT~!#:hG:0!#:hG:1!#6VD:2!#6V5:3!#6V>:!,=n|:2!#6V5:3!#6V>:4!#:h~!#:hQ:5!w8F6!w877!w8@8!w8}6!w877!w8@8!#:h~!#:h~TQ:9!#:hG::!#6VD:;!#6V5:<!#6V>:=!#6V{:;!#6V5:<!#6V>:=!#:h~!#:hQ:>!w8F?!w87@!w8@!,D[|:?!w87@!w8@A!$1o~!$1o~!$1o~!$1o7!sUM!'xLM8tQ!'xA;!'wuN8uQ7\O2S:B!%_47!'wFN2XQ7_O2S:C!%_47:D!&i4Mg!%,<7:E!&OFMh!$o[7:F!&OFMh!$o[7:G!&ItJhQ!$o[6:H!&It,!$3L6@!$3L~!$3L1D!%J2r!$4@5!$3L`9XQ9n!$3BL=!$3BF!w_%!$sD2:I!&M|D!s`%!$sD2:J!&M|{:H!&M|,!$Z/&:I!&M|>:J!&SN~!&SNWh!$sD7:K!|XQ!$sD2:L!&SN;!sW%!$@X2:M!xPJ!$sD3:N!xP}L!&SN5:M!xP@N!&SN~!&SN~!&SN&i!#7D8O!&SNMi!#7D8P!&M|Ji!#7D8Q!&M|,!%K20i!#3<8R!&M|Di!#3<8S!&M|{:Q!&M|,!#3<'R!&M|>:S!&SN~!&SNWi!#3<8T!xPQ!#3<3U!&SN;i!#3<8V!xPJ!#3<4W!xP}U!&SN5:V!xP@W!&m<~!&m<~!&m<Yj!#Dt8X!#DtMk!#4V8Y!#DtMk!#4V8Z!#;BJk!#4V8[!#;B,!%520k!#4V8\!#;BDk!#4V8]!#;B|[!#@l-!%52%:\!#;B?]!#@l~!#@lWk!#4V8^!xPQ!#4V3_!#@l;k!#4V8`!xPJ!#4V4a!xP}_!#@l6`!xP@a!#@l~!#@l~!#@l&l!#3<8b!#@lMl!#3<8c!#;BJl!#3<8d!#@l-a!sW5!#3<3e!#;BDl!#3<8f!#;B|d!#@l-!#3<&e!#;B?f!#@l~!#@lWl!#3<8g!xPQ!#3<3h!#@l;l!#3<8i!xPJ!#3<4j!xP}h!#@l6i!xP@j!&m<~!&m<~!&m<~3fLQ:D!&m<G:E!&YRG:F!&YRG:G!&U@D:H!&U@,!$wI&:I!&U@>:J!&U@{:H!&U@,!#Y`,!&U@=:J!&YR~!&YRQ:K!w8FL!&YR5:M!w8@N!w8}L!&YR5:M!w8@N!&YR~!&YR~TQ:O!&YRG:P!&U@D:Q!&U@,!|H+R!&U@>:S!&U@{:Q!&U@,!#Vl,!&U@=:S!&YR~!&YRQ:T!w8FU!&YR5:V!w8@W!w8}U!&YR5:V!w8@W!&m<~!&m<~!&m<S:X!#:hHY!#:hHZ!#6VE[!#:h-!#G~%:\!#6V?]!#6V|[!#:h-h!t\,H!t\@!#:h~!#:hP^!w8F_!#:h6`!w8@a!w8}_!#:h6`!w8@a!#:h~!#:h~TQ:b!#:hHc!#6VEd!#:h-!|H'e!#6V?f!#6V|d!#:h-h!t\,L!t\@!#:h~!#:hPg!w8Fh!#:h6i!w8@j!w8}h!#:h6i!w8@j!&m<~!&m<~!&m<~!&m<7!%>3E!$1p$!'ss\!$1e$!%>33:k!$1eR!$x33:l!$1eR!$ku4m!$1eR!$ku4n!$$3O!$ku4o!$$3@!$ku4p!$$3I!$ku4!+z8|:!+z86:!+z8?:q!$,]~!$,]\!$ku4r!xPQ!$ku3s!xPB!$ku3t!xPK!$ku3u!xP}s!xP7t!xP@u!$,]~!$,]~!$,]/!#3<4v!$,]R!#3<4w!$$3O!#3<4x!$$3@!#3<4y!$$3I!#3<4z!#fE|x!#fE6y!#fE?z!$,]~!$,]\!#3<4{!xPQ!#3<3|!xPB!#3<3}!xPK!#3<3!+~:|:!+~:6:!+~:?:~!$,]~!$,]~!$,]^!#@l3;0!$,]R!#4V3;1!$,]R!#4V3;2!$$3O!#4V3;3!$$3@!#4V3;4!$$3I!#4V3;!+~:|;3!#;B5;!+~:?;5!$,]~!$,]\!#4V3;6!xPQ!#4V2;7!xPB!#4V2;8!xPK!#4V2;!+~:|;!+~:6;!+~:?;9!$,]~!$,]~!$,]/!#3<4:!$,]R!#3<4;!$$3O!#3<4<!$$3@!#3<4=!$$3I!#3<4!+~:|;<!#;B5;!+~:?;>!$,]~!$,]\!#3<4?!xPQ!#3<3@!xPB!#3<3A!xPK!#3<3!+~:|;!+~:6;!+~:?;!+~:~!+~:~!+~:~!$,]$k!$,]Hl!#qsHm!#qsH!+whE:!+wh6:!+wh?:!+wh|:!+wh6:!+wh?:q!#qs~!#qsRr!w8Fs!w87t!w8@u!w8}s!w87t!w8@u!#qs~!#qs~TQ:v!#qsHw!#maEx!#ma6y!#ma?z!#ma|x!#ma6y!#ma?z!#qs~!#qsR!+zRE:!+zR6:!+zR?:!+zR|:!+zR6:!+zR?:!+zR~!+zR~!+zRT;!+zRH;!+zRH;!+zRE;3!#6V5;!+zR?;!+zR|;3!#6V5;!+zR?;!+zR~!+zRR;!+zRE;!+zR6;!+zR?;!+zR|;!+zR6;!+zR?;!+zR~!+zR~fTQ;!+zRH;!+zRE;<!#6V5;!+zR?;!+zR|;<!#6V5;!+zR?;!+zR~!+zRR;!+zRE;!+zR6;!+zR?;!+zR|;!+zR6;!+zR?;!+zR~!+zR~!+zR~!+zR8!sUM!'ssV!sUHQ1<Q2~!1A8$S;Cg00a!1AF$6Q13!1J>,2v!s+$!1L{%3!2-v$;DO2Q2{Q3@!#Vz0Q!1Jt-!1N%-;C!0iY$S;EQ!sc$!1J&&?O3S;FQ!1Cl2O3eQ2|g00a`!1DH$f0Q2xO5O6Q1Jf8Q2yO2g00c1!1K:%2xO4!u0'2}!tU+;E!1E1&!1KH$!t86S;GO3e!t^$Q15!t%$Q2tf2Q2zf6!1N5$f5!s;/0!tT%!vB$!s['!1Nh'!vp&!1Nl$;!#:t'!1Nl;i2Q2I!1b,$Q!s+$5f0O!0M\$5i2R1A!s1$Ro").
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
  Definition sget : SM St St := fun s => MRet (s, s).
  Definition sgets {A} (f : St -> A) : SM St A := fun s => MRet (f s, s).
  Definition sput (s : St) : SM St unit := fun _ => MRet (tt, s).
  Definition smodify (f : St -> St) : SM St unit := fun s => MRet (tt, f s).

  Definition sout (bs : list Z) : SM St unit := fun s => MOut (bytesz bs) (MRet (tt, s)).

  Definition soutb (bs : list byte) : SM St unit := fun s => MOut bs (MRet (tt, s)).

  Definition sexit {A} (code : Z) : SM St A := fun _ => MExit code.

  Definition stry : SM St bool := fun s => MTry (fun b => MRet (b, s)).

  Definition slift {A} (m : M A) : SM St A := fun s => mbind m (fun a => MRet (a, s)).

  Definition swhen (b : bool) (m : SM St unit) : SM St unit := if b then m else sret tt.
  Definition sunless (b : bool) (m : SM St unit) : SM St unit := if b then sret tt else m.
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

  Definition sforZ {A : Type} (lo hi : Z) (body : Z -> A -> SM St A) (a : A) : SM St A :=
    do r <- sloopZ (hi - lo)
              (fun ia : Z * A => let '(i, a) := ia in
                 if i <? hi then (do a' <- body i a ; sret (true, (i + 1, a')))
                 else sret (false, (i, a)))
              (lo, a) ;
    sret (snd r).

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
Definition Z_VERSION_ERROR : Z := -6.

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
Definition zs_set_data_type (v : Z) (z : zstrm) : zstrm :=
  mkZS (zs_total_in z) (zs_total_out z) (zs_adler z) v (zs_msg z).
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

Definition zcalloc_hooks {St : Type}
  (raw_malloc : Z -> SM St (option blk)) (raw_free : blk -> SM St unit)
  (garb : blk -> Z -> Z) : zhooks St :=
  mkHooks (fun items size => do r <- raw_malloc (mul32 items size) ;
                             sret (match r with Some b => Some (b, garb b) | None => None end))
          raw_free.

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

Definition zret_sane (c : ZCall) (r : ZRet) : Prop :=
  0 <= zr_consumed r <= zlength (zc_input c) /\
  0 <= zlength (zr_output r) <= zc_avail_out c.
