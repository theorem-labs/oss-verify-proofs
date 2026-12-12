(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import FMapPositive.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZIface () := KReplay.lz_vm "##LTI47Corelib4Init9Datatypes3nat00C!sE;7nat_indC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface4parr!t^,7Numbers7BinNums1Z00!t|25Logic2eq00!tVn7arr_get!syn<arr_fill_nat!w9<4bool!w:>4andbC56Stdlib6ZArith6BinInt1Z3le!sC?t!sC>add!sC<6of_nat!v~sin!t^=8leb_spec!vH<8BoolSpec00!sl<2le!sB>tK!{_@1K!zF?1!v+slenK!y+A1!vL>t!vL%C4!sH&9micromega;ZifyClasses7rew_iff!sMB5mkrelC!|w78iff_reflK!}=;1!t'B6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@Eapp!vv=list01I!sk5:ZM!sv,!w3$!xQ$!#4,3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!~'=8positive!sKI3!tfD3Op205!tbE3!sIE1K!w/A!sF=6option!yk8!t}63!wXF3!y'<8B!sJ&!sH6!|X-CZ!sT$Checker_sound!sXA=!sX0C!{h<4find!#6=A2!#5#8eq_ind_r!#8<?2!#8<rse!#9tA2!#=A<eq!#;~<4succ!#8v<eq!#<DA7reflec!#C}4!vL%3not!t+34Znat5Nat2Z9is_nonneg!|XG1!#7>A!zy7!#7>:!{ME5Psatz06!sOK4!}T>3Pol!#>^A3!t6K!u\O1!~'I!#6]F7!#Gn75False!#B04!xR-8inj_!y|$!{ym;!#H=%_s!#HAo;!#B6%_set".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)Definition two31 : Z := 2147483648.
Definition two32 : Z := 4294967296.
Definition two63 : Z := 9223372036854775808.
Definition two64 : Z := 18446744073709551616.

Definition wrap8  (z : Z) : Z := Z.land z 255.          (* [comment removed for export] *)
Definition wrap16 (z : Z) : Z := Z.land z 65535.        (* [comment removed for export] *)
Definition wrap32 (z : Z) : Z := Z.land z 4294967295.   (* [comment removed for export] *)
Definition wrap64 (z : Z) : Z := Z.land z 18446744073709551615. (* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)Definition swrap32 (z : Z) : Z := wrap32 (z + two31) - two31.
Definition swrap64 (z : Z) : Z := wrap64 (z + two63) - two63.

Lemma swrap32_range : forall z, - 2^31 <= swrap32 z < 2^31.
Proof. intro z. unfold swrap32, two31. pose proof (wrap32_range (z + 2147483648)). lia. Qed.
(* [comment removed for export] *)
Lemma swrap32_id : forall z, - 2^31 <= z < 2^31 -> swrap32 z = z.
Proof. intros z H. unfold swrap32, two31. rewrite wrap32_id; lia. Qed.
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)Definition u64_of_s (z : Z) : Z := wrap64 z.
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition shl32 (x n : Z) : Z := wrap32 (Z.shiftl x n).
Definition shl64 (x n : Z) : Z := wrap64 (Z.shiftl x n).
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)Definition not64 (x : Z) : Z := wrap64 (Z.lnot x).
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)Definition nz (z : Z) : bool := negb (z =? 0).

(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)Definition mul32 (a b : Z) : Z := wrap32 (a * b).
Definition add64 (a b : Z) : Z := wrap64 (a + b).
Definition sub64 (a b : Z) : Z := wrap64 (a - b).
Definition mul64 (a b : Z) : Z := wrap64 (a * b).
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition zbyte (b : byte) : Z := bv_unsigned b.
(* [comment removed for export] *)Definition zbytes (l : list byte) : list Z := map zbyte l.
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma zbytes_length : forall l, length (zbytes l) = length l.
Proof. intro l. apply length_map. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint zlist_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && zlist_eqb a' b'
  | _, _ => false
  end.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint arr_fill_nat {A} (a : parr A) (ofs : Z) (n : nat) (v : A) : parr A :=
  match n with
  | O => a
  | S k => arr_fill_nat (arr_set a ofs v) (ofs + 1) k v
  end.
Definition arr_fill {A} (a : parr A) (ofs n : Z) (v : A) : parr A :=
  arr_fill_nat a ofs (Z.to_nat n) v.

(* [comment removed for export] *)
Fixpoint arr_upd {A} (a : parr A) (ofs : Z) (l : list A) : parr A :=
  match l with
  | [] => a
  | x :: r => arr_upd (arr_set a ofs x) (ofs + 1) r
  end.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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
(* [comment removed for export] *)

Lemma arr_slice_nat_nth : forall {A} n (a : parr A) ofs k (d : A),
  (k < n)%nat -> nth k (arr_slice_nat a ofs n) d = arr_get a (ofs + Z.of_nat k).
Proof.
  induction n as [|n IH]; intros a ofs k d Hk; [lia|].
  cbn [arr_slice_nat]. destruct k as [|k].
  - cbn [nth]. rewrite Z.add_0_r. reflexivity.
  - cbn [nth]. rewrite IH by lia. f_equal. lia.
Qed.
(* [comment removed for export] *)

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
  ltac2:(KReplay.run1z_chk (kr_t_ZIface ()) [] "#1k2p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p200g0000S1!s-$OQ!s-$10S11f2O1g002@S12f4Q12g002^S13f6g0038S14!s0$4KS15f6f3f2f4f1O5f0O3g005cS16f7g006CS17Q1!s1$aS18f2f0O2S19g007>S1:f0g007[S1;f2g0088S1<f4O1O2O2O!s8$XS1=!t2$0O3O2f1Q14!s5'n010!s#$20000O3i201jpB1120i211v!s1$1i223ofs!s3$2i231a!s1$3S1>i241npB0124Q11f1O1Q12f3!uh%9kS1?!u#%g00:MS1@g00;1S1A!s<+;MS1Bf0f2O2Q19O3Q18f3f1O2S1CQ16Q1@Q1Af4f2O2S1DQ1Bf2f4O2S1EQ13f9Q14f9f7f4O3S1FQ16f:Q!vN$f1Q1:f4Q1;f6Q1<g00;iS1G!v6'!sK$8g00<HS1H!sx%I!sX$g00<fS1Jf9f7!sR%O2f5Q1F!vJ3f1Q1Af5f3O2Q1?Q!sl'K!u%%!s6&Q1Bf4Q1HO2Q1IO3S1LQ18Q1Hf5O2S1M!uX+Q1Hf6O2S1NQ1Bf6!sX$S1OQ13f=Q14f=f;f8O3S1PQ16f>Q!y&'>9S1QQ1:f8Q1;f:Q1<Q!u[%S1RO2S1S!ua$!v'%8Q1Jf=f;!uJ%S1TO2f9Q1P!uO8Q1Hf7O2S1Ug00>YS1Vf8Q!sz%W!u%$B!s6&!sR$Rf8O2Q1SO3S1XQ1:f9Q1;f;!t],O2S1Y!ud'Bf:Q1;f<!t|/ZO2S1[!ss$Zf:O2S1\Q13fAQ14fAf?f<O3S1]Q16fB!us%Q1Q!y=%^!s3%Q1:f<Q1JfAf?O2S1_O2S1`O2S1aO2f=Q1]!u^7Bf;Q1;f=!tY/bO2S1cQ1Vf<Q!sm%d!u,&!s6%!ts$_f<O2Q1`O3S1eQ1:f=Q1JfBf@!ub%f!ub,>Q1JfCfAO2S1gO2S1h!sg$gf>O2S1iQ13fEQ14fEfCf@O3S1jQ16fF!u\+Q1QO2S1kQ1^O2S1lfAQ1j!uB9?Q1JfDfBO2S1mO2S1ng00?;Q1Bf@Q1;fB!u]/o!z\%!s?'H!u/%pg00?bQ12!s%$BQ12f0i251x!~C$5!s9%!~=%@GQ1Bf1!#4>$qO1i261y!sM$6!sS%f@f@g00@eS1rQ12f@O2Q1o!t>&2f0!sy'HO1S1s!~m$A?!tI'!s%/;!sU0!s19;!sS'r!tl%Ae!tw+BHQ1;!tw%O4O2i271m!s]$7!#4h$fBfB!s^%fBO2!vB'Q1sg00BlQ10!tY-!zs%!tQ90!sk%Q1<f0O1O2!s>'GQ1H!sA'HO2O<OBO<f4O4Q1pp-0!tv+CQS1tg00D1S1uO1g00D]S1vQ!s3&E=S1w!sP%E[S1xQ12!#5m$yf1g00F9S1zQ12O1O4S1{g00FWS1|!s8$g00G5S1}g00GYS1~!s;'HDS20g00HcS21Q21g00ICS22g00IcS23Q!sQ&Q20Q!sG$Q!sB$JGS2!#:t%K2S!u|$g00KUS26g00L:S27!yz$28g00L_S29g00MFS2:Q12Q!sV$Q27O2S2;g00MiS2<!v;'S2=O3O4g00NLS2>O7g00NlS2?Q21O1Q1}!ta7Q!tx9Q!ts$Q!t3$ONS2@Q28O4Q2>O7Q!sw&g00P5S2A!se7f4O6S2BO8O8g00PY!sJ,2O2S2Cg00Q;f0f!z2%6!}^$Q13Q16g00Qm!#:s&QO3dg00RY!uY%f1O3O4S2Di284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!yk$;i2<4__x!yy%<i2=4__p!sB%=!yi+!}U$Q1;f0!~=&Q1Af1f2O2f4pB1000!s++12;!s+$<!s+$=f0Q13fGQ14fGfEfBO3fCO3fBfDf1f>O5i2>7__arith!tl$>i2?2H3!s2$?!#5$%!#4u,kQ1kO2S2E!#4j7ei2@2H!uA%@f0O!#9u$mf?O2S2FQ1r!st$O2S2G!t%87Q1Qg00S8S2!yW$IO2S2J!t99!t3,i2A1bn200212A!sK&1100!sX%i2B2b0!uF$B!s+$Ai2C2H!w$%C!ts+bf;O2S2KQ1dQ1eQ!#8E+hQ!#8$'!t{,2I!#7j$2L!#7j;nQ!u[62I!v^&M!uKCQ2F!sg:!v4%N!sgC!v/30!v/'!v%/!u{,!v^81!sU2i2D2H!#5{$D!vX%Bf7!~K&OQ1WQ1XQ!#>[+[Q!#>8'!#>,,^!u=$HQ1`O2S2P!#=h=c!wRI!yO%2Hf1O2S2QO2S2R!w\Q!sh'!#=6$2SO2S2T!wgZ!sr+!{$%UO2S2V!wrrQ!zeN!v/%W!zeT!u|%X!ze^!uq$Y!ze~!ze<!z_,!{<JE1H!sZ$E!{;'3f5O2Q1KQ1LQ!#IR+NQ!#I>'!#I3-!yP$SO2Q!#HV?U!|-I2QQ!#Fe?!{{J2S!#4O%Z!xhRS!#4O%[!xh[S!#4O%\!{[~!{[AU!uq&]!uqRU!uq&^!uq[U!uq&_!{[~!{[FQ!#72J2QQ!#7#f2S!#3l%`!z&T!#3l$a!z&^UO2S2b!z&~!z&C!uq%c!z&T!uq%d!z&^!uq$e!#6_~!#6_i!#6Z+!sUHQ13f5Q14f5!#]q$S2fQ16f6!#6l%19Q1:f0Q1;f2!#W=-O2S2g!sG$8Q1Hf0O2S2h!sQ&J!#Z|$!#[J%1Q2f!vP4!tD%!t9-2gQ1=!tR'!s\8S2i!s_+14f5Q15!sV$2Q1G!#a9&Q!sJ$!ux$!#Ao$!#EO$!#GJ$3Q10Q1>Q11f3!#_V$!#N?%SXS2jf7Q16f8!um'8Q!#aO%T6S2kQ!#NW&l!u`%m!v3'Q2lQ1<f5!v3,nQ1=f7g00TTS2of7f3f2f1O4S2p!#b#-7Q!s6%S2q!u]3rf7Q13f8f0Q16f9!t`'CQ1:!#K]$3!#`#$UgS2sf6O1!tK,tQ1=f8f4f1!t8$2Q14!s5'S2u!wL3!v4&2jQ12Q1Jf7f3O2S2v!s5$3f8!tM0!v/$3Q!v&-w!#D2$x!tf'Q2wQ1<!t_$!t]&y!y7,!sQ$z!sQ$f0!y0&!tm%Q2o!tr$3f2O!tx$!tu1!tS+2t!s+$!sj%Q1Jf8f4O2S2{!t:%|!sw$!u[3S2}O3i2F1z!uc$FQ!xW/g00VFS2~!#e'$!w~$!tT$!wk,!{y&30!s|231!wj&!tl,yQ2|O2S32f2f!sU2Q2}!w31g00VcS33!yQ'1!w813!v9$!t#'~!#fV$!vi,3O2Q1:f3Q!uq%!un8!vb:!y^2!wP'Q!v\:!u+&FQ1?Q!{a%!#eL%!s3'Bf0Q2lO2Q2mO3Q2x!#en,;f4!yC-34!#U'$Bf2Q34O!ud$;Q16f<!te%f!#hE'!#hH$!s`+Q1<f9!#hL/!#h=$Q1Jf;f7O2S35!xo$36!#h>$!sy&2~f6!#go$!vU'6!vU%6Q!sW%!sT%4f;!#i|%37!v`C<!{q+!t%'!#jG'!x9%9!}A,Q!t]&!s|3!#gL';f5!v=/8!xD%!#G%9?Q16f@!tM'!#i-'Q1;f:!vI1=!tO%S39O!#i71?f;O2S3:!sE%;!#Gb$!s|&2~f:!#hX$!vK':O2S3<Q1:f:Q!sZ%!sW%4f?!#jp%3=!{z3>!vQ5!u&+8!t/'!#k8'!vQ%=!vQ/!tc%!t#5?!#IJ'?!tj+@!y~'!s6$!#j:%HO2Q3<O3S3A!u>&!uj$B!zU-Hf<O2S3C!#he%HO2S3DQ13fCQ16fD!w&0<!w&&>!w&1A!w&'EO2S3F!sV0JfCf?O2S3GO2S3!t+$I!#Cz$!t'&2~f>!#iy$!wc&>Q3G!v~&=Q14fC!#k{%3J!u}3K!v~5!t~+8!s|%S3L!u/'f>!w%&A!#8o,3MQ!t^&!t,5N!#o$,=O2S3OQ1?!s}'P!v^%!u2'Bf<f>O2Q3LO3S3QQ18f?!s[%R!w2+f@f>O2S3SQ1Bf>f@O2S3TQ!#^]$6fH!w00@!w0&B!w01E!|'%UO2S3VO2S3W!sY0JfGfCO2S3XO2S3YO2S3ZO2S3[fA!t1+2~!#ms$S3\!sb,BQ!sY%]!w=$A!#`=$!#m\$3^!v63_!w=5!u3&!x/%!#lw%!w3%E!w3/`Q3Z!t-$!s{5a!w3&!#q+%3bQ1Vf@Q!ua%c!v_$B!s6&Q1AQ3Uf@O2Q3VO3S3dQ1:fA!vP&C!vP1F!zZ'e!wN'BfB!sQ&D!sQ1!#o5$3fO2S3g!t3$ffBO2S3hQ13fKQ16fL!u^$!#s/,DQ1JfKf!{C$iO2S3jO2S3kO2S3lfE!sY+2~fFfDO2S3m!sb,FQ!sY%n!w;$EQ14fKfGfDO3S3o!v>3p!s73q!t^,!t[-;fF!w?&I!w?'S3rO2S3sQ3k!t5$!t&5t!#rU&C!v7&E!v71H!v7%uO2S3vQ1VfD!u0&w!vo&!s6%!vQ$ifDO2Q3jO3S3xQ1:fEQ1JfLf!#rt$3y!wL,FQ1JfMfIO2S3zO2S3{!sg$zfFO2S3|Q13fOQ16fPQ1lfI!s0&!vi$JfHO2S3}!up,JQ1JfOfKO2S3~O2S40!vr$IQ14fOfKfHO3S41!un242!s733!t4+!t$+HQ1;fJ!vr&M!vr+44O2S45Q1^!t5$!t&56!vr'GQ1JfNfJO2S47O2S48Q1VfJQ!tv%9!v'&!s6%!uw$~fJO2Q40O3S4:Q1:fKQ1JfPfL!tG%;!v`,LQ1JfQfMO2S4<O2S4=Q1AQ4<fLO2S4>Q13fSQ16fTQ2EfM!s0%!v`%N!sI%?!u6%MQ14fSfOfLO3S4@!uA3A!s73B!sq+!vE+LQ1;fN!vE&Q!vE%S4CO2S4DO2S4EQ1k!t8$!t,5F!vH'MQ1JfRfNO2S4GO2S4HQ1VfLQ!sm%I!uk+4C!vH%4CfLO2Q4DO3S4JQ1:fMQ1;fO!tT&R!ws,K!vR,NQ1;fP!sI&S!tw'!v+$M!s{$L!tO%NQ13fWQ16fXQ2EfQ!s0%!v\%RfPO2S4O!uJ%QQ14fWfSfPO3S4!#_c1S4Q!s73R!sq+1^!sh'!s]5S!v4'OQ1;fQ!u#&T!u#'TO2S4Ug00WA!t]'Vg00WcS4WQ13Q12!s=$3Q4OO2S4XQ2~fSfQO2S4YQ16Q!sL+TfRO3S4ZQ13f[Q16f\Q2EfU!s0%!#7x$kO2fUQ14f[fWfTO3S4[!t|3\!s73]!sq-!sU5^!uS%!tO$UfSO3S4_Q1rf[fUO2S4`!t[:!z&$!t\%!sz5a!s73bQ4^O3ei2G1!#R_$Gf0O1g00XFQ4_O1S4cQ!t9=2H!t9=d!s73e!t9'H2n!#Sm$Hf0O1i2I1rn10212A12I00021112G11124!#WB&212Ii2J2H!$$z$Jf!#rq%4Tf!x%$fQ4VQ4XQ!w~+!wr'!w&+M!ts8g!w&$4_g00X_S4hfY!#sq%HQ1<fY!y]%i!#x1,2Q1tQ1uO1Q!#~h%Q1w!s<$yf1Q!#~c$3O2S4jO4S4kQ!#~O%!#|7X!#}U$;Q!#}^,g00YD!#Iu&4lQ!#}`$!#J0+4mO3S4nO3S4oQ!#|p6!tXY8Q29!tU'!td'!t9%pQ4lO3S4q!t63!#}{95O6S4rO8O8Q2CQ2D!xI$8!s+$9!s+$:!xO$;!s+$<i2K4__x!#P^$K!s+$=!wS1AQ1;!#P\%S4s!#RP$Bf!$-C$;f1!v9/t!w`%uO2f5!#|~?K!#}+-]fWQ14f]fYfVO3S4vO3S4wQ1<f[O1fVfXf6fBO6S4x!u5$>i2L4cstr!s4$LS4y!zF&bQ4g!#\S&!|r$Q4cQ!sD+e!sD-!{|$!{wG!{q,!#pQIM2H5!s[$M!|N+G!#;_$zQ4IQ4JQ!#8S'4MQ!#8+<4OQ2I!#799{!s73|Q!#7M%4U!}[;!#6O6!t/$!}i7}!s73~Q!#6%%4_Q!#5l?!sy;5!#ZF251!#4Y$!ws2!#5]>!t&<!#Au253!t&-!xYVQ!#5B=~Q!#5#'!yq+51!z7?53!z7~!z7'!z1,!sU/1!zf=N2H4!s[$N!zf+7fGO2S54Q49Q4:Q!#Cg'4=Q!#CJ0JfMQ!#Bk355Q!#Bk&4E!wr%!#BC55!#Ee$4H!{sDJfQQ!#@B357Q!#@B,!|/;58!{sHJfUQ!#>o359!sD/!z%4:!xj+!#:f$!#:W,g00YiS5;Q1ug00ZIS5<g00[5S5=!sD%[^S5>!s1%\G!s-&h!#69&5?g00]FS5@Q12Q2s!$?{&5AO3Q!s;%1!we$BO3S5Cg00]oS5DO!#;s'O3!#;u+{!#;[`;g00^[S5E!#:zi4p!#;n82BO8S5F!#:FH!#:833Q12f0f!uo$AQ4t!$7l-S5G!$7o=4wfVfXf2fRO5!t7$>!s+$LS5H!y64!#CT25IQ5:!~J41rf[Q4[O2S5J!si4!#C+25K!si-!#4Mp!z|+N!z|8L!#4h3IQ5L!uD4!u:'5K!sD-!#4h~!#4h$Q!#;iE!~t$!#;F25MQ!~QO!#:|25NQ!~6,!x-5!#:Y4O!xq7!s_6!#:63P!xg}NQ!xL,!x-+O!xL@P!xL~!xL5!#:6G!sU$N!sUQ?!#:_&3ufCO2S5QQ3wQ3xQ!#[&'3{Q!#Ze/2LfIQ!#Yk35RQ!#X{%48!#;ICM!#;I7SQ!#VC%!#:~EM!#:~7T!#CPJM!#:[7U!#C-;M!#4{7V!#Bc7!#:y3Q!#NR5!#N8b8Q29Q4o!#9Vgq!#9V8!#LsL!s+$!#Lk%S5W!uo1Bf1Q4s!#[1%uf2!#LKJS5X!#LN%Q4vfWO3S5Y!#LC3!tZ$!#9v'!xQ5!#933[!#FZ{5U!#FZ,!#;Q&5V!#FZ6!#3J'[!#FZ~!#FZ3!#8pFM!#8p7\!|fP!#8p3]!|f-!wk5!#8p4^!|f7!s_6!#423_!xL}]!xL/!x-'^!xL@_!#L$~!#L$X!sU$!#Kz$!#KpEN!#7M7`Q!#KMLN!#7M7a!#?WJN!#7M7bQ!#Jg5Q5WQ5XQ!#X3&!~q'c!su4!#7l3d!#?vDN!#3R7e!#?v|b!#?v-!#3R&d!#?v?e!#ED~!#EDWN!#3R7f!xkP!#3R3g!#ED;N!#3R7h!xLI!#3R4i!xL}g!#ED6h!xL@i!#ED~!#ED~!#ED5!sUM!$`L%Bf?fAO2S5jQ3cQ3dQ!#~D'3gQ!#}m&!#|802HQ3rO2S5k!#{v;5l!wJ$3v!#Fo=!#yA02HQ44O2S5m!#y#;5n!#G&D!#vw02HQ4DO2S5o!#vZ;5p!#6nD!#t>,2Q!#t>;5q!}1B!#nL'[!#Ra7r!#6v3!#Cs,!#n52{!#Fae2;!#Em2!#X@[qQ!#W}FF!#W}4s!v9&bQ5r!}X5!sD'e!sD-!#ddq!wZ'^!wZ8t!#3Q'!tw-t!tw@t!#8w~!#8wN4|Q!zQE~Q!z6,!u<'51!wS?53!wS}~Q!w8551!w8?53!w8~!w85!#D7o!#hf,5o!#hf<u!#4OD!#hK,2Q!#hK<v!x|B!#`2'\!{s8w!wa4IQ5w!#<F<K!sD-!#b'y_!tw8x!tw7x!tw@x!}l~!}lP5MQ!wnENQ!wS-!#_9,!wS>P!wS}NQ!w8-!t\-x!t\@x!#BQ~!#BQ~!#BQ2Q!#`e?5RQ!#@FF5SQ!#?pF5T!#7zD5U!#7z6V!#7z7!#X{+!#7zz5U!#7z6V!#7z7!t\-!#<4~!#<4O5\!w8F]!w8/!#Wg+!w8?_!w8}]!w8/!t\-t!t\@!#<4~!#<4~5`Q!#;iGa!#6VEbQ!#;'5d!#6V?e!#6V|bQ!#:h5d!#6V?e!#:h~!#:hRf!w8Fg!#:h6h!w8@i!w8}g!#:h6h!w8@i!#:h~!#:h~!#:h5!#V;Q!sUM!%6C%Bf=!$^<$5yQ3PQ3QQ!$ZY'3SQ!$ZG/!$YF/3!$5~&!$Y3'!$X'35z!s71Q!$X<%3b!#W}=16fLQ!$VC/!$V:$2HQ!$V0'!#X%4!#_\3|Q!$U5%!#X=?!$Sm4!$Sd$2HQ!$SQ'!#XA4!#`23~!#xYM!$QH-4?Q2Q!#K$86!#`g261!#x|M!$=q2S!#KC86!#a;263!$=qYS!$;r864!s735!$=qK!sy;6!s737!$=qT!t&;8!s739!#po{65!$=q567!$=q>69!#v=~!#v=W!z#3U!z#::!s73;!z#ZU!x$:<!s73=!z#L!sy;!$o,1S6?!z#U!t&;!~M4A!z#}=!z#7?!z#@A!#wp~!#wp~!#wp&JfMQ!#6A4BQ!$D?P!#5v4C!$8IN!#5T4D!$8I?!#514E!$8IH!#4f4F!#r'{6D!#r'56E!#r'>6F!$=o~!$=o[!#4C4G!xLP!#3y3H!xLA!#3V3I!xLJ!#333J!xL}H!xL7!$C=?6J!$=o~!$=o~!$=o6!$=eI!#D236K!$=eQ!#4L4L!$=eQ!#4L4M!$3}N!#4L4N!$3}?!#4L4O!$3}H!#4L4P!#;3|N!$3}56O!$3}>6P!$9K~!$9K[!#4L4Q!xLP!#4L3R!xLA!#4L3S!xLJ!#4L3T!xL}R!xL7S!xL@T!$9K~!$9K~!$9K-!#334U!$9KQ!#334V!$3^N!#334W!$3^?!#334X!$3^H!#334Y!#;3|W!#;36X!#;3?Y!$9+~!$9+[!#334Z!xLP!#333[!xLA!#333\!xLJ!#333]!xL}[!xL7\!xL@]!$9+~!$9+~!$9+e!$8{?5|Q!$8MF5~!#vWG61!#vWG63!#rED65!#vW567!$/S>69!#rE{65!#vW567!$/S>69!#vW~!#vWQ6;!w8F=!w87?!w8@A!w8}=!w87?!w8@A!#vW~!#vW~SQ6B!#vWG6C!#rED6D!#rE56E!#rE>6F!#rE{6D!#rE56E!#rE>6F!#vW~!#vWQ6G!w8FH!w87!$6n?6J!w8}H!w87!$6S?6J!$2A~!$2A~!$2AS6K!#:hHL!#:hHM!#6VEN!$-/56O!$-/>6P!#6V|N!$-/56O!$-/>6P!#:h~!#:hRQ!w8FR!w87S!w8@T!w8}R!w87S!w8@T!#:h~!#:h~SQ6U!#:hHV!#6VEW!#6V6X!#6V?Y!#6V|W!#6V6X!#6V?Y!#:h~!#:hRZ!w8F[!w87\!w8@]!w8}[!w87\!w8@]!$2A~!$2A~!$2A~!$2A7!sUM!&-E'3@Q3AQ!%jM'3CQ!%j92!%id$2HQ3HO2S6^!%gq$!%hg:3MQ!sI'!%h<26_!xg$3O!$4'B17Q!%ft$2HQ3YO2S6`O2S6afAQ!%ep;3`Q6`!$4J86b!tF%!$49C1!&A3,3jO2S6cO2S6dfEQ!%b{36e!sZ+3sQ6c!$4[86f!tI%!$4GC2R!%,O66gQ!$4[&45!$3F$!$4S56h!|_%!#o3DT!$uK66iQ!%B=-S!$4S9j!#8OD!#]{$T!$un66kQ!$,R&1^!$4S<l!#4{A!#]5$T!$v966m!sD/!$'L3n!#3{'H!sq4!$v526oQ6n!#4>;!s_-!$v526p!s_-!#67q!uU'X!uU8!#Av%!$+d,oQ6q!#6R<p!sD-!#:d~!#:dF!yM-!$=r26rQ!y&O!#x83sQ!xg-!x-4!$vP36t!xgI!$vP36u!xg}sQ!xL,!x-+t!xL@u!xL~!xL5!#EBo!#4W$V!#4W7v!#4W/U!#4W9w!#4WJV!#4W7x!#4W/!$;':y!zSHV!#4W7z!sD/!~$4{!#4W8V!#4W7|Q6{!znBV!#4W7}!s_-!znr!uU'Y!uU8~!#4W3|Q6~!{1=}!sD-!#4W~!#4WLV!#4W670Q!y&O!#4W271Q!xg-!x-4!#4W372!xgI!#4W373!xg|71Q!xL,!tY'72!xL?73!xL~!xL5!#IQ~!$3VHW!#Cl674Q!#CILX!#5p675Q!#B~LX!#5M676!#<WJX!#5&677!#<W-c!sV4!#4g278!#<WDX!#4g679!#<W{77!#<W-!#6{%78!#<W>79!#A}~!#A}WX!#4L7:!xLP!#4L3;!#A};X!#4L7<!xLI!#4L4=!xL};!#A}57<!xL@=!#A}~!#A}~!#A}&Y!#337>Q!#AZLY!#337?!#;3JY!#337@!#;3-c!sV4!#333A!#;3DY!#337B!#;3|@!#;3-!#33&A!#;3?B!#@Y~!#@YWY!#337C!xLP!#333D!#@Y;Y!#337E!xLI!#334F!xL}D!#@Y6E!xL@F!#@Y~!#@Y~!#@Y5!sUM!$3VE!#^h,5k!#^h;7G!w6$!#^h?!#^M,5m!#^M;7H!#B&D!#^2,5o!#^2;7I!#5}D!#]o,2Q!#]o;7J!|_B!#Z}'a!#ML67K!zK+!$/?&oQ7K!zK<6p!sD-!#\vyd!tw8L!tw7L!tw@!$BB~!$BBO6rQ!wnEsQ!wS-!u<'t!wS@u!wS}sQ7L!t\7L!t\@L!#@c~!#@c}!#[G,5o!#[G;7M!}lFx!}l0!#[+97N!x|C!#X:&b!{s8O!{s4|Q7O!wa=}!sD-!#Z3ye!tw8P!tw7P!tw@P!}l~!}lP70Q!wnD71Q!wS-!#=H&2!wS?73!wS|71Q!w8-!t\-P!t\@P!#?D~!#?D~!#?D2!#Xw@74Q!#=XF75Q!#=5F76!#7zD77Q!#<O478!#7z>79!#7z{77Q!#<4478!#7z>79!#<4~!#<4Q7:!w8F;!#<457<!w8@=!w8};!#<457<!w8@=!#<4~!#<4~SQ7>Q!#;iF7?!#6VE@Q!#;'47A!#6V?B!#6V|@Q!#:h47A!#6V?B!#:h~!#:hRC!w8FD!#:h6E!w8@F!w8}D!#:h6E!w8@F!#:h~!#:h~!#:h5!#S-Q!sUM!%BO$!%BED6afAQ!%Ar3!$4_K6dfEQ!%AG37QQ!$3~P!${h37RQ!$3[P!$o[37SQ!$38P!$o[37T!$+iN!$o[37U!$+i?!$o[37V!$+iH!$o[37W!#ij|U!#ij6V!#ij?W!$27~!$27[!$o[37X!xLP!$o[27Y!xLA!$o[27Z!xLJ!#QC3[!xL}Y!xL7Z!xL@[!$27~!$27~!$27-!#334\Q!$1lP!#334]!$'EN!#334^!$'E?!#334_!$'EH!#334`!#ij|^!#ij6_!#ij?`!$0k~!$0k[!#334a!xLP!#333b!xLA!#333c!xLJ!#333d!xL}b!xL7c!xL@d!$0k~!$0k~!$0k]!#@Y4e!$0kQ!#4L4f!$0kQ!#4L4g!$'EN!#4L4h!$'E?!#4L4i!$'EH!#4L4j!#;3|h!#;36i!#;3?j!$0k~!$0k[!#4L4k!xLP!#4L3l!xLA!#4L3m!xLJ!#4L3n!xL}l!xL7m!xL@n!$0k~!$0k~!$0k-!#334o!$0kQ!#334p!$'EN!#334q!$'E?!#334r!$'EH!#334s!#;3|q!#;36r!#;3?s!$0k~!$0k[!#334t!xLP!#333u!xLA!#333v!xLJ!#333w!xL}u!xL7v!xL@w!$0k~!$0k~!$0k~3fKQ7QQ!$0HF7R!#qKHS!#qKHT!#m9EU!#m96V!#m9?W!#m9|U!#m96V!#m9?W!#qK~!#qKRX!w8FY!w87Z!w8@[!w8}Y!w87Z!w8@[!#qK~!#qK~SQ7\!#qKH]!#m9E^!#m96_!#m9?`!#m9|^!#m96_!#m9?`!#qK~!#qKRa!w8Fb!w87c!w8@d!w8}b!w87c!w8@d!$,5~!$,5~!$,5Te!#:hHf!#:hHg!#6VEh!#6V6i!#6V?j!#6V|h!#6V6i!#6V?j!#:h~!#:hRk!w8Fl!w87m!w8@n!w8}l!w87m!w8@n!#:h~!#:h~SQ7o!#:hHp!#6VEq!#6V6r!#6V?s!#6V|q!#6V6r!#6V?s!#:h~!#:hRt!w8Fu!w87v!w8@w!w8}u!w87v!w8@w!$,5~!$,5~!$,5~!$,57!sUMD!sUQ!+M:+Q38O!+,8I2HQ39!+&o,!+'_2!+&o+!%>pD!su&EO2S7x!+#c'!%>p2!+#c%!%>MG!sx&VO2S7yQ3ZO2S7z!%>M6!&K=K!$PH$3kO2S7{!%=w67!&JuM2Z!$xf7}!&,>M[!$lY7~!&,>M[!$lY680!&#pJ[!$lY681!&B9;[!$lY682!&An7!&|?eg00_B!&|XW5E!&|X+S83O6!'jlc@!&}Q5!'X]X!'k`,8!'kZ$84!'Wr6!'EDO!'Wq31f0O3S85g00_f!&~e$Q1Af2!'k7+2w!'EQ5!s+%!'#445YfXfVf2fFfR!'E=186!y94!$r3287!&,J{81!&F}-!'K2~!'K2'!x&+nO3S8!y21S89!y5l84!'qa$8:!'KQh!'q>51!'q>$8;!+C,&!+Hn$lf3O2S8<!'q/M!'pp+XfV!'pp%8=!y?1>!wy&2!&20>87!&7V~!&7VW[!$vq68?!#6dO!$$r28@!#6d-!zv85;Q1uQ5<Q5=!s5$!'fJ&!'fM&1O2S8A!sD'AQ5BO3S8BO3Q!'fH0S8C!'{B2!s+$4jf2Q!+zq'f1!s2,S8D!|1C83!{Na!+zB$6!s%$7!uC'E!'{Hm!|W$8E!|I9!|Kb85Q1Af3!+Kq$Ef6!#6CE!|8,5YQ1Jf]fYO2S8F!#6U%:f>O7!|<1G!yZ3!$|u38H!#<h6!#764!$|u38I!#76|@!&=Z58H!~P@I!&=Z~!&=Z~!&=Z&\!#CO68J!&=ZM\!#CO7K!&84J\!#CO7L!&84,!#3iH>!s+$?Q8AO3Q!#3Q7M!#3Q'!#3&~!#3&$8!}y9!srW!#3a%;!~m|Bf2!+TI$D!~mR4wQ!~d?N!xU4!#HN3!'mWE\!#Bt7!'mW|8L!&=3,!#>6'!'mW?8P!&BY~!&BYW\!#>67Q!}KP!#>63R!&BY;\!#827S!xLI!#824T!xL}R!&BY58S!xL@T!&\4~!&\4~!&\4Y]!#Ut68U!#UtM^!#9K7V!#UtM^!#9K7W!#F6J^!#9K7X!#Ut;^!#4L7Y!#UtJ!#Ngt!#D1$!#D}g8:!#96>!'rsS8Z!'rs20Q8;!'rs$8<f1!'rsK8[!#E$%!#N:1!tN$!#9;'\!wm4!#8Z3]!#D@|X!#TPC!#?m18AQ5C!#?b3!y,l=Q2@Q4l!y,J!#@SD!#UI,!#?5g!+e1$2O2S8^!#Zl%2!+3_&1;f3Q34O2f2O2!#?PT!y=-1f2f6!#?T2_!wy&Y!#H~?]!#TP~!#TPW^!#=@7`!#5@O!#=@3a!#5@,!|Q5!#=@4b!#NL7!s_5!#8d3c!}2}a!#NL6b!xL@c!#NL~!#NL~!#NL&_!#<#7d!#NLM_!#<#7e!#D#J_!#<#7f!#NL6Q8ZQ8[Q!#^h2g!su4!#<F3!'r#E_!#887!'r#|8f!#Il-!#3R&!'r#?8i!#Il~!#IlW_!#3R7j!xkP!#3R3k!#Il;_!#3R7l!xLI!#3R4m!xL}k!#Il6l!xL@m!&eG~!&eG~!&eG~3fKQ7!&eGH7}!&Q]G7~!&Q]G80!&MKD81!&MK,!'u+g!#[Lb!#ox$!+Nm7!#uwX!#ZM$!,_NJ4w!#uP&!'u^18n!vP&2!&P`>87!&P`{81!&P`,!#pk,!&P`=87!&Tr~!&TrQ8?!zMF@!&Tr58H!w8@I!w8}@!&Tr58H!w8@I!&Tr~!&Tr~SQ8J!&TrG8K!&P`D8L!&P`,!|H+!'oe?8!'oe|8L!&P`,!#b}-x!t\@!&Tr~!&TrO8Q!w8FR!&Tr58S!w8@T!w8}R!&Tr58S!w8@T!&h\~!&h\~!&h\S8U!#=}G8V!#=}HW!#6VEX!#6V,!#K5&8Y!#6V?]!#6V|X!#:h-n!t\,t!t\@!#:h~!#:hP`!w8Fa!#:h6b!w8@c!w8}a!#:h6b!w8@c!#:h~!#:h~SQ8d!#:hHe!#6VEf!#:h-!|H'!'oe?8!'oe|8f!#:h-n!t\,x!t\@!#:h~!#:hPj!w8Fk!#:h6l!w8@m!w8}k!#:h6l!w8@m!&h\~!&h\~!&h\~!&h\7!%XNE7z!%XN6!$O'K7{!%XN68o!$NxQ!%>s38p!$NxQ!%2f38q!$NxQ!%2f38r!$?:N!%2f38s!$?:@!$1s,!#UM~!#UM$!+Ku$=!$=bg=!#wc8!$M<^!$1j%!'{b$8tQ8^!$LzTJfN!#wP0!wh4!%6x28u!$=HH!%6x38v!#mz|s!#mz6u!#mz?v!$Hr~!$Hr[!%6x38w!|^P!%6x28x!#sH-!$Bn3!%6x38y!xLJ!%6x28z!xL}x!xL7y!xL@z!$Bn~!$Bn~!$Bn-!#7E4{!$BnQ!#7E4|!$8IN!#7E4}!$8I?!#334~!$8IH!#33390!#m[|}!#m[6~!#m[>90!$=o~!$=o[!#33391!xLP!#33292!xLA!#33293!xLJ!#33294!xL|92!xL693!xL@4!$=o~!$=o~!$=o]!#Dk395!$=oQ!#4L396!$=oQ!#4L397!$/UN!#4L398!$/U?!#4L399!$/UH!#4L4:!#;3{98!#;3599!#;3>9:!$4{~!$4{[!#4L4;!xLP!#4L3<!xLA!#4L3=!xLJ!#4L3>!xL}<!xL7=!xL@>!$4{~!$4{~!$4{-!#334?!$4{Q!#334@!$/6N!#334A!$/6?!#334B!$/6H!#334C!#;3|A!#;36B!#;3?C!$4\~!$4\[!#334D!xLP!#333E!xLA!#333F!xLJ!#333G!xL}E!xL7F!xL@G!$4\~!$4\~!$4\~3fKQ8o!$4\G8p!#u]Hq!#u]Hr!#qKEs!#qK6u!#qK?v!#qK|s!#qK6u!#qK?v!#u]~!#u]Rw!w8Fx!w87y!w8@z!w8}x!w87y!w8@z!#u]~!#u]~SQ8{!#u]H|!#qKE}!#qK6~!#qK>90!#qK|}!#qK6~!#qK>90!#u]~!#u]Q91!w8E92!w8693!w8@4!w8|92!w8693!w8@4!$1G~!$1G~!$1GS95!#:hG96!#:hG97!#6VD98!#6V599!#6V>9:!#6V{98!#6V599!#6V>9:!#:h~!#:hQ9!+-gE9<!w87=!w8@>!w8}<!w87=!w8@>!#:h~!#:h~SQ9?!#:hG9@!#6VEA!#6V6B!#6V?C!#6V|A!#6V6B!#6V?C!#:h~!#:hRD!w8FE!w87F!w8@G!w8}E!w87F!w8@G!$1G~!$1G~!$1G~!$1G7!sUM!'r}M7xQ!'rr:!'rON7yQ6`O2S9H!%Zu6!'qyN2QQ6cO2S9I!%Zu69J!&dKM`!%+#69K!&JpMa!$n~69L!&JpMa!$n~69M!&EJJa!$n~69N!&EJ,!$2{6C!$2{~!$2{1=!%I_r!$3o4!$2{a8^Q8t!$2qK!$bC'!$2q?a!$rg69O!&IRDa!$rg69P!&IR{9N!&IR,!$YV&9O!&IR>9P!&Nx~!&NxWa!$rg69Q!|TP!#xw3R!&Nx;a!$rg69S!xLI!$rg39T!xL}R!&Nx59S!xL@T!&Nx~!&Nx~!&Nx&b!#7;7U!&NxMb!#7;7V!&IRJb!#7;7W!&IR,!%Ib0b!#337X!&IRDb!#337Y!&IR{9W!&IR,!#33'X!&IR>9Y!&Nx~!&NxWb!#337Z!xLP!#333[!&Nx;b!#337\!xLI!#334]!xL}[!&Nx59\!xL@]!&hS~!&hS~!&hSYc!#Da7^!#DaMd!#4L7_!#DaMd!#4L7`!#;3Jd!#4L7a!#;3,!%4B0d!#4L7b!#;3Dd!#4L7c!#;3|a!#@Y-!%4B%9b!#;3?c!#@Y~!#@YWd!#4L7d!xLP!#4L3e!#@Y;d!#4L7f!xLI!#4L4g!xL}e!#@Y6f!xL@g!#@Y~!#@Y~!#@Y&e!#337h!#@YMe!#337i!#;3Je!#337j!#@Y-g!sV4!#333k!#;3De!#337l!#;3|j!#@Y-!#33&k!#;3?l!#@Y~!#@YWe!#337m!xLP!#333n!#@Y;e!#337o!xLI!#334p!xL}n!#@Y6o!xL@p!&hS~!&hS~!&hS~3fKQ9J!&hSG9K!&TiG9L!&TiG9M!&PWD9N!&PW,!$vP&9O!&PW>9P!&PW{9N!&PW,!#Y@,!&PW=9P!&Ti~!&TiQ9Q!w8FR!&Ti59S!w8@T!w8}R!&Ti59S!w8@T!&Ti~!&Ti~SQ9U!&TiG9V!&PWD9W!&PW,!|H+X!&PW>9Y!&PW{9W!&PW,!#VU,!&PW=9Y!&Ti~!&TiQ9Z!w8F[!&Ti59\!w8@]!w8}[!&Ti59\!w8@]!&hS~!&hS~!&hSS9^!#:hH_!#:hH`!#6VEa!#:h-!#Gx%9b!#6V?c!#6V|a!#:h-n!t\,L!t\@!#:h~!#:hPd!w8Fe!#:h6f!w8@g!w8}e!#:h6f!w8@g!#:h~!#:h~SQ9h!#:hHi!#6VEj!#:h-!|H'k!#6V?l!#6V|j!#:h-n!t\,P!t\@!#:h~!#:hPm!w8Fn!#:h6o!w8@p!w8}n!#:h6o!w8@p!&hS~!&hS~!&hS~!&hS7!%=:E9H!'nb_9I!%=:69q!$1=Q!$wM4r!$1=Q!$k@4s!$1=Q!$k@4t!$#gN!$k@4u!$#g?!$k@4v!$#gH!$k@4w!#f4|u!#f46v!#f4?w!$,5~!$,5[!$k@4x!xLP!$k@3y!xLA!$k@3z!xLJ!$k@3{!xL}y!xL7z!xL@{!$,5~!$,5~!$,5-!#334|!$,5Q!#334}!$#gN!#334~!$#g?!#333:0!$#gH!#333:1!#f4|~!#f45:0!#f4>:1!$,5~!$,5[!#333:2!xLP!#332:3!xLA!#332:4!xLJ!#332:5!xL|:3!xL74!xL@5!$,5~!$,5~!$,5]!#@Y3:6!$,5Q!#4L3:7!$,5Q!#4L3:8!$#gN!#4L3:9!$#g?!#4L4:!$#gH!#4L4;!#;3{:9!#;35::!#;3>:;!$,5~!$,5[!#4L4<!xLP!#4L3=!xLA!#4L3>!xLJ!#4L3?!xL}=!xL7>!xL@?!$,5~!$,5~!$,5-!#334@!$,5Q!#334A!$#gN!#334B!$#g?!#334C!$#gH!#334D!#;3|B!#;36C!#;3?D!$,5~!$,5[!#334E!xLP!#333F!xLA!#333G!xLJ!#333H!xL}F!xL7G!xL@H!$,5~!$,5~!$,5~3fKQ9q!$,5Hr!#qKHs!#qKHt!#m9Eu!#m96v!#m9?w!#m9|u!#m96v!#m9?w!#qK~!#qKRx!w8Fy!w87z!w8@{!w8}y!w87z!w8@{!#qK~!#qK~SQ9|!#qKH}!#m9E~!#m95:0!#m9>:1!#m9|~!#m95:0!#m9>:1!#qK~!#qKQ:2!w8E:3!w874!w8@5!w8|:3!w874!w8@5!$,5~!$,5~!$,5S:6!#:hG:7!#:hG:8!#6VD:9!#6V5::!#6V>:;!#6V{:9!#6V5::!#6V>:;!#:h~!#:hQ:<!w8F=!w87>!w8@?!w8}=!w87>!w8@?!#:h~!#:h~SQ:@!#:hG:A!#6VEB!#6V6C!#6V?D!#6V|B!#6V6C!#6V?D!#:h~!#:hRE!w8FF!w87G!w8@H!w8}F!w87G!w8@H!$,5~!$,5~!$,5~!$,57!sUM!'nbV!sUHQ1<Q2s!0{9$S:Ig00`C!s4$6Q13!1&_,2n!s+$!1+~%2vO2O2S:JO2f1Q3!,JB1Q!1'<-!1-'-:I!0kN%:KQ!sb'!#_e1O3eQ2qg00`g!1'/%0f1O5O6Q1Jf7Q2pO2g00b>!1'L+!tx'2r!tF+:K!0~x&!1'e&!0~m3:LO3e!1'|$15!t#$Q2lf5!1-4&f4!s8&1f0!t1,!sU+f3f2!vU&!1-f':!#8}'!1-f5i2O2I!1AZ$O!s+$4f0O!0HV$4i2P1!w}%Po").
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition SM (St A : Type) : Type := St -> M (A * St).

Section SMOps.
  Context {St : Type}.

  Definition sret {A} (a : A) : SM St A := fun s => MRet (a, s).
  Definition sbind {A B} (m : SM St A) (f : A -> SM St B) : SM St B :=
    fun s => mbind (m s) (fun p => f (fst p) (snd p)).
(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)End SMOps.

(* [comment removed for export] *)
Declare Scope sm_scope.
Delimit Scope sm_scope with sm.
Notation "'do' x <- m ; k" := (sbind m (fun x => k))
  (at level 200, x name, m at level 100, k at level 200) : sm_scope.
Notation "'let*' x ':=' m 'in' k" := (sbind m (fun x => k))
  (at level 200, x pattern, m at level 100, k at level 200) : sm_scope.
Notation "m ;; k" := (sbind m (fun _ => k))
  (at level 100, right associativity) : sm_scope.
Local Open Scope sm_scope.

(* [comment removed for export] *)
Lemma sbind_ret_l : forall {St A B} (a : A) (f : A -> SM St B), sbind (sret a) f = f a.
Proof. reflexivity. Qed.

(* [comment removed for export] *)

Lemma mbind_assoc' : forall {A B C} (m : M A) (f : A -> M B) (g : B -> M C),
  mbind (mbind m f) g = mbind m (fun a => mbind (f a) g).
Proof.
  intros A B C m f g. apply mbind_assoc. intros h1 h2 H. f_equal. extensionality b. apply H.
Qed.

(* [comment removed for export] *)

Lemma sbind_assoc : forall {St A B C} (m : SM St A) (f : A -> SM St B) (g : B -> SM St C),
  sbind (sbind m f) g = sbind m (fun a => sbind (f a) g).
Proof.
  intros St A B C m f g. extensionality s. unfold sbind. rewrite mbind_assoc'. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Definition forZ {A : Type} (lo hi : Z) (body : Z -> A -> A) (a : A) : A :=
  snd (loopZ (hi - lo)
         (fun ia : Z * A => let '(i, a) := ia in
            if i <? hi then (true, (i + 1, body i a)) else (false, (i, a)))
         (lo, a)).

(* [comment removed for export] *)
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

(* [comment removed for export] *)

(* [comment removed for export] *)

  Definition siterZ {A B : Type} (n : Z) (step : A -> SM St (A + B)) (dflt : A -> B) (a : A) : SM St B :=
    match n with
    | Zpos p => do r <- siterK_pos p step a ; sret (match r with inl a' => dflt a' | inr b => b end)
    | _ => sret (dflt a)
    end.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

  Definition sloopZ {A : Type} (n : Z) (step : A -> SM St (bool * A)) (a : A) : SM St A :=
    siterZ n (fun a => do r <- step a ; sret (if fst r then inl (snd r) else inr (snd r)))
           (fun a => a) a.

(* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)
  (* [comment removed for export] *)
  Fixpoint sfor_each {A B : Type} (l : list B) (body : B -> A -> SM St A) (a : A) : SM St A :=
    match l with
    | [] => sret a
    | x :: r => do a' <- body x a ; sfor_each r body a'
    end.
End SLoops.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section RawMalloc.
  Variable MM : MallocModel.
  Context {St : Type}.
  Variable get_mm : St -> mm_state MM.
  Variable set_mm : mm_state MM -> St -> St.

  Definition smalloc (n : Z) : SM St (option blk) :=
    fun s => mbind (malloc_M MM (get_mm s) n) (fun r => MRet (snd r, set_mm (fst r) s)).

  Definition sfree (b : blk) : SM St unit :=
    fun s => MRet (tt, set_mm (mm_free MM (get_mm s) b) s).

  (* [comment removed for export] *)
  Definition sfree_opt (b : option blk) : SM St unit :=
    match b with None => sret tt | Some b => sfree b end.
End RawMalloc.

Arguments smalloc MM {St} get_mm set_mm n.
Arguments sfree MM {St} get_mm set_mm b.
Arguments sfree_opt MM {St} get_mm set_mm b.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition Z_OK            : Z := 0.
Definition Z_STREAM_END    : Z := 1.
Definition Z_NEED_DICT     : Z := 2.
Definition Z_ERRNO         : Z := -1.
Definition Z_STREAM_ERROR  : Z := -2.
Definition Z_DATA_ERROR    : Z := -3.
Definition Z_MEM_ERROR     : Z := -4.
Definition Z_BUF_ERROR     : Z := -5.
(* [comment removed for export] *)
Definition Z_NO_FLUSH      : Z := 0.
Definition Z_PARTIAL_FLUSH : Z := 1.
Definition Z_SYNC_FLUSH    : Z := 2.   (* restored: lost in the bundle export (            ,           ) *)
Definition Z_FULL_FLUSH    : Z := 3.
Definition Z_FINISH        : Z := 4.
Definition Z_BLOCK         : Z := 5.
Definition Z_TREES         : Z := 6.

Definition Z_NO_COMPRESSION      : Z := 0.
Definition Z_BEST_SPEED          : Z := 1.   (* restored: lost in the bundle export *)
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

(* [comment removed for export] *)
Definition MSG_NULL : Z := -1.
Definition MSG_ERR (err : Z) : Z := if (err <? -6) || (2 <? err) then 9 else 2 - err.
(* [comment removed for export] *)
Definition MSG_incorrect_header_check      : Z := 10.  (* [comment removed for export] *)
Definition MSG_unknown_compression_method  : Z := 11.  (* [comment removed for export] *)
Definition MSG_invalid_window_size         : Z := 12.  (* [comment removed for export] *)
Definition MSG_unknown_header_flags_set    : Z := 13.  (* [comment removed for export] *)
Definition MSG_header_crc_mismatch         : Z := 14.  (* [comment removed for export] *)
Definition MSG_invalid_block_type          : Z := 15.  (* [comment removed for export] *)
Definition MSG_invalid_stored_block_lengths : Z := 16. (* [comment removed for export] *)
Definition MSG_too_many_length_or_distance_symbols : Z := 17. (* [comment removed for export] *)
Definition MSG_invalid_code_lengths_set    : Z := 18.  (* [comment removed for export] *)
Definition MSG_invalid_bit_length_repeat   : Z := 19.  (* [comment removed for export] *)
Definition MSG_invalid_code_missing_end_of_block : Z := 20. (* [comment removed for export] *)
Definition MSG_invalid_literal_lengths_set : Z := 21.  (* [comment removed for export] *)
Definition MSG_invalid_distances_set       : Z := 22.  (* [comment removed for export] *)
Definition MSG_invalid_literal_length_code : Z := 23.  (* [comment removed for export] *)
Definition MSG_invalid_distance_code       : Z := 24.  (* [comment removed for export] *)
Definition MSG_invalid_distance_too_far_back : Z := 25. (* [comment removed for export] *)
Definition MSG_incorrect_data_check        : Z := 26.  (* [comment removed for export] *)
Definition MSG_incorrect_length_check      : Z := 27.  (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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
(*                          compress's Z/ZIface.v l.608-609, for zlib 1.4's inflateResetKeep (strm->data_type = 0) *)
Definition zs_set_data_type (v : Z) (z : zstrm) : zstrm :=
  mkZS (zs_total_in z) (zs_total_out z) (zs_adler z) v (zs_msg z).
(* [comment removed for export] *)Definition zs_set_msg (v : Z) (z : zstrm) : zstrm :=
  mkZS (zs_total_in z) (zs_total_out z) (zs_adler z) (zs_data_type z) v.

(* [comment removed for export] *)
Record ZCall : Type := mkZCall {
  zc_input : list Z;
  zc_avail_out : Z;
  zc_strm : zstrm
}.

(* [comment removed for export] *)
Record ZRet : Type := mkZRet {
  zr_consumed : Z;
  zr_output : list Z;
  zr_strm : zstrm;
  zr_rc : Z
}.

(* [comment removed for export] *)
Definition zret0 (z : zstrm) (rc : Z) : ZRet := mkZRet 0 [] z rc.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record zhooks (St : Type) : Type := mkHooks {
  zalloc : Z -> Z -> SM St (option (blk * (Z -> Z)));
  zfree : blk -> SM St unit
}.
Arguments mkHooks {St} _ _.
Arguments zalloc {St} _ _ _.
Arguments zfree {St} _ _.

(* [comment removed for export] *)
Definition init_u8 (init : Z -> Z) (base i : Z) : Z := wrap8 (init (base + i)).
Definition init_u16 (init : Z -> Z) (base i : Z) : Z :=
  wrap8 (init (base + 2 * i)) + 256 * wrap8 (init (base + 2 * i + 1)).
Definition init_u32 (init : Z -> Z) (base i : Z) : Z :=
  init_u16 init base (2 * i) + 65536 * init_u16 init base (2 * i + 1).
Definition init_u64 (init : Z -> Z) (base i : Z) : Z :=
  init_u32 init base (2 * i) + 4294967296 * init_u32 init base (2 * i + 1).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record deflate_api (DS : Type) : Type := mkDeflateApi {
  (* [comment removed for export] *)
  da_deflateInit2 : forall St : Type, zhooks St -> ZCall ->
      Z -> Z -> Z -> Z -> Z -> SM St (option DS * ZRet);
  (* [comment removed for export] *)
  da_deflateSetDictionary : DS -> ZCall -> list Z -> DS * ZRet;
  (* [comment removed for export] *)
  da_deflateBound : DS -> Z -> Z;
  (* [comment removed for export] *)
  da_deflate : DS -> ZCall -> Z -> DS * ZRet;
  (* [comment removed for export] *)
  da_deflateEnd : forall St : Type, zhooks St -> DS -> ZCall -> SM St ZRet;
  (* [comment removed for export] *)
  da_compressBound : Z -> Z;
  (* [comment removed for export] *)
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
  (* [comment removed for export] *)
  ia_inflateInit2 : forall St : Type, zhooks St -> ZCall -> Z -> SM St (option IS * ZRet);
  (* [comment removed for export] *)
  ia_inflate : forall St : Type, zhooks St -> IS -> ZCall -> Z -> SM St (IS * ZRet);
  (* [comment removed for export] *)
  ia_inflateSetDictionary : forall St : Type, zhooks St -> IS -> ZCall -> list Z ->
      SM St (IS * ZRet);
  (* [comment removed for export] *)
  ia_inflateEnd : forall St : Type, zhooks St -> IS -> ZCall -> SM St ZRet;
  (* [comment removed for export] *)
  ia_uncompress2 : forall St : Type, zhooks St -> Z -> list Z -> Z ->
      SM St (Z * list Z * Z * Z)
}.
Arguments mkInflateApi {IS} _ _ _ _ _.
Arguments ia_inflateInit2 {IS} _ {St} _ _ _.
Arguments ia_inflate {IS} _ {St} _ _ _ _.
Arguments ia_inflateSetDictionary {IS} _ {St} _ _ _ _.
Arguments ia_inflateEnd {IS} _ {St} _ _ _.
Arguments ia_uncompress2 {IS} _ {St} _ _ _ _.

(* [comment removed for export] *)
(* [comment removed for export] *)