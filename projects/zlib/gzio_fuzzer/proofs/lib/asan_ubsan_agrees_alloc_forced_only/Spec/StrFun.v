(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11-01: copied from proofs/plugin-hostd/fuzz_reply/lib/CJ/Spec/StrFun.v (the cf layer at R that carried fuzz_reply's ASan tops), with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/curl/fuzz_bufq/lib/R/CJ/Spec/StrFun.v; 32 of its 495 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/curl/fuzz_bufq/proofs/lib/R/A/Bz/Spec/StrFun.v, with its module paths changed; 117 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Cells Step Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_StrFun () := KReplay.lz_vm "##I|I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!sD,4Init5Logic3and01!s{>t!sB<3pow!t@@2!sD=8positive!sKI3!tS=add!sC<>pow_pos_nonneg!uw29Datatypes4list01I4!sn&9micromega:ZM!s1';!t'%Proof00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!|N82eq01!va=bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4find!zP@2!z2F8!wbI3!xTE2!v/<6option02!~2<=pow_lt_mono_r!t:E3I!#5M;0C!sA78eq_ind_r!tQ<4lan!#3{<3ltb!sC<6modulo!tG86!tG%!up=mod_pos_bou!}m4!si%4True!#8r=:pow!#5c%!zr<:comparison!sp>7!sL%e!yl@3!#8&F!#9s<3mul!sC<9pow_add_!{^79SatDivModCZ_mod!uj&!s,&!sz=ltb_spec!#8,<7reflect00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib7ZBridgeBzb_land_pow2_small!}SF5!sJF!#<4<9!t?$comm!zX83no!#>E=sub!}=E4!#3CH!x{>lor!w9o4Spec6StrFun7lor_!#?/>7div_mo!~S>div!}oAneg!}o%!sM+5!um$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!~c=1!z^s9LiaTuning9zify_done!z3F7!y2E5!#4z75Fals!#4{>8mod_same!w}=lor_0!#7p=!{^%dia!~r=@!sI$lor_distr_r!vvs5Bytes?!t5$!#80$w2_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Fixpoint find_byte (c : Z) (l : list byte) : option nat :=
  match l with
  | [] => None
  | b :: l' => if bv_unsigned b =? c then Some 0%nat
               else match find_byte c l' with Some i => Some (S i) | None => None end
  end.

Lemma find_byte_Some : forall c l i, find_byte c l = Some i ->
  (i < length l)%nat /\ (exists b, nth_error l i = Some b /\ bv_unsigned b = c) /\
  (forall j b, (j < i)%nat -> nth_error l j = Some b -> bv_unsigned b <> c).
Proof.
  intros c l; induction l as [|b l IH]; intros i H; cbn in H; [discriminate|].
  destruct (Z.eqb_spec (bv_unsigned b) c) as [E|NE].
  - injection H as <-. cbn. split; [lia|]. split. { exists b. auto. } intros; lia.
  - destruct (find_byte c l) as [i'|] eqn:F; [|discriminate]. injection H as <-.
    destruct (IH i' eq_refl) as (Hl & (b' & Hn & Hb') & Hmin). cbn. split; [lia|]. split. { exists b'. auto. }
    intros [|j] b2 Hj Hn2; cbn in Hn2. { injection Hn2 as <-. exact NE. } eapply Hmin; [|exact Hn2]. lia.
Qed.

Lemma find_byte_None : forall c l, find_byte c l = None -> forall j b, nth_error l j = Some b -> bv_unsigned b <> c.
Proof.
  intros c l; induction l as [|b l IH]; intros H j b2 Hn; [destruct j; discriminate|].
  cbn in H. destruct (Z.eqb_spec (bv_unsigned b) c) as [E|NE]; [discriminate|].
  destruct (find_byte c l) eqn:F; [discriminate|].
  destruct j as [|j]; cbn in Hn. { injection Hn as <-. exact NE. } eapply IH; eauto.
Qed.

Lemma find_byte_app_r : forall c l1 l2, find_byte c l1 = None ->
  find_byte c (l1 ++ l2) = match find_byte c l2 with Some i => Some (length l1 + i)%nat | None => None end.
Proof.
  intros c l1; induction l1 as [|b l1 IH]; intros l2 H; cbn in *. { destruct (find_byte c l2); reflexivity. }
  destruct (bv_unsigned b =? c); [discriminate|]. destruct (find_byte c l1) eqn:F; [discriminate|].
  rewrite (IH l2 eq_refl). destruct (find_byte c l2); reflexivity.
Qed.

Lemma find_byte_charact : forall c l i b,
  nth_error l i = Some b -> bv_unsigned b = c ->
  (forall j b', (j < i)%nat -> nth_error l j = Some b' -> bv_unsigned b' <> c) ->
  find_byte c l = Some i.
Proof.
  intros c l i b Hn Hb Hmin. destruct (find_byte c l) as [i'|] eqn:F.
  - destruct (find_byte_Some _ _ _ F) as (Hl & (b' & Hn' & Hb') & Hmin').
    destruct (Nat.lt_trichotomy i i') as [Hlt|[->|Hgt]].
    + exfalso. exact (Hmin' _ _ Hlt Hn Hb).
    + reflexivity.
    + exfalso. exact (Hmin _ _ Hgt Hn' Hb').
  - exfalso. exact (find_byte_None _ _ F _ _ Hn Hb).
Qed.

Lemma find_byte_None_intro : forall c l,
  (forall j b, nth_error l j = Some b -> bv_unsigned b <> c) -> find_byte c l = None.
Proof.
  intros c l H. destruct (find_byte c l) as [i|] eqn:F; [|reflexivity].
  destruct (find_byte_Some _ _ _ F) as (_ & (b & Hn & Hb) & _). exfalso. exact (H _ _ Hn Hb).
Qed.

Lemma find_byte_notin : forall c l, (forall b, In b l -> bv_unsigned b <> c) -> find_byte c l = None.
Proof.
  intros c l H. apply find_byte_None_intro. intros j b Hn. apply H. eapply nth_error_In; eauto.
Qed.

Lemma find_byte_hit : forall c l b rest,
  (forall b', In b' l -> bv_unsigned b' <> c) -> bv_unsigned b = c ->
  find_byte c (l ++ b :: rest) = Some (length l).
Proof.
  intros c l b rest Hl Hb. rewrite find_byte_app_r by (apply find_byte_notin; exact Hl).
  cbn. rewrite (proj2 (Z.eqb_eq _ _) Hb). f_equal. lia.
Qed.

Definition memchr_res (A : Z) (c : Z) (n : Z) (buf : list byte) : Z :=
  match find_byte c (firstn (Z.to_nat n) buf) with Some i => A + Z.of_nat i | None => 0 end.

Definition memchr_ok (A c n : Z) (buf : list byte) : Prop :=
  match find_byte c (firstn (Z.to_nat n) buf) with
  | Some j => (n <= Z.of_nat (length buf) \/
               Z.of_nat j + 1 + (- (A + Z.of_nat j + 1)) mod 8 <= Z.of_nat (length buf))%Z
  | None => (n <= Z.of_nat (length buf))%Z
  end.

Definition strnlen_res (n : Z) (buf : list byte) : Z :=
  match find_byte 0 (firstn (Z.to_nat n) buf) with Some i => Z.of_nat i | None => n end.

Section NulTerminated.
  Variables (A n : Z) (str slack : list byte).
  Hypothesis NONUL : ~ In (Z_to_bv 8 0) str.
  Hypothesis PAD : ((- (A + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z.

  Lemma str_bytes_nz : forall b, In b str -> bv_unsigned b <> 0.
  Proof. intros b Hb E. apply NONUL. replace (Z_to_bv 8 0) with b; [exact Hb|]. apply bv_eq. rewrite E. reflexivity. Qed.

  Lemma find_byte_cstr : (Z.of_nat (length str) < n)%Z ->
    find_byte 0 (firstn (Z.to_nat n) (str ++ Z_to_bv 8 0 :: slack)) = Some (length str).
  Proof.
    intros Hn. rewrite firstn_app. rewrite firstn_all2 by lia.
    destruct (Z.to_nat n - length str)%nat as [|k] eqn:E; [lia|]. cbn [firstn].
    apply find_byte_hit; [apply str_bytes_nz| reflexivity].
  Qed.

  Lemma find_byte_cstr_short : (n <= Z.of_nat (length str))%Z ->
    find_byte 0 (firstn (Z.to_nat n) (str ++ Z_to_bv 8 0 :: slack)) = None.
  Proof.
    intros Hn. rewrite firstn_app. replace (Z.to_nat n - length str)%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r.
    apply find_byte_notin. intros b Hb. apply str_bytes_nz. rewrite <- (firstn_skipn (Z.to_nat n) str). apply in_or_app. left. exact Hb.
  Qed.

  Lemma memchr_ok_cstr : memchr_ok A 0 n (str ++ Z_to_bv 8 0 :: slack).
  Proof.
    unfold memchr_ok. destruct (Z.lt_ge_cases (Z.of_nat (length str)) n) as [Hn|Hn].
    - rewrite find_byte_cstr by lia. right. rewrite length_app. cbn [length]. lia.
    - rewrite find_byte_cstr_short by lia. rewrite length_app. cbn [length]. lia.
  Qed.

  Lemma strnlen_res_cstr :
    strnlen_res n (str ++ Z_to_bv 8 0 :: slack) = Z.min (Z.of_nat (length str)) n.
  Proof.
    unfold strnlen_res. destruct (Z.lt_ge_cases (Z.of_nat (length str)) n).
    - rewrite find_byte_cstr by lia. lia.
    - rewrite find_byte_cstr_short by lia. lia.
  Qed.
End NulTerminated.

Fixpoint strncmp_walk (l r : list byte) (k : nat) {struct l} : option Z :=
  match l, r with
  | a :: l', b :: r' =>
      if ((bv_unsigned a =? 0) || (bv_unsigned b =? 0) || Nat.eqb k 0 || negb (bv_unsigned a =? bv_unsigned b))%bool
      then Some (bv_unsigned a - bv_unsigned b)
      else match k with O => Some (bv_unsigned a - bv_unsigned b) | S k' => strncmp_walk l' r' k' end
  | _, _ => None
  end.
Definition strncmp_model (l r : list byte) (n : Z) : option Z :=
  if n =? 0 then Some 0 else strncmp_walk l r (Z.to_nat (n - 1)).

Fixpoint memcmp_model (l r : list byte) (n : nat) {struct n} : option Z :=
  match n with
  | O => Some 0
  | S n' =>
      match l, r with
      | a :: l', b :: r' => if bv_unsigned a =? bv_unsigned b then memcmp_model l' r' n' else Some (bv_unsigned a - bv_unsigned b)
      | _, _ => None
      end
  end.

Section WithSegs.
Variable segs : list MemImageType.Segment.

Lemma u8arr_write_bytes : forall m A bs (i : Z) xs,
  u8arr segs m A bs -> (0 <= i)%Z -> (Z.to_nat i + length xs <= length bs)%nat ->
  u8arr segs (write_to_mem m (wa (A + i)) xs) A (upd_bytes bs (Z.to_nat i) xs).
Proof.
  intros m A bs i xs [Hb Hw] Hi Hl. split.
  - apply bytes_at_write_inside; assumption.
  - rewrite upd_bytes_length by lia. apply wr_at_write. exact Hw.
Qed.

Lemma u8arr_store_ok_n : forall m A bs (i : Z) n a,
  u8arr segs m A bs -> (0 <= i)%Z -> (i + Z.of_nat n <= Z.of_nat (length bs))%Z -> a = wa (A + i) ->
  store_ok segs m a n = true.
Proof. intros m A bs i n a [_ Hw] Hi Hn ->. eapply wr_at_store_ok; eauto; lia. Qed.

Lemma rw_cells_CB_length : forall m A n bs, rw_cells segs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[H _] _]. cbn in H. tauto. Qed.
End WithSegs.

Definition filled (c : byte) (bs : list byte) (Q : Z -> Prop) : Prop :=
  forall j, (0 <= j < Z.of_nat (length bs))%Z -> Q j -> nth_error bs (Z.to_nat j) = Some c.

Lemma filled_init : forall c bs, filled c bs (fun _ => False).
Proof. intros c bs j _ []. Qed.

Lemma nth_error_repeat' : forall {X} (x : X) k i, (i < k)%nat -> nth_error (repeat x k) i = Some x.
Proof. intros X x k; induction k as [|k IH]; intros [|i] H; cbn; try lia; auto. apply IH. lia. Qed.

Lemma filled_upd : forall c bs Q i k,
  filled c bs Q -> (i + k <= length bs)%nat ->
  filled c (upd_bytes bs i (repeat c k)) (fun j => Q j \/ (Z.of_nat i <= j < Z.of_nat i + Z.of_nat k)%Z).
Proof.
  intros c bs Q i k HF Hk j Hj HQ. rewrite upd_bytes_length in Hj by (rewrite repeat_length; lia).
  rewrite upd_bytes_nth by (rewrite ?repeat_length; lia). rewrite repeat_length.
  destruct (Nat.leb_spec0 i (Z.to_nat j)); destruct (Nat.ltb_spec0 (Z.to_nat j) (i + k)); cbn [andb];
    first [ apply nth_error_repeat'; lia | destruct HQ as [HQ|HQ]; [apply HF; [lia| exact HQ] | exfalso; lia] ].
Qed.

Lemma filled_updZ : forall c bs Q (i : Z) k,
  filled c bs Q -> (0 <= i)%Z -> (Z.to_nat i + k <= length bs)%nat ->
  filled c (upd_bytes bs (Z.to_nat i) (repeat c k)) (fun j => Q j \/ (i <= j < i + Z.of_nat k)%Z).
Proof.
  intros c bs Q i k HF Hi Hk j Hj HQ. apply (filled_upd c bs Q (Z.to_nat i) k HF Hk j Hj). destruct HQ; [left; assumption| right; lia].
Qed.

Lemma filled_all : forall c bs Q, filled c bs Q -> (forall j, (0 <= j < Z.of_nat (length bs))%Z -> Q j) -> bs = repeat c (length bs).
Proof.
  intros c bs Q HF HQ. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length bs)) as [Hi|Hi].
  - rewrite nth_error_repeat' by lia. replace i with (Z.to_nat (Z.of_nat i)) by lia. apply HF; [lia|]. apply HQ. lia.
  - rewrite (proj2 (nth_error_None _ _)) by lia. rewrite (proj2 (nth_error_None _ _)) by (rewrite repeat_length; lia). reflexivity.
Qed.

Lemma Z_to_bv8_mod : forall z, Z_to_bv 8 z = Z_to_bv 8 (z mod 256).
Proof. intros z. apply bv_eq. rewrite !Z_to_bv_unsigned. change (bv_wrap 8 ?x) with (x mod 256)%Z. rewrite Z.mod_mod by lia. reflexivity. Qed.

Lemma land_align_down : forall x j, 0 <= x < 2^64 -> 0 <= j <= 64 ->
  Z.land x (2^64 - 2^j) = x - x mod 2^j.
Proof.
  intros x j Hx Hj.
  replace (2^64 - 2^j)%Z with (Z.ldiff (Z.ones 64) (Z.ones j)).
  2:{ rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
      unfold Z.ones. rewrite Z.shiftl_mul_pow2 by lia.
      replace (2^64)%Z with (2^j * 2^(64-j))%Z by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
      replace (Z.pred (1 * (2 ^ j * 2 ^ (64 - j))))%Z with ((2^(64-j) - 1) * 2^j + (2^j - 1))%Z by lia.
      rewrite Z.div_add_l by lia. rewrite Z.div_small by (split; [lia| apply Z.lt_pred_l || lia]). lia. }
  rewrite Z.ldiff_land, Z.land_assoc. rewrite <- Z.ldiff_land.
  rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  pose proof (Z.div_mod x (2^j)%Z ltac:(lia)). lia.
Qed.

Definition zseq (n : nat) : list Z := map Z.of_nat (seq 0 n).
Lemma forallb_zseq : forall n f, forallb f (zseq n) = true -> forall c, 0 <= c < Z.of_nat n -> f c = true.
Proof.
  intros n f H c Hc. rewrite forallb_forall in H. apply H. unfold zseq. apply in_map_iff.
  exists (Z.to_nat c). split; [lia|]. apply in_seq. lia.
Qed.

Lemma brute256_ok : forall (P : Z -> bool), forallb P (zseq 256) = true -> forall c, 0 <= c < 256 -> P c = true.
Proof. intros P H c Hc. exact (forallb_zseq 256 P H c Hc). Qed.

Lemma word_eq_of_eqb : forall x y : Z, (x mod 2^64 =? y mod 2^64) = true -> Z_to_bv 64 x = Z_to_bv 64 y.
Proof. intros x y H. apply Z.eqb_eq in H. apply bv_eq. rewrite !Z_to_bv_unsigned. exact H. Qed.

Lemma map_unsigned_inj : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hx Hl. f_equal; [apply bv_eq; exact Hx| apply IH; exact Hl].
Qed.

Definition list_Z_eqb (l1 l2 : list Z) : bool := if list_eq_dec Z.eq_dec l1 l2 then true else false.
Lemma list_Z_eqb_eq : forall l1 l2, list_Z_eqb l1 l2 = true -> l1 = l2.
Proof. intros l1 l2. unfold list_Z_eqb. destruct (list_eq_dec Z.eq_dec l1 l2); [auto|discriminate]. Qed.

Lemma bcast_ok : forall (F : Z -> list byte) k,
  forallb (fun c => list_Z_eqb (map bv_unsigned (F c)) (repeat c k)) (zseq 256) = true ->
  forall c, 0 <= c < 256 -> F c = repeat (Z_to_bv 8 c) k.
Proof.
  intros F k H c Hc. apply map_unsigned_inj.
  pose proof (forallb_zseq 256 _ H c Hc) as E. cbn beta in E. apply list_Z_eqb_eq in E. rewrite E.
  rewrite map_repeat. f_equal. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small. unfold bv_modulus. cbn. lia.
Qed.

Definition BC4 := 16843009.
Definition BC8 := 72340172838076673.

Lemma le4_bcast : forall c, 0 <= c < 256 -> le4 (Z_to_bv 64 (c * BC4)) = repeat (Z_to_bv 8 c) 4.
Proof. apply (bcast_ok (fun c => le4 (Z_to_bv 64 (c * BC4))) 4). vm_compute. reflexivity. Qed.
Lemma le8_bcast : forall c, 0 <= c < 256 -> le8 (Z_to_bv 64 (c * BC8)) = repeat (Z_to_bv 8 c) 8.
Proof. apply (bcast_ok (fun c => le8 (Z_to_bv 64 (c * BC8))) 8). vm_compute. reflexivity. Qed.
Lemma le1_byte : forall x : word, le1 x = [Z_to_bv 8 (bv_unsigned x mod 256)].
Proof. intros x. cbn. rewrite <- Z_to_bv8_mod. reflexivity. Qed.

Definition copied (src bs : list byte) (k : nat) : Prop :=
  length bs = length src /\ firstn k bs = firstn k src.

Lemma copied_0 : forall src bs, length bs = length src -> copied src bs 0.
Proof. intros src bs H. split; [exact H| reflexivity]. Qed.

Lemma copied_all : forall src bs k, copied src bs k -> (length src <= k)%nat -> bs = src.
Proof.
  intros src bs k [Hl Hf] Hk. rewrite <- (firstn_all2 (n:=k) bs) by lia. rewrite <- (firstn_all2 (n:=k) src) by lia. exact Hf.
Qed.

Lemma firstn_app_len : forall {X} (a b : list X) k, k = length a -> firstn k (a ++ b) = a.
Proof. intros X a b k ->. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r. Qed.

Lemma app_firstn_mid_skipn : forall {X} (l : list X) p k,
  firstn p l ++ firstn k (skipn p l) ++ skipn (p + k) l = l.
Proof.
  intros X l p k. rewrite <- (firstn_skipn p l) at 4. f_equal.
  replace (skipn (p + k) l) with (skipn k (skipn p l)) by (rewrite skipn_skipn; f_equal; lia). apply firstn_skipn.
Qed.

Lemma copied_upd : forall src bs p xs,
  copied src bs p -> firstn (length xs) (skipn p src) = xs -> (p + length xs <= length src)%nat ->
  copied src (upd_bytes bs p xs) (p + length xs).
Proof.
  intros src bs p xs [Hl Hf] Hx Hp. split.
  - rewrite upd_bytes_length by lia. exact Hl.
  - unfold upd_bytes. rewrite app_assoc.
    assert (L1 : length (firstn p bs ++ xs) = (p + length xs)%nat) by (rewrite app_length, firstn_length; lia).
    rewrite (firstn_app_len (firstn p bs ++ xs)) by lia.
    transitivity (firstn (p + length xs) (firstn p src ++ xs ++ skipn (p + length xs) src)).
    + assert (L2 : length (firstn p src ++ xs) = (p + length xs)%nat) by (rewrite app_length, firstn_length; lia).
      rewrite app_assoc, (firstn_app_len (firstn p src ++ xs)) by lia. rewrite Hf. reflexivity.
    + f_equal. etransitivity; [ | apply (app_firstn_mid_skipn src p (length xs))]. rewrite Hx. reflexivity.
Qed.

Lemma copied_updZ : forall src bs (P : Z) xs,
  copied src bs (Z.to_nat P) -> (0 <= P)%Z -> firstn (length xs) (skipn (Z.to_nat P) src) = xs ->
  (Z.to_nat P + length xs <= length src)%nat ->
  copied src (upd_bytes bs (Z.to_nat P) xs) (Z.to_nat (P + Z.of_nat (length xs))).
Proof.
  intros src bs P xs HC HP Hx Hl. replace (Z.to_nat (P + Z.of_nat (length xs))) with (Z.to_nat P + length xs)%nat by lia.
  apply copied_upd; assumption.
Qed.

Lemma window_ex : forall (l : list byte) (i : Z) (k : nat), (Z.to_nat i + k <= length l)%nat ->
  exists xs, firstn k (skipn (Z.to_nat i) l) = xs /\ length xs = k.
Proof. intros l i k H. eexists. split; [reflexivity|]. rewrite firstn_length, skipn_length. lia. Qed.

Lemma window_nth : forall (l xs : list byte) (base : Z) (k c : nat) (i : Z),
  firstn k (skipn (Z.to_nat base) l) = xs -> (0 <= base)%Z -> (c < k)%nat -> i = base + Z.of_nat c ->
  nth_error l (Z.to_nat i) = nth_error xs c.
Proof.
  intros l xs base k c i H Hb Hc ->. rewrite <- H. rewrite nth_error_firstn.
  replace (Nat.ltb c k) with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite nth_error_skipn. f_equal. lia.
Qed.

Lemma window_sub : forall (l xs : list byte) (base : Z) (k c j : nat) (i : Z),
  firstn k (skipn (Z.to_nat base) l) = xs -> (0 <= base)%Z -> (c + j <= k)%nat -> i = base + Z.of_nat c ->
  firstn j (skipn (Z.to_nat i) l) = firstn j (skipn c xs).
Proof.
  intros l xs base k c j i H Hb Hc ->. rewrite <- H.
  rewrite skipn_firstn_comm, firstn_firstn, skipn_skipn by lia. f_equal; [lia|]. f_equal. lia.
Qed.

Lemma byte_range : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b) as H. unfold bv_modulus in H. cbn in H. cbn. lia. Qed.

Lemma bv_wrap32_eq : forall z, bv_wrap 32 z = z mod 2^32.
Proof. reflexivity. Qed.
Lemma bv_swrap32_eq : forall z, bv_swrap 32 z = (z + 2^31) mod 2^32 - 2^31.
Proof. reflexivity. Qed.

Lemma le_bytes_to_word4 : forall b0 b1 b2 b3 : byte,
  bv_unsigned (le_bytes_to_word [b0;b1;b2;b3]) = bv_unsigned b0 + 256 * bv_unsigned b1 + 65536 * bv_unsigned b2 + 16777216 * bv_unsigned b3.
Proof.
  intros. unfold le_bytes_to_word. rewrite bytes_le_to_Z_le_val. cbn [map le_val].
  pose proof (byte_range b0). pose proof (byte_range b1). pose proof (byte_range b2). pose proof (byte_range b3).
  rewrite unsigned_lit by lia. lia.
Qed.

Lemma lw_unsigned4 : forall b0 b1 b2 b3 : byte,
  bv_unsigned (sext 64 (bv_extract 0 32 (le_bytes_to_word [b0;b1;b2;b3]))) =
  bv_unsigned b0 + 256 * bv_unsigned b1 + 65536 * bv_unsigned b2 + 16777216 * bv_unsigned b3 + (2^64 - 2^32) * (bv_unsigned b3 / 128).
Proof.
  intros. rewrite sext_small, Z_to_bv_unsigned, signed_of_extract, le_bytes_to_word4 by reflexivity.
  pose proof (byte_range b0). pose proof (byte_range b1). pose proof (byte_range b2). pose proof (byte_range b3).
  rewrite bv_swrap32_eq. change (bv_wrap 64 ?x) with (x mod 2^64).
  Z.div_mod_to_equations. lia.
Qed.

Lemma Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (byte_range b) as Hb.
  assert (HR : 0 <= bytes_le_to_Z bs). { rewrite bytes_le_to_Z_le_val. apply (proj1 (le_val_range _ (bytes_ok_map bs))). }
  rewrite lor_shiftl8_add by lia.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8)%Z. change (2^8) with 256.
    replace (bv_unsigned b + 256 * bytes_le_to_Z bs) with (bv_unsigned b + bytes_le_to_Z bs * 256) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
    replace (bv_unsigned b + 256 * bytes_le_to_Z bs) with (bv_unsigned b + bytes_le_to_Z bs * 256) by lia.
    rewrite Z.div_add, Z.div_small by lia. cbn [Z.add]. exact IH.
Qed.

Lemma le4_of_mod32 : forall (v : word) (bs : list byte), length bs = 4%nat ->
  bv_unsigned v mod 2^32 = le_val (map bv_unsigned bs) -> le4 v = bs.
Proof.
  intros v bs Hl Hv. unfold le4.
  rewrite <- (Z_to_le_bytes_mod 4 _ 32) by (cbn; lia). change (2 ^ 32) with (2^32) in *. rewrite Hv.
  rewrite <- bytes_le_to_Z_le_val, <- Hl. apply Z_to_le_bytes_to_Z.
Qed.

Lemma le1_of_mod8 : forall (v : word) (b : byte), bv_unsigned v mod 2^8 = bv_unsigned b -> le1 v = [b].
Proof.
  intros v b Hv. unfold le1. rewrite <- (Z_to_le_bytes_mod 1 _ 8) by (cbn; lia). change (2^8) with (2^8) in *. rewrite Hv.
  cbn. f_equal. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma le1_zxb : forall b : byte, le1 (Z_to_bv 64 (bv_unsigned b)) = [b].
Proof. intros b. apply le1_of_mod8. pose proof (byte_range b). rewrite unsigned_lit by lia. apply Z.mod_small. cbn. lia. Qed.

Lemma le4_lw : forall w : list byte, length w = 4%nat -> le4 (sext 64 (bv_extract 0 32 (le_bytes_to_word w))) = w.
Proof.
  intros w Hl. destruct w as [|b0 [|b1 [|b2 [|b3 [|]]]]]; try (cbn in Hl; discriminate).
  apply le4_of_mod32; [reflexivity|]. rewrite lw_unsigned4. cbn [map le_val].
  pose proof (byte_range b0). pose proof (byte_range b1). pose proof (byte_range b2). pose proof (byte_range b3).
  Z.div_mod_to_equations. lia.
Qed.

Lemma lor_add : forall hi lo k, 0 <= k -> 0 <= lo < 2^k -> hi mod 2^k = 0 -> Z.lor hi lo = hi + lo.
Proof.
  intros hi lo k Hk Hlo Hhi.
  assert (HL : Z.land hi lo = 0).
  { rewrite <- (Z.mod_small lo (2^k)) by lia. rewrite <- Z.land_ones by lia.
    rewrite (Z.land_comm lo), Z.land_assoc, Z.land_ones, Hhi by lia. apply Z.land_0_l. }
  pose proof (Z.add_lor_land hi lo). lia.
Qed.
Lemma lor_add' : forall lo hi k, 0 <= k -> 0 <= lo < 2^k -> hi mod 2^k = 0 -> Z.lor lo hi = lo + hi.
Proof. intros. rewrite Z.lor_comm, (lor_add hi lo k); lia. Qed.

Lemma land_single_bit : forall x k, 0 <= x -> 0 <= k ->
  Z.land x (2^k) = if x mod 2^(k+1) <? 2^k then 0 else 2^k.
Proof.
  ltac2:(KReplay.run1z (kr_t_StrFun ()) [] "#$>-p%1p%2p%3p%4p'2g0000S10Q10g000NS11g000jS12f1O2S13Q13g001Hg001cS14Q12g002?S15g002\S16g003:S17g003_S18O1O1S19f2O2S1:O2S1;Q14Q1:Q15Q19g004DS1<f2Q16Q!sU$2S1=O!sU$>g004aS1?Q19f2g005IS1@g005iS1AO1g006US1BQ!s3&75S1CQ10!s3%SS1D!s3'81S1Eg008US1F!s;'9@S1Gg009_S1HQ!uL$:?S1Ig00:_S1J!u~%;JS1KQ10Q1!tb$Lg00;mS1MQ!s<&9O2S1NO4g00<TS1OO7g00=4Q!t6&Q1IO2S1Pg00=Vf0!u=$>HS1Qg00>bS1Rg00?BS1SO2g00?bS1TQ!s;$@<f0f2O2Q1SO3dg00@h!tT%f1O3O4S1Ui204__ffpB2120i218__varmap!s8$1i225__wit!s5$2!w=$2!u#&Vf0i237__arith!sG$3!t,$@!vk$Q!vs,AGS1WQ10!xq%XQ!vs,AeS1Y!u^,GQ!vd$Q1IQ1E!s=9J!t1$Lg00BIS1Zg00C0S1[!s<$8O2S1\O4Q1OO7S1]g00CSS1^Q1HO1Q1]O8Q1PQ1U!ud%!uX%!uO%i244__x1pB0124S1_!sv$1Q12f0O2S1`Q13pB1000pB1!sH$af0f3!uG%b!ur%!x-$D5!z#$Q1=!u~3Q!yn&!ut'!uXB!y0%!{6,cQ1MQ1N!uS&!u>;!wg$!s[%!wl$f0!w^<Q!wO,Q!wJ;]Q!v[+!wUAQ!wP$D\S1d!s7$\Q1cO3S1e!t~&!w@=!w8'f!s^$`!w;%Q1<f1!ut,O2S1g!wE1hQ!w='!uQC!u/@\!vt$e!vtB!tr%!sW$4f0Q1<f!wa-O2!tb%f0f3O!sW%3O6!x{$E?S1iQ1;Q1>!}Q$EZS1j!~q%F8S1k!#4n$f3O2S1lf4O2S1m!t4$TQ10f0Q1R!sS&VS1ng00G3S1of5!s]%Q1<f4!y8/pO2S1qO2!s|&!su$rO2!vm$rn010!s#$20000O3i251z!uN$5S1sg00GSS1t!tK$kQ1lQ1of4!t6,3!t6/u!wW%vO2Q1sQ1v!tr%GoS1wf5Q1qQ1?!s]$pO2Q1V!x?,5!sk/xO!#3S'!t3'6!sF/yO2S1z!vz$!xd%00!}G&!#4+%{g00HVS1|g00I2S1}!sl&7!sl/~f1O3pB0000i262Ha!uh$6Q1{Q1|!su'!tN%~O2S20!t?-!sN$?Q19f6!u?-f7!u/1f8O2S21!s^'S2!s/&!t1'}Q19f9!tU,!tO;f9O2S23!tN1f1Q1Qg00IVg00J<!us'!t]$eS24O1S25!tf&8!tf+!sl,f4Q!sK%6!wL,9!v>-27!wL5:!sF/!uS$9!su'!y4$!#8-6J]S2:!sA$!#59$f1Q!#8>$2O2S2;O4!#3oC!#8RWQ1ZQ!#3v%[!zC%K;!u1+<Q1cO3!~7+!#4uJMQ!#97+2=O8!s`,!tq\2<!tT32=O8!#5hBi274__x!s4%7!wA'g!wu%f!z/+!xl&!w/$>!sC&2!|E1!#4M$!s+$7f0f;!xZ,;!#6a/2?f1f9O4!#4q$i286__sat3!s6$8i29!s6%!tt%9i2:!s6%!u2%:!s<';!s<%2!s6$;!sb%O3Q1iQ1`!#6=%q!{%%!#3t$!tZ%xO2S2@!s7$iQ!u?$f2f0!#6[$0125f!xL$`S2A!|=&5!#5>&!u91Bg00L=!sG$!#;N+Q!s~$of6Q2@O2S2CO2!#6a%1Q2CO3S2DeS2EQ2Dg00L`S2Ff7Q1zf5O3S2G!|I'zO2S2H!s4'of8Q2!to&!~W%I!#5N&~O2S2J!#5Q/8!tt/!}$027!sj/K!s/'L!#3F-Q28!#3G2S2M!#3J/!}[,!#3@$S2N!#4k%9O2S2O!#4n+:!#4n1;O2S2P!yH1S2Q!#4n/<!tM5R!#4q5<O2S2S!tW3TQ!#4R';!#4R+!sM+S2UQ!#4N-<!#4--V!#4N4=!sF/WO2S2X!sq,YQ1_Q1af0f>f<O!zB%!z~&!z^%!zj/!z`/i2<!zv%!{d%<i2=5heq_r!s5$=Q!y4$Q2GQ2IQ2JQ2LQ2MQ2NQ2OQ2QQ2RQ!u]%!uB%2Y!#D&a!#50$c!#CrC!vR%!v,'!#Cr&!ufG!u\%!uS%O5O6!}V$3Q14f1Q2BO2O2g00MQf!xI'6O2S2Z!s<$N4S2[!}W$Q2ZO2Q1n!s0&!s2%3!sX&7O2S2\O2Q1RQ!sV%4Q21!}0'Q!#A3':O2S2]!t/%^!#A$$f!{9%]!#@B2f1Q14f5Q23O2S2_Q1j!sp%f6Q2]O2!s3$!#Ap&2!zo$125S2`g00NWS2af6f:!~l,;!|C$S2b!~l+6Q2bO3S2ceS2dQ2cQ2Ff<Q2?f:O3S2e!|y'?O!wA+of=!}~'VO2S2f!~'/g!~o&!sA%h!~o,2W!{=5>!{=/iO!#7i1S2j!~o01<f?!sW/k!}W5l!#@s52kO2S2m!}X3n!#31%>O2S2o!#31+?!#311@!te5p!#3-/A!tU5q!#3-5AO2S2r!tT3s!#3-+@!#3-+!sM+S2t!#3-/A!uv/u!vo5B!sF/vO2S2wO2S2x!st'yp-!#@_9Q!#@Z$2;f!}n+O4S2z!#@SC!#K0E!#Q^$7!tg+{!#?R'|!#?PAg00PBS2}!#Ng9g00PfS2~!sE7f4O6S30!#?g-!sm;Q2|O7S31!#@-D!#?~$i2>4__p!#S>$>!vq-4f!#UD$32!#3a$f3O2!#=r-3O!#@4=!s+$>f!sm$?Q!#>2'CO2S33!#G%&33f?f9f=O5!#5MXQ!~B&eQ2gQ2hQ2jQ2lQ2nQ2oQ2pQ2qQ!zQ%!z6%2y!#9Q'CfA!#9QN!tB/S34O4Q2^g00QJS35Q!#5P$O6i2?2Hl!vd$?f!#Xi$QmS36Q2_O1!#5?&<Q2]g00RFS37!#5J%S38!#5O/f7!#5N&!uUU!{r9z!#:RI!#UN%g00RcS39!|P${Q1\O3O3g00SFS3:Q!{V+!yrG!t`'!#8~$<f0Q37f1!#DD$!#3o$!#FV/?Q33!w^[g00SmS3;Q2]Q38O2S3<g00TJ!s6%f:Q34!vnGg00UjS3=fA!#46+@!#46,3>O2S3?O2Q36!uN&3?Q12O3O1!x0&B!xU$!sf'2uO2S3@g00VKS3AfBQ3@!#<W$o!s2+O!#]/%Q1w!s:&!#5a%!s1%i!#:J+CQ2wO2S3B!sI%3B!s6$!}='g00VhS3C!sM&Q14Q2wQ12!sk&!#Ud,C!#HB/3DQ1ofDQ3DO2S3E!#;c$3E!s`$!t&-WOS3F!sM&!ur'D!ur$!s4'AfE!t2,D!t21GO2!#=j%!su&X5S3HfEQ!s@%!sg%G!sI$S3I!yJ'ofF!sx,E!sx1JO2fF!sw/[S3Kg00Y7S3LfFQ3JO2S3MeQ3Mf0Q1|Q1{f8!#5'$i2@1!#VH$@S3NQ1{!#:|/H!um&12@f9!#T-$3O!#:w%H!#<@1IO2S3!#HK'f3!t6&=!t6%!t1'Q!t12Q1<fK!ym/R!tA->!tA&S!sX&3R!#;b4L!sc/TO2S3U!#73'!#;\<!#;GBg00Z[S3V!#3+72|O6!#SRB!#:4930!#<IEg00[?!#3{&N!#UO'!#;:E!#HXD!#4|$1\Q2{O3S3W!#4r'!sa?3WQ1M!#5G+O7!#<AJ!#<9$S3X!wQ,32g00[bS3Y!~I'if!#H{&Af!#[[&!~L/37!#<R$S3Z!~K&Z!#<aFS3[f!#VQ&!zZ$\!zg&MO2fIfCfG!#<\5;i2A2z!#lo$A!#6r3A!tc0B!sv&FO2S3]O2S3^!tn&^Q3]O2O2ei2B2H!#NE$Bi2C2H!t:%Ci2D2H!#8-$Di2E2H!vZ%Ei2F2H!vl%Fi2G1H!s1$G!tQ-!#>A<!#<G%2Q2`!#;vT!#OIa3:Q1L!#OIC!#4w$!#5S$!#OGZQ1oQ2]Q2]O2g00\?!s3$!udQ!zJ'!#mYS!}+:2=Q!#F&93O6!}k-!#3T9!~nC!vz/O6!}-H!#F;'!#;2$!#rV$3_f!#Qi'f1!#:L$!};'!|R4!#F/$Q33!#;&$33f@O3!wxYO2O6O6O!#>c'<f6O3!#^p%3;Q2PQ37f7Q2PO2S3`O2S3aQ!#Aa+kQ2Sf0O2Q2SO3i2H1r!uX$H!{U&3;!sI$P!se&b!s4&!sn%cO!#SN/2S!#D~'!sc%2P!t7,3;f!t<&Q37f8Q2S!#45%!s\41kQ3`!t>&d!sg/!tx/!sX%S3e!}M,3eg00\aQ2PO1Q3dQ2aQ3`f;!#Ts+<Q2?O2S3f!wl+7Q3fO3S3geS3hQ3gQ2Ff=Q2ff;O3S3!#49&2!sW$!#AO&>Q2X!#5s+S3j!#Th&WO2S3k!#Th,i!#<;'!#SM/!s\$l!#TQ/3>!#Rk33m!#Rk/3?!#Ra13!#T7&!uI$oQ1VQ2t!t+'!#Sp0B!t'5!#Sp6BO2S3!#Sp23sQ3=!#DY&!#E_+@!#E_0C!#E_%2wQ3A!#DB%O2Q3B!#EH0!#D[%2x!#85,E!#7y%E!{o$!tL'Q3C!#D,'4!#D&%!#E1&3GQ1o!#CT%S3t!wb%3t!#Dr/Q3F!#Cv&!#Ch'3A!#C0%!#DK,Q3H!s;+!sK%J!#E=-1ofG!#A@+F!#DC0uO2fG!so,KQ3LfGQ3uO2S3veQ3v!#D9$!#C{-!#CE%12@Q3OQ3\!#Cf/J!u5,!#Cc$!#CR-!#BS%!s`$!#C4'T!#C44M!tr/!v+,XQ!#=C,!ud$!tA$NO2fJfDfH!#=@6!s+$!#=:BC!sp&!wR$wO2S3!#wS%3xQ3!xt$e!s\$B!s+$C!s+$D!s+$E!s+$F!s+$!#<oH!}Y%3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3!#[],A!v:+!{:,!#[Z+2v!sE,D!sE+!#Tc&DfBO!#P'YO4O6Q3cQ35!#5}&O6Q3bg00]BQ2PO1O6!#6A&aO2g00]e!#6\$Q3`O3O6f7f0O6!v3'!#U8&i2I1bi2J1li2K1nn10212I12H00021112J1112K!s]$Ii2L2r!#:X$Li2M2H!#hf$M!s+-HQ1mg00^OQ1lf4Q1u!#nM&!z{$y!#nM,p!#4r+@!#4r2z!#bE0y!#3m4{!sH&2H!#3[0|!#4j%5O2S3}!#a{+6!t<,\!t<3~!#5&/!#oK440!#5&/!#|U+!tC&41Q25Q22Q26Q2!$/W$!#K~U!#@2>|!#?r-1!#I7H!tV'iQ3_Q3!#5;&!#H~$f2!#HS/!#Wf,Q29Q2]!#Z^$!zdKQ3yQ3zQ3{Q3|Q3}Q3~Q40Q!v43fQ1hf0f:f8!{hO!#m+$kf4Q1lO2Q35!s0&O6i2N3Hpk!sM$Ni2O2Hk!uo$Oi2P2Hx!s2$Pi2Q1!s=%Qi2R1!s<%Ro").
Qed.

Lemma land_bit_2 : forall x, 0 <= x -> Z.land x 2 = if x mod 4 <? 2 then 0 else 2.
Proof. intros x Hx. exact (land_single_bit x 1 Hx ltac:(lia)). Qed.
Lemma land_bit_4 : forall x, 0 <= x -> Z.land x 4 = if x mod 8 <? 4 then 0 else 4.
Proof. intros x Hx. exact (land_single_bit x 2 Hx ltac:(lia)). Qed.
Lemma land_bit_8 : forall x, 0 <= x -> Z.land x 8 = if x mod 16 <? 8 then 0 else 8.
Proof. intros x Hx. exact (land_single_bit x 3 Hx ltac:(lia)). Qed.

Lemma land_1 : forall x, Z.land x 1 = x mod 2.
Proof. intros x. change 1 with (2^1 - 1) at 1. rewrite zb_land_mask by lia. reflexivity. Qed.
Lemma land_3 : forall x, Z.land x 3 = x mod 4.
Proof. intros x. change 3 with (2^2 - 1). rewrite zb_land_mask by lia. reflexivity. Qed.
Lemma land_7 : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (2^3 - 1). rewrite zb_land_mask by lia. reflexivity. Qed.

Definition strncpy_bytes (n : Z) (buf : list byte) : list byte :=
  firstn (Z.to_nat (strnlen_res n buf)) buf
  ++ repeat (Z_to_bv 8 0) (Z.to_nat (n - strnlen_res n buf)).

