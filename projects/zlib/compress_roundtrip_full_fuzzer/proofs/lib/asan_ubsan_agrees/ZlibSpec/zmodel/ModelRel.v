(* [comment removed for export] *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Fixpoint mrel {A B : Type} (Q : A -> B -> Prop) (m1 : M A) (m2 : M B) : Prop :=
  match m1 with
  | MRet a => match m2 with MRet b => Q a b | _ => False end
  | MOut bs1 k1 => match m2 with MOut bs2 k2 => bs1 = bs2 /\ mrel Q k1 k2 | _ => False end
  | MExit c1 => match m2 with MExit c2 => c1 = c2 | _ => False end
  | MTry k1 => match m2 with MTry k2 => forall b, mrel Q (k1 b) (k2 b) | _ => False end
  end.

Section MRel.
  Context {A B : Type}.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
End MRel.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma mrel_trans : forall {A B C : Type} (Q : A -> B -> Prop) (R : B -> C -> Prop)
    (m1 : M A) (m2 : M B) (m3 : M C),
  mrel Q m1 m2 -> mrel R m2 m3 -> mrel (fun a c => exists b, Q a b /\ R b c) m1 m3.
Proof.
  intros A B C Q R m1. induction m1 as [a|bs k IH|c|k IH]; intros m2 m3 H12 H23;
    destruct m2; cbn in *; try contradiction; destruct m3; cbn in *; try contradiction.
  - exists a0. split; assumption.
  - destruct H12 as [-> H12]. destruct H23 as [-> H23]. split; [reflexivity|]. eapply IH; eassumption.
  - congruence.
  - intro b. eapply IH; [apply H12 | apply H23].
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

Fixpoint mall {A : Type} (P : A -> Prop) (m : M A) : Prop :=
  match m with
  | MRet a => P a
  | MOut _ k => mall P k
  | MExit _ => True
  | MTry k => forall b, mall P (k b)
  end.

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
Definition sum_rel {A1 A2 B1 B2 : Type} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
  (p : A1 + B1) (q : A2 + B2) : Prop :=
  match p, q with
  | inl a, inl b => RA a b
  | inr a, inr b => RB a b
  | _, _ => False
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition st_rel {St A B : Type} (R : A -> B -> Prop) (p : A * St) (q : B * St) : Prop :=
  R (fst p) (fst q) /\ snd p = snd q.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section SRel.
  Context {St : Type}.

  Definition srel {A B : Type} (R : A -> B -> Prop) (m1 : SM St A) (m2 : SM St B) : Prop :=
    forall s, mrel (st_rel R) (m1 s) (m2 s).

  (* [comment removed for export] *)
  Definition sall {A : Type} (I : St -> Prop) (P : A -> St -> Prop) (m : SM St A) : Prop :=
    forall s, I s -> mall (fun p => P (fst p) (snd p)) (m s).

(* [comment removed for export] *)

  Lemma srel_ret : forall {A B} (R : A -> B -> Prop) (a : A) (b : B),
    R a b -> srel R (sret a) (sret b).
  Proof. intros A B R a b H s. cbn. split; [exact H | reflexivity]. Qed.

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
(* [comment removed for export] *)
End SRel.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma iterK_nat_rel : forall {A1 A2 B1 B2} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
    n (step1 : A1 -> A1 + B1) (step2 : A2 -> A2 + B2) a1 a2,
  (forall a b, RA a b -> sum_rel RA RB (step1 a) (step2 b)) ->
  RA a1 a2 ->
  sum_rel RA RB (iterK_nat n step1 a1) (iterK_nat n step2 a2).
Proof.
  intros A1 A2 B1 B2 RA RB n. induction n as [|n IH]; intros step1 step2 a1 a2 Hs Ha; cbn.
  - exact Ha.
  - pose proof (Hs a1 a2 Ha) as H. destruct (step1 a1) as [x1|y1], (step2 a2) as [x2|y2]; cbn in H; try contradiction.
    + apply IH; assumption.
    + exact H.
Qed.

Lemma iterZ_rel : forall {A1 A2 B1 B2} (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
    n (step1 : A1 -> A1 + B1) (step2 : A2 -> A2 + B2) d1 d2 a1 a2,
  (forall a b, RA a b -> sum_rel RA RB (step1 a) (step2 b)) ->
  (forall a b, RA a b -> RB (d1 a) (d2 b)) ->
  RA a1 a2 ->
  RB (iterZ n step1 d1 a1) (iterZ n step2 d2 a2).
Proof.
  intros A1 A2 B1 B2 RA RB n step1 step2 d1 d2 a1 a2 Hs Hd Ha.
  rewrite !iterZ_nat.
  pose proof (iterK_nat_rel RA RB (Z.to_nat n) step1 step2 a1 a2 Hs Ha) as H.
  destruct (iterK_nat _ step1 a1) as [x1|y1], (iterK_nat _ step2 a2) as [x2|y2]; cbn in H; try contradiction.
  - apply Hd. exact H.
  - exact H.
Qed.

Lemma loopZ_rel : forall {A1 A2} (RA RB : A1 -> A2 -> Prop)
    n (step1 : A1 -> bool * A1) (step2 : A2 -> bool * A2) a1 a2,
  (forall a b, RA a b ->
     fst (step1 a) = fst (step2 b) /\
     (if fst (step1 a) then RA (snd (step1 a)) (snd (step2 b)) else RB (snd (step1 a)) (snd (step2 b)))) ->
  (forall a b, RA a b -> RB a b) ->
  RA a1 a2 ->
  RB (loopZ n step1 a1) (loopZ n step2 a2).
Proof.
  intros A1 A2 RA RB n step1 step2 a1 a2 Hs Hd Ha. unfold loopZ.
  apply (iterZ_rel RA RB); [|exact Hd|exact Ha].
  intros a b Hab. pose proof (Hs a b Hab) as [Hc Hr].
  destruct (step1 a) as [c1 x1], (step2 b) as [c2 x2]; cbn in *. subst c2. destruct c1; cbn; exact Hr.
Qed.

Lemma forZ_unfold : forall {A} lo hi (body : Z -> A -> A) a,
  forZ lo hi body a = if lo <? hi then forZ (lo + 1) hi body (body lo a) else a.
Proof.
  intros A lo hi body a. unfold forZ.
  destruct (Z.ltb_spec lo hi).
  - rewrite loopZ_step by lia. rewrite (proj2 (Z.ltb_lt lo hi)) by lia.
    replace (hi - lo - 1) with (hi - (lo + 1)) by lia. reflexivity.
  - rewrite loopZ_le0 by lia. reflexivity.
Qed.

Lemma forZ_rel : forall {A1 A2} (RA : Z -> A1 -> A2 -> Prop)
    lo hi (body1 : Z -> A1 -> A1) (body2 : Z -> A2 -> A2) a1 a2,
  (forall i a b, lo <= i < hi -> RA i a b -> RA (i + 1) (body1 i a) (body2 i b)) ->
  RA lo a1 a2 ->
  lo <= hi ->
  RA hi (forZ lo hi body1 a1) (forZ lo hi body2 a2).
Proof.
  intros A1 A2 RA lo hi body1 body2 a1 a2 Hb Ha Hle.
  remember (Z.to_nat (hi - lo)) as n eqn:Hn.
  revert lo a1 a2 Hb Ha Hle Hn. induction n as [|n IH]; intros lo a1 a2 Hb Ha Hle Hn.
  - assert (lo = hi) by lia. subst lo.
    rewrite (forZ_unfold hi hi body1), (forZ_unfold hi hi body2).
    rewrite (proj2 (Z.ltb_ge hi hi)) by lia. exact Ha.
  - rewrite (forZ_unfold lo hi body1), (forZ_unfold lo hi body2). rewrite (proj2 (Z.ltb_lt lo hi)) by lia.
    apply IH; [| apply Hb; [lia | exact Ha] | lia | lia].
    intros i x y Hi Hr. apply Hb; [lia | exact Hr].
Qed.

(* [comment removed for export] *)
Lemma forZ_ind : forall {A} (P : Z -> A -> Prop) lo hi (body : Z -> A -> A) a,
  (forall i x, lo <= i < hi -> P i x -> P (i + 1) (body i x)) ->
  P lo a -> lo <= hi -> P hi (forZ lo hi body a).
Proof.
  intros A P lo hi body a Hb Ha Hle.
  apply (proj1 (B := forZ lo hi body a = forZ lo hi body a)).
  apply (forZ_rel (fun i x y => P i x /\ x = y) lo hi body body a a); [|split; [exact Ha|reflexivity]|exact Hle].
  intros i x y Hi [Hp He]. subst y. split; [apply Hb; assumption | reflexivity].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition agree {A : Type} (n : Z) (a1 a2 : parr A) : Prop :=
  arr_len a1 = arr_len a2 /\ forall i, 0 <= i < n -> arr_get a1 i = arr_get a2 i.

Section Agree.
  Context {A : Type}.
  Implicit Types a : parr A.

(* [comment removed for export] *)

  Lemma agree_get : forall n a1 a2 i, agree n a1 a2 -> 0 <= i < n -> arr_get a1 i = arr_get a2 i.
  Proof. intros n a1 a2 i [_ H] Hi. apply H. exact Hi. Qed.

(* [comment removed for export] *)

  Lemma agree_refl : forall n a, agree n a a.
  Proof. intros n a. split; [reflexivity|]. intros; reflexivity. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma agree_set : forall n a1 a2 i v, agree n a1 a2 -> agree n (arr_set a1 i v) (arr_set a2 i v).
  Proof.
    intros n a1 a2 i v [HL H]. split; [rewrite !arr_len_set; exact HL|].
    intros j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite <- HL.
    destruct (_ && _); [reflexivity | apply H; exact Hj].
  Qed.

  (* [comment removed for export] *)
  Lemma agree_set_ext : forall n a1 a2 i v,
    agree n a1 a2 -> 0 <= i <= n -> i < arr_len a1 ->
    agree (Z.max n (i + 1)) (arr_set a1 i v) (arr_set a2 i v).
  Proof.
    intros n a1 a2 i v [HL H] Hi Hi2. split; [rewrite !arr_len_set; exact HL|].
    intros j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite <- HL.
    destruct (Z.eqb_spec i j).
    - subst j. replace ((0 <=? i) && (i <? arr_len a1)) with true; [reflexivity|].
      symmetry. apply Bool.andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
    - cbn [andb]. apply H. lia.
  Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

  Lemma arr_slice_nat_agree : forall k n (a1 a2 : parr A) ofs,
    agree n a1 a2 -> 0 <= ofs -> ofs + Z.of_nat k <= n ->
    arr_slice_nat a1 ofs k = arr_slice_nat a2 ofs k.
  Proof.
    induction k as [|k IH]; intros n a1 a2 ofs H Hofs Hk; cbn [arr_slice_nat].
    - reflexivity.
    - rewrite Nat2Z.inj_succ in Hk. f_equal.
      + apply (agree_get n); [exact H | lia].
      + apply (IH n); [exact H | lia | lia].
  Qed.

  (* [comment removed for export] *)
  Lemma agree_slice : forall n (a1 a2 : parr A) ofs k,
    agree n a1 a2 -> 0 <= ofs -> ofs + Z.max 0 k <= n ->
    arr_slice a1 ofs k = arr_slice a2 ofs k.
  Proof.
    intros n a1 a2 ofs k H Hofs Hk. unfold arr_slice.
    apply (arr_slice_nat_agree (Z.to_nat k) n); [exact H | exact Hofs | lia].
  Qed.

  Lemma agree_blit_nat : forall k n m (d1 d2 s1 s2 : parr A) dofs sofs,
    agree n d1 d2 -> agree m s1 s2 ->
    0 <= sofs -> sofs + Z.of_nat k <= m ->
    0 <= dofs <= n -> dofs + Z.of_nat k <= arr_len d1 ->
    agree (Z.max n (dofs + Z.of_nat k)) (arr_blit_nat d1 dofs s1 sofs k) (arr_blit_nat d2 dofs s2 sofs k).
  Proof.
    induction k as [|k IH]; intros n m d1 d2 s1 s2 dofs sofs Hd Hs Hso Hsk Hdo Hdk; cbn [arr_blit_nat].
    - replace (Z.max n (dofs + Z.of_nat 0)) with n by lia. exact Hd.
    - rewrite Nat2Z.inj_succ in *.
      rewrite (agree_get m s1 s2 sofs Hs) by lia.
      pose proof (agree_set_ext n d1 d2 dofs (arr_get s2 sofs) Hd ltac:(lia) ltac:(lia)) as H1.
      pose proof (IH (Z.max n (dofs + 1)) m _ _ s1 s2 (dofs + 1) (sofs + 1) H1 Hs ltac:(lia) ltac:(lia) ltac:(lia)) as H2.
      rewrite arr_len_set in H2. specialize (H2 ltac:(lia)).
      replace (Z.max n (dofs + Z.succ (Z.of_nat k))) with (Z.max (Z.max n (dofs + 1)) (dofs + 1 + Z.of_nat k)) by lia.
      exact H2.
  Qed.

  (* [comment removed for export] *)
  Lemma agree_blit : forall n m (d1 d2 s1 s2 : parr A) dofs sofs k,
    agree n d1 d2 -> agree m s1 s2 ->
    0 <= sofs -> sofs + Z.max 0 k <= m ->
    0 <= dofs <= n -> dofs + Z.max 0 k <= arr_len d1 ->
    agree (Z.max n (dofs + Z.max 0 k)) (arr_blit d1 dofs s1 sofs k) (arr_blit d2 dofs s2 sofs k).
  Proof.
    intros n m d1 d2 s1 s2 dofs sofs k Hd Hs Hso Hsk Hdo Hdk. unfold arr_blit.
    replace (Z.max 0 k) with (Z.of_nat (Z.to_nat k)) in * by lia.
    apply (agree_blit_nat (Z.to_nat k) n m); assumption.
  Qed.

(* [comment removed for export] *)
End Agree.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wrap32_le : forall z, 0 <= z -> 0 <= wrap32 z <= z.
Proof.
  intros z Hz. rewrite wrap32_mod. split; [apply Z.mod_pos_bound; lia|]. apply Z.mod_le; lia.
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma wrap32_nonneg : forall z, 0 <= wrap32 z.
Proof. intros z. apply wrap32_range. Qed.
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

(* [comment removed for export] *)
