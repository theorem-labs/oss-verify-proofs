(*         (lane B of PBL_SMALL, P6's resource half): the walk over a tree's used codes that PblShare.hsplit3 makes
   (each used code c, L c <> 0, seen with the gap g = c - prev - 1 since the previous used code), for any per-code
   function phi c g; its algebra (sums, scaling, monotonicity, a split point), the gap-free sums as ziota sums, and the
   position count (the gaps telescope). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HuffTree HuffBuild PblShare.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint ugo (L : Z -> Z) (phi : Z -> Z -> Z) (k : nat) (c prev : Z) : Z :=
  match k with
  | O => 0
  | S k' => if L c =? 0 then ugo L phi k' (c + 1) prev else phi c (c - prev - 1) + ugo L phi k' (c + 1) c
  end.

(** the last used code of [c, c + k), or prev *)
Fixpoint lastu (L : Z -> Z) (k : nat) (c prev : Z) : Z :=
  match k with O => prev | S k' => lastu L k' (c + 1) (if L c =? 0 then prev else c) end.

Lemma hsplit3_ugo : forall R L k c prev,
  hsplit3_go R L k c prev = ugo L (fun c g => Rp3 R (L c) + 3 * zgap R g) k c prev.
Proof. intros R L k. induction k as [|k IH]; intros c prev; cbn; [reflexivity|]. rewrite !IH. reflexivity. Qed.

Lemma ugo_add : forall L f h k c prev,
  ugo L (fun c g => f c g + h c g) k c prev = ugo L f k c prev + ugo L h k c prev.
Proof. intros L f h k. induction k as [|k IH]; intros c prev; cbn; [reflexivity|]. destruct (L c =? 0); rewrite !IH; lia. Qed.

Lemma ugo_scale : forall L f a k c prev, ugo L (fun c g => a * f c g) k c prev = a * ugo L f k c prev.
Proof. intros L f a k. induction k as [|k IH]; intros c prev; cbn; [lia|]. destruct (L c =? 0); rewrite !IH; lia. Qed.

(** monotone in phi on the walk's range, at gaps >= 0 (prev < c) *)
Lemma ugo_le : forall L f h k c prev, prev < c ->
  (forall c' g, c <= c' < c + Z.of_nat k -> L c' <> 0 -> 0 <= g <= c' - c + (c - prev - 1) -> f c' g <= h c' g) ->
  ugo L f k c prev <= ugo L h k c prev.
Proof.
  intros L f h k. induction k as [|k IH]; intros c prev Hp H; cbn; [lia|].
  destruct (Z.eqb_spec (L c) 0) as [E|NE].
  - apply IH; [lia|]. intros c' g Hc Hl Hg. apply H; lia.
  - assert (f c (c - prev - 1) <= h c (c - prev - 1)) by (apply H; lia).
    assert (ugo L f k (c + 1) c <= ugo L h k (c + 1) c) by (apply IH; [lia|]; intros c' g Hc Hl Hg; apply H; lia).
    lia.
Qed.

Lemma ugo_ext : forall L f h k c prev,
  (forall c' g, c <= c' < c + Z.of_nat k -> f c' g = h c' g) -> ugo L f k c prev = ugo L h k c prev.
Proof.
  intros L f h k. induction k as [|k IH]; intros c prev H; cbn; [reflexivity|].
  destruct (L c =? 0); [apply IH; intros; apply H; lia|]. rewrite (H c) by lia. f_equal. apply IH. intros; apply H; lia.
Qed.

(** a gap-free phi: the sum over the used codes of the range *)
Lemma ugo_nogap : forall L (w : Z -> Z) k c prev,
  ugo L (fun c _ => w c) k c prev = zsum (map (fun c' => if L c' =? 0 then 0 else w c') (ziota c k)).
Proof. intros L w k. induction k as [|k IH]; intros c prev; cbn; [reflexivity|]. destruct (L c =? 0); rewrite !IH; lia. Qed.

(** the positions: the gaps (+ 1) telescope, from prev to the last used code *)
Lemma ugo_pos : forall L k c prev, prev < c -> ugo L (fun _ g => g + 1) k c prev <= (c + Z.of_nat k - 1) - prev.
Proof.
  intros L k. induction k as [|k IH]; intros c prev Hp; cbn; [lia|].
  destruct (L c =? 0); [specialize (IH (c + 1) prev ltac:(lia)); lia|]. specialize (IH (c + 1) c ltac:(lia)). lia.
Qed.

Lemma ugo_split : forall L phi k1 k2 c prev,
  ugo L phi (k1 + k2) c prev = ugo L phi k1 c prev + ugo L phi k2 (c + Z.of_nat k1) (lastu L k1 c prev).
Proof.
  intros L phi k1. induction k1 as [|k1 IH]; intros k2 c prev; cbn [ugo lastu Nat.add];
    [replace (c + Z.of_nat 0) with c by lia; lia|].
  destruct (L c =? 0); cbv beta iota; rewrite IH; replace (c + 1 + Z.of_nat k1) with (c + Z.of_nat (S k1)) by lia; lia.
Qed.

Lemma lastu_last : forall L k c prev, L (c + Z.of_nat k) <> 0 -> lastu L (S k) c prev = c + Z.of_nat k.
Proof.
  intros L k. induction k as [|k IH]; intros c prev H.
  - cbn [lastu]. replace (c + Z.of_nat 0) with c in H by lia. destruct (Z.eqb_spec (L c) 0); [contradiction| lia].
  - change (lastu L (S (S k)) c prev) with (lastu L (S k) (c + 1) (if L c =? 0 then prev else c)).
    rewrite (IH (c + 1)) by (replace (c + 1 + Z.of_nat k) with (c + Z.of_nat (S k)) by lia; exact H). lia.
Qed.

Lemma lastu_lt : forall L k c prev, prev < c -> lastu L k c prev < c + Z.of_nat k \/ lastu L k c prev = prev.
Proof.
  intros L k. induction k as [|k IH]; intros c prev Hp; cbn [lastu]; [right; reflexivity|].
  destruct (Z.eqb_spec (L c) 0).
  - destruct (IH (c + 1) prev ltac:(lia)) as [X|X]; [left; lia| right; exact X].
  - destruct (IH (c + 1) c ltac:(lia)) as [X|X]; left; lia.
Qed.

(** the indicator sum over a range as a sum over its used codes *)
Lemma zsum_indic_filter : forall (L w : Z -> Z) l,
  zsum (map (fun c => if L c =? 0 then 0 else w c) l) = zsum (map w (filter (fun c => negb (L c =? 0)) l)).
Proof. intros L w l. induction l as [|x l IH]; cbn; [reflexivity|]. destruct (L x =? 0); cbn; rewrite IH; lia. Qed.

Lemma ziota_app11 : forall k1 k2 a, ziota a (k1 + k2) = ziota a k1 ++ ziota (a + Z.of_nat k1) k2.
Proof.
  intros k1. induction k1 as [|k1 IH]; intros k2 a; cbn [ziota Nat.add app]; [f_equal; lia|].
  rewrite IH. f_equal. f_equal. f_equal. lia.
Qed.
