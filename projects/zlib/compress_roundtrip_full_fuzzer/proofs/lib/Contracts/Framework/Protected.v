(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
Local Open Scope Z_scope.

(* The caller chooses addresses in the complement of the write footprint.
   No decision procedure for the footprint is needed. *)
Definition keeps (A : Z -> Prop) (m n : heap) :=
  forall x : word, A (bv_unsigned x) -> n x = m x.

Definition rule (A : Z -> Prop) (m n : heap) :=
  forall P, (forall x, support P x -> A (bv_unsigned x)) -> holds P m -> holds P n.

Lemma lift {A m n} : keeps A m n -> rule A m n.
Proof. intros E P S. apply local. intros x H. exact (E x (S _ H)). Qed.

Lemma lower {A m n} : rule A m n -> keeps A m n.
Proof.
  intro H. exact (H (snapshot (fun x => A (bv_unsigned x)) m) (fun _ h => h) (fun _ _ => eq_refl)).
Qed.

Lemma chain A m n p : keeps A m n -> keeps A n p -> keeps A m p.
Proof. intros H G. apply lower. intros P S. intro K. exact (lift G _ S (lift H _ S K)). Qed.

Lemma restrict (A B : Z -> Prop) m n :
  (forall x, B x -> A x) -> keeps A m n -> keeps B m n.
Proof. intros H K. apply lower. intros P S. apply (lift K P (fun x U => H _ (S x U))). Qed.

(* A byte may come from the loaded image when there is no heap overlay. *)
Definition contents (rom : heap) (a : Z) (bs : list byte) : assertion.
Proof.
  refine {| support := fun x => a <= bv_unsigned x < a + Z.of_nat (length bs);
            holds := fun m => 0 <= a /\ a + Z.of_nat (length bs) <= 2^64 /\
              forall i, (i < length bs)%nat ->
                let w := Z_to_bv 64 (a + Z.of_nat i) in
                match m w with Some b => Some b | None => rom w end = nth_error bs i |}.
  intros m n E (Lo & Hi & Read). split; [exact Lo|]. split; [exact Hi|].
  intros i H. cbn zeta. rewrite E; [exact (Read i H)|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small; [lia|].
  change (0 <= a + Z.of_nat i < 2^64). lia.
Defined.

Lemma transport rom A m n a bs :
  holds (contents rom a bs) m -> keeps A m n ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> A x) ->
  holds (contents rom a bs) n.
Proof. intros H K D. exact (lift K (contents rom a bs) (fun x => D (bv_unsigned x)) H). Qed.

Lemma store A m n a bs :
  keeps A m n ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> ~ A x) ->
  (forall x, write_to_mem n (Z_to_bv 64 a) bs x =
    if (Z.leb a (bv_unsigned x) && Z.ltb (bv_unsigned x) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (bv_unsigned x - a)) else n x) ->
  keeps A m (write_to_mem n (Z_to_bv 64 a) bs).
Proof.
  intros K D E. eapply chain; [exact K|]. intros x Out. rewrite E.
  destruct (Z.leb_spec0 a (bv_unsigned x)); [|reflexivity].
  destruct (Z.ltb_spec0 (bv_unsigned x) (a + Z.of_nat (length bs))); [|reflexivity].
  exact (False_rect _ (D (bv_unsigned x) ltac:(lia) Out)).
Qed.

Section Stack.
Variables (rom : heap) (writable : heap -> word -> Prop).

Definition read (m : heap) x :=
  match m x with Some b => Some b | None => rom x end.

Definition stack (m : heap) lo hi :=
  0 <= lo /\ hi <= 2^64 /\
  forall a, lo <= a < hi ->
    writable m (Z_to_bv 64 a) /\ exists b, read m (Z_to_bv 64 a) = Some b.

Lemma split_stack m lo mid hi :
  stack m lo hi -> lo <= mid <= hi -> stack m lo mid /\ stack m mid hi.
Proof.
  intros (L & H & U) R. split; (split; [lia|]; split; [lia|]); intros a Ha; apply U; lia.
Qed.

Lemma join_stack m lo mid hi :
  stack m lo mid -> stack m mid hi -> lo <= mid <= hi -> stack m lo hi.
Proof.
  intros (L & _ & U) (_ & H & V) R. split; [exact L|]. split; [exact H|].
  intros a Ha. destruct (Z.ltb_spec a mid); [apply U | apply V]; lia.
Qed.

Lemma bytes m lo hi :
  stack m lo hi -> lo <= hi ->
  exists bs, length bs = Z.to_nat (hi - lo) /\ holds (contents rom lo bs) m.
Proof.
  intros (L & H & U) R. set (n := Z.to_nat (hi - lo)).
  pose (value := fun i => match read m (Z_to_bv 64 (lo + Z.of_nat i)) with
    | None => Z_to_bv 8 0 | Some b => b end).
  exists (map value (seq 0 n)). rewrite length_map, length_seq. split; [reflexivity|].
  split; [exact L|]. rewrite length_map, length_seq. split; [lia|]. intros i I.
  destruct (proj2 (U (lo + Z.of_nat i) ltac:(lia))) as [b E].
  rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt i n) I). cbn [option_map Nat.add].
  unfold value, read in *. cbv zeta. rewrite E. reflexivity.
Qed.

Lemma carry A m n lo hi :
  stack m lo hi -> keeps A m n ->
  (forall x, writable m x -> writable n x) ->
  (forall a, lo <= a < hi -> A a \/ exists b, n (Z_to_bv 64 a) = Some b) ->
  stack n lo hi.
Proof.
  intros (L & H & U) K Grow Covered. split; [exact L|]. split; [exact H|].
  intros a Range. destruct (U a Range) as [W [b E]]. split; [exact (Grow _ W)|].
  destruct (Covered a Range) as [Out|[v V]].
  - exists b. unfold read. rewrite (lower (lift K)); [exact E|].
    rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small; [exact Out|].
    change (0 <= a < 2^64). lia.
  - exists v. unfold read. now rewrite V.
Qed.

Lemma write m lo hi a bs :
  stack m lo hi -> 0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (forall x, writable m x -> writable (write_to_mem m (Z_to_bv 64 a) bs) x) ->
  (forall x, write_to_mem m (Z_to_bv 64 a) bs x =
    if (Z.leb a (bv_unsigned x) && Z.ltb (bv_unsigned x) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (bv_unsigned x - a)) else m x) ->
  stack (write_to_mem m (Z_to_bv 64 a) bs) lo hi.
Proof.
  intros S Lo Hi Grow E.
  refine (carry (fun x => ~ (a <= x < a + Z.of_nat (length bs))) _ _ _ _ S _ Grow _).
  - eapply store; [intros x _; reflexivity|intros x In Out; exact (Out In)|exact E].
  - intros x H. destruct (Z.leb_spec0 a x); [|left; lia].
    destruct (Z.ltb_spec0 x (a + Z.of_nat (length bs))); [|left; lia].
    right. rewrite E, Z_to_bv_unsigned. unfold bv_wrap.
    rewrite Z.mod_small by (change (0 <= x < 2^64); lia).
    rewrite (proj2 (Z.leb_le a x) ltac:(lia)), (proj2 (Z.ltb_lt x (a + Z.of_nat (length bs))) ltac:(lia)).
    cbn [andb]. destruct (nth_error bs (Z.to_nat (x-a))) eqn:N.
    + eexists. reflexivity.
    + apply nth_error_None in N. lia.
Qed.
End Stack.
