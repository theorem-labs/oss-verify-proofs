(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Extracted from the checked ANULL/VNULL YM00/YM01 free-slot proofs.
   Binary-independent capacity witness only: native Linux placement, backing
   budgets, reserved ranges and refusal policy remain consumer obligations.
   The same source is checked against the old and new pinned LPS versions. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Definition rm (x : Z) (l : list Z) : list Z := List.filter (fun y => negb (y =? x)) l.
Lemma rm_cons : forall x y l,
rm x (y :: l) = if negb (y =? x) then y :: rm x l else rm x l.
Proof. reflexivity. Qed.
Lemma rm_length_le : forall l x, (length (rm x l) <= length l)%nat.
Proof.
induction l as [|y l IH]; intros x; [cbn; lia|].
rewrite rm_cons. destruct (negb (y =? x)); cbn [length]; specialize (IH x); lia.
Qed.
Lemma rm_length_lt : forall l x, In x l -> (length (rm x l) < length l)%nat.
Proof.
induction l as [|y l IH]; intros x Hin; [destruct Hin|].
rewrite rm_cons. destruct Hin as [-> | Hin].
- rewrite Z.eqb_refl. cbn [negb length]. pose proof (rm_length_le l x). lia.
- destruct (negb (y =? x)); cbn [length]; specialize (IH x Hin); lia.
Qed.
Lemma rm_in : forall l x j, In j l -> j <> x -> In j (rm x l).
Proof.
intros l x j Hin Hne. unfold rm. apply List.filter_In. split; [exact Hin|].
apply Bool.negb_true_iff. apply Z.eqb_neq. exact Hne.
Qed.
Lemma range_covered_length : forall (n : nat) (l : list Z) (lo : Z),
(forall j, lo <= j < lo + Z.of_nat n -> In j l) -> (n <= length l)%nat.
Proof.
induction n as [|n IH]; intros l lo Hcov; [lia|].
assert (Hlo : In lo l) by (apply Hcov; lia).
pose proof (rm_length_lt l lo Hlo) as Hlt.
assert (Hrest : (n <= length (rm lo l))%nat).
{ apply (IH (rm lo l) (lo + 1)). intros j Hj. apply rm_in; [apply Hcov; lia | lia]. }
lia.
Qed.
Lemma range_search : forall (n : nat) (l : list Z) (lo : Z),
(exists j, lo <= j < lo + Z.of_nat n /\ ~ In j l)
\/ (forall j, lo <= j < lo + Z.of_nat n -> In j l).
Proof.
induction n as [|n IH]; intros l lo.
- right. intros j Hj. lia.
- destruct (in_dec Z.eq_dec lo l) as [Hin | Hnin].
+ destruct (IH l (lo + 1)) as [(j & Hj & Hnj) | Hall].
* left. exists j. split; [lia | exact Hnj].
* right. intros j Hj.
destruct (Z.eq_dec j lo) as [-> | Hne]; [exact Hin | apply Hall; lia].
+ left. exists lo. split; [lia | exact Hnin].
Qed.
Lemma pigeonhole_Z : forall (l : list Z) (lo : Z) (n : nat),
(length l < n)%nat -> exists j, lo <= j < lo + Z.of_nat n /\ ~ In j l.
Proof.
intros l lo n Hlen.
destruct (range_search n l lo) as [H | Hall]; [exact H|].
pose proof (range_covered_length n l lo Hall). lia.
Qed.

Lemma u64_bounds : forall w : word, 0 <= bv_unsigned w < 2 ^ 64.
Proof.
intro w. pose proof (bv_unsigned_in_range 64 w) as H.
unfold bv_modulus in H. change (Z.of_N 64) with 64 in H. exact H.
Qed.
Lemma Z_to_bv64_small : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
intros z Hz. apply Z_to_bv_small. unfold bv_modulus. change (Z.of_N 64) with 64. exact Hz.
Qed.

Definition slot28 : Z := 2 ^ 28.
Lemma slot28_pos : 0 < slot28.
Proof. unfold slot28. lia. Qed.
Fixpoint ivs_bytes (ivs : list (word * word)) : Z :=
match ivs with
| [] => 0
| p :: r => bv_unsigned (snd p) + ivs_bytes r
end.
Lemma ivs_bytes_nonneg : forall ivs, 0 <= ivs_bytes ivs.
Proof. induction ivs as [|p r IH]; cbn; [lia|]. pose proof (u64_bounds (snd p)). lia. Qed.
Lemma ivs_bytes_app : forall l1 l2, ivs_bytes (l1 ++ l2) = ivs_bytes l1 + ivs_bytes l2.
Proof. induction l1 as [|p r IH]; intros l2; cbn; [lia|]. rewrite IH. lia. Qed.
Lemma ivs_bytes_live_bytes : forall ivs, ivs_bytes ivs = live_bytes ivs.
Proof. induction ivs as [|[a s] r IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Fixpoint zrange (lo : Z) (n : nat) : list Z :=
match n with
| O => []
| S k => lo :: zrange (lo + 1) k
end.
Lemma zrange_in : forall n lo j, lo <= j < lo + Z.of_nat n -> In j (zrange lo n).
Proof.
induction n as [|n IH]; intros lo j Hj; cbn; [lia|].
destruct (Z.eq_dec j lo) as [-> | Hne]; [left; reflexivity | right]. apply IH. lia.
Qed.
Lemma zrange_length : forall n lo, length (zrange lo n) = n.
Proof. induction n as [|n IH]; intros lo; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Definition blocked (nZ : Z) (p : word * word) : list Z :=
let b := bv_unsigned (fst p) in
let s := bv_unsigned (snd p) in
zrange ((b - nZ) / slot28 + 1) (Z.to_nat (s / slot28 + 2)).
Fixpoint blocked_all (nZ : Z) (ivs : list (word * word)) : list Z :=
match ivs with
| [] => []
| p :: r => blocked nZ p ++ blocked_all nZ r
end.
Lemma div_superadd : forall a b c, 0 < c -> a / c + b / c <= (a + b) / c.
Proof.
intros a b c Hc. apply Z.div_le_lower_bound; [exact Hc|].
pose proof (Z.mul_div_le a c Hc). pose proof (Z.mul_div_le b c Hc). lia.
Qed.
Lemma div_subadd : forall a b c, 0 < c -> (a + b) / c <= a / c + b / c + 1.
Proof.
intros a b c Hc.
pose proof (Z_div_mod_eq_full a c) as Ea. pose proof (Z.mod_pos_bound a c Hc) as Ma.
pose proof (Z_div_mod_eq_full b c) as Eb. pose proof (Z.mod_pos_bound b c Hc) as Mb.
apply Z.lt_succ_r. rewrite <- Z.add_1_r. apply Z.div_lt_upper_bound; [exact Hc|].
set (qa := a / c) in *. set (qb := b / c) in *. set (ma := a mod c) in *. set (mb := b mod c) in *.
clearbody qa qb ma mb. nia.
Qed.
Lemma blocked_all_length : forall nZ ivs,
Z.of_nat (length (blocked_all nZ ivs)) <= 2 * Z.of_nat (length ivs) + ivs_bytes ivs / slot28.
Proof.
intros nZ ivs. induction ivs as [|[b s] r IH].
{ cbn [blocked_all ivs_bytes length Z.of_nat]. rewrite Zdiv_0_l. lia. }
cbn [blocked_all ivs_bytes length fst snd].
rewrite length_app, Nat2Z.inj_add, Nat2Z.inj_succ. unfold blocked. cbn [fst snd]. rewrite zrange_length.
pose proof (u64_bounds s) as Hs. pose proof (ivs_bytes_nonneg r) as Hr.
assert (H1 : 0 <= bv_unsigned s / slot28) by (apply Z.div_pos; unfold slot28; lia).
rewrite Z2Nat.id by lia.
pose proof (div_superadd (bv_unsigned s) (ivs_bytes r) slot28 slot28_pos) as H2.
(* The quotient bounds already suffice. Hide division terms before lia so its
   preprocessing does not reconstruct division algorithms for 2^28. *)
set (qs := bv_unsigned s / slot28) in *.
set (qr := ivs_bytes r / slot28) in *.
set (qt := (bv_unsigned s + ivs_bytes r) / slot28) in *.
clearbody qs qr qt. lia.
Qed.
Lemma overlap_in_blocked : forall (b s : word) (j nZ : Z),
0 < nZ <= slot28 ->
0 <= j * slot28 < 2 ^ 64 ->
iv_overlap (Z_to_bv 64 (j * slot28)) (Z_to_bv 64 nZ) b s = true ->
In j (blocked nZ (b, s)).
Proof.
intros b s j nZ HnZ Hj Hov.
assert (Hslotv : slot28 = 268435456) by reflexivity.
unfold iv_overlap in Hov. apply andb_true_iff in Hov as [H1 H2].
apply Z.ltb_lt in H1. apply Z.ltb_lt in H2.
rewrite (Z_to_bv64_small (j * slot28)) in H1 by lia.
rewrite (Z_to_bv64_small (j * slot28)) in H2 by lia.
rewrite (Z_to_bv64_small nZ) in H2 by (rewrite Hslotv in HnZ; lia).
unfold blocked. cbn [fst snd]. apply zrange_in.
pose proof (u64_bounds b) as Hb. pose proof (u64_bounds s) as Hs.
assert (Hsl : 0 < slot28) by (rewrite Hslotv; lia).
assert (Hs0 : 0 <= bv_unsigned s / slot28) by (apply Z.div_pos; lia).
rewrite Z2Nat.id by lia.
assert (Q1 : (bv_unsigned b - nZ) / slot28 < j).
{ apply Z.div_lt_upper_bound; [exact Hsl|]. lia. }
assert (Q2 : j <= (bv_unsigned b + bv_unsigned s - 1) / slot28).
{ apply Z.div_le_lower_bound; [exact Hsl|]. lia. }
pose proof (div_subadd (bv_unsigned b - nZ) (bv_unsigned s + nZ - 1) slot28 Hsl) as D.
replace (bv_unsigned b - nZ + (bv_unsigned s + nZ - 1)) with (bv_unsigned b + bv_unsigned s - 1) in D by lia.
assert (Q3 : (bv_unsigned s + nZ - 1) / slot28 < bv_unsigned s / slot28 + 2).
{ apply Z.div_lt_upper_bound; [exact Hsl|].
pose proof (Z_div_mod_eq_full (bv_unsigned s) slot28) as E. pose proof (Z.mod_pos_bound (bv_unsigned s) slot28 Hsl) as M.
set (q := bv_unsigned s / slot28) in *. set (m := bv_unsigned s mod slot28) in *. clearbody q m. nia. }
set (qa := (bv_unsigned b - nZ) / slot28) in *.
set (qb := (bv_unsigned b + bv_unsigned s - 1) / slot28) in *.
set (qc := (bv_unsigned s + nZ - 1) / slot28) in *.
set (qd := bv_unsigned s / slot28) in *.
clearbody qa qb qc qd. lia.
Qed.
Lemma in_blocked_all : forall nZ ivs p j, In p ivs -> In j (blocked nZ p) -> In j (blocked_all nZ ivs).
Proof.
intros nZ ivs p j Hp Hj. induction ivs as [|q r IH]; [destruct Hp|].
cbn [blocked_all]. apply in_app_iff. destruct Hp as [-> | Hp]; [left; exact Hj | right; apply IH; exact Hp].
Qed.
(* lps-new port: a free slot in the bottom-up window [task_unmapped_base, alloc_top) of the head LPS's
   Sys.Mm.Mmap.linux_place (task_unmapped_base = 0x2aaaaab000 < 683 * 2^28), so that
   Placement.linux_place_exists applies.  Same pigeonhole, over the slots JB..JB+JLO-1 only. *)
Definition JB : Z := 683.
Definition JLO : Z := 87000.
Theorem region_free_exists_low : forall (ivs : list (word * word)) (nZ : Z),
0 < nZ <= slot28 ->
2 * Z.of_nat (length ivs) + ivs_bytes ivs / slot28 < JLO ->
exists a : word,
bv_unsigned a mod page_size = 0 /\ 0x2aaaaab000 <= bv_unsigned a /\
bv_unsigned a + nZ <= (JB + JLO) * slot28 /\
region_free ivs a (Z_to_bv 64 nZ) = true.
Proof.
intros ivs nZ HnZ Hcnt.
assert (Hslotv : slot28 = 268435456) by reflexivity.
pose proof (blocked_all_length nZ ivs) as HL.
destruct (pigeonhole_Z (blocked_all nZ ivs) JB (Z.to_nat JLO)) as (j & Hj & Hnotin).
{ unfold JB, JLO in *. lia. }
rewrite Z2Nat.id in Hj by (unfold JB, JLO; lia).
assert (Hjs : 0 <= j * slot28 < 2 ^ 64) by (unfold JB, JLO in Hj; rewrite Hslotv; lia).
exists (Z_to_bv 64 (j * slot28)).
rewrite Z_to_bv64_small by exact Hjs.
split; [|split; [|split]].
- unfold page_size. rewrite Hslotv.
replace (j * 268435456) with ((j * 65536) * 4096) by lia. apply Z_mod_mult.
- unfold JB in *. rewrite Hslotv. lia.
- unfold JB, JLO in *. rewrite Hslotv in *. nia.
- induction ivs as [|[b s] ivs IH]; [reflexivity|].
cbn [region_free]. apply andb_true_iff. split.
+ apply Bool.negb_true_iff.
destruct (iv_overlap (Z_to_bv 64 (j * slot28)) (Z_to_bv 64 nZ) b s) eqn:Hov; [|reflexivity].
exfalso. apply Hnotin. cbn [blocked_all]. apply in_app_iff. left.
apply (overlap_in_blocked b s j nZ HnZ Hjs Hov).
+ apply IH.
* cbn [length ivs_bytes fst snd] in Hcnt. pose proof (u64_bounds s).
pose proof (div_superadd (bv_unsigned s) (ivs_bytes ivs) slot28 slot28_pos).
assert (0 <= bv_unsigned s / slot28) by
  (apply Z.div_pos; [pose proof (u64_bounds s); lia | exact slot28_pos]).
set (qs := bv_unsigned s / slot28) in *.
set (qr := ivs_bytes ivs / slot28) in *.
set (qt := (bv_unsigned s + ivs_bytes ivs) / slot28) in *.
clearbody qs qr qt. lia.
* cbn [blocked_all length] in HL |- *. rewrite length_app, Nat2Z.inj_add in HL.
pose proof (blocked_all_length nZ ivs). exact H.
* intro Hin. apply Hnotin. cbn [blocked_all]. apply in_app_iff. right. exact Hin.
Qed.
Corollary region_free_exists_low_std : forall (ivs : list (word * word)) (nZ : Z),
0 < nZ <= 2 ^ 28 ->
Z.of_nat (length ivs) <= 2 ^ 15 + 64 ->
ivs_bytes ivs <= 2 ^ 36 ->
exists a : word,
bv_unsigned a mod page_size = 0 /\ 0x2aaaaab000 <= bv_unsigned a /\
bv_unsigned a + nZ <= (JB + JLO) * slot28 /\
region_free ivs a (Z_to_bv 64 nZ) = true.
Proof.
intros ivs nZ HnZ Hc Hb. apply region_free_exists_low; [exact HnZ|].
assert (ivs_bytes ivs / slot28 <= 2 ^ 8).
{ apply Z.div_le_upper_bound; [unfold slot28; lia|]. unfold slot28. lia. }
unfold JLO. lia.
Qed.
Lemma JLO_below_ceil : (JB + JLO) * slot28 <= 140735332483072.
Proof. vm_compute. discriminate. Qed.
