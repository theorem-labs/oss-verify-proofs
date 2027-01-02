(*         (lane B of PBL_SMALL, P6's resource half): what one built tree gives the certificate. From
   HuffFlush.bt_post (the hbuild profile, the repair, Kraft) and HuffFib.hbuild_fib: when the total weight is below
   fibZ (ML + 3) there is no overflow, every used code's length is its leaf depth L j >= 1, Kraft is exact, and each
   leaf's weight is under the Fibonacci cap fibZ (L + 1) w + fibZ L <= Ftot. Also: the pads of a tree with two nonzero
   frequencies are empty; a padded tree has exactly two leaves, both at depth 1. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState HuffTree HuffBuild HuffFib HuffSpec
     HuffFlush.
Import ListNotations.
Local Open Scope Z_scope.

(** a leaf's Fibonacci cap, read off an hbuild tree through the two profile permutations *)
Lemma hfib_U : forall (U : list Z) (F L : Z -> Z) T,
  hbuild (map (fun j => HL (F j) j) U) T ->
  Permutation (map (fun e => (ea e, ed e)) (hprof 0 T)) (map (fun j => (j, L j)) U) ->
  Permutation (map (fun e => (ea e, ew e)) (hprof 0 T)) (map (fun j => (j, F j)) U) ->
  (forall j, In j U -> 1 <= F j) ->
  forall j, In j U -> fibZ (L j + 1) * F j + fibZ (L j) <= hw T.
Proof.
  intros U F L T HB P1 P2 FPOS j Hj.
  assert (LF : leaf_forest (map (fun j => HL (F j) j) U)).
  { intros t Ht. apply in_map_iff in Ht. destruct Ht as (j' & <- & _). exact I. }
  assert (HW : forall t, In t (map (fun j => HL (F j) j) U) -> 1 <= hw t).
  { intros t Ht. apply in_map_iff in Ht. destruct Ht as (j' & <- & Hj'). cbn [hw]. exact (FPOS j' Hj'). }
  pose proof (hbuild_fib _ _ HB LF HW) as FIB.
  assert (IN1 : In (j, L j) (map (fun e => (ea e, ed e)) (hprof 0 T))).
  { apply (Permutation_in _ (Permutation_sym P1)). apply in_map_iff. exists j. split; [reflexivity| exact Hj]. }
  apply in_map_iff in IN1. destruct IN1 as (e & Ee & He). injection Ee as Ea Ed.
  assert (IN2 : In (ea e, ew e) (map (fun j' => (j', F j')) U)).
  { apply (Permutation_in _ P2). apply in_map_iff. exists e. split; [reflexivity| exact He]. }
  apply in_map_iff in IN2. destruct IN2 as (j' & Ej' & _). injection Ej' as E1 E2.
  specialize (FIB e He). rewrite Ed in FIB. rewrite <- E2, E1, Ea in FIB. exact FIB.
Qed.

(** one tree, built without overflow *)
Lemma post_facts : forall s0 t s' L Lz, bt_pre s0 t -> bt_post s0 t s' L Lz ->
  bt_Ftot s0 t < fibZ (sd_max_length t + 3) ->
  (forall j, In j (bt_U s0 t) ->
     Lz j = L j /\ Len s' t j = L j /\ 1 <= L j <= sd_max_length t
     /\ fibZ (L j + 1) * bt_F s0 t j + fibZ (L j) <= bt_Ftot s0 t)
  /\ zsum (map (fun j => 2 ^ (sd_max_length t - L j)) (bt_U s0 t)) = 2 ^ sd_max_length t.
Proof.
  intros s0 t s' L Lz PRE PO FT.
  destruct PO as ((T & HB & P1 & P2 & HT) & L1 & LML & _ & _ & LZ & LEN & _ & KR & _).
  specialize (LML FT). specialize (LZ LML).
  destruct (bt_U_facts s0 t) as (ND & RG & _ & _ & NZ & ZF & _).
  assert (FPOS : forall j, In j (bt_U s0 t) -> 1 <= bt_F s0 t j).
  { intros j Hj. destruct (Z.eq_dec (Freq s0 t j) 0) as [E|NE]; [rewrite (ZF j Hj E); lia|].
    destruct (RG j Hj) as (RJ & _). rewrite (proj2 (NZ j RJ NE)).
    pose proof (bp_freq s0 t PRE j RJ). lia. }
  split.
  - intros j Hj. rewrite (LZ j Hj). destruct (LEN j Hj) as (E1 & _). rewrite (LZ j Hj) in E1.
    split; [reflexivity|]. split; [exact E1|]. split; [split; [exact (L1 j Hj)| exact (LML j Hj)]|].
    rewrite <- HT. exact (hfib_U _ _ _ T HB P1 P2 FPOS j Hj).
  - rewrite <- KR. apply zsum_map_ext. intros j Hj. rewrite (LZ j Hj). reflexivity.
Qed.

(** two nonzero frequencies: no pads *)
Lemma npad_zero : forall s0 t a b, 0 <= a < sd_elems t -> 0 <= b < sd_elems t -> a <> b ->
  Freq s0 t a <> 0 -> Freq s0 t b <> 0 -> bt_npad s0 t = 0.
Proof.
  intros s0 t a b Ha Hb NE Fa Fb. unfold bt_npad, pads.
  assert (IA : In a (Ulist (tree_fc s0 t) t)).
  { unfold Ulist. apply Ul_in; [unfold sd_elems in *; destruct t; lia|]. split; [exact Ha| exact Fa]. }
  assert (IB : In b (Ulist (tree_fc s0 t) t)).
  { unfold Ulist. apply Ul_in; [unfold sd_elems in *; destruct t; lia|]. split; [exact Hb| exact Fb]. }
  destruct (Ulist (tree_fc s0 t) t) as [|x [|y r]]; [destruct IA| | reflexivity].
  destruct IA as [<-|[]]. destruct IB as [<-|[]]. contradiction.
Qed.

(** a padded tree has exactly two used codes *)
Lemma pads_two : forall s0 t, bt_npad s0 t <> 0 -> zlen (bt_U s0 t) = 2.
Proof.
  intros s0 t NP. destruct (bt_U_facts s0 t) as (_ & _ & _ & _ & _ & _ & _ & ZL). rewrite ZL.
  unfold bt_npad, pads in *. destruct (Ulist (tree_fc s0 t) t) as [|x [|y r]]; cbn in *; try reflexivity.
  exfalso. apply NP. reflexivity.
Qed.

(** two leaves, Kraft exact at depth bound 15, lengths >= 1: both lengths are 1 *)
Lemma two_leaves_depth1 : forall (U : list Z) (L : Z -> Z), zlen U = 2 -> (forall j, In j U -> 1 <= L j <= 15) ->
  zsum (map (fun j => 2 ^ (15 - L j)) U) = 2 ^ 15 -> forall j, In j U -> L j = 1.
Proof.
  intros U L ZL R K j Hj. destruct U as [|a [|b [|c r]]]; cbn in ZL; unfold zlen in ZL; cbn in ZL; try lia.
  cbn [map zsum] in K.
  assert (Ra : 1 <= L a <= 15) by (apply R; left; reflexivity).
  assert (Rb : 1 <= L b <= 15) by (apply R; right; left; reflexivity).
  assert (Pa : 2 ^ (15 - L a) <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia).
  assert (Pb : 2 ^ (15 - L b) <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia).
  assert (Ea : 2 ^ (15 - L a) = 2 ^ 14) by lia. assert (Eb : 2 ^ (15 - L b) = 2 ^ 14) by lia.
  assert (La : L a = 1).
  { destruct (Z.eq_dec (L a) 1) as [X|X]; [exact X|]. exfalso.
    assert (2 ^ (15 - L a) < 2 ^ 14) by (apply Z.pow_lt_mono_r; lia). lia. }
  assert (Lb : L b = 1).
  { destruct (Z.eq_dec (L b) 1) as [X|X]; [exact X|]. exfalso.
    assert (2 ^ (15 - L b) < 2 ^ 14) by (apply Z.pow_lt_mono_r; lia). lia. }
  destruct Hj as [<-|[<-|[]]]; assumption.
Qed.
