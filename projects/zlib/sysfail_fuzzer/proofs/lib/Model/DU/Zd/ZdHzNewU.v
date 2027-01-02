(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateInvHash DeflateDeq DeflateDeqLz.
Local Open Scope Z_scope.



Definition pend_view (m ws n : Z) (a : arr) : arr :=
  if m =? 1 then arr_init n (fun i => if ws <=? arr_get a i then arr_get a i - ws else 0) else a.



Definition HZn (s1 s2 : deflate_state) : Prop :=
  ds_level s1 = 0 -> 0 <= ds_matches s1 < 2 ->
  exists Ins,
    hc_inv Ins (ds_strstart s1) (ds_w_size s1)
      (pend_view (ds_matches s1) (ds_w_size s1) (ds_hash_size s1) (ds_head s1))
      (pend_view (ds_matches s1) (ds_w_size s1) (ds_w_size s1) (ds_prev s1)) (ds_hash_size s1)
    /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
    /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
    /\ prev_agree Ins (ds_strstart s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2).

Definition PH (s : deflate_state) : Prop :=
  ds_level s <> 0 ->
  exists Ins, hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s)
              /\ (forall p, Ins p -> p < ds_strstart s - ds_insert s)
              /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s + ds_lookahead s).



Definition FWQ14 (s : deflate_state) : Prop :=
  ds_lookahead s < MIN_MATCH \/ (ds_insert s = 0 \/ ds_lookahead s + ds_insert s < MIN_MATCH).



Definition HZ14 (s1 s2 : deflate_state) : Prop :=
  HZn s1 s2 /\ PH s1 /\ (ds_level s1 <> 0 -> ds_matches s1 = 0) /\ (ds_level s1 <> 0 -> FWQ14 s1).



Definition KEEP_NOBUF (x : deflate_state) : Prop := ds_lookahead x = 0.

 
Definition hz14f (s : deflate_state) :=
  (ds_level s, ds_matches s, ds_strstart s, ds_insert s, ds_lookahead s, ds_w_size s, ds_hash_size s, ds_head s,
   ds_prev s).

Lemma HZ14_by : forall s1 s2 t1 t2, HZ14 s1 s2 -> hz14f t1 = hz14f s1 -> ds_prev t2 = ds_prev s2 -> HZ14 t1 t2.
Proof.
  intros s1 s2 t1 t2 H E P2. unfold hz14f in E. injection E; intros.
  unfold HZ14, HZn, PH, FWQ14 in *.
  repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
  rewrite P2. exact H.
Qed.

Lemma FWQ14_by : forall s t, ds_lookahead t = ds_lookahead s -> ds_insert t = ds_insert s -> FWQ14 s -> FWQ14 t.
Proof. intros s t L I H. unfold FWQ14 in *. rewrite L, I. exact H. Qed.

 
Lemma FWQ14_look0 : forall s, ds_lookahead s = 0 -> FWQ14 s.
Proof. intros s L. left. rewrite L. unfold MIN_MATCH. lia. Qed.

 
Lemma HZ14_nz : forall s1 s2, ds_level s1 <> 0 ->
  (exists Ins, hc_inv Ins (ds_strstart s1) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
               /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
               /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)) ->
  ds_matches s1 = 0 -> FWQ14 s1 -> HZ14 s1 s2.
Proof.
  intros s1 s2 L P M Q. split; [| split; [| split]].
  - intros L0. contradiction.
  - intros _. exact P.
  - intros _. exact M.
  - intros _. exact Q.
Qed.

Lemma HZ14_nz_inv : forall s1 s2, ds_level s1 <> 0 -> HZ14 s1 s2 ->
  (exists Ins, hc_inv Ins (ds_strstart s1) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
               /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
               /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1))
  /\ ds_matches s1 = 0 /\ FWQ14 s1.
Proof. intros s1 s2 L (_ & P & M & Q). split; [exact (P L) | split; [exact (M L) | exact (Q L)]]. Qed.

 
Lemma HZ14_z : forall s1 s2, ds_level s1 = 0 -> HZn s1 s2 -> HZ14 s1 s2.
Proof.
  intros s1 s2 L H. split; [exact H | split; [| split]]; intros N; contradiction.
Qed.

 
Lemma pend_view_zero : forall m ws n (a : arr), 0 < ws -> (forall h, 0 <= h < n -> arr_get a h = 0) ->
  forall h, 0 <= h < n -> arr_get (pend_view m ws n a) h = 0.
Proof.
  intros m ws n a Hws Z0 h Hh. unfold pend_view. destruct (m =? 1); [| exact (Z0 h Hh)].
  rewrite arr_get_init, (Z0 h Hh). destruct (Z.leb_spec ws 0); [lia | reflexivity].
Qed.

Lemma HZ14_empty : forall s1 s2, 0 < ds_w_size s1 ->
  (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head s1) h = 0) ->
  (ds_level s1 <> 0 -> ds_matches s1 = 0) -> (ds_level s1 <> 0 -> FWQ14 s1) -> HZ14 s1 s2.
Proof.
  intros s1 s2 Hws Z0 M Q. split; [| split; [| split; [exact M | exact Q]]].
  - intros _ _. exists (fun _ : Z => False). split; [| split; [| split]].
    + apply hc_inv_empty. exact (pend_view_zero _ _ _ _ Hws Z0).
    + intros p [].
    + intros p [].
    + intros p [].
  - intros _. exists (fun _ : Z => False). split; [apply hc_inv_empty; exact Z0 | split; intros p []].
Qed.

 

 
Definition hz14g (s : deflate_state) :=
  (ds_level s, ds_strstart s, ds_insert s, ds_lookahead s, ds_w_size s, ds_hash_size s, ds_head s, ds_prev s).

 
Lemma HZ14_keep : forall s1 s2 t1 t2, HZ14 s1 s2 -> hz14g t1 = hz14g s1 ->
  (ds_level s1 = 0 -> ds_matches t1 = ds_matches s1) -> (ds_level s1 <> 0 -> ds_matches t1 = 0) ->
  ds_prev t2 = ds_prev s2 -> HZ14 t1 t2.
Proof.
  intros s1 s2 t1 t2 (HN & HP & HM & HQ) E M MZ P2. unfold hz14g in E. injection E; intros.
  split; [| split; [| split]].
  - unfold HZn in *.
    repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
    rewrite P2. intros L. rewrite (M L). exact (HN L).
  - unfold PH in *.
    repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
    exact HP.
  - repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
    exact MZ.
  - unfold FWQ14 in *.
    repeat match goal with H : ?a = ?b |- _ => match a with context [t1] => rewrite H; clear H end end.
    exact HQ.
Qed.

 
Lemma pend_view_0 : forall ws n (a : arr), pend_view 0 ws n a = a.
Proof. reflexivity. Qed.

Lemma HZn_m0 : forall s1 s2, ds_matches s1 = 0 ->
  (ds_level s1 = 0 ->
   exists Ins, hc_inv Ins (ds_strstart s1) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
               /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
               /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
               /\ prev_agree Ins (ds_strstart s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2)) ->
  HZn s1 s2.
Proof.
  intros s1 s2 M H. unfold HZn. intros L _. rewrite M, !pend_view_0. exact (H L).
Qed.

 
Lemma HZ14_empty0 : forall s1 s2, ds_matches s1 = 0 ->
  (forall h, 0 <= h < ds_hash_size s1 -> arr_get (ds_head s1) h = 0) -> ds_lookahead s1 = 0 -> HZ14 s1 s2.
Proof.
  intros s1 s2 M0 Z0 LK. split; [| split; [| split]].
  - apply HZn_m0; [exact M0|]. intros _. exists (fun _ : Z => False).
    split; [apply hc_inv_empty; exact Z0 | split; [| split]; intros p []].
  - intros _. exists (fun _ : Z => False). split; [apply hc_inv_empty; exact Z0 | split; intros p []].
  - intros _. exact M0.
  - intros _. exact (FWQ14_look0 s1 LK).
Qed.
