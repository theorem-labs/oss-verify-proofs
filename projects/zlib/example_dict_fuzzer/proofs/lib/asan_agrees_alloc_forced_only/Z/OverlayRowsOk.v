(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff4.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayTF.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayLP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayBlock.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayRows.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayFacts.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayTrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayRuns.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayDamage.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition WL (b : oblock) : Z := lsum (fL b) (zrange 0 286).
Definition WD (b : oblock) : Z := vP b + Z.of_nat (length (ob_forced b)).

Definition rho_of (LL : Z) : Z * Z := if LL <=? 9 then (3, 8) else (1, 1).
Definition Kbl_of (LL : Z) : Z := if LL <=? 9 then 13 else 19.

Definition n1_of (b : oblock) : Z := countZ (fun c => usedLb b c && (ob_lenL b c =? 1)) (zrange 0 286).
Definition d1_of (b : oblock) : Z :=
  fold_right (fun c m => if fL b c =? 1 then Z.min (ob_lenL b c) m else m) (ob_lenL b 256) (zrange 0 286).

Record prm_ok (prm : oprm) (lbs : Z) (b : oblock) : Prop := {
  po_lbs : p_lbs prm = lbs;
  po_LL : 1 <= p_LL prm <= 15 /\ lbs + 1 < fib (p_LL prm + 3);
  po_blc : p_blc prm = (if p_LL prm <=? 14 then 18 else 19);
  po_d1 : p_d1 prm = d1_of b;
  po_n1 : p_n1 prm = n1_of b;
  po_rho : (p_rnum prm, p_rden prm) = rho_of (p_LL prm);
  po_dmg : dmg_cert (Kbl_of (p_LL prm)) (fst (rho_of (p_LL prm))) (snd (rho_of (p_LL prm))) = true
}.

Lemma oeval_app b l1 l2 : oeval b (l1 ++ l2) = oeval b l1 + oeval b l2.
Proof. induction l1 as [|[v a] r IH]; cbn; [lia|]. rewrite IH. lia. Qed.

Lemma oeval_scale b c l : oeval b (scale c l) = c * oeval b l.
Proof. unfold scale. induction l as [|[v a] r IH]; [cbn; lia|]. cbn [map oeval]. rewrite IH. lia. Qed.

Lemma oeval_cat {A} b (f : A -> list (ovar * Z)) (L : list A) :
  oeval b (cat (map f L)) = fold_right (fun i acc => oeval b (f i) + acc) 0 L.
Proof. induction L as [|i r IH]; cbn; [reflexivity|]. unfold cat in *. cbn. rewrite oeval_app, IH. reflexivity. Qed.

Fixpoint gsum {A} (f : A -> Z) (L : list A) : Z := match L with [] => 0 | i :: r => f i + gsum f r end.
Lemma oeval_catg {A} b (f : A -> list (ovar * Z)) (L : list A) : oeval b (cat (map f L)) = gsum (fun i => oeval b (f i)) L.
Proof. rewrite oeval_cat. induction L; cbn; [reflexivity|]. rewrite IHL. reflexivity. Qed.
Lemma gsum_lsum f L : gsum f L = lsum f L.
Proof. induction L; cbn; [reflexivity|]. rewrite IHL. reflexivity. Qed.
Lemma gsum_ext {A} (f g : A -> Z) L : (forall i, In i L -> f i = g i) -> gsum f L = gsum g L.
Proof. induction L; cbn; intros; [reflexivity|]. rewrite H, IHL; auto. Qed.
Lemma gsum_add {A} (f g : A -> Z) L : gsum (fun i => f i + g i) L = gsum f L + gsum g L.
Proof. induction L; cbn; [reflexivity|]. rewrite IHL. lia. Qed.
Lemma gsum_scale {A} c (f : A -> Z) L : gsum (fun i => c * f i) L = c * gsum f L.
Proof. induction L; cbn; [lia|]. rewrite IHL. lia. Qed.

Lemma gsum_nonneg {A} (f : A -> Z) L : (forall i, In i L -> 0 <= f i) -> 0 <= gsum f L.
Proof. induction L; cbn; intros; [lia|]. pose proof (H a (or_introl eq_refl)). specialize (IHL ltac:(intros; apply H; auto)). lia. Qed.
Lemma gsum_const0 {A} (L : list A) : gsum (fun _ => 0) L = 0.
Proof. induction L; cbn; lia. Qed.
Lemma gsum_app {A} (f : A -> Z) L1 L2 : gsum f (L1 ++ L2) = gsum f L1 + gsum f L2.
Proof. induction L1; cbn; [reflexivity|]. rewrite IHL1. lia. Qed.
Lemma gsum_map {A B} (f : B -> Z) (g : A -> B) L : gsum f (map g L) = gsum (fun i => f (g i)) L.
Proof. induction L; cbn; [reflexivity|]. rewrite IHL. reflexivity. Qed.

Lemma gsum_swap {A B} (F : A -> B -> Z) LA LB : gsum (fun a => gsum (fun c => F a c) LB) LA = gsum (fun c => gsum (fun a => F a c) LA) LB.
Proof.
  induction LA as [|a r IH]; cbn.
  - induction LB; cbn; [reflexivity|lia].
  - rewrite IH. rewrite <- gsum_add. reflexivity.
Qed.

Lemma gsum_pick (f : Z -> Z) (L : list Z) (v : Z) : NoDup L -> In v L ->
  gsum (fun l => if l =? v then f l else 0) L = f v.
Proof.
  intros ND I. rewrite gsum_lsum.
  rewrite (lsum_ext _ (fun l => if l =? v then f v else 0)) by (intros l _; destruct (Z.eqb_spec l v); [subst; reflexivity|reflexivity]).
  destruct (lsum_in_split L v I ND) as (l1 & l2 & E & N1 & N2). rewrite E, lsum_app. cbn. rewrite Z.eqb_refl.
  rewrite (lsum_ext _ (fun _ => 0) l1) by (intros l Hl; destruct (Z.eqb_spec l v); [subst; tauto|reflexivity]).
  rewrite (lsum_ext _ (fun _ => 0) l2) by (intros l Hl; destruct (Z.eqb_spec l v); [subst; tauto|reflexivity]).
  rewrite !lsum_zero. lia.
Qed.
Lemma gsum_miss (f : Z -> Z) (L : list Z) (v : Z) : ~ In v L -> gsum (fun l => if l =? v then f l else 0) L = 0.
Proof. intros N. rewrite gsum_lsum. rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]. intros l Hl. destruct (Z.eqb_spec l v); [subst; tauto|reflexivity]. Qed.

Lemma zrange_in lo n x : In x (zrange lo n) <-> lo <= x < lo + Z.of_nat n.
Proof.
  unfold zrange. rewrite in_map_iff. split.
  - intros (k & <- & Hk). apply in_seq in Hk. lia.
  - intros H. exists (Z.to_nat (x - lo)). split; [lia|]. apply in_seq. lia.
Qed.
Lemma zrange_length lo n : length (zrange lo n) = n.
Proof. unfold zrange. rewrite length_map, length_seq. reflexivity. Qed.
Lemma zrange_nodup lo n : NoDup (zrange lo n).
Proof. unfold zrange. apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup]. intros x y _ _ E. lia. Qed.
Lemma ks_in n k : In k (ks n) <-> (k < n)%nat.
Proof. unfold ks. rewrite in_seq. lia. Qed.

Lemma classesL_concat : cat (map (fun k => lc_codes (lcl k)) (ks nLC)) = zrange 0 286.
Proof. vm_compute. reflexivity. Qed.
Lemma classesD_concat : cat (map (fun k => dc_codes (dcl k)) (ks nDC)) = zrange 0 30.
Proof. vm_compute. reflexivity. Qed.
Lemma classesLit_concat : cat (map (fun k => if is_lit k then lc_codes (lcl k) else []) (ks nLC)) = zrange 0 256.
Proof. vm_compute. reflexivity. Qed.
Lemma classesLen_concat : cat (map (fun k => if is_len k then lc_codes (lcl k) else []) (ks nLC)) = zrange 257 29.
Proof. vm_compute. reflexivity. Qed.
Lemma classesEob : forall k, (k < nLC)%nat -> is_eob k = true -> lc_codes (lcl k) = [256].
Proof. intros k Hk E. unfold nLC in Hk. do 11 (destruct k as [|k]; [first [reflexivity | discriminate] |]). lia. Qed.
Lemma classL_SL : forall k c, (k < nLC)%nat -> In c (lc_codes (lcl k)) -> lc_SL (lcl k) = sl_of_code c /\ (is_len k = true -> lc_xl (lcl k) = xl_of_lcode c) /\ 0 <= c < 286
  /\ (is_lit k = true <-> c < 256) /\ (is_len k = true <-> 257 <= c) /\ (is_eob k = true <-> c = 256).
Proof.
  intros k c Hk. unfold nLC in Hk. do 11 (destruct k as [|k]; [cbn; intros H; repeat (destruct H as [<-|H]; [vm_compute; intuition (congruence || lia)|]); destruct H |]). lia.
Qed.
Lemma classD_xd : forall k d, (k < nDC)%nat -> In d (dc_codes (dcl k)) -> dc_xd (dcl k) = xd_of_dcode d /\ 0 <= d < 30 /\ ((k = 0)%nat <-> d <= 3).
Proof.
  intros k d Hk. unfold nDC in Hk. do 14 (destruct k as [|k]; [cbn; intros H; repeat (destruct H as [<-|H]; [vm_compute; intuition (congruence || lia)|]); destruct H |]). lia.
Qed.

Lemma gsum_classesL (f : Z -> Z) : gsum (fun k => lsum f (lc_codes (lcl k))) (ks nLC) = lsum f (zrange 0 286).
Proof. rewrite <- classesL_concat. unfold cat. generalize (ks nLC). induction l; cbn [gsum concat map]; [reflexivity|]. rewrite lsum_app, IHl. reflexivity. Qed.
Lemma gsum_classesD (f : Z -> Z) : gsum (fun k => lsum f (dc_codes (dcl k))) (ks nDC) = lsum f (zrange 0 30).
Proof. rewrite <- classesD_concat. unfold cat. generalize (ks nDC). induction l; cbn [gsum concat map]; [reflexivity|]. rewrite lsum_app, IHl. reflexivity. Qed.
Lemma gsum_classesLit (f : Z -> Z) : gsum (fun k => if is_lit k then lsum f (lc_codes (lcl k)) else 0) (ks nLC) = lsum f (zrange 0 256).
Proof.
  rewrite <- classesLit_concat. unfold cat. generalize (ks nLC). induction l; cbn [gsum concat map]; [reflexivity|].
  rewrite lsum_app, IHl. destruct (is_lit a); reflexivity.
Qed.
Lemma gsum_classesLen (f : Z -> Z) : gsum (fun k => if is_len k then lsum f (lc_codes (lcl k)) else 0) (ks nLC) = lsum f (zrange 257 29).
Proof.
  rewrite <- classesLen_concat. unfold cat. generalize (ks nLC). induction l; cbn [gsum concat map]; [reflexivity|].
  rewrite lsum_app, IHl. destruct (is_len a); reflexivity.
Qed.

Lemma scount_nonneg (P : osym -> bool) l : 0 <= scount P l.
Proof. unfold scount. induction l; cbn; [lia|]. destruct (P a); lia. Qed.
Lemma scount_le_len (P : osym -> bool) l : scount P l <= Z.of_nat (length l).
Proof. unfold scount. induction l; cbn; [lia|]. destruct (P a); lia. Qed.
Lemma ssum_ext f g l : (forall s, In s l -> f s = g s) -> ssum f l = ssum g l.
Proof. induction l; cbn; intros; [reflexivity|]. rewrite H, IHl; auto. Qed.
Lemma ssum_add f g l : ssum (fun s => f s + g s) l = ssum f l + ssum g l.
Proof. induction l; cbn; [reflexivity|]. rewrite IHl. lia. Qed.
Lemma ssum_le f g l : (forall s, In s l -> f s <= g s) -> ssum f l <= ssum g l.
Proof. induction l; cbn; intros; [lia|]. pose proof (H a (or_introl eq_refl)). specialize (IHl ltac:(intros; apply H; auto)). lia. Qed.

Lemma lsum_scount (key : osym -> Z) (w : Z -> Z) (S : list Z) (l : list osym) : NoDup S ->
  lsum (fun c => w c * scount (fun s => key s =? c) l) S = ssum (fun s => if existsb (Z.eqb (key s)) S then w (key s) else 0) l.
Proof.
  intros ND. induction l as [|s r IH]; cbn.
  - unfold scount; cbn. induction S; cbn; [reflexivity|]. inversion ND; subst. rewrite IHS; [lia|assumption].
  - unfold scount in *. cbn.
    rewrite (lsum_ext (fun c => w c * ((if key s =? c then 1 else 0) + ssum (fun s0 => if key s0 =? c then 1 else 0) r))
                      (fun c => (if c =? key s then w c else 0) + w c * ssum (fun s0 => if key s0 =? c then 1 else 0) r))
      by (intros c _; rewrite (Z.eqb_sym (key s) c); destruct (c =? key s); lia).
    rewrite lsum_add, IH. rewrite <- gsum_lsum.
    destruct (in_dec Z.eq_dec (key s) S) as [I|NI].
    + rewrite (gsum_pick w S (key s) ND I). replace (existsb (Z.eqb (key s)) S) with true; [lia|].
      symmetry. apply existsb_exists. exists (key s). rewrite Z.eqb_refl. auto.
    + rewrite (gsum_miss w S (key s) NI). replace (existsb (Z.eqb (key s)) S) with false; [lia|].
      symmetry. apply Bool.not_true_iff_false. rewrite existsb_exists. intros (x & Ix & Ex). apply Z.eqb_eq in Ex. subst. tauto.
Qed.

Definition keyL (s : osym) : Z := match s with OLit c => c | OPair lc _ => lc end.
Definition keyD (s : osym) : Z := match s with OLit _ => -1 | OPair _ dc => dc end.

Lemma lsum_sublist (g : Z -> Z) (S F : list Z) : NoDup S -> NoDup F -> (forall x, In x F -> In x S) ->
  lsum (fun d => if existsb (Z.eqb d) F then g d else 0) S = lsum g F.
Proof.
  intros NS. induction F as [|x F IH]; intros NF SUB.
  - cbn. etransitivity; [apply (lsum_ext _ (fun _ => 0)); intros; reflexivity | apply lsum_zero].
  - inversion NF; subst.
    rewrite (lsum_ext _ (fun d => (if d =? x then g d else 0) + (if existsb (Z.eqb d) F then g d else 0))).
    2:{ intros d _. cbn. destruct (Z.eqb_spec d x); cbn; [|reflexivity]. subst.
        replace (existsb (Z.eqb x) F) with false; [lia|]. symmetry. apply Bool.not_true_iff_false. rewrite existsb_exists.
        intros (y & Iy & Ey). apply Z.eqb_eq in Ey. subst. tauto. }
    rewrite lsum_add, IH; [|assumption|intros; apply SUB; right; assumption].
    rewrite <- gsum_lsum, (gsum_pick g S x NS); [cbn [gsum lsum]; rewrite ?gsum_lsum; lia|]. apply SUB. left. reflexivity.
Qed.
Lemma countZ_le_len (Q : Z -> bool) S : countZ Q S <= Z.of_nat (length S).
Proof. unfold countZ. induction S; cbn; [lia|]. destruct (Q a); lia. Qed.
Lemma countZ_nonneg (Q : Z -> bool) S : 0 <= countZ Q S.
Proof. unfold countZ. apply lsum_nonneg. intros; destruct (Q x); lia. Qed.
Lemma Forall_map_iff {A B} (P : B -> Prop) (f : A -> B) (L : list A) : (forall i, In i L -> P (f i)) -> Forall P (map f L).
Proof. intros H. apply Forall_forall. intros y Iy. apply in_map_iff in Iy. destruct Iy as (i & <- & Ii). auto. Qed.
Lemma Forall_cat {A} (P : A -> Prop) (L : list (list A)) : (forall l, In l L -> Forall P l) -> Forall P (cat L).
Proof. intros H. unfold cat. apply Forall_forall. intros x Ix. apply in_concat in Ix. destruct Ix as (l & Il & Ix). pose proof (H l Il). rewrite Forall_forall in H0. auto. Qed.
Lemma Forall_app2 {A} (P : A -> Prop) l1 l2 : Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof. intros. apply Forall_app. auto. Qed.

Section Sound.
Variable b : oblock.
Variable lbs : Z.
Hypothesis OK : oblock_ok b lbs.
Notation lenL := (ob_lenL b).
Notation lenD := (ob_lenD b).
Notation BC := (ob_BC b).
Notation BD := (ob_BD b).
Notation syms := (ob_syms b).

Lemma sym_ok_in s : In s syms -> sym_ok s.
Proof. intros I. pose proof (ok_syms b lbs OK) as F. rewrite Forall_forall in F. apply F. exact I. Qed.

Lemma fL_eq c : fL b c = scount (fun s => keyL s =? c) syms + (if c =? 256 then 1 else 0).
Proof.
  unfold fL. f_equal. unfold scount. apply ssum_ext. intros s I. destruct s; reflexivity.
Qed.
Lemma gD_eq d : 0 <= d -> gD b d = scount (fun s => keyD s =? d) syms.
Proof.
  intros Hd. unfold gD, scount. apply ssum_ext. intros s I. destruct s as [c|lc dc]; [|reflexivity]. cbn [keyD].
  replace (-1 =? d) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.
Lemma fL_nonneg c : 0 <= fL b c.
Proof. unfold fL. pose proof (scount_nonneg (fun s => match s with OLit c' => c' =? c | OPair lc _ => lc =? c end) syms). destruct (c =? 256); lia. Qed.
Lemma gD_nonneg d : 0 <= gD b d.
Proof. unfold gD. apply scount_nonneg. Qed.
Lemma fL_256 : fL b 256 = 1.
Proof.
  rewrite fL_eq. rewrite Z.eqb_refl.
  enough (scount (fun s => keyL s =? 256) syms = 0) by lia.
  unfold scount. rewrite (ssum_ext _ (fun _ => 0)); [generalize (ob_syms b); intros l; induction l; cbn; lia|].
  intros s I. pose proof (sym_ok_in s I). destruct s as [c'|lc dc]; cbn [keyL sym_ok] in *;
    [destruct (Z.eqb_spec c' 256) | destruct (Z.eqb_spec lc 256)]; try reflexivity; lia.
Qed.

Lemma keyL_range s : In s syms -> (0 <= keyL s < 256 /\ exists c, s = OLit c) \/ (257 <= keyL s <= 285 /\ exists lc dc, s = OPair lc dc /\ 0 <= dc <= 29).
Proof. intros I. pose proof (sym_ok_in s I). destruct s; cbn in *; [left; split; [lia|eexists; reflexivity] | right; split; [lia|do 2 eexists; split; [reflexivity|lia]]]. Qed.

Lemma lsum_fL_w (w : Z -> Z) (lo : Z) (n : nat) :
  lsum (fun c => w c * fL b c) (zrange lo n) =
  ssum (fun s => if existsb (Z.eqb (keyL s)) (zrange lo n) then w (keyL s) else 0) syms
  + (if existsb (Z.eqb 256) (zrange lo n) then w 256 else 0).
Proof.
  rewrite (lsum_ext _ (fun c => w c * scount (fun s => keyL s =? c) syms + (if c =? 256 then w c else 0))) by (intros c _; rewrite fL_eq; destruct (c =? 256); lia).
  rewrite lsum_add, (lsum_scount keyL w) by apply zrange_nodup. f_equal.
  rewrite <- gsum_lsum. destruct (in_dec Z.eq_dec 256 (zrange lo n)) as [I|NI].
  - rewrite (gsum_pick w _ 256 (zrange_nodup lo n) I). replace (existsb (Z.eqb 256) (zrange lo n)) with true; [reflexivity|].
    symmetry. apply existsb_exists. exists 256. split; [exact I|reflexivity].
  - rewrite (gsum_miss w _ 256 NI). replace (existsb (Z.eqb 256) (zrange lo n)) with false; [reflexivity|].
    symmetry. apply Bool.not_true_iff_false. rewrite existsb_exists. intros (x & Ix & Ex). apply Z.eqb_eq in Ex. subst. tauto.
Qed.
Lemma existsb_zrange x lo n : existsb (Z.eqb x) (zrange lo n) = ((lo <=? x) && (x <? lo + Z.of_nat n)).
Proof.
  destruct (existsb (Z.eqb x) (zrange lo n)) eqn:E.
  - apply existsb_exists in E. destruct E as (y & Iy & Ey). apply Z.eqb_eq in Ey. subst. apply zrange_in in Iy. symmetry. apply andb_true_intro. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
  - symmetry. apply Bool.not_true_iff_false. intros H. apply Bool.not_true_iff_false in E. apply E. apply existsb_exists. exists x. rewrite Z.eqb_refl. split; [|reflexivity].
    apply zrange_in. apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma lsum_gD_w (w : Z -> Z) : lsum (fun d => w d * gD b d) (zrange 0 30) = ssum (fun s => match s with OPair _ dc => w dc | _ => 0 end) syms.
Proof.
  rewrite (lsum_ext _ (fun d => w d * scount (fun s => keyD s =? d) syms)) by (intros d Id; apply zrange_in in Id; rewrite gD_eq by lia; reflexivity).
  rewrite (lsum_scount keyD w) by apply zrange_nodup. apply ssum_ext. intros s I.
  rewrite existsb_zrange. destruct (keyL_range s I) as [(R & c & ->)|(R & lc & dc & -> & Rd)]; cbn [keyD keyL] in *.
  - reflexivity.
  - replace ((0 <=? dc) && (dc <? 0 + Z.of_nat 30)) with true; [reflexivity|]. symmetry. apply andb_true_intro. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
Qed.

Lemma vP_eq : vP b = ssum (fun s => match s with OPair _ _ => 1 | _ => 0 end) syms.
Proof. unfold vP, scount. apply ssum_ext. intros s _. destruct s; reflexivity. Qed.
Lemma vNLIT_eq : vNLIT b = ssum (fun s => match s with OLit _ => 1 | _ => 0 end) syms.
Proof. unfold vNLIT, scount. apply ssum_ext. intros s _. destruct s; reflexivity. Qed.

Lemma WL_eq : WL b = NSYM b + 1.
Proof.
  unfold WL.
  rewrite (lsum_ext (fL b) (fun c => 1 * scount (fun s => keyL s =? c) syms + (if c =? 256 then 1 else 0)) (zrange 0 286)) by (intros; rewrite fL_eq; lia).
  rewrite lsum_add. rewrite (lsum_scount keyL (fun _ => 1)) by apply zrange_nodup.
  rewrite <- gsum_lsum, (gsum_pick (fun _ => 1) _ 256 (zrange_nodup 0 286)) by (apply zrange_in; lia).
  unfold NSYM. enough (ssum (fun s => if existsb (Z.eqb (keyL s)) (zrange 0 286) then 1 else 0) syms = Z.of_nat (length syms)) by lia.
  rewrite (ssum_ext _ (fun _ => 1)); [generalize (ob_syms b); intros l; induction l; [reflexivity|cbn [ssum length]; rewrite Nat2Z.inj_succ; lia]|].
  intros s I. pose proof (sym_ok_in s I).
  replace (existsb (Z.eqb (keyL s)) (zrange 0 286)) with true; [reflexivity|]. symmetry. apply existsb_exists.
  exists (keyL s). rewrite Z.eqb_refl. split; [|reflexivity]. apply zrange_in. destruct s; cbn in *; lia.
Qed.
Lemma zrange_rangeZ lo n : zrange lo n = rangeZ lo n.
Proof.
  unfold zrange. revert lo. induction n as [|n IH]; intros lo; [reflexivity|].
  cbn [seq map rangeZ]. f_equal; [lia|]. rewrite <- seq_shift, map_map. rewrite <- (IH (lo + 1)). apply map_ext. intros; lia.
Qed.
Lemma lsum_zrange f lo n : lsum f (zrange lo n) = zsum f lo n.
Proof. rewrite zrange_rangeZ. apply lsum_zsum. Qed.
Lemma countZ_zsum (P : Z -> bool) lo n : countZ P (zrange lo n) = zsum (fun c => if P c then 1 else 0) lo n.
Proof. unfold countZ. apply lsum_zrange. Qed.
Lemma ffreq_nil F c : ffreq F [] c = F c. Proof. reflexivity. Qed.
Lemma TL_W zL : tree_facts zL 286 15 (fL b) [] -> g_W (zt_g zL) = NSYM b + 1.
Proof.
  intros TF. rewrite <- (sumW zL 286 15 (fL b) [] TF). change (Z.to_nat 286) with 286%nat.
  rewrite <- lsum_zrange. rewrite <- WL_eq. unfold WL. apply lsum_ext. intros; reflexivity.
Qed.
Lemma lenL_used c : 0 <= c < 286 -> 0 < fL b c -> 1 <= lenL c <= 15.
Proof.
  intros Hc U. destruct (ok_TL b lbs OK) as (zL & TF & _ & EL). rewrite EL by lia.
  apply (tlen_used zL 286 15 (fL b) [] TF c Hc). rewrite ffreq_nil. lia.
Qed.
Lemma lenL_unused c : 0 <= c < 286 -> fL b c = 0 -> lenL c = 0.
Proof.
  intros Hc U. destruct (ok_TL b lbs OK) as (zL & TF & _ & EL). rewrite EL by lia.
  apply (tlen_unused zL 286 15 (fL b) [] TF c Hc). rewrite ffreq_nil. exact U.
Qed.
Lemma forced_facts : NoDup (ob_forced b) /\ (length (ob_forced b) <= 2)%nat /\ (forall d, In d (ob_forced b) -> 0 <= d <= 2 /\ gD b d = 0).
Proof.
  destruct (ok_TD b lbs OK) as (zD & TF & _ & _). destruct (tFl zD 30 15 (gD b) (ob_forced b) TF) as (A & B & C).
  split; [exact B|]. split; [exact A|]. intros d Hd. destruct (C d Hd) as (X & Y & W). lia.
Qed.
Lemma forcedD_spec d : forcedD b d = true <-> In d (ob_forced b).
Proof. unfold forcedD. apply existsb_In. Qed.
Lemma ffreqD d : ffreq (gD b) (ob_forced b) d = (if forcedD b d then 1 else gD b d).
Proof. reflexivity. Qed.
Lemma usedDb_W d : usedDb b d = true <-> ffreq (gD b) (ob_forced b) d <> 0.
Proof.
  rewrite ffreqD. unfold usedDb. pose proof (gD_nonneg d). rewrite Bool.orb_true_iff, Z.ltb_lt.
  destruct (forcedD b d); split.
  - intros; lia.
  - intros; right; reflexivity.
  - intros [X|X]; [lia|discriminate].
  - intros; left; lia.
Qed.
Lemma sum_gD : lsum (gD b) (zrange 0 30) = vP b.
Proof.
  rewrite vP_eq, <- (lsum_gD_w (fun _ => 1)). apply lsum_ext. intros; lia.
Qed.
Lemma TD_W zD : tree_facts zD 30 15 (gD b) (ob_forced b) -> g_W (zt_g zD) = WD b.
Proof.
  intros TF. rewrite <- (sumW zD 30 15 (gD b) (ob_forced b) TF). rewrite (sumW_F zD 30 15 (gD b) (ob_forced b) TF).
  change (Z.to_nat 30) with 30%nat. rewrite <- lsum_zrange, sum_gD. reflexivity.
Qed.
Lemma WD_le : WD b <= lbs + 1.
Proof.
  unfold WD. destruct forced_facts as (_ & LF & _). unfold vP.
  pose proof (scount_le_len (fun s => match s with OLit _ => false | OPair _ _ => true end) syms). pose proof (ok_N b _ OK). unfold NSYM in *. lia.
Qed.
Lemma lenD_used d : 0 <= d < 30 -> usedDb b d = true -> 1 <= lenD d <= 15.
Proof.
  intros Hd U. destruct (ok_TD b lbs OK) as (zD & TF & _ & EL). rewrite EL by lia.
  apply (tlen_used zD 30 15 (gD b) (ob_forced b) TF d Hd). apply usedDb_W. exact U.
Qed.
Lemma lenD_unused d : 0 <= d < 30 -> usedDb b d = false -> lenD d = 0.
Proof.
  intros Hd U. destruct (ok_TD b lbs OK) as (zD & TF & _ & EL). rewrite EL by lia.
  apply (tlen_unused zD 30 15 (gD b) (ob_forced b) TF d Hd).
  destruct (Z.eq_dec (ffreq (gD b) (ob_forced b) d) 0); [assumption|]. apply usedDb_W in n. congruence.
Qed.
Lemma D2 : 2 <= vV b.
Proof.
  destruct (ok_TD b lbs OK) as (zD & TF & _ & EL). pose proof (tused_two zD 30 15 (gD b) (ob_forced b) TF) as T.
  change (Z.to_nat 30) with 30%nat in T. unfold vV. destruct forced_facts as (ND & _ & FF).
  rewrite countZ_zsum.
  rewrite (zsum_ext _ (fun d => (if 0 <? gD b d then 1 else 0) + (if existsb (Z.eqb d) (ob_forced b) then 1 else 0))) in T.
  2:{ intros d Hd. rewrite ffreqD. unfold forcedD. pose proof (gD_nonneg d).
      destruct (existsb (Z.eqb d) (ob_forced b)) eqn:X.
      - apply existsb_In in X. destruct (FF d X). replace (0 <? gD b d) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
      - destruct (Z.ltb_spec 0 (gD b d)); destruct (Z.eqb_spec (gD b d) 0); lia. }
  rewrite zsum_add in T. rewrite <- (lsum_zrange (fun d => if existsb (Z.eqb d) (ob_forced b) then 1 else 0)) in T.
  rewrite (lsum_support (fun _ => 1) (zrange 0 30) (ob_forced b) (zrange_nodup 0 30) ND) in T.
  2:{ intros x Hx. apply zrange_in. destruct (FF x Hx). lia. }
  replace (lsum (fun _ => 1) (ob_forced b)) with (Z.of_nat (length (ob_forced b))) in T; [lia|].
  generalize (ob_forced b). intros l. induction l; [reflexivity|]. cbn [lsum length]. lia.
Qed.
Lemma bforced_facts : NoDup (ob_bforced b) /\ (length (ob_bforced b) <= 2)%nat /\ (forall x, In x (ob_bforced b) -> 0 <= x < 19 /\ BC x = 0).
Proof.
  destruct (ok_TB b lbs OK) as (zB & TF & _ & _). destruct (tFl zB 19 7 BC (ob_bforced b) TF) as (A & B & C).
  split; [exact B|]. split; [exact A|]. intros x Hx. destruct (C x Hx) as (X & Y & W). lia.
Qed.
Lemma BC'_eq x : BC' b x = BC x + (if existsb (Z.eqb x) (ob_bforced b) then 1 else 0).
Proof.
  unfold BC', ffreq. destruct (existsb (Z.eqb x) (ob_bforced b)) eqn:X; [|lia].
  apply existsb_In in X. destruct bforced_facts as (_ & _ & C). destruct (C x X). lia.
Qed.
Lemma BC_nonneg x : 0 <= x < 19 -> 0 <= BC x.
Proof.
  intros Hx. destruct (ok_TB b lbs OK) as (zB & TF & _ & _).
  pose proof (W_nonneg zB 19 7 BC (ob_bforced b) TF x Hx) as P. fold (BC' b) in P. rewrite BC'_eq in P.
  destruct (existsb (Z.eqb x) (ob_bforced b)) eqn:X; [|lia].
  apply existsb_In in X. destruct bforced_facts as (_ & _ & C). destruct (C x X). lia.
Qed.

Lemma BC_le_BC' x : BC x <= BC' b x.
Proof. rewrite BC'_eq. destruct (existsb _ _); lia. Qed.
Lemma BD_range x : 0 <= x < 19 -> 0 <= BD x <= 7.
Proof.
  intros Hx. destruct (ok_TB b lbs OK) as (zB & TF & _ & EB). rewrite EB by lia.
  destruct (Z.eq_dec (BC' b x) 0) as [Z0|NZ].
  - rewrite (tlen_unused zB 19 7 BC (ob_bforced b) TF x Hx Z0). lia.
  - pose proof (tlen_used zB 19 7 BC (ob_bforced b) TF x Hx NZ). lia.
Qed.
Lemma BD_unused x : 0 <= x < 19 -> BC' b x = 0 -> BD x = 0.
Proof.
  intros Hx Z0. destruct (ok_TB b lbs OK) as (zB & TF & _ & EB). rewrite EB by lia.
  exact (tlen_unused zB 19 7 BC (ob_bforced b) TF x Hx Z0).
Qed.
Lemma WB'_eq : zsum (BC' b) 0 19 = vWB b + Z.of_nat (length (ob_bforced b)).
Proof.
  destruct (ok_TB b lbs OK) as (zB & TF & _ & _). unfold vWB.
  exact (sumW_F zB 19 7 BC (ob_bforced b) TF).
Qed.
Lemma WB'_le : zsum (BC' b) 0 19 <= vWB b + 2 /\ vWB b <= 316.
Proof. rewrite WB'_eq. destruct bforced_facts as (_ & L & _). pose proof (ok_WB b lbs OK). unfold vWB. lia. Qed.
Lemma d1_of_le c : In c (zrange 0 286) -> fL b c = 1 -> d1_of b <= lenL c.
Proof.
  unfold d1_of. generalize (zrange 0 286). intros S. induction S as [|x S IH]; cbn; intros I F; [destruct I|].
  destruct I as [->|I].
  - rewrite F, Z.eqb_refl. lia.
  - specialize (IH I F). destruct (fL b x =? 1); lia.
Qed.
Lemma d1_of_attained : exists c, In c (zrange 0 286) /\ fL b c = 1 /\ lenL c = d1_of b.
Proof.
  unfold d1_of.
  assert (G : forall S, (exists c, In c S /\ fL b c = 1 /\ lenL c = fold_right (fun c m => if fL b c =? 1 then Z.min (lenL c) m else m) (lenL 256) S)
                      \/ fold_right (fun c m => if fL b c =? 1 then Z.min (lenL c) m else m) (lenL 256) S = lenL 256).
  { induction S as [|x S IH]; cbn; [right; reflexivity|].
    destruct (Z.eqb_spec (fL b x) 1) as [F|F].
    - destruct IH as [(c & Ic & Fc & Lc)|E].
      + destruct (Z_le_gt_dec (lenL x) (fold_right (fun c m => if fL b c =? 1 then Z.min (lenL c) m else m) (lenL 256) S)).
        * left. exists x. repeat split; auto. lia.
        * left. exists c. repeat split; auto. lia.
      + rewrite E. destruct (Z_le_gt_dec (lenL x) (lenL 256)).
        * left. exists x. repeat split; auto. lia.
        * right. lia.
    - destruct IH as [(c & Ic & Fc & Lc)|E]; [left; exists c; repeat split; auto|right; exact E]. }
  destruct (G (zrange 0 286)) as [H|E]; [exact H|].
  exists 256. split; [apply zrange_in; lia|]. split; [apply fL_256|]. symmetry. exact E.
Qed.
Lemma len_le_gen L : 0 <= L -> lbs + 1 < fib (L + 3) -> fib (L + 3) <= fib 18 ->
  forall c, 0 <= c < 286 -> 0 < fL b c -> 1 <= lenL c <= L.
Proof.
  intros L0 FL F18 c Hc U. destruct (ok_TL b lbs OK) as (zL & TF & _ & EL). rewrite EL by lia.
  pose proof (TL_W zL TF) as W. pose proof (ok_N b _ OK).
  split; [pose proof (tlen_used zL 286 15 (fL b) [] TF c Hc ltac:(rewrite ffreq_nil; lia)); lia|].
  rewrite (tnoovf2 zL 286 15 (fL b) [] TF ltac:(rewrite W; change (15 + 3) with 18; lia) c Hc ltac:(rewrite ffreq_nil; lia)).
  apply (tdepth_le2 zL 286 15 (fL b) [] TF L); [rewrite W; lia|lia|lia|rewrite ffreq_nil; lia].
Qed.
Lemma d1_range L : 0 <= L -> lbs + 1 < fib (L + 3) -> fib (L + 3) <= fib 18 -> 1 <= d1_of b <= L.
Proof.
  intros L0 FL F18. destruct d1_of_attained as (c & Ic & Fc & Lc). apply zrange_in in Ic.
  pose proof (len_le_gen L L0 FL F18 c ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma n1_range : lbs + 1 < fib 18 -> 0 <= n1_of b <= 2.
Proof.
  intros F18. unfold n1_of. split; [apply countZ_nonneg|].
  destruct (ok_TL b lbs OK) as (zL & TF & _ & EL). pose proof (TL_W zL TF) as W. pose proof (ok_N b _ OK).
  pose proof (tkraft2 zL 286 15 (fL b) [] TF ltac:(rewrite W; change (15 + 3) with 18; lia)) as K.
  change (Z.to_nat 286) with 286%nat in K. rewrite <- lsum_zrange in K. unfold countZ.
  enough (lsum (fun c => 2 ^ 14 * (if usedLb b c && (lenL c =? 1) then 1 else 0)) (zrange 0 286) <= 2 ^ 15) by (rewrite lsum_scale in H0; lia).
  rewrite <- K. apply lsum_le. intros c Hc. apply zrange_in in Hc. rewrite ffreq_nil. unfold usedLb. pose proof (fL_nonneg c).
  destruct (Z.ltb_spec 0 (fL b c)); destruct (Z.eqb_spec (fL b c) 0); try lia; cbn [andb]; [|lia].
  rewrite <- EL by lia. destruct (Z.eqb_spec (lenL c) 1) as [E1|NE]; [rewrite E1; lia|].
  pose proof (pow2_pos (15 - zt_len zL c)) as P. rewrite <- EL in P by lia.
  pose proof (tlen_used zL 286 15 (fL b) [] TF c ltac:(lia) ltac:(rewrite ffreq_nil; lia)) as TL1. rewrite <- EL in TL1 by lia. lia.
Qed.
Lemma d1_n1 : d1_of b = 1 -> 1 <= n1_of b.
Proof.
  intros D1. destruct d1_of_attained as (c & Ic & Fc & Lc). unfold n1_of, countZ.
  pose proof (lsum_ge_member (fun c0 => if usedLb b c0 && (lenL c0 =? 1) then 1 else 0) (zrange 0 286) c ltac:(intros y _; cbv beta; destruct (usedLb b y && (lenL y =? 1)); lia) Ic) as G.
  cbv beta in G. unfold usedLb in G at 1. rewrite Fc, Lc, D1 in G. change (if (0 <? 1) && (1 =? 1) then 1 else 0) with 1 in G. unfold n1_of, countZ. lia.
Qed.
Lemma n1_d1 : lbs + 1 < fib 18 -> n1_of b = 2 -> d1_of b = 1.
Proof.
  intros F18 N2. pose proof (d1_range 15 ltac:(lia) ltac:(change (15 + 3) with 18; lia) ltac:(change (15+3) with 18; lia)) as DR.
  enough (lenL 256 = 1) by (pose proof (d1_of_le 256 ltac:(apply zrange_in; lia) fL_256); lia).
  destruct (ok_TL b lbs OK) as (zL & TF & _ & EL). pose proof (TL_W zL TF) as W. pose proof (ok_N b _ OK).
  pose proof (tkraft2 zL 286 15 (fL b) [] TF ltac:(rewrite W; change (15 + 3) with 18; lia)) as K.
  change (Z.to_nat 286) with 286%nat in K. rewrite <- lsum_zrange in K.

  set (one := fun c => if usedLb b c && (lenL c =? 1) then 1 else 0).
  set (rest := fun c => if usedLb b c && negb (lenL c =? 1) then 2 ^ (15 - lenL c) else 0).
  assert (E : forall c, In c (zrange 0 286) -> (if ffreq (fL b) [] c =? 0 then 0 else 2 ^ (15 - zt_len zL c)) = 2 ^ 14 * one c + rest c).
  { intros c Hc. apply zrange_in in Hc. rewrite ffreq_nil. unfold one, rest, usedLb. pose proof (fL_nonneg c). rewrite <- EL by lia.
    destruct (Z.ltb_spec 0 (fL b c)); destruct (Z.eqb_spec (fL b c) 0); try lia; cbn [andb negb]; [|lia].
    destruct (Z.eqb_spec (lenL c) 1) as [E1|NE]; cbn [negb]; [rewrite E1; lia|lia]. }
  rewrite (lsum_ext _ _ _ E), lsum_add, lsum_scale in K. fold (countZ (fun c => usedLb b c && (lenL c =? 1)) (zrange 0 286)) in K.
  change (lsum one (zrange 0 286)) with (n1_of b) in K. rewrite N2 in K.
  assert (R0 : forall c, In c (zrange 0 286) -> 0 <= rest c).
  { intros c Hc. apply zrange_in in Hc. unfold rest, usedLb. pose proof (fL_nonneg c).
    destruct (Z.ltb_spec 0 (fL b c)); cbn [andb]; [|lia]. destruct (negb (lenL c =? 1)); [|lia].
    pose proof (lenL_used c ltac:(lia) ltac:(lia)). apply Z.lt_le_incl, pow2_pos. lia. }
  assert (RZ : lsum rest (zrange 0 286) = 0) by (pose proof (lsum_nonneg rest (zrange 0 286) R0); lia).
  pose proof (lsum_ge_member rest (zrange 0 286) 256 R0 ltac:(apply zrange_in; lia)) as G.
  unfold rest in G at 1. unfold usedLb in G. rewrite fL_256 in G. cbn [Z.ltb andb] in G.
  pose proof (lenL_used 256 ltac:(lia) ltac:(rewrite fL_256; lia)).
  destruct (Z.eqb_spec (lenL 256) 1) as [E1|NE]; [exact E1|]. cbn [negb] in G. replace ((0 <? 1) && true) with true in G by reflexivity.
  pose proof (pow2_pos (15 - lenL 256) ltac:(lia)). lia.
Qed.

Variable prm : oprm.
Hypothesis PRM : prm_ok prm lbs b.
Local Notation LL := (p_LL prm).
Local Notation Ls := (lens prm).

Lemma LL_facts : 1 <= LL <= 15 /\ lbs + 1 < fib (LL + 3) /\ fib (LL + 3) <= fib 18 /\ NSYM b + 1 <= lbs.
Proof.
  destruct (po_LL prm _ b PRM) as [R1 R2]. pose proof (ok_N b _ OK).
  pose proof (fib_mono (p_LL prm + 3) 18 ltac:(lia)). lia.
Qed.

Lemma TL_noovf zL : tree_facts zL 286 15 (fL b) [] -> g_W (zt_g zL) < fib (15 + 3).
Proof. intros TF. rewrite (TL_W zL TF). pose proof LL_facts. change (15 + 3) with 18. lia. Qed.

Lemma lenL_depth zL c : tree_facts zL 286 15 (fL b) [] -> (forall c, 0 <= c < 286 -> lenL c = zt_len zL c) ->
  0 <= c < 286 -> 0 < fL b c -> lenL c = tdepth zL c.
Proof.
  intros TF EL Hc U. rewrite EL by lia. apply (tnoovf2 zL 286 15 (fL b) [] TF (TL_noovf zL TF) c Hc). rewrite ffreq_nil. lia.
Qed.
Lemma kraftL : lsum (fun c => if usedLb b c then 2 ^ (15 - lenL c) else 0) (zrange 0 286) = 2 ^ 15.
Proof.
  destruct (ok_TL b lbs OK) as (zL & TF & _ & EL).
  rewrite <- (tkraft2 zL 286 15 (fL b) [] TF (TL_noovf zL TF)). change (Z.to_nat 286) with 286%nat. rewrite lsum_zrange.
  apply zsum_ext. intros c Hc. rewrite ffreq_nil. unfold usedLb. pose proof (fL_nonneg c).
  destruct (Z.ltb_spec 0 (fL b c)); destruct (Z.eqb_spec (fL b c) 0); try lia. rewrite EL by lia. reflexivity.
Qed.
Lemma fibL c : 0 <= c < 286 -> 0 < fL b c -> fL b c * fib (lenL c + 1) <= WL b.
Proof.
  intros Hc U. destruct (ok_TL b lbs OK) as (zL & TF & _ & EL).
  rewrite (lenL_depth zL c TF EL Hc U). rewrite WL_eq, <- (TL_W zL TF).
  pose proof (tfib zL 286 15 (fL b) [] TF c Hc) as X. rewrite ffreq_nil in X. apply X. lia.
Qed.
Lemma monoL a c : 0 <= a < 286 -> 0 <= c < 286 -> 0 < fL b a -> fL b a < fL b c -> lenL c <= lenL a.
Proof.
  intros Ha Hc Ua LT. destruct (ok_TL b lbs OK) as (zL & TF & _ & EL).
  rewrite (lenL_depth zL a TF EL Ha Ua), (lenL_depth zL c TF EL Hc ltac:(lia)).
  apply (tmono zL 286 15 (fL b) [] TF a c Ha Hc); rewrite !ffreq_nil; lia.
Qed.
Lemma spreadL s c : 0 <= s < 286 -> 0 <= c < 286 -> fL b s = 1 -> 0 < fL b c -> lenL c <= lenL s + 1.
Proof.
  intros Hs Hc Us Uc. destruct (ok_TL b lbs OK) as (zL & TF & _ & EL).
  rewrite (lenL_depth zL s TF EL Hs ltac:(lia)), (lenL_depth zL c TF EL Hc Uc).
  apply (tspread zL 286 15 (fL b) [] TF s c Hs Hc); rewrite !ffreq_nil; lia.
Qed.

Lemma TD_noovf zD : tree_facts zD 30 15 (gD b) (ob_forced b) -> g_W (zt_g zD) < fib (15 + 3).
Proof. intros TF. rewrite (TD_W zD TF). pose proof LL_facts. pose proof WD_le. change (15 + 3) with 18. lia. Qed.

Lemma lenD_depth zD d : tree_facts zD 30 15 (gD b) (ob_forced b) -> (forall d, 0 <= d < 30 -> lenD d = zt_len zD d) ->
  0 <= d < 30 -> usedDb b d = true -> lenD d = tdepth zD d.
Proof.
  intros TF EL Hd U. rewrite EL by lia. apply (tnoovf2 zD 30 15 (gD b) (ob_forced b) TF (TD_noovf zD TF) d Hd). apply usedDb_W. exact U.
Qed.
Lemma kraftD : lsum (fun d => if usedDb b d then 2 ^ (15 - lenD d) else 0) (zrange 0 30) = 2 ^ 15.
Proof.
  destruct (ok_TD b lbs OK) as (zD & TF & _ & EL).
  rewrite <- (tkraft2 zD 30 15 (gD b) (ob_forced b) TF (TD_noovf zD TF)). change (Z.to_nat 30) with 30%nat. rewrite lsum_zrange.
  apply zsum_ext. intros d Hd. destruct (usedDb b d) eqn:U.
  - pose proof (proj1 (usedDb_W d) U). destruct (Z.eqb_spec (ffreq (gD b) (ob_forced b) d) 0); [lia|]. rewrite EL by lia. reflexivity.
  - destruct (Z.eqb_spec (ffreq (gD b) (ob_forced b) d) 0); [reflexivity|]. apply usedDb_W in n. congruence.
Qed.
Lemma gD_max d : usedDb b d = true -> Z.max (gD b d) 1 = ffreq (gD b) (ob_forced b) d.
Proof.
  rewrite ffreqD. unfold usedDb. intros U. destruct (forcedD b d) eqn:Fd.
  - apply forcedD_spec in Fd. destruct forced_facts as (_ & _ & C). destruct (C d Fd). lia.
  - rewrite Bool.orb_false_r in U. apply Z.ltb_lt in U. lia.
Qed.
Lemma fibD d : 0 <= d < 30 -> usedDb b d = true -> Z.max (gD b d) 1 * fib (lenD d + 1) <= WD b.
Proof.
  intros Hd U. destruct (ok_TD b lbs OK) as (zD & TF & _ & EL).
  rewrite (lenD_depth zD d TF EL Hd U), (gD_max d U), <- (TD_W zD TF).
  apply (tfib zD 30 15 (gD b) (ob_forced b) TF d Hd). apply usedDb_W. exact U.
Qed.

Lemma lenL_range c : 0 <= c < 286 -> 0 < fL b c -> 1 <= lenL c <= LL.
Proof.
  intros Hc U. pose proof (lenL_used c Hc U). split; [lia|].
  destruct (ok_TL b lbs OK) as (zL & TF & _ & EL). rewrite (lenL_depth zL c TF EL Hc U).
  pose proof LL_facts as (R1 & R2 & _ & R4).
  apply (tdepth_le2 zL 286 15 (fL b) [] TF LL); [rewrite (TL_W zL TF); lia|lia|lia|rewrite ffreq_nil; lia].
Qed.

Lemma lenD_range d : 0 <= d < 30 -> usedDb b d = true -> 1 <= lenD d <= LL.
Proof.
  intros Hd U. pose proof (lenD_used d Hd U). split; [lia|].
  destruct (ok_TD b lbs OK) as (zD & TF & _ & EL). rewrite (lenD_depth zD d TF EL Hd U).
  pose proof LL_facts as (R1 & R2 & _ & R4). pose proof WD_le.
  apply (tdepth_le2 zD 30 15 (gD b) (ob_forced b) TF LL); [rewrite (TD_W zD TF); lia|lia|lia|apply usedDb_W; exact U].
Qed.

Lemma lens_in l : In l Ls <-> 1 <= l <= LL.
Proof. unfold lens. rewrite zrange_in. destruct (po_LL prm _ b PRM). lia. Qed.
Lemma lens_nodup : NoDup Ls. Proof. unfold lens. apply zrange_nodup. Qed.

Definition cntL (k : nat) (l : Z) : Z := countZ (fun c => usedLb b c && (lenL c =? l)) (lc_codes (lcl k)).
Definition wgtL (k : nat) (l : Z) : Z := lsum (fun c => if usedLb b c && (lenL c =? l) then fL b c else 0) (lc_codes (lcl k)).
Definition cntD (k : nat) (m : Z) : Z := countZ (fun d => usedDb b d && (lenD d =? m)) (dc_codes (dcl k)).
Definition wgtD (k : nat) (m : Z) : Z := lsum (fun d => if (0 <? gD b d) && (lenD d =? m) then gD b d else 0) (dc_codes (dcl k)).

Lemma oeval_uL k l : oeval b (uL k l) = cntL k l.
Proof.
  unfold uL. cbn [oeval oval]. unfold vU1, vU2, vU3, cellL, cntL, countZ. rewrite Z.add_0_r, !Z.mul_1_l.
  rewrite <- !lsum_add. apply lsum_ext. intros c _. unfold usedLb.
  pose proof (fL_nonneg c).
  destruct (Z.eqb_spec (fL b c) 1), (Z.eqb_spec (fL b c) 2), (Z.leb_spec 3 (fL b c)), (Z.ltb_spec 0 (fL b c)); cbn; try lia; destruct (lenL c =? l); lia.
Qed.
Lemma oeval_FL k l : oeval b (FL k l) = wgtL k l.
Proof.
  unfold FL. cbn [oeval oval]. unfold vU1, vU2, vF3, cellL, wgtL, countZ. rewrite Z.add_0_r, !Z.mul_1_l.
  rewrite <- (lsum_scale 2). rewrite <- !lsum_add. apply lsum_ext. intros c _. unfold usedLb.
  pose proof (fL_nonneg c).
  destruct (Z.eqb_spec (fL b c) 1), (Z.eqb_spec (fL b c) 2), (Z.leb_spec 3 (fL b c)), (Z.ltb_spec 0 (fL b c)); cbn; try lia; destruct (lenL c =? l); lia.
Qed.

Lemma oeval_vD k m : (k < nDC)%nat -> oeval b (vD k m) = cntD k m.
Proof.
  intros Hk. unfold vD. rewrite oeval_app. cbn [oeval oval]. unfold vV1, vV2, vV3, cellD, cntD, countZ. rewrite Z.add_0_r, !Z.mul_1_l.
  destruct forced_facts as (NDf & LF & FF).
  transitivity (lsum (fun d => if (0 <? gD b d) && (lenD d =? m) then 1 else 0) (dc_codes (dcl k))
                + lsum (fun d => if existsb (Z.eqb d) (ob_forced b) then (if lenD d =? m then 1 else 0) else 0) (dc_codes (dcl k))).
  - f_equal.
    + rewrite <- !lsum_add. apply lsum_ext. intros d _. pose proof (gD_nonneg d).
      destruct (Z.eqb_spec (gD b d) 1), (Z.eqb_spec (gD b d) 2), (Z.leb_spec 3 (gD b d)), (Z.ltb_spec 0 (gD b d)); cbn; try lia; destruct (lenD d =? m); lia.
    + destruct (Nat.eqb_spec k 0) as [->|NZ].
      * cbn [oeval oval]. unfold vVF, countZ. rewrite Z.add_0_r, Z.mul_1_l. symmetry.
        apply lsum_sublist; [apply (zrange_nodup 0 4)|exact NDf|]. intros x Ix. destruct (FF x Ix) as [R _].
        change (dc_codes (dcl 0)) with (zrange 0 4). apply zrange_in. lia.
      * cbn [oeval]. symmetry. rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]. intros d Id.
        destruct (classD_xd k d Hk Id) as (_ & _ & K0).
        replace (existsb (Z.eqb d) (ob_forced b)) with false; [reflexivity|]. symmetry. apply Bool.not_true_iff_false.
        rewrite existsb_exists. intros (y & Iy & Ey). apply Z.eqb_eq in Ey. subst. destruct (FF y Iy) as [R _].
        assert (k = 0)%nat by (apply K0; lia). lia.
  - rewrite <- lsum_add. apply lsum_ext. intros d Id. unfold usedDb, forcedD.
    destruct (Z.ltb_spec 0 (gD b d)); cbn.
    + replace (existsb (Z.eqb d) (ob_forced b)) with false; [lia|]. symmetry. apply Bool.not_true_iff_false.
      rewrite existsb_exists. intros (y & Iy & Ey). apply Z.eqb_eq in Ey. subst. destruct (FF y Iy) as [_ G0]. lia.
    + destruct (existsb (Z.eqb d) (ob_forced b)); [|reflexivity]. destruct (lenD d =? m); reflexivity.
Qed.

Lemma oeval_GD k m : oeval b (GD k m) = wgtD k m.
Proof.
  unfold GD. cbn [oeval oval]. unfold vV1, vV2, vG3, cellD, wgtD, countZ. rewrite Z.add_0_r, !Z.mul_1_l.
  rewrite <- (lsum_scale 2). rewrite <- !lsum_add. apply lsum_ext. intros d _. pose proof (gD_nonneg d).
  destruct (Z.eqb_spec (gD b d) 1), (Z.eqb_spec (gD b d) 2), (Z.leb_spec 3 (gD b d)), (Z.ltb_spec 0 (gD b d)); cbn; try lia; destruct (lenD d =? m); lia.
Qed.

Lemma pick_len (S : list Z) (Q : Z -> bool) (len w : Z -> Z) :
  (forall c, In c S -> Q c = true -> In (len c) Ls) ->
  gsum (fun l => lsum (fun c => if Q c && (len c =? l) then w c else 0) S) Ls = lsum (fun c => if Q c then w c else 0) S.
Proof.
  intros H. rewrite <- (gsum_lsum _ S).
  rewrite (gsum_ext (fun l => lsum _ S) (fun l => gsum (fun c => if Q c && (len c =? l) then w c else 0) S)) by (intros; symmetry; apply gsum_lsum).
  rewrite gsum_swap. apply gsum_ext. intros c Ic.
  destruct (Q c) eqn:Qc; cbn.
  - rewrite (gsum_ext _ (fun l => if l =? len c then w c else 0)) by (intros l _; rewrite Z.eqb_sym; reflexivity).
    apply (gsum_pick (fun _ => w c) Ls (len c) lens_nodup). apply H; assumption.
  - clear. induction Ls; cbn; lia.
Qed.

Lemma used_len_in c : In c (zrange 0 286) -> usedLb b c = true -> In (lenL c) Ls.
Proof. intros Ic U. apply zrange_in in Ic. apply Z.ltb_lt in U. apply lens_in. apply lenL_range; lia. Qed.
Lemma usedD_len_in d : In d (zrange 0 30) -> usedDb b d = true -> In (lenD d) Ls.
Proof. intros Id U. apply zrange_in in Id. apply lens_in. apply lenD_range; [lia|exact U]. Qed.
Lemma classL_in k c : (k < nLC)%nat -> In c (lc_codes (lcl k)) -> In c (zrange 0 286).
Proof. intros Hk Ic. destruct (classL_SL k c Hk Ic) as (_ & _ & R & _). apply zrange_in. lia. Qed.
Lemma classD_in k d : (k < nDC)%nat -> In d (dc_codes (dcl k)) -> In d (zrange 0 30).
Proof. intros Hk Id. destruct (classD_xd k d Hk Id) as (_ & R & _). apply zrange_in. lia. Qed.

Lemma sum_cntL k : (k < nLC)%nat -> gsum (fun l => cntL k l) Ls = countZ (usedLb b) (lc_codes (lcl k)).
Proof. intros Hk. unfold cntL, countZ. apply pick_len. intros c Ic U. apply used_len_in; [apply (classL_in k); assumption|assumption]. Qed.
Lemma sum_wgtL k (w : Z -> Z) : (k < nLC)%nat ->
  gsum (fun l => lsum (fun c => if usedLb b c && (lenL c =? l) then w c else 0) (lc_codes (lcl k))) Ls = lsum (fun c => if usedLb b c then w c else 0) (lc_codes (lcl k)).
Proof. intros Hk. apply pick_len. intros c Ic U. apply used_len_in; [apply (classL_in k); assumption|assumption]. Qed.
Lemma sum_cntD k : (k < nDC)%nat -> gsum (fun m => cntD k m) Ls = countZ (usedDb b) (dc_codes (dcl k)).
Proof. intros Hk. unfold cntD, countZ. apply pick_len. intros d Id U. apply usedD_len_in; [apply (classD_in k); assumption|assumption]. Qed.
Lemma sum_wgtD k (w : Z -> Z) : (k < nDC)%nat ->
  gsum (fun m => lsum (fun d => if usedDb b d && (lenD d =? m) then w d else 0) (dc_codes (dcl k))) Ls = lsum (fun d => if usedDb b d then w d else 0) (dc_codes (dcl k)).
Proof. intros Hk. apply pick_len. intros d Id U. apply usedD_len_in; [apply (classD_in k); assumption|assumption]. Qed.

Lemma usedD_gD d : 0 <= d < 30 -> (if usedDb b d then gD b d else 0) = gD b d.
Proof.
  intros Hd. unfold usedDb. pose proof (gD_nonneg d). destruct (Z.ltb_spec 0 (gD b d)); cbn; [reflexivity|].
  destruct (forcedD b d); lia.
Qed.
Lemma wgtD_used k m d : In d (dc_codes (dcl k)) -> (k < nDC)%nat ->
  (if (0 <? gD b d) && (lenD d =? m) then gD b d else 0) = (if usedDb b d && (lenD d =? m) then gD b d else 0).
Proof.
  intros. unfold usedDb. pose proof (gD_nonneg d). destruct (Z.ltb_spec 0 (gD b d)); cbn; [reflexivity|].
  destruct (forcedD b d && (lenD d =? m)); lia.
Qed.

Lemma oholds_le l r : oeval b l <= r -> oholds b (mk l Le r). Proof. exact (fun H => H). Qed.
Lemma oholds_ge l r : oeval b l >= r -> oholds b (mk l Ge r). Proof. exact (fun H => H). Qed.
Lemma oholds_eq l r : oeval b l = r -> oholds b (mk l Eq r). Proof. exact (fun H => H). Qed.

Lemma oeval_cat_uL k : oeval b (cat (map (uL k) Ls)) = gsum (fun l => cntL k l) Ls.
Proof. rewrite oeval_catg. apply gsum_ext. intros. apply oeval_uL. Qed.
Lemma oeval_cat_vD k : (k < nDC)%nat -> oeval b (cat (map (vD k) Ls)) = gsum (fun m => cntD k m) Ls.
Proof. intros. rewrite oeval_catg. apply gsum_ext. intros. apply oeval_vD. assumption. Qed.

Lemma rows_class_sound : Forall (oholds b) (rows_class prm).
Proof.
  unfold rows_class. apply Forall_app2; [|apply Forall_app2].
  - apply Forall_map_iff. intros k Hk. apply ks_in in Hk.
    destruct (is_eob k) eqn:E.
    + apply oholds_eq. rewrite oeval_cat_uL, (sum_cntL k Hk). rewrite (classesEob k Hk E). cbn.
      unfold countZ. cbn. unfold usedLb. rewrite fL_256. reflexivity.
    + apply oholds_le. rewrite oeval_cat_uL, (sum_cntL k Hk). apply countZ_le_len.
  - apply Forall_map_iff. intros k Hk. apply ks_in in Hk. apply oholds_le.
    rewrite (oeval_cat_vD k Hk), (sum_cntD k Hk). apply countZ_le_len.
  - apply Forall_cat. intros l Il. apply in_map_iff in Il. destruct Il as (k & <- & Hk). apply ks_in in Hk.
    destruct (is_eob k) eqn:E; [|constructor].
    apply Forall_cat. intros r Ir. apply in_map_iff in Ir. destruct Ir as (l & <- & Il).
    pose proof (classesEob k Hk E) as CE.
    repeat constructor; cbn [oholds mk oeval oval]; unfold vU2, vU3, cellL; rewrite CE; cbn; rewrite fL_256; reflexivity.
Qed.

Lemma sum_usedD : gsum (fun k => gsum (fun m => cntD k m) Ls) (ks nDC) = vV b.
Proof.
  rewrite (gsum_ext _ (fun k => countZ (usedDb b) (dc_codes (dcl k)))).
  2:{ intros k Hk. apply ks_in in Hk. apply sum_cntD. exact Hk. }
  unfold countZ. rewrite (gsum_classesD (fun c => if usedDb b c then 1 else 0)).
  unfold vV, countZ. destruct forced_facts as (NDf & LF & FF).
  rewrite (lsum_ext (fun c => if usedDb b c then 1 else 0) (fun c => (if 0 <? gD b c then 1 else 0) + (if existsb (Z.eqb c) (ob_forced b) then 1 else 0)) (zrange 0 30)).
  2:{ intros d Id. unfold usedDb, forcedD. pose proof (gD_nonneg d). destruct (Z.ltb_spec 0 (gD b d)); cbn.
      - replace (existsb (Z.eqb d) (ob_forced b)) with false; [lia|]. symmetry. apply Bool.not_true_iff_false.
        rewrite existsb_exists. intros (y & Iy & Ey). apply Z.eqb_eq in Ey. subst. destruct (FF y Iy). lia.
      - destruct (existsb (Z.eqb d) (ob_forced b)); reflexivity. }
  rewrite lsum_add. rewrite (lsum_sublist (fun _ => 1) (zrange 0 30) (ob_forced b) (zrange_nodup 0 30) NDf).
  2:{ intros x Ix. destruct (FF x Ix). apply zrange_in. lia. }
  f_equal. clear. induction (ob_forced b); [reflexivity|]. cbn [lsum length]. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma rows_dmin_sound : Forall (oholds b) (rows_dmin prm).
Proof.
  unfold rows_dmin. constructor; [|constructor; [|constructor]].
  - apply oholds_ge. rewrite oeval_catg.
    rewrite (gsum_ext _ (fun k => gsum (fun m => cntD k m) Ls)) by (intros k Hk; apply oeval_cat_vD; apply ks_in; exact Hk).
    rewrite sum_usedD. pose proof (D2). lia.
  - apply oholds_le. destruct forced_facts as (NDf & LF & FF).
    transitivity (gsum (fun m => vVF b m) Ls).
    { apply Z.eq_le_incl. generalize Ls. intros LS. induction LS as [|m LS IH]; [reflexivity|]. cbn [map oeval gsum]. cbn [oval]. rewrite IH. lia. }
    unfold vVF, countZ.
    transitivity (lsum (fun d => if true then 1 else 0) (ob_forced b)).
    + rewrite <- (pick_len (ob_forced b) (fun _ => true) (fun d => lenD d) (fun _ => 1)).
      * apply Z.eq_le_incl. apply gsum_ext. intros. apply lsum_ext. intros. reflexivity.
      * intros d Id _. destruct (FF d Id). apply usedD_len_in; [apply zrange_in; lia|]. unfold usedDb. rewrite (proj2 (forcedD_spec d) Id). apply Bool.orb_true_r.
    + transitivity (Z.of_nat (length (ob_forced b))); [|lia]. apply Z.eq_le_incl.
      change (lsum (fun _ => 1) (ob_forced b) = Z.of_nat (length (ob_forced b))). clear.
      induction (ob_forced b) as [|x F IH]; [reflexivity|]. cbn [lsum length]. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma Zdiv_cap f F W : 0 < F -> 0 <= f -> f * F <= W -> f <= W / F.
Proof. intros. apply Z.div_le_lower_bound; lia. Qed.

Lemma rows_cells_sound : Forall (oholds b) (rows_cells prm).
Proof.
  pose proof (ok_N b _ OK) as HN. pose proof (po_lbs prm _ b PRM) as PL.
  unfold rows_cells. apply Forall_app2.
  - apply Forall_cat. intros rs Irs. apply in_map_iff in Irs. destruct Irs as (k & <- & Hk). apply ks_in in Hk.
    apply Forall_cat. intros r Ir. apply in_map_iff in Ir. destruct Ir as (l & <- & Il).
    apply Forall_app2.
    + constructor; [|constructor; [|constructor]].
      * apply oholds_ge. cbn [oeval oval mk]. unfold vF3, vU3, cellL, countZ. rewrite Z.add_0_r, Z.mul_1_l.
        enough (3 * lsum (fun c => if (3 <=? fL b c) && (lenL c =? l) then 1 else 0) (lc_codes (lcl k)) <= lsum (fun c => if (3 <=? fL b c) && (lenL c =? l) then fL b c else 0) (lc_codes (lcl k))) by lia.
        rewrite <- lsum_scale. apply lsum_le. intros c _. destruct (Z.leb_spec 3 (fL b c)); cbn; [|lia]. destruct (lenL c =? l); lia.
      * apply oholds_le. cbn [oeval oval mk]. unfold vF3, vU3, cellL, countZ. rewrite Z.add_0_r, Z.mul_1_l.
        enough (lsum (fun c => if (3 <=? fL b c) && (lenL c =? l) then fL b c else 0) (lc_codes (lcl k)) <= capL prm l * lsum (fun c => if (3 <=? fL b c) && (lenL c =? l) then 1 else 0) (lc_codes (lcl k))) by lia.
        rewrite <- lsum_scale. apply lsum_le. intros c Ic. destruct (Z.leb_spec 3 (fL b c)); cbn; [|lia].
        destruct (Z.eqb_spec (lenL c) l); [|lia]. rewrite Z.mul_1_r. unfold capL. rewrite PL.
        destruct (classL_SL k c Hk Ic) as (_ & _ & Rc & _).
        pose proof (fibL c Rc ltac:(lia)) as F. rewrite WL_eq, e in F.
        apply Zdiv_cap; [|lia|lia]. pose proof (fib_mono 1 (l + 1)). pose proof (lens_in l). rewrite fib_1 in H0. apply H1 in Il. lia.
    + destruct (Z.ltb_spec (capL prm l) 2); [|constructor]. constructor; [|constructor].
      apply oholds_eq. cbn [oeval oval mk]. unfold vU2, cellL, countZ. rewrite Z.add_0_r, Z.mul_1_l.
      etransitivity; [apply (lsum_ext _ (fun _ => 0))|apply lsum_zero]. intros c Ic.
      destruct (Z.eqb_spec (fL b c) 2); cbn; [|reflexivity]. destruct (Z.eqb_spec (lenL c) l); [exfalso|reflexivity].
      destruct (classL_SL k c Hk Ic) as (_ & _ & Rc & _).
      pose proof (fibL c Rc ltac:(lia)) as F. rewrite WL_eq, e, e0 in F.
      unfold capL in H. rewrite PL in H.
      pose proof (fib_mono 1 (l + 1)). pose proof (lens_in l). rewrite fib_1 in H0. apply H1 in Il.
      assert (2 <= lbs / fib (l + 1)) by (apply Z.div_le_lower_bound; lia). lia.
  - apply Forall_cat. intros rs Irs. apply in_map_iff in Irs. destruct Irs as (k & <- & Hk). apply ks_in in Hk.
    apply Forall_cat. intros r Ir. apply in_map_iff in Ir. destruct Ir as (m & <- & Im).
    assert (WDle : WD b <= lbs + 1).
    { unfold WD. destruct forced_facts as (_ & LF & _). unfold vP.
      pose proof (scount_le_len (fun s => match s with OLit _ => false | OPair _ _ => true end) syms). unfold NSYM in *. lia. }
    apply Forall_app2.
    + constructor; [|constructor; [|constructor]].
      * apply oholds_ge. cbn [oeval oval mk]. unfold vG3, vV3, cellD, countZ. rewrite Z.add_0_r, Z.mul_1_l.
        enough (3 * lsum (fun d => if (3 <=? gD b d) && (lenD d =? m) then 1 else 0) (dc_codes (dcl k)) <= lsum (fun d => if (3 <=? gD b d) && (lenD d =? m) then gD b d else 0) (dc_codes (dcl k))) by lia.
        rewrite <- lsum_scale. apply lsum_le. intros d _. destruct (Z.leb_spec 3 (gD b d)); cbn; [|lia]. destruct (lenD d =? m); lia.
      * apply oholds_le. cbn [oeval oval mk]. unfold vG3, vV3, cellD, countZ. rewrite Z.add_0_r, Z.mul_1_l.
        enough (lsum (fun d => if (3 <=? gD b d) && (lenD d =? m) then gD b d else 0) (dc_codes (dcl k)) <= capD prm m * lsum (fun d => if (3 <=? gD b d) && (lenD d =? m) then 1 else 0) (dc_codes (dcl k))) by lia.
        rewrite <- lsum_scale. apply lsum_le. intros d Id. destruct (Z.leb_spec 3 (gD b d)); cbn; [|lia].
        destruct (Z.eqb_spec (lenD d) m); [|lia]. rewrite Z.mul_1_r. unfold capD. rewrite PL.
        destruct (classD_xd k d Hk Id) as (_ & Rd & _).
        assert (U : usedDb b d = true) by (unfold usedDb; destruct (Z.ltb_spec 0 (gD b d)); [reflexivity|lia]).
        pose proof (fibD d Rd U) as F. rewrite e in F. rewrite Z.max_l in F by lia.
        apply Zdiv_cap; [|lia|lia]. pose proof (fib_mono 1 (m + 1)). pose proof (lens_in m). rewrite fib_1 in H0. apply H1 in Im. lia.
    + destruct (Z.ltb_spec (capD prm m) 2); [|constructor]. constructor; [|constructor].
      apply oholds_eq. cbn [oeval oval mk]. unfold vV2, cellD, countZ. rewrite Z.add_0_r, Z.mul_1_l.
      etransitivity; [apply (lsum_ext _ (fun _ => 0))|apply lsum_zero]. intros d Id.
      destruct (Z.eqb_spec (gD b d) 2); cbn; [|reflexivity]. destruct (Z.eqb_spec (lenD d) m); [exfalso|reflexivity].
      destruct (classD_xd k d Hk Id) as (_ & Rd & _).
      assert (U : usedDb b d = true) by (unfold usedDb; destruct (Z.ltb_spec 0 (gD b d)); [reflexivity|lia]).
      pose proof (fibD d Rd U) as F. rewrite e, e0 in F. rewrite Z.max_l in F by lia.
      unfold capD in H. rewrite PL in H.
      pose proof (fib_mono 1 (m + 1)). pose proof (lens_in m). rewrite fib_1 in H0. apply H1 in Im.
      assert (2 <= (lbs + 1) / fib (m + 1)) by (apply Z.div_le_lower_bound; lia). lia.
Qed.

Lemma rows_kraft_sound : Forall (oholds b) (rows_kraft prm).
Proof.
  unfold rows_kraft. constructor; [|constructor; [|constructor]].
  - apply oholds_eq. rewrite oeval_catg.
    rewrite (gsum_ext _ (fun k => lsum (fun c => if usedLb b c then 2 ^ (15 - lenL c) else 0) (lc_codes (lcl k)))).
    2:{ intros k Hk. apply ks_in in Hk. rewrite oeval_catg.
        rewrite (gsum_ext _ (fun l => lsum (fun c => if usedLb b c && (lenL c =? l) then 2 ^ (15 - lenL c) else 0) (lc_codes (lcl k)))).
        - apply sum_wgtL. exact Hk.
        - intros l Il. rewrite oeval_scale, oeval_uL. unfold cntL, countZ. rewrite <- lsum_scale. apply lsum_ext.
          intros c _. destruct (usedLb b c); cbn; [|lia]. destruct (Z.eqb_spec (lenL c) l); [subst; lia|lia]. }
    rewrite gsum_classesL. apply (kraftL).
  - apply oholds_eq. rewrite oeval_catg.
    rewrite (gsum_ext _ (fun k => lsum (fun d => if usedDb b d then 2 ^ (15 - lenD d) else 0) (dc_codes (dcl k)))).
    2:{ intros k Hk. apply ks_in in Hk. rewrite oeval_catg.
        rewrite (gsum_ext _ (fun m => lsum (fun d => if usedDb b d && (lenD d =? m) then 2 ^ (15 - lenD d) else 0) (dc_codes (dcl k)))).
        - apply sum_wgtD. exact Hk.
        - intros m Im. rewrite oeval_scale, (oeval_vD k m Hk). unfold cntD, countZ. rewrite <- lsum_scale. apply lsum_ext.
          intros d _. destruct (usedDb b d); cbn; [|lia]. destruct (Z.eqb_spec (lenD d) m); [subst; lia|lia]. }
    rewrite gsum_classesD. apply (kraftD).
Qed.

Lemma gsum_FL_sel (sel : nat -> bool) (w : nat -> Z -> Z) :
  gsum (fun k => if sel k then gsum (fun l => oeval b (scale (w k l) (FL k l))) Ls else 0) (ks nLC)
  = gsum (fun k => if sel k then lsum (fun c => w k (lenL c) * fL b c) (lc_codes (lcl k)) else 0) (ks nLC).
Proof.
  apply gsum_ext. intros k Hk. apply ks_in in Hk. destruct (sel k); [|reflexivity].
  rewrite (gsum_ext _ (fun l => lsum (fun c => if usedLb b c && (lenL c =? l) then w k (lenL c) * fL b c else 0) (lc_codes (lcl k)))).
  2:{ intros l _. rewrite oeval_scale, oeval_FL. unfold wgtL. rewrite <- lsum_scale. apply lsum_ext. intros c _.
      destruct (usedLb b c); cbn; [|lia]. destruct (Z.eqb_spec (lenL c) l); [subst; lia|lia]. }
  rewrite (sum_wgtL k (fun c => w k (lenL c) * fL b c) Hk). apply lsum_ext. intros c _.
  unfold usedLb. pose proof (fL_nonneg c). destruct (Z.ltb_spec 0 (fL b c)); [reflexivity|]. replace (fL b c) with 0 by lia. lia.
Qed.
Lemma gsum_GD_w (w : nat -> Z -> Z) :
  gsum (fun k => gsum (fun m => oeval b (scale (w k m) (GD k m))) Ls) (ks nDC)
  = gsum (fun k => lsum (fun d => w k (lenD d) * gD b d) (dc_codes (dcl k))) (ks nDC).
Proof.
  apply gsum_ext. intros k Hk. apply ks_in in Hk.
  rewrite (gsum_ext _ (fun m => lsum (fun d => if usedDb b d && (lenD d =? m) then w k (lenD d) * gD b d else 0) (dc_codes (dcl k)))).
  2:{ intros m _. rewrite oeval_scale, oeval_GD. unfold wgtD. rewrite <- lsum_scale. apply lsum_ext. intros d Id.
      rewrite (wgtD_used k m d Id Hk). destruct (usedDb b d); cbn; [|lia]. destruct (Z.eqb_spec (lenD d) m); [subst; lia|lia]. }
  rewrite (sum_wgtD k (fun d => w k (lenD d) * gD b d) Hk). apply lsum_ext. intros d Id.
  destruct (classD_xd k d Hk Id) as (_ & Rd & _). pose proof (usedD_gD d Rd).
  destruct (usedDb b d); [reflexivity|]. replace (gD b d) with 0 by lia. lia.
Qed.

Lemma cat_FL_as_scale (sel : nat -> bool) :
  oeval b (cat (map (fun k => if sel k then cat (map (FL k) Ls) else []) (ks nLC)))
  = gsum (fun k => if sel k then lsum (fun c => 1 * fL b c) (lc_codes (lcl k)) else 0) (ks nLC).
Proof.
  rewrite oeval_catg. rewrite <- (gsum_FL_sel sel (fun _ _ => 1)). apply gsum_ext. intros k _.
  destruct (sel k); [|reflexivity]. rewrite oeval_catg. apply gsum_ext. intros l _. rewrite oeval_scale. lia.
Qed.

Lemma rows_defs_sound : Forall (oholds b) (rows_defs prm).
Proof.
  unfold rows_defs.
  assert (HP : oeval b (cat (map (fun k => if is_len k then cat (map (FL k) Ls) else []) (ks nLC))) = vP b).
  { rewrite cat_FL_as_scale.
    rewrite (gsum_classesLen (fun c => 1 * fL b c)). rewrite lsum_fL_w. rewrite (existsb_zrange 256).
    replace ((257 <=? 256) && (256 <? 257 + Z.of_nat 29)) with false by reflexivity.
    rewrite vP_eq, Z.add_0_r. apply ssum_ext. intros s I. rewrite existsb_zrange.
    destruct (keyL_range s I) as [(R & c & ->)|(R & lc & dc & -> & Rd)]; cbn [keyL] in *;
      [replace ((257 <=? c) && (c <? 257 + Z.of_nat 29)) with false; [reflexivity|symmetry; apply Bool.andb_false_iff; left; apply Z.leb_gt; lia]
      |replace ((257 <=? lc) && (lc <? 257 + Z.of_nat 29)) with true; [reflexivity|symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia]]. }
  assert (HL : oeval b (cat (map (fun k => if is_lit k then cat (map (FL k) Ls) else []) (ks nLC))) = vNLIT b).
  { rewrite cat_FL_as_scale. rewrite (gsum_classesLit (fun c => 1 * fL b c)). rewrite lsum_fL_w. rewrite (existsb_zrange 256).
    replace ((0 <=? 256) && (256 <? 0 + Z.of_nat 256)) with false by reflexivity.
    rewrite vNLIT_eq, Z.add_0_r. apply ssum_ext. intros s I. rewrite existsb_zrange.
    destruct (keyL_range s I) as [(R & c & ->)|(R & lc & dc & -> & Rd)]; cbn [keyL] in *;
      [replace ((0 <=? c) && (c <? 0 + Z.of_nat 256)) with true; [reflexivity|symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia]
      |replace ((0 <=? lc) && (lc <? 0 + Z.of_nat 256)) with false; [reflexivity|symmetry; apply Bool.andb_false_iff; right; apply Z.ltb_ge; lia]]. }
  constructor. { apply oholds_eq. rewrite oeval_app, HP. cbn [oeval oval]. lia. }
  constructor. { apply oholds_eq. rewrite oeval_app, HL. cbn [oeval oval]. lia. }
  constructor. { apply oholds_eq. cbn [oeval oval]. rewrite vP_eq, vNLIT_eq. unfold NSYM.
                 enough (ssum (fun s => match s with OPair _ _ => 1 | _ => 0 end) syms + ssum (fun s => match s with OLit _ => 1 | _ => 0 end) syms = Z.of_nat (length syms)) by lia.
                 rewrite <- ssum_add. clear. induction (ob_syms b) as [|x r IH]; [reflexivity|]. cbn [ssum length]. rewrite Nat2Z.inj_succ, <- IH. destruct x; lia. }
  constructor. { apply oholds_eq. rewrite oeval_app. cbn [oeval oval].
                 rewrite oeval_catg. rewrite (gsum_ext _ (fun k => gsum (fun m => oeval b (scale 1 (GD k m))) Ls)).
                 2:{ intros k _. rewrite oeval_catg. apply gsum_ext. intros. rewrite oeval_scale. lia. }
                 rewrite (gsum_GD_w (fun _ _ => 1)). rewrite (gsum_classesD (fun d => 1 * gD b d)). rewrite lsum_gD_w, vP_eq.
                 enough (ssum (fun s => match s with OLit _ => 0 | OPair _ _ => 1 end) syms = ssum (fun s => match s with OLit _ => 0 | OPair _ _ => 1 end) syms) by lia. reflexivity. }
  constructor. { apply oholds_le. cbn [oeval oval]. pose proof (ok_N b _ OK). rewrite (po_lbs prm _ b PRM). lia. }
  constructor. { apply oholds_eq. rewrite oeval_app. cbn [oeval oval]. rewrite oeval_catg.
                 rewrite (gsum_ext _ (fun k => countZ (usedLb b) (lc_codes (lcl k)))) by (intros k Hk; apply ks_in in Hk; rewrite oeval_cat_uL; apply sum_cntL; exact Hk).
                 unfold countZ. rewrite gsum_classesL. unfold vU, countZ, usedLb. lia. }
  constructor. { apply oholds_eq. rewrite oeval_app. cbn [oeval oval]. rewrite oeval_catg.
                 rewrite (gsum_ext _ (fun k => if is_lit k then lsum (fun c => if usedLb b c then 1 else 0) (lc_codes (lcl k)) else 0)).
                 2:{ intros k Hk. apply ks_in in Hk. destruct (is_lit k); [|reflexivity]. rewrite oeval_cat_uL. apply sum_cntL. exact Hk. }
                 rewrite gsum_classesLit. unfold vNLITC, countZ, usedLb. lia. }
  constructor. { apply oholds_eq. rewrite oeval_app. cbn [oeval oval]. rewrite oeval_catg.
                 rewrite (gsum_ext _ (fun k => if is_len k then lsum (fun c => if usedLb b c then 1 else 0) (lc_codes (lcl k)) else 0)).
                 2:{ intros k Hk. apply ks_in in Hk. destruct (is_len k); [|reflexivity]. rewrite oeval_cat_uL. apply sum_cntL. exact Hk. }
                 rewrite gsum_classesLen. unfold vNLENC, countZ, usedLb. lia. }
  constructor. { apply oholds_eq. rewrite oeval_app. cbn [oeval oval]. rewrite oeval_catg.
                 rewrite (gsum_ext _ (fun k => gsum (fun m => cntD k m) Ls)) by (intros k Hk; apply oeval_cat_vD; apply ks_in; exact Hk).
                 rewrite sum_usedD. lia. }
  constructor; [|constructor].

  apply oholds_eq. rewrite !oeval_app. cbn [oeval oval].
  rewrite oeval_catg. rewrite (gsum_ext _ (fun k => if true then gsum (fun l => oeval b (scale (lc_SL (lcl k) - l) (FL k l))) Ls else 0)) by (intros; rewrite oeval_catg; reflexivity).
  rewrite (gsum_FL_sel (fun _ => true) (fun k l => lc_SL (lcl k) - l)).
  rewrite (gsum_ext _ (fun k => lsum (fun c => (sl_of_code c - lenL c) * fL b c) (lc_codes (lcl k)))).
  2:{ intros k Hk. apply ks_in in Hk. cbv iota beta. apply lsum_ext. intros c Ic. destruct (classL_SL k c Hk Ic) as (-> & _). reflexivity. }
  rewrite (gsum_classesL (fun c => (sl_of_code c - lenL c) * fL b c)). rewrite (lsum_fL_w (fun c => sl_of_code c - lenL c)).
  rewrite oeval_catg. rewrite (gsum_ext _ (fun k => gsum (fun m => oeval b (scale (5 - m) (GD k m))) Ls)) by (intros; rewrite oeval_catg; reflexivity).
  rewrite (gsum_GD_w (fun _ m => 5 - m)). rewrite (gsum_classesD (fun d => (5 - lenD d) * gD b d)). rewrite (lsum_gD_w (fun d => 5 - lenD d)).
  rewrite (existsb_zrange 256).
  replace (if (0 <=? 256) && (256 <? 0 + Z.of_nat 286) then sl_of_code 256 - lenL 256 else 0) with (7 - lenL 256) by reflexivity.
  unfold vSV. rewrite Z.add_0_r.
  enough (ssum (fun s => scostS s - dcostS b s) syms =
          ssum (fun s => if existsb (Z.eqb (keyL s)) (zrange 0 286) then sl_of_code (keyL s) - lenL (keyL s) else 0) syms
          + ssum (fun s => match s with OLit _ => 0 | OPair _ dc => 5 - lenD dc end) syms) by lia.
  rewrite <- ssum_add. apply ssum_ext. intros s I. rewrite existsb_zrange.
  destruct (keyL_range s I) as [(R & c & ->)|(R & lc & dc & -> & Rd)]; cbn [keyL scostS dcostS] in *;
    [replace ((0 <=? c) && (c <? 0 + Z.of_nat 286)) with true; [lia|symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia]
    |replace ((0 <=? lc) && (lc <? 0 + Z.of_nat 286)) with true; [lia|symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia]].
Qed.

Lemma oeval_U1row l : oeval b (map (fun k => (OU1 k l, 1)) (ks nLC)) = countZ (fun c => (fL b c =? 1) && (lenL c =? l)) (zrange 0 286).
Proof.
  transitivity (gsum (fun k => countZ (fun c => (fL b c =? 1) && (lenL c =? l)) (lc_codes (lcl k))) (ks nLC)).
  - generalize (ks nLC). intros K. induction K as [|k K IH]; [reflexivity|]. cbn [map oeval gsum oval]. rewrite IH. unfold vU1, cellL. lia.
  - unfold countZ. apply gsum_classesL.
Qed.

Lemma rows_case_sound : Forall (oholds b) (rows_case prm).
Proof.
  unfold rows_case. rewrite (po_d1 prm _ b PRM), (po_n1 prm _ b PRM).
  destruct d1_of_attained as (s0 & Is0 & Fs0 & Ls0). pose proof Is0 as Rs0. apply zrange_in in Rs0.
  apply Forall_app2.
  - apply Forall_cat. intros rs Irs. apply in_map_iff in Irs. destruct Irs as (l & <- & Il).
    destruct (Z.ltb_spec l (d1_of b)) as [LT|GE].
    + constructor; [|constructor]. apply oholds_eq. rewrite oeval_U1row. unfold countZ.
      etransitivity; [apply (lsum_ext _ (fun _ => 0))|apply lsum_zero]. intros c Ic.
      destruct (Z.eqb_spec (fL b c) 1); cbn; [|reflexivity]. destruct (Z.eqb_spec (lenL c) l); [|reflexivity].
      pose proof (d1_of_le c Ic e). lia.
    + destruct (Z.eqb_spec l (d1_of b)) as [EQ|NE].
      * constructor; [|constructor]. apply oholds_ge. rewrite oeval_U1row. unfold countZ.
        pose proof (lsum_ge_member (fun c => if (fL b c =? 1) && (lenL c =? l) then 1 else 0) (zrange 0 286) s0
                      ltac:(intros y _; cbn beta; destruct ((fL b y =? 1) && (lenL y =? l)); lia) Is0). cbn beta in H.
        rewrite Fs0, Ls0, <- EQ, !Z.eqb_refl in H. change (if true && true then 1 else 0) with 1 in H. lia.
      * destruct (Z.eqb_spec l (d1_of b + 1)) as [EQ1|NE1].
        -- apply Forall_cat. intros rs Irs. apply in_map_iff in Irs. destruct Irs as (k & <- & Hk). apply ks_in in Hk.
           constructor; [|constructor; [|constructor]]; apply oholds_eq; cbn [oeval oval]; unfold vU2, vU3, cellL, countZ; rewrite Z.add_0_r, Z.mul_1_l;
             (etransitivity; [apply (lsum_ext _ (fun _ => 0))|apply lsum_zero]); intros c Ic;
             destruct (classL_SL k c Hk Ic) as (_ & _ & Rc & _);
             [destruct (Z.eqb_spec (fL b c) 2) | destruct (Z.leb_spec 3 (fL b c))]; cbn; try reflexivity;
             destruct (Z.eqb_spec (lenL c) l); try reflexivity; exfalso;
             pose proof (monoL s0 c ltac:(lia) Rc ltac:(lia) ltac:(lia)); lia.
        --
           apply Forall_cat. intros rs Irs. apply in_map_iff in Irs. destruct Irs as (k & <- & Hk). apply ks_in in Hk.
           assert (NONE : forall c, In c (lc_codes (lcl k)) -> 0 < fL b c -> lenL c <> l).
           { intros c Ic U. destruct (classL_SL k c Hk Ic) as (_ & _ & Rc & _).
             pose proof (spreadL s0 c ltac:(lia) Rc Fs0 U). lia. }
           constructor; [|constructor; [|constructor; [|constructor]]]; apply oholds_eq; cbn [oeval oval]; unfold vU1, vU2, vU3, cellL, countZ; rewrite Z.add_0_r, Z.mul_1_l;
             (etransitivity; [apply (lsum_ext _ (fun _ => 0))|apply lsum_zero]); intros c Ic;
             [destruct (Z.eqb_spec (fL b c) 1) | destruct (Z.eqb_spec (fL b c) 2) | destruct (Z.leb_spec 3 (fL b c))]; cbn; try reflexivity;
             destruct (Z.eqb_spec (lenL c) l); try reflexivity; exfalso; apply (NONE c Ic); lia.
  - constructor; [|constructor]. apply oholds_eq. rewrite oeval_catg.
    rewrite (gsum_ext _ (fun k => cntL k 1)) by (intros; apply oeval_uL).
    unfold n1_of, cntL, countZ. apply gsum_classesL.
Qed.

Lemma ssum_swap_g {A} (F : A -> osym -> Z) (L : list A) (l : list osym) :
  gsum (fun a => ssum (fun s => F a s) l) L = ssum (fun s => gsum (fun a => F a s) L) l.
Proof.
  induction L as [|a r IH]; cbn.
  - induction l; cbn; [reflexivity|lia].
  - rewrite IH, <- ssum_add. reflexivity.
Qed.
Lemma ssum_nonneg f l : (forall s, In s l -> 0 <= f s) -> 0 <= ssum f l.
Proof. induction l; cbn; intros; [lia|]. pose proof (H a (or_introl eq_refl)). specialize (IHl ltac:(intros; apply H; auto)). lia. Qed.
Lemma gsum_ge_member {A} (f : A -> Z) (L : list A) (x : A) : (forall y, In y L -> 0 <= f y) -> In x L -> f x <= gsum f L.
Proof.
  induction L as [|y r IH]; cbn; intros P I; [destruct I|]. destruct I as [->|I].
  - pose proof (gsum_nonneg f r ltac:(intros; apply P; auto)). lia.
  - pose proof (P y (or_introl eq_refl)). specialize (IH ltac:(intros; apply P; auto) I). lia.
Qed.

Lemma oeval_PIsum (g : Z -> ovar) (h : Z -> osym -> bool) (S : list Z) :
  (forall c, oval b (g c) = scount (h c) syms) ->
  oeval b (map (fun c => (g c, 1)) S) = ssum (fun s => gsum (fun c => if h c s then 1 else 0) S) syms.
Proof.
  intros E. rewrite <- ssum_swap_g. induction S as [|c r IH]; [reflexivity|]. cbn [map oeval gsum]. rewrite IH, E. unfold scount. lia.
Qed.

Lemma pairA_count a : 1 <= a ->
  gsum (fun k => if is_len k then lsum (fun c => (if lenL c + lc_xl (lcl k) =? a then 1 else 0) * fL b c) (lc_codes (lcl k)) else 0) (ks nLC)
  = scount (fun s => pairA b s =? a) syms.
Proof.
  intros Ha.
  rewrite (gsum_ext _ (fun k => if is_len k then lsum (fun c => (if lenL c + xl_of_lcode c =? a then 1 else 0) * fL b c) (lc_codes (lcl k)) else 0)).
  2:{ intros k Hk. apply ks_in in Hk. destruct (is_len k) eqn:L; [|reflexivity]. apply lsum_ext. intros c Ic.
      destruct (classL_SL k c Hk Ic) as (_ & X & _). rewrite (X L). reflexivity. }
  rewrite (gsum_classesLen (fun c => (if lenL c + xl_of_lcode c =? a then 1 else 0) * fL b c)).
  rewrite (lsum_fL_w (fun c => if lenL c + xl_of_lcode c =? a then 1 else 0)). rewrite (existsb_zrange 256).
  replace ((257 <=? 256) && (256 <? 257 + Z.of_nat 29)) with false by reflexivity. rewrite Z.add_0_r.
  unfold scount. apply ssum_ext. intros s I. rewrite existsb_zrange.
  destruct (keyL_range s I) as [(R & c & ->)|(R & lc & dc & -> & Rd)]; cbn [keyL pairA] in *.
  - replace ((257 <=? c) && (c <? 257 + Z.of_nat 29)) with false by (symmetry; apply Bool.andb_false_iff; left; apply Z.leb_gt; lia).
    destruct (Z.eqb_spec (-1) a); [lia|reflexivity].
  - replace ((257 <=? lc) && (lc <? 257 + Z.of_nat 29)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia). reflexivity.
Qed.

Lemma pairB_count c : 0 <= c ->
  gsum (fun k => lsum (fun d => (if lenD d + dc_xd (dcl k) =? c then 1 else 0) * gD b d) (dc_codes (dcl k))) (ks nDC)
  = scount (fun s => pairB b s =? c) syms.
Proof.
  intros Hc.
  rewrite (gsum_ext _ (fun k => lsum (fun d => (if lenD d + xd_of_dcode d =? c then 1 else 0) * gD b d) (dc_codes (dcl k)))).
  2:{ intros k Hk. apply ks_in in Hk. apply lsum_ext. intros d Id. destruct (classD_xd k d Hk Id) as (-> & _). reflexivity. }
  rewrite (gsum_classesD (fun d => (if lenD d + xd_of_dcode d =? c then 1 else 0) * gD b d)).
  rewrite (lsum_gD_w (fun d => if lenD d + xd_of_dcode d =? c then 1 else 0)).
  unfold scount. apply ssum_ext. intros s I. destruct (keyL_range s I) as [(R & c' & ->)|(R & lc & dc & -> & Rd)]; cbn [pairB].
  - destruct (Z.eqb_spec (-1) c); [lia|reflexivity].
  - reflexivity.
Qed.

Lemma gsum_catmap {A B} (f : B -> Z) (g : A -> list B) (L : list A) : gsum f (cat (map g L)) = gsum (fun a => gsum f (g a)) L.
Proof. unfold cat. induction L; cbn; [reflexivity|]. rewrite gsum_app, IHL. reflexivity. Qed.

Lemma ssum_ge_member f l x : (forall s, In s l -> 0 <= f s) -> In x l -> f x <= ssum f l.
Proof.
  induction l as [|y r IH]; cbn; intros P I; [destruct I|]. destruct I as [->|I].
  - pose proof (ssum_nonneg f r ltac:(intros; apply P; auto)). lia.
  - pose proof (P y (or_introl eq_refl)). specialize (IH ltac:(intros; apply P; auto) I). lia.
Qed.
Lemma in_syms_fL s : In s syms -> 1 <= fL b (keyL s).
Proof.
  intros I. rewrite fL_eq. pose proof (ssum_ge_member (fun s' => if keyL s' =? keyL s then 1 else 0) syms s ltac:(intros s0 _; cbv beta; destruct (keyL s0 =? keyL s); lia) I) as X.
  cbv beta in X. rewrite Z.eqb_refl in X. unfold scount. destruct (keyL s =? 256); lia.
Qed.
Lemma in_syms_gD lc dc : In (OPair lc dc) syms -> 1 <= gD b dc.
Proof.
  intros I. pose proof (sym_ok_in _ I) as SO. cbn in SO. rewrite gD_eq by lia.
  pose proof (ssum_ge_member (fun s' => if keyD s' =? dc then 1 else 0) syms (OPair lc dc) ltac:(intros s0 _; cbv beta; destruct (keyD s0 =? dc); lia) I) as X.
  cbv beta in X. cbn [keyD] in X. rewrite Z.eqb_refl in X. unfold scount. lia.
Qed.
Lemma ssum_scale c f l : ssum (fun s => c * f s) l = c * ssum f l.
Proof. induction l; cbn; [lia|]. rewrite IHl. lia. Qed.
Lemma oeval_PI_pairs (h : Z * Z -> Z) (L : list (Z * Z)) :
  oeval b (map (fun ac => (OPI (fst ac) (snd ac), h ac)) L)
  = ssum (fun s => gsum (fun ac => if (pairA b s =? fst ac) && (pairB b s =? snd ac) then h ac else 0) L) syms.
Proof.
  rewrite <- ssum_swap_g. induction L as [|ac r IH]; [reflexivity|]. cbn [map oeval gsum oval]. rewrite IH. f_equal.
  unfold vPI, scount. rewrite <- ssum_scale. apply ssum_ext. intros s _. destruct (_ && _); lia.
Qed.
Lemma pairs_sum (f : Z * Z -> Z) : gsum f (pairsAB prm) = gsum (fun a => gsum (fun c => f (a, c)) (filter (fun c => 24 <? a + c) (Bs prm))) (As prm).
Proof. unfold pairsAB. rewrite gsum_catmap. apply gsum_ext. intros a _. rewrite gsum_map. reflexivity. Qed.

Lemma rows_ex_sound : Forall (oholds b) (rows_ex prm).
Proof.
  unfold rows_ex. apply Forall_app2; [|apply Forall_app2].
  - apply Forall_map_iff. intros a Ia. unfold As in Ia. apply zrange_in in Ia. apply oholds_le. rewrite oeval_app.
    rewrite (oeval_PIsum (fun c => OPI a c) (fun c s => (pairA b s =? a) && (pairB b s =? c))) by (intros; reflexivity).
    rewrite oeval_catg.
    rewrite (gsum_ext _ (fun k => if is_len k then gsum (fun l => oeval b (scale (if l + lc_xl (lcl k) =? a then -1 else 0) (FL k l))) Ls else 0)).
    2:{ intros k _. destruct (is_len k); cbn [andb].
        - rewrite oeval_catg. apply gsum_ext. intros l _. destruct (l + lc_xl (lcl k) =? a); [reflexivity|]. rewrite oeval_scale. cbn. lia.
        - rewrite oeval_catg. rewrite (gsum_ext _ (fun _ => 0)) by reflexivity. apply gsum_const0. }
    rewrite (gsum_FL_sel is_len (fun k l => if l + lc_xl (lcl k) =? a then -1 else 0)).
    rewrite (gsum_ext _ (fun k => -1 * (if is_len k then lsum (fun c => (if lenL c + lc_xl (lcl k) =? a then 1 else 0) * fL b c) (lc_codes (lcl k)) else 0))).
    2:{ intros k _. destruct (is_len k); [|lia]. rewrite <- lsum_scale. apply lsum_ext. intros. destruct (_ =? a); lia. }
    rewrite gsum_scale, (pairA_count a) by lia.
    enough (ssum (fun s => gsum (fun c => if (pairA b s =? a) && (pairB b s =? c) then 1 else 0) (filter (fun c => 24 <? a + c) (Bs prm))) syms
            <= scount (fun s => pairA b s =? a) syms) by lia.
    unfold scount. apply ssum_le. intros s I. destruct (Z.eqb_spec (pairA b s) a); cbn.
    +
      transitivity (gsum (fun c => if c =? pairB b s then 1 else 0) (filter (fun c => 24 <? a + c) (Bs prm))).
      * apply Z.eq_le_incl. apply gsum_ext. intros. rewrite Z.eqb_sym. reflexivity.
      * destruct (in_dec Z.eq_dec (pairB b s) (filter (fun c => 24 <? a + c) (Bs prm))) as [IN|NI].
        -- rewrite (gsum_pick (fun _ => 1)); [lia|apply NoDup_filter; unfold Bs; apply zrange_nodup|exact IN].
        -- rewrite (gsum_miss (fun _ => 1)) by exact NI. lia.
    + rewrite ?(gsum_ext _ (fun _ => 0)) by reflexivity. rewrite ?gsum_const0. apply gsum_nonneg || lia. all: try (intros; lia).
  - apply Forall_map_iff. intros c Ic. unfold Bs in Ic. apply zrange_in in Ic. apply oholds_le. rewrite oeval_app.
    rewrite (oeval_PIsum (fun a => OPI a c) (fun a s => (pairA b s =? a) && (pairB b s =? c))) by (intros; reflexivity).
    rewrite oeval_catg.
    rewrite (gsum_ext _ (fun k => gsum (fun m => oeval b (scale (if m + dc_xd (dcl k) =? c then -1 else 0) (GD k m))) Ls)).
    2:{ intros k _. rewrite oeval_catg. apply gsum_ext. intros m _. destruct (m + dc_xd (dcl k) =? c); [reflexivity|]. rewrite oeval_scale. cbn [oeval]. lia. }
    rewrite (gsum_GD_w (fun k m => if m + dc_xd (dcl k) =? c then -1 else 0)).
    rewrite (gsum_ext _ (fun k => -1 * lsum (fun d => (if lenD d + dc_xd (dcl k) =? c then 1 else 0) * gD b d) (dc_codes (dcl k)))).
    2:{ intros k _. rewrite <- lsum_scale. apply lsum_ext. intros. destruct (_ =? c); lia. }
    rewrite gsum_scale, (pairB_count c) by lia.
    enough (ssum (fun s => gsum (fun a => if (pairA b s =? a) && (pairB b s =? c) then 1 else 0) (filter (fun a => 24 <? a + c) (As prm))) syms
            <= scount (fun s => pairB b s =? c) syms) by lia.
    unfold scount. apply ssum_le. intros s I. destruct (Z.eqb_spec (pairB b s) c); cbn.
    + transitivity (gsum (fun a => if a =? pairA b s then 1 else 0) (filter (fun a => 24 <? a + c) (As prm))).
      * apply Z.eq_le_incl. apply gsum_ext. intros. rewrite Z.eqb_sym, Bool.andb_true_r. reflexivity.
      * destruct (in_dec Z.eq_dec (pairA b s) (filter (fun a => 24 <? a + c) (As prm))) as [IN|NI].
        -- rewrite (gsum_pick (fun _ => 1)); [lia|apply NoDup_filter; unfold As; apply zrange_nodup|exact IN].
        -- rewrite (gsum_miss (fun _ => 1)) by exact NI. lia.
    + rewrite (gsum_ext _ (fun _ => 0)) by (intros; rewrite Bool.andb_false_r; reflexivity). rewrite gsum_const0. lia.
  - constructor; [|constructor]. apply oholds_le. cbn [oeval oval]. rewrite Z.mul_1_l.
    rewrite (oeval_PI_pairs (fun ac => - (fst ac + snd ac - 24))).
    enough (vEX b <= ssum (fun s => gsum (fun ac => if (pairA b s =? fst ac) && (pairB b s =? snd ac) then fst ac + snd ac - 24 else 0) (pairsAB prm)) syms).
    { match goal with |- vEX b + ssum ?f syms <= 0 =>
        match type of H with vEX b <= ssum ?g syms =>
          enough (E : ssum f syms = -1 * ssum g syms) by lia end end.
      rewrite <- ssum_scale. apply ssum_ext. intros s _. rewrite <- gsum_scale. apply gsum_ext. intros. destruct (_ && _); lia. }
    unfold vEX. apply ssum_le. intros s I. unfold exS. rewrite pairs_sum.
    pose proof LL_facts as (RL & _ & _ & _).
    destruct (keyL_range s I) as [(R & c & ->)|(R & lc & dc & -> & Rd)]; cbn [dcostS pairA pairB keyL] in *.
    +
      pose proof (in_syms_fL _ I) as U. cbn [keyL] in U. pose proof (lenL_range c ltac:(lia) ltac:(lia)).
      rewrite (gsum_ext _ (fun _ => 0)).
      2:{ intros a Ia. unfold As in Ia. apply zrange_in in Ia. rewrite (gsum_ext _ (fun _ => 0)); [apply gsum_const0|].
          intros x _. cbn [fst snd]. replace (-1 =? a) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
      rewrite gsum_const0. lia.
    +
      pose proof (in_syms_fL _ I) as U. cbn [keyL] in U. pose proof (lenL_range lc ltac:(lia) ltac:(lia)) as RA.
      pose proof (in_syms_gD _ _ I) as UD.
      pose proof (lenD_range dc ltac:(lia) ltac:(unfold usedDb; rewrite (proj2 (Z.ltb_lt 0 (gD b dc))) by lia; reflexivity)) as RB.
      assert (XL : 0 <= xl_of_lcode lc <= 5).
      { unfold xl_of_lcode. clear - R. assert (Hn : (Z.to_nat (lc - 257) < 29)%nat) by lia.
        generalize dependent (Z.to_nat (lc - 257)). intros n Hn.
        do 29 (destruct n as [|n]; [cbn; lia|]). lia. }
      assert (XD : 0 <= xd_of_dcode dc <= 13).
      { unfold xd_of_dcode. clear - Rd. assert (Hn : (Z.to_nat dc < 30)%nat) by lia.
        generalize dependent (Z.to_nat dc). intros n Hn.
        do 30 (destruct n as [|n]; [cbn; lia|]). lia. }
      set (A := lenL lc + xl_of_lcode lc) in *. set (B := lenD dc + xd_of_dcode dc) in *.
      rewrite (gsum_ext _ (fun a => if a =? A then gsum (fun c0 => if c0 =? B then A + c0 - 24 else 0) (filter (fun c0 => 24 <? a + c0) (Bs prm)) else 0)).
      2:{ intros a _. destruct (Z.eqb_spec a A) as [->|NE].
          - apply gsum_ext. intros x _. cbn [fst snd]. rewrite Z.eqb_refl, (Z.eqb_sym B x). cbn [andb]. reflexivity.
          - rewrite (gsum_ext _ (fun _ => 0)); [apply gsum_const0|]. intros x _. cbn [fst snd].
            replace (A =? a) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
      rewrite (gsum_pick (fun a => gsum (fun c0 => if c0 =? B then A + c0 - 24 else 0) (filter (fun c0 => 24 <? a + c0) (Bs prm))) (As prm) A).
      2:{ unfold As. apply zrange_nodup. }
      2:{ unfold As. apply zrange_in. lia. }
      cbv beta. destruct (Z_lt_le_dec 24 (A + B)).
      * rewrite (gsum_pick (fun c0 => A + c0 - 24) _ B); [lia| apply NoDup_filter; unfold Bs; apply zrange_nodup |].
        apply filter_In. split; [unfold Bs; apply zrange_in; lia|]. apply Z.ltb_lt. lia.
      * rewrite (gsum_miss (fun c0 => A + c0 - 24) _ B); [lia|]. intros IN. apply filter_In in IN. destruct IN as [_ X]. apply Z.ltb_lt in X. lia.
Qed.

Lemma vV_used : vV b = countZ (usedDb b) (zrange 0 30).
Proof.
  rewrite <- sum_usedD. rewrite (gsum_ext _ (fun k => countZ (usedDb b) (dc_codes (dcl k)))).
  2:{ intros k Hk. apply ks_in in Hk. apply sum_cntD. exact Hk. }
  unfold countZ. apply (gsum_classesD (fun c => if usedDb b c then 1 else 0)).
Qed.

Lemma rows_bc_sound : Forall (oholds b) (rows_bc prm).
Proof.
  unfold rows_bc. apply Forall_app2.
  - apply Forall_map_iff. intros j Ij. apply zrange_in in Ij. apply oholds_le. cbn [oeval oval]. unfold vBC. rewrite Z.mul_1_l.
    pose proof (ok_sc1 b lbs OK j ltac:(lia)) as S1. pose proof LL_facts as (RL & _).
    destruct (Z.leb_spec j (p_LL prm)).
    + rewrite oeval_app, !oeval_catg.
      rewrite (gsum_ext _ (fun k => -1 * cntL k j) (ks nLC)) by (intros k _; rewrite oeval_scale, oeval_uL; reflexivity).
      rewrite (gsum_ext _ (fun k => -1 * cntD k j) (ks nDC)) by (intros k Hk; apply ks_in in Hk; rewrite oeval_scale, oeval_vD by exact Hk; reflexivity).
      rewrite !gsum_scale. unfold cntL, cntD, countZ in *.
      rewrite (gsum_classesL (fun c => if usedLb b c && (lenL c =? j) then 1 else 0)).
      rewrite (gsum_classesD (fun d => if usedDb b d && (lenD d =? j) then 1 else 0)). lia.
    + cbn [oeval]. enough (countZ (fun c => usedLb b c && (lenL c =? j)) (zrange 0 286) = 0 /\ countZ (fun d => usedDb b d && (lenD d =? j)) (zrange 0 30) = 0) by lia.
      unfold countZ. split; (rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]); intros c Hc; apply zrange_in in Hc.
      * unfold usedLb. destruct (Z.ltb_spec 0 (fL b c)); [|reflexivity]. pose proof (lenL_range c ltac:(lia) ltac:(lia)).
        replace (lenL c =? j) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
      * destruct (usedDb b c) eqn:U; [|reflexivity]. pose proof (lenD_range c ltac:(lia) U).
        replace (lenD c =? j) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - constructor; [|constructor; [|constructor]]; apply oholds_le.
    + rewrite oeval_app. cbn [oeval oval]. unfold vBC.
      replace (oeval b (map (fun j => (OBC j, 1)) (zrange 1 15))) with (zsum BC 1 15).
      2:{ symmetry. rewrite <- (lsum_zrange BC 1 15). generalize (zrange 1 15). intros l. induction l; [reflexivity|]. cbn [map oeval oval lsum]. unfold vBC. rewrite IHl. lia. }
      pose proof (ok_sc2 b lbs OK). lia.
    + cbn [oeval oval]. unfold vBC. pose proof (ok_sc3 b lbs OK). lia.
Qed.

Lemma run_pieces r : 1 <= r -> is1 r + is2 r + isa r + isb r = 1.
Proof.
  intros Hr. unfold is1, is2, isa, isb, rem138.
  destruct (Z.ltb_spec 138 r); [destruct (Z.eqb_spec (r - 138) 1); destruct (Z.eqb_spec (r - 138) 2) | destruct (Z.eqb_spec r 1); destruct (Z.eqb_spec r 2)];
    try lia; cbn [andb];
    repeat match goal with |- context [?a <=? ?c] => destruct (Z.leb_spec a c); cbn [andb] end; lia.
Qed.
Lemma run_lo r : 1 <= r <= 276 -> is1 r + 2 * is2 r + 3 * isa r + 11 * isb r + 138 * nlong r <= r.
Proof.
  intros Hr. unfold is1, is2, isa, isb, nlong, rem138.
  destruct (Z.ltb_spec 138 r); [destruct (Z.eqb_spec (r - 138) 1); destruct (Z.eqb_spec (r - 138) 2) | destruct (Z.eqb_spec r 1); destruct (Z.eqb_spec r 2)];
    try lia; cbn [andb];
    repeat match goal with |- context [?a <=? ?c] => destruct (Z.leb_spec a c); cbn [andb] end; lia.
Qed.
Lemma run_hi r : 1 <= r <= 276 -> r <= is1 r + 2 * is2 r + 10 * isa r + 138 * isb r + 138 * nlong r.
Proof.
  intros Hr. unfold is1, is2, isa, isb, nlong, rem138.
  destruct (Z.ltb_spec 138 r); [destruct (Z.eqb_spec (r - 138) 1); destruct (Z.eqb_spec (r - 138) 2) | destruct (Z.eqb_spec r 1); destruct (Z.eqb_spec r 2)];
    try lia; cbn [andb];
    repeat match goal with |- context [?a <=? ?c] => destruct (Z.leb_spec a c); cbn [andb] end; lia.
Qed.
Lemma nlong_short r : 1 <= r <= 138 -> nlong r = 0.
Proof. intros. unfold nlong. destruct (Z.ltb_spec 138 r); lia. Qed.
Lemma nlong_nonneg r : 0 <= nlong r. Proof. unfold nlong. destruct (_ <? _); lia. Qed.

Lemma zruns_0 L lo : zruns L lo 0 = [].
Proof. reflexivity. Qed.
Lemma length_lsum (l : list Z) : Z.of_nat (length l) = lsum (fun _ => 1) l.
Proof. induction l; [reflexivity|]. cbn [length lsum]. lia. Qed.

Lemma lmaxc_spec : 256 <= lmaxc b < 286 /\ 0 < fL b (lmaxc b) /\ (forall c, 0 <= c < 286 -> 0 < fL b c -> c <= lmaxc b).
Proof.
  unfold lmaxc. set (Fu := filter (fun c => 0 <? fL b c) (zrange 0 286)).
  assert (IN : forall c, In c Fu <-> 0 <= c < 286 /\ 0 < fL b c).
  { intros c. unfold Fu. rewrite filter_In, zrange_in, Z.ltb_lt. simpl. tauto. }
  assert (I256 : In 256 Fu) by (apply IN; rewrite fL_256; lia).
  destruct (lmax_in (fun c => c) Fu ltac:(intros E; rewrite E in I256; exact I256) ltac:(intros x Hx; apply IN in Hx; lia)) as (x & Ix & Ex).
  pose proof (lmax_ge (fun c => c) Fu 256 I256). apply IN in Ix. rewrite <- Ex. cbv beta in *.
  split; [lia|]. split; [tauto|]. intros c Hc U. pose proof (lmax_ge (fun c => c) Fu c ltac:(apply IN; lia)). cbv beta in *. lia.
Qed.
Lemma dmaxc_spec : 0 <= dmaxc b < 30 /\ usedDb b (dmaxc b) = true /\ (forall d, 0 <= d < 30 -> usedDb b d = true -> d <= dmaxc b).
Proof.
  unfold dmaxc. set (Fu := filter (fun d => (0 <? gD b d) || forcedD b d) (zrange 0 30)).
  assert (IN : forall d, In d Fu <-> 0 <= d < 30 /\ usedDb b d = true).
  { intros d. unfold Fu, usedDb. rewrite filter_In, zrange_in. simpl. tauto. }
  assert (NE : Fu <> []).
  { intros E. pose proof D2 as V2. rewrite vV_used in V2. unfold countZ in V2.
    rewrite (lsum_ext _ (fun _ => 0)) in V2; [rewrite lsum_zero in V2; lia|]. intros d Hd.
    destruct (usedDb b d) eqn:U; [|reflexivity]. exfalso. assert (In d Fu) by (apply IN; apply zrange_in in Hd; split; [lia|exact U]). rewrite E in H. exact H. }
  destruct (lmax_in (fun d => d) Fu NE ltac:(intros x Hx; apply IN in Hx; lia)) as (x & Ix & Ex).
  apply IN in Ix. rewrite <- Ex. cbv beta in *. split; [lia|]. split; [tauto|]. intros d Hd U. pose proof (lmax_ge (fun d => d) Fu d ltac:(apply IN; auto)). cbv beta in *. lia.
Qed.

Lemma lenL_nz c : 0 <= c < 286 -> (lenL c =? 0) = negb (usedLb b c).
Proof.
  intros Hc. unfold usedLb. pose proof (fL_nonneg c). destruct (Z.ltb_spec 0 (fL b c)); cbn.
  - pose proof (lenL_used c Hc ltac:(lia)). apply Z.eqb_neq. lia.
  - apply Z.eqb_eq. apply lenL_unused; lia.
Qed.
Lemma lenD_nz d : 0 <= d < 30 -> (lenD d =? 0) = negb (usedDb b d).
Proof.
  intros Hd. destruct (usedDb b d) eqn:U; cbn.
  - pose proof (lenD_used d Hd U). apply Z.eqb_neq. lia.
  - apply Z.eqb_eq. apply lenD_unused; auto.
Qed.

Lemma runs1_facts :
  lsum (fun _ => 1) (runs1 b) <= vNLITC b + 1
  /\ lsum (fun r => r) (runs1 b) = 256 - vNLITC b
  /\ (forall r, In r (runs1 b) -> 1 <= r <= 257).
Proof.
  unfold runs1.
  assert (E256 : lenL (0 + Z.of_nat 256) <> 0).
  { change (0 + Z.of_nat 256) with 256. pose proof (lenL_used 256 ltac:(lia) ltac:(rewrite fL_256; lia)). lia. }
  assert (SPLIT : forall f, lsum f (zruns lenL 0 257) = lsum f (zruns lenL 0 256)).
  { intros f. change 257%nat with (256 + 1)%nat. rewrite (zruns_split f lenL 0 256 0 E256), zruns_0. cbn [lsum]. lia. }
  assert (NZ : zsum (fun j => zind (negb (lenL j =? 0))) 0 256 = vNLITC b).
  { unfold vNLITC. rewrite countZ_zsum. apply zsum_ext. intros j Hj. rewrite lenL_nz by lia. unfold usedLb, zind. destruct (0 <? fL b j); reflexivity. }
  split; [|split].
  - rewrite SPLIT, <- length_lsum. pose proof (zruns_length lenL 0 256). lia.
  - rewrite SPLIT, zruns_sum. rewrite <- (Z.add_0_l (zsum _ 0 256)).
    transitivity (zsum (fun j => 1 - zind (negb (lenL j =? 0))) 0 256).
    + apply zsum_ext. intros j _. unfold zind. destruct (lenL j =? 0); reflexivity.
    + rewrite (zsum_ext (fun j => 1 - zind (negb (lenL j =? 0))) (fun j => (fun _ => 1) j + (-1) * zind (negb (lenL j =? 0)))) by (intros; lia).
      rewrite zsum_add, zsum_scale, zsum_const1, NZ. lia.
  - intros r Hr. pose proof (zruns_pos lenL 0 257 r Hr). lia.
Qed.

Lemma runs2_facts :
  lsum (fun _ => 1) (runs2 b) <= vNLENC b
  /\ lsum (fun r => r) (runs2 b) = (lmaxc b - 256) - vNLENC b
  /\ (forall r, In r (runs2 b) -> 1 <= r <= 29).
Proof.
  unfold runs2. destruct lmaxc_spec as (RM & UM & MAX).
  assert (NZ : forall n, (lmaxc b - 256 <= Z.of_nat n <= 29)%Z -> zsum (fun j => zind (negb (lenL j =? 0))) 257 n = vNLENC b).
  { intros n Hn. unfold vNLENC. rewrite countZ_zsum.
    replace 29%nat with (n + (29 - n))%nat by lia. rewrite zsum_split.
    rewrite (zsum_0 _ (257 + Z.of_nat n)).
    2:{ intros j Hj. pose proof (fL_nonneg j). destruct (Z.ltb_spec 0 (fL b j)); [|reflexivity]. exfalso. pose proof (MAX j ltac:(lia) ltac:(lia)). lia. }
    rewrite Z.add_0_r. apply zsum_ext. intros j Hj. rewrite lenL_nz by lia. unfold usedLb, zind. destruct (0 <? fL b j); reflexivity. }
  destruct (Z_lt_le_dec 256 (lmaxc b)) as [GT|LE].
  -
    set (n := Z.to_nat (lmaxc b - 257)).
    assert (EN : Z.to_nat (lmaxc b - 256) = (n + 1)%nat) by lia.
    assert (EM : lenL (257 + Z.of_nat n) <> 0).
    { replace (257 + Z.of_nat n) with (lmaxc b) by lia. pose proof (lenL_used (lmaxc b) ltac:(lia) UM). lia. }
    assert (SPLIT : forall f, lsum f (zruns lenL 257 (Z.to_nat (lmaxc b - 256))) = lsum f (zruns lenL 257 n)).
    { intros f. rewrite EN. rewrite (zruns_split f lenL 257 n 0 EM), zruns_0. cbn [lsum]. lia. }
    split; [|split].
    + rewrite SPLIT, <- length_lsum. pose proof (zruns_length lenL 257 n).

      pose proof (NZ (n + 1)%nat ltac:(lia)) as X. rewrite Nat.add_1_r, zsum_snoc in X.
      replace (lenL (257 + Z.of_nat n) =? 0) with false in X by (symmetry; apply Z.eqb_neq; exact EM). cbn [negb zind] in X. lia.
    + rewrite SPLIT, zruns_sum. pose proof (NZ (n + 1)%nat ltac:(lia)) as X. rewrite Nat.add_1_r, zsum_snoc in X.
      replace (lenL (257 + Z.of_nat n) =? 0) with false in X by (symmetry; apply Z.eqb_neq; exact EM). cbn [negb zind] in X.
      transitivity (zsum (fun j => 1 + (-1) * zind (negb (lenL j =? 0))) 257 n); [apply zsum_ext; intros; unfold zind; destruct (lenL _ =? 0); reflexivity|].
      rewrite zsum_add, zsum_scale, zsum_const1. lia.
    + intros r Hr. pose proof (zruns_pos lenL 257 _ r Hr). lia.
  -
    replace (Z.to_nat (lmaxc b - 256)) with 0%nat by lia. rewrite zruns_0. cbn [lsum].
    pose proof (NZ 0%nat ltac:(lia)) as X. cbn [zsum] in X. split; [lia|]. split; [lia|]. intros r F; destruct F.
Qed.

Lemma runs3_facts :
  lsum (fun _ => 1) (runs3 b) <= vV b
  /\ lsum (fun r => r) (runs3 b) = (dmaxc b + 1) - vV b
  /\ (forall r, In r (runs3 b) -> 1 <= r <= 30).
Proof.
  unfold runs3. destruct dmaxc_spec as (RM & UM & MAX).
  set (n := Z.to_nat (dmaxc b)).
  assert (EN : Z.to_nat (dmaxc b + 1) = (n + 1)%nat) by lia.
  assert (EM : lenD (0 + Z.of_nat n) <> 0).
  { replace (0 + Z.of_nat n) with (dmaxc b) by lia. pose proof (lenD_used (dmaxc b) ltac:(lia) UM). lia. }
  assert (SPLIT : forall f, lsum f (zruns lenD 0 (Z.to_nat (dmaxc b + 1))) = lsum f (zruns lenD 0 n)).
  { intros f. rewrite EN. rewrite (zruns_split f lenD 0 n 0 EM), zruns_0. cbn [lsum]. lia. }
  assert (NZ : zsum (fun j => zind (negb (lenD j =? 0))) 0 (n + 1) = vV b).
  { rewrite vV_used, countZ_zsum. replace 30%nat with ((n + 1) + (29 - n))%nat by lia. rewrite (zsum_split _ 0 (n + 1) (29 - n)).
    rewrite (zsum_0 _ (0 + Z.of_nat (n + 1))).
    2:{ intros j Hj. destruct (usedDb b j) eqn:U; [|reflexivity]. exfalso. pose proof (MAX j ltac:(lia) U). lia. }
    rewrite Z.add_0_r. apply zsum_ext. intros j Hj. rewrite lenD_nz by lia. unfold zind. destruct (usedDb b j); reflexivity. }
  rewrite Nat.add_1_r, zsum_snoc in NZ.
  replace (lenD (0 + Z.of_nat n) =? 0) with false in NZ by (symmetry; apply Z.eqb_neq; exact EM). cbn [negb zind] in NZ.
  split; [|split].
  - rewrite SPLIT, <- length_lsum. pose proof (zruns_length lenD 0 n). lia.
  - rewrite SPLIT, zruns_sum.
    transitivity (zsum (fun j => 1 + (-1) * zind (negb (lenD j =? 0))) 0 n); [apply zsum_ext; intros; unfold zind; destruct (lenD _ =? 0); reflexivity|].
    rewrite zsum_add, zsum_scale, zsum_const1. lia.
  - intros r Hr. pose proof (zruns_pos lenD 0 _ r Hr). lia.
Qed.

Lemma pieces_count (l : list Z) : (forall r, In r l -> 1 <= r) ->
  lsum is1 l + lsum is2 l + lsum isa l + lsum isb l = lsum (fun _ => 1) l.
Proof. intros H. rewrite <- !lsum_add. apply lsum_ext. intros r Hr. apply run_pieces. apply H. exact Hr. Qed.
Lemma pieces_lo (l : list Z) : (forall r, In r l -> 1 <= r <= 276) ->
  lsum is1 l + 2 * lsum is2 l + 3 * lsum isa l + 11 * lsum isb l + 138 * lsum nlong l <= lsum (fun r => r) l.
Proof. intros H. rewrite <- !lsum_scale, <- !lsum_add. apply lsum_le. intros r Hr. pose proof (run_lo r (H r Hr)). lia. Qed.
Lemma pieces_hi (l : list Z) : (forall r, In r l -> 1 <= r <= 276) ->
  lsum (fun r => r) l <= lsum is1 l + 2 * lsum is2 l + 10 * lsum isa l + 138 * lsum isb l + 138 * lsum nlong l.
Proof. intros H. rewrite <- !lsum_scale, <- !lsum_add. apply lsum_le. intros r Hr. pose proof (run_hi r (H r Hr)). lia. Qed.
Lemma nlong_zero (l : list Z) : (forall r, In r l -> 1 <= r <= 138) -> lsum nlong l = 0.
Proof. intros H. rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]. intros r Hr. apply nlong_short. auto. Qed.

Lemma reg1 : vR1 b 1 + vR2 b 1 + vRA b 1 + vRB b 1 <= vNLITC b + 1
  /\ vR1 b 1 + 2 * vR2 b 1 + 3 * vRA b 1 + 11 * vRB b 1 + 138 * vRLONG b <= 256 - vNLITC b
  /\ 256 - vNLITC b <= vR1 b 1 + 2 * vR2 b 1 + 10 * vRA b 1 + 138 * vRB b 1 + 138 * vRLONG b
  /\ 0 <= vRLONG b.
Proof.
  destruct runs1_facts as (A1 & A2 & A3). destruct runs2_facts as (B1 & B2 & B3). destruct runs3_facts as (C1 & C2 & C3).
  pose proof (pieces_count (runs1 b) ltac:(intros r Hr; pose proof (A3 r Hr); lia)) as P1.
  pose proof (pieces_lo (runs1 b) ltac:(intros r Hr; pose proof (A3 r Hr); lia)) as L1.
  pose proof (pieces_hi (runs1 b) ltac:(intros r Hr; pose proof (A3 r Hr); lia)) as H1.
  pose proof (nlong_zero (runs2 b) ltac:(intros r Hr; pose proof (B3 r Hr); lia)) as N2.
  pose proof (nlong_zero (runs3 b) ltac:(intros r Hr; pose proof (C3 r Hr); lia)) as N3.
  pose proof (lsum_nonneg nlong (runs1 b) ltac:(intros; apply nlong_nonneg)) as N1.
  assert (R1 : runs_of b 1 = runs1 b) by reflexivity.
  unfold vR1, vR2, vRA, vRB, vRLONG. rewrite R1. lia.
Qed.
Lemma reg2 : vR1 b 2 + vR2 b 2 + vRA b 2 + vRB b 2 <= vNLENC b
  /\ vR1 b 2 + 2 * vR2 b 2 + 3 * vRA b 2 + 11 * vRB b 2 + vNLENC b <= 29.
Proof.
  destruct runs2_facts as (B1 & B2 & B3). destruct lmaxc_spec as (RM & _).
  pose proof (pieces_count (runs2 b) ltac:(intros r Hr; pose proof (B3 r Hr); lia)) as P2.
  pose proof (pieces_lo (runs2 b) ltac:(intros r Hr; pose proof (B3 r Hr); lia)) as L2.
  pose proof (lsum_nonneg nlong (runs2 b) ltac:(intros; apply nlong_nonneg)) as N2.
  assert (R2 : runs_of b 2 = runs2 b) by reflexivity.
  unfold vR1, vR2, vRA, vRB. rewrite R2. lia.
Qed.
Lemma reg3 : vR1 b 3 + vR2 b 3 + vRA b 3 + vRB b 3 <= vV b
  /\ vR1 b 3 + 2 * vR2 b 3 + 3 * vRA b 3 + 11 * vRB b 3 + vV b <= 30.
Proof.
  destruct runs3_facts as (C1 & C2 & C3). destruct dmaxc_spec as (RD & _).
  pose proof (pieces_count (runs3 b) ltac:(intros r Hr; pose proof (C3 r Hr); lia)) as P3.
  pose proof (pieces_lo (runs3 b) ltac:(intros r Hr; pose proof (C3 r Hr); lia)) as L3.
  pose proof (lsum_nonneg nlong (runs3 b) ltac:(intros; apply nlong_nonneg)) as N3.
  assert (R3 : runs_of b 3 = runs3 b) by reflexivity.
  unfold vR1, vR2, vRA, vRB. rewrite R3. lia.
Qed.

Lemma rows_runs_sound : Forall (oholds b) rows_runs.
Proof.
  unfold rows_runs.
  pose proof reg1 as (A1 & A2 & A3 & A4). pose proof reg2 as (B1 & B2). pose proof reg3 as (C1 & C2).
  pose proof (ok_sc4a b lbs OK) as S4a. pose proof (ok_sc4b b lbs OK) as S4b. pose proof (ok_sc4c b lbs OK) as S4c.
  assert (WBrow : oeval b (map (fun x => (OBC x, 1)) (zrange 0 19)) = zsum BC 0 19).
  { rewrite <- (lsum_zrange BC 0 19). generalize (zrange 0 19). intros l. induction l; [reflexivity|]. cbn [map oeval oval lsum]. unfold vBC. rewrite IHl. lia. }
  repeat apply Forall_cons; try apply Forall_nil;
    first [apply oholds_le | apply oholds_ge | apply oholds_eq]; rewrite ?oeval_app; cbn [oeval oval];
    unfold vBC, vWB; rewrite ?WBrow; lia.
Qed.

Lemma tmax_ge tau k : 0 <= tmax tau /\ nth k tau 0 <= tmax tau.
Proof.
  revert k. induction tau as [|t r IH]; intros k; cbn [tmax fold_right nth].
  - destruct k; cbn; lia.
  - fold (tmax r). destruct k as [|k]; [pose proof (IH 0%nat); lia|]. pose proof (IH k). lia.
Qed.

Lemma oeval_mapBC (c : Z -> Z) : oeval b (map (fun x => (OBC x, c x)) (zrange 0 19)) = zsum (fun x => c x * BC x) 0 19.
Proof.
  rewrite <- (lsum_zrange (fun x => c x * BC x) 0 19). generalize (zrange 0 19). intros l.
  induction l; [reflexivity|]. cbn [map oeval oval lsum]. unfold vBC. rewrite IHl. reflexivity.
Qed.

Lemma WB_nonneg : 0 <= vWB b.
Proof. unfold vWB. apply zsum_nonneg. intros; apply BC_nonneg; lia. Qed.
Lemma zsum_WB (f : Z -> Z) : (forall x, f x = BC x) -> zsum f 0 19 = vWB b.
Proof. intros E. unfold vWB. apply zsum_ext. intros; apply E. Qed.

Lemma bl_used_count : zsum (fun x => if BC' b x =? 0 then 0 else 1) 0 19 <= Kbl_of LL.
Proof.
  unfold Kbl_of. pose proof LL_facts as (RL & _). destruct (Z.leb_spec LL 9).
  - change 19%nat with (10 + (6 + 3))%nat. rewrite !zsum_split.
    rewrite (zsum_0 _ (0 + Z.of_nat 10) 6).
    2:{ intros x Hx. rewrite BC'_eq. destruct bforced_facts as (_ & _ & FF).
        replace (existsb (Z.eqb x) (ob_bforced b)) with false.
        2:{ symmetry. apply Bool.not_true_iff_false. intros X. apply existsb_In in X. destruct (ok_TB b lbs OK) as (zB & TF & _).
            destruct (tFl zB 19 7 BC (ob_bforced b) TF) as (_ & _ & C). destruct (C x X). lia. }
        pose proof (ok_sc1 b lbs OK x ltac:(lia)) as S1. pose proof (BC_nonneg x ltac:(lia)) as S0.
        enough (CC : countZ (fun c => usedLb b c && (lenL c =? x)) (zrange 0 286) = 0 /\ countZ (fun d => usedDb b d && (lenD d =? x)) (zrange 0 30) = 0).
        { destruct CC as [C1 C2]. rewrite C1, C2 in S1. replace (BC x) with 0 by lia. reflexivity. }
        unfold countZ. split; (rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]); intros c Hc; apply zrange_in in Hc.
        * unfold usedLb. destruct (Z.ltb_spec 0 (fL b c)); [|reflexivity]. pose proof (lenL_range c ltac:(lia) ltac:(lia)).
          replace (lenL c =? x) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
        * destruct (usedDb b c) eqn:U; [|reflexivity]. pose proof (lenD_range c ltac:(lia) U).
          replace (lenD c =? x) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
    pose proof (zsum_mono (fun x => if BC' b x =? 0 then 0 else 1) (fun _ => 1) 0 10 ltac:(intros; cbv beta; destruct (_ =? 0); lia)).
    pose proof (zsum_mono (fun x => if BC' b x =? 0 then 0 else 1) (fun _ => 1) (0 + Z.of_nat 10 + Z.of_nat 6) 3 ltac:(intros; cbv beta; destruct (_ =? 0); lia)).
    rewrite !zsum_const1 in *. lia.
  - pose proof (zsum_mono (fun x => if BC' b x =? 0 then 0 else 1) (fun _ => 1) 0 19 ltac:(intros; cbv beta; destruct (_ =? 0); lia)).
    rewrite zsum_const1 in H0. lia.
Qed.

Lemma row_tpl_sound tau : tpl_okb tau = true -> oholds b (row_tpl prm tau).
Proof.
  intros TOK. unfold tpl_okb in TOK. apply andb_prop in TOK. destruct TOK as [T1 T2].
  rewrite forallb_forall in T1. apply Z.leb_le in T2.
  assert (TR : forall x, 0 <= x < 19 -> 1 <= nth (Z.to_nat x) tau 0 <= KT).
  { intros x Hx. specialize (T1 x ltac:(apply zrange_in; lia)). apply andb_prop in T1. destruct T1 as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. lia. }
  pose (tauf := fun x => nth (Z.to_nat x) tau 0).
  unfold row_tpl. apply oholds_le. cbn [oeval oval]. rewrite (oeval_mapBC (fun x => - (p_rden prm * nth (Z.to_nat x) tau 0 + p_rnum prm))).
  pose proof (po_rho prm _ b PRM) as RHO. pose proof (po_dmg prm _ b PRM) as DMG.
  destruct (rho_of (p_LL prm)) as [rnum rden] eqn:ERHO. cbn [fst snd] in DMG.
  assert (Ern : p_rnum prm = rnum) by congruence. assert (Erd : p_rden prm = rden) by congruence. rewrite Ern, Erd in *. clear RHO Ern Erd.
  pose proof (dmg_cert_pos _ _ _ DMG) as [Rn Rd].
  destruct (ok_TB b lbs OK) as (zB & TF & _ & EB).
  pose proof (WB'_le) as [W1 W2]. pose proof WB'_eq as WE.
  assert (GW : g_W (zt_g zB) = zsum (BC' b) 0 19) by (symmetry; exact (sumW zB 19 7 BC (ob_bforced b) TF)).

  pose proof (bl_damage zB BC (ob_bforced b) (Kbl_of LL) rnum rden TF DMG ltac:(rewrite GW; change (fib 14) with 377; lia) bl_used_count) as D.
  fold (BC' b) in D. rewrite GW in D.

  pose proof (topt zB 19 7 BC (ob_bforced b) TF KT tauf ltac:(unfold KT; lia) ltac:(intros c Hc _; pose proof (TR c Hc); unfold tauf; lia)) as O.
  fold (BC' b) in O. change (Z.to_nat 19) with 19%nat in *.
  specialize (O ltac:(etransitivity; [|exact T2]; apply zsum_mono; intros x Hx; cbv beta; unfold tauf; pose proof (pow2_pos (KT - nth (Z.to_nat x) tau 0) ltac:(pose proof (TR x ltac:(lia)); lia)); destruct (_ =? 0); lia)).

  assert (B1 : vB b <= zsum (fun x => BC' b x * zt_len zB x) 0 19).
  { unfold vB. apply zsum_mono. intros x Hx. rewrite <- EB by lia. pose proof (BC_le_BC' x). pose proof (BD_range x ltac:(lia)). pose proof (BC_nonneg x ltac:(lia)). nia. }

  assert (B2 : zsum (fun x => BC' b x * tauf x) 0 19 <= zsum (fun x => tauf x * BC x) 0 19 + 2 * tmax tau).
  { rewrite (zsum_ext (fun x => BC' b x * tauf x) (fun x => tauf x * BC x + tauf x * (BC' b x - BC x))) by (intros; lia).
    rewrite zsum_add.
    pose proof (zsum_mono (fun x => tauf x * (BC' b x - BC x)) (fun x => tmax tau * (BC' b x - BC x)) 0 19
      ltac:(intros x Hx; cbv beta; pose proof (BC_le_BC' x); pose proof (tmax_ge tau (Z.to_nat x)); unfold tauf; nia)).
    rewrite zsum_scale in H.
    rewrite (zsum_ext (fun x => BC' b x - BC x) (fun x => BC' b x + (-1) * BC x)) in H by (intros; lia).
    rewrite zsum_add, zsum_scale in H. rewrite (zsum_WB BC) in H by reflexivity. pose proof (tmax_ge tau 0) as [T0 _].
    assert (M2 : tmax tau * (zsum (BC' b) 0 19 + -1 * vWB b) <= tmax tau * 2) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
  rewrite (zsum_ext (fun x => - (rden * nth (Z.to_nat x) tau 0 + rnum) * BC x) (fun x => (- rden) * (tauf x * BC x) + (- rnum) * BC x)) by (intros; unfold tauf; lia).
  rewrite zsum_add, !zsum_scale. rewrite ?(zsum_WB BC), ?(zsum_WB (fun x => BC x)) by reflexivity. pose proof (tmax_ge tau 0) as [T0 _].
  assert (M1 : rden * vB b <= rden * zsum (fun x => BC' b x * zt_len zB x) 0 19) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (M3 : rden * zsum (fun x => BC' b x * tdepth zB x) 0 19 <= rden * (zsum (fun x => tauf x * BC x) 0 19 + 2 * tmax tau)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (M4 : rnum * zsum (BC' b) 0 19 <= rnum * (vWB b + 2)) by (apply Z.mul_le_mono_nonneg_l; lia).
  lia.
Qed.

Lemma rows_tpl_sound T : forallb tpl_okb T = true -> Forall (oholds b) (map (row_tpl prm) T).
Proof. intros H. apply Forall_map_iff. rewrite forallb_forall in H. intros tau I. apply row_tpl_sound. apply H. exact I. Qed.

Lemma xb_sum : zsum (fun x => BC x * (BD x + xb_of_bl x)) 0 19 = vB b + 2 * BC 16 + 3 * BC 17 + 7 * BC 18.
Proof.
  rewrite (zsum_ext _ (fun x => BC x * BD x + BC x * xb_of_bl x)) by (intros; lia). rewrite zsum_add. unfold vB.
  enough (E : zsum (fun x => BC x * xb_of_bl x) 0 19 = 2 * BC 16 + 3 * BC 17 + 7 * BC 18) by lia.
  change 19%nat with (16 + 3)%nat. rewrite zsum_split. rewrite (zsum_0 _ 0 16).
  2:{ intros x Hx. unfold xb_of_bl. replace (x =? 16) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (x =? 17) with false by (symmetry; apply Z.eqb_neq; lia). replace (x =? 18) with false by (symmetry; apply Z.eqb_neq; lia). cbn. lia. }
  cbn [zsum Z.of_nat Pos.of_succ_nat Pos.succ]. unfold xb_of_bl.
  change (0 + 16 + 0) with 16. change (0 + 16 + 1) with 17. change (0 + 16 + 2) with 18. cbn [Z.eqb Pos.eqb]. lia.
Qed.

Lemma Hc1_bounds : 0 <= ob_Hc1 b /\ ob_Hc1 b = 14 + 3 * ob_blcodes b + vB b + 2 * BC 16 + 3 * BC 17 + 7 * BC 18 /\ 0 <= vB b <= 7 * vWB b.
Proof.
  pose proof (ok_Hc1 b lbs OK) as E. rewrite xb_sum in E. pose proof (ok_blc b lbs OK) as [BL _].
  pose proof (BC_nonneg 16 ltac:(lia)). pose proof (BC_nonneg 17 ltac:(lia)). pose proof (BC_nonneg 18 ltac:(lia)).
  assert (0 <= vB b <= 7 * vWB b).
  { unfold vB, vWB. rewrite <- zsum_scale. split.
    - apply zsum_nonneg. intros x Hx. pose proof (BC_nonneg x ltac:(lia)). pose proof (BD_range x ltac:(lia)). nia.
    - apply zsum_mono. intros x Hx. pose proof (BC_nonneg x ltac:(lia)). pose proof (BD_range x ltac:(lia)). nia. }
  lia.
Qed.

Lemma rows_hdr_sound : Forall (oholds b) (rows_hdr prm).
Proof.
  unfold rows_hdr. pose proof Hc1_bounds as (H0 & HE & HB). pose proof (ok_blc b lbs OK) as [BL B15].
  constructor; [|constructor; [|constructor]]; apply oholds_le; cbn [oeval oval]; unfold vH, vBC.
  - rewrite (po_blc prm _ b PRM). pose proof LL_facts as (RL & _).
    destruct (Z.leb_spec (p_LL prm) 14); [|lia].
    enough (BD 15 = 0) by (specialize (B15 H1); lia).
    apply BD_unused; [lia|]. rewrite BC'_eq.
    replace (existsb (Z.eqb 15) (ob_bforced b)) with false.
    2:{ symmetry. apply Bool.not_true_iff_false. intros X. apply existsb_In in X. destruct (ok_TB b lbs OK) as (zB & TF & _).
        destruct (tFl zB 19 7 BC (ob_bforced b) TF) as (_ & _ & C). destruct (C 15 X). lia. }
    pose proof (ok_sc1 b lbs OK 15 ltac:(lia)) as S1. pose proof (BC_nonneg 15 ltac:(lia)).
    enough (countZ (fun c => usedLb b c && (lenL c =? 15)) (zrange 0 286) = 0 /\ countZ (fun d => usedDb b d && (lenD d =? 15)) (zrange 0 30) = 0) by lia.
    unfold countZ. split; (rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]); intros c Hc; apply zrange_in in Hc.
    + unfold usedLb. destruct (Z.ltb_spec 0 (fL b c)); [|reflexivity]. pose proof (lenL_range c ltac:(lia) ltac:(lia)).
      replace (lenL c =? 15) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    + destruct (usedDb b c) eqn:U; [|reflexivity]. pose proof (lenD_range c ltac:(lia) U).
      replace (lenD c =? 15) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - unfold vSV. pose proof (ok_dyn b lbs OK) as DY.
    rewrite (ssum_ext (fun s0 => scostS s0 - dcostS b s0) (fun s0 => scostS s0 + (-1) * dcostS b s0)) by (intros; lia).
    rewrite ssum_add, ssum_scale. lia.
Qed.

Lemma pieces_nonneg (l : list Z) : 0 <= lsum is1 l /\ 0 <= lsum is2 l /\ 0 <= lsum isa l /\ 0 <= lsum isb l
  /\ lsum is1 l <= lsum (fun _ => 1) l /\ lsum is2 l <= lsum (fun _ => 1) l /\ lsum isa l <= lsum (fun _ => 1) l /\ lsum isb l <= lsum (fun _ => 1) l.
Proof.
  unfold is1, is2, isa, isb. repeat split; (apply lsum_nonneg || apply lsum_le); intros; destruct (_ : bool); lia.
Qed.
Lemma var_ok_R r : (0 <= vR1 b r <= 316) /\ (0 <= vR2 b r <= 316) /\ (0 <= vRA b r <= 316) /\ (0 <= vRB b r <= 316).
Proof.
  destruct runs1_facts as (D1 & _). destruct runs2_facts as (D2 & _). destruct runs3_facts as (D3 & _).
  pose proof (pieces_nonneg (runs1 b)) as P1. pose proof (pieces_nonneg (runs2 b)) as P2. pose proof (pieces_nonneg (runs3 b)) as P3.
  assert (NL : vNLITC b <= 256) by (unfold vNLITC; pose proof (countZ_le_len (fun c => 0 <? fL b c) (zrange 0 256)); rewrite ?zrange_length in *; lia).
  assert (NE : vNLENC b <= 29) by (unfold vNLENC; pose proof (countZ_le_len (fun c => 0 <? fL b c) (zrange 257 29)); rewrite ?zrange_length in *; lia).
  assert (NV : vV b <= 32) by (rewrite vV_used; destruct forced_facts as (_ & LF & _); pose proof (countZ_le_len (usedDb b) (zrange 0 30)); rewrite ?zrange_length in *; lia).
  assert (R : runs_of b r = runs1 b \/ runs_of b r = runs2 b \/ runs_of b r = runs3 b).
  { unfold runs_of. destruct (r =? 1); [auto|]. destruct (r =? 2); auto. }
  unfold vR1, vR2, vRA, vRB. destruct R as [R|[R|R]]; rewrite R; lia.
Qed.

Lemma lclass_len k : Z.of_nat (length (lc_codes (lcl k))) <= 144.
Proof.
  enough ((length (lc_codes (lcl k)) <= 144)%nat) by lia.
  unfold lcl. destruct (le_lt_dec 11 k) as [GE|LT].
  - rewrite nth_overflow by (cbn; lia). cbn. lia.
  - do 11 (destruct k as [|k]; [vm_compute; lia|]). lia.
Qed.
Lemma dclass_len k : Z.of_nat (length (dc_codes (dcl k))) <= 4.
Proof.
  enough ((length (dc_codes (dcl k)) <= 4)%nat) by lia.
  unfold dcl. destruct (le_lt_dec 14 k) as [GE|LT].
  - rewrite nth_overflow by (cbn; lia). cbn. lia.
  - do 14 (destruct k as [|k]; [vm_compute; lia|]). lia.
Qed.
Lemma lclass_nil k : (nLC <= k)%nat -> lc_codes (lcl k) = [].
Proof. intros. unfold lcl. rewrite nth_overflow by (cbn; unfold nLC in *; lia). reflexivity. Qed.
Lemma dclass_nil k : (nDC <= k)%nat -> dc_codes (dcl k) = [].
Proof. intros. unfold dcl. rewrite nth_overflow by (cbn; unfold nDC in *; lia). reflexivity. Qed.

Lemma class_fL_le k : lsum (fL b) (lc_codes (lcl k)) <= NSYM b + 1.
Proof.
  destruct (le_lt_dec nLC k) as [GE|LT]; [rewrite lclass_nil by exact GE; cbn; pose proof (ok_N b _ OK); lia|].
  rewrite <- WL_eq. unfold WL. rewrite <- (gsum_classesL (fL b)).
  apply (gsum_ge_member (fun k => lsum (fL b) (lc_codes (lcl k))) (ks nLC) k).
  - intros k' _. apply lsum_nonneg. intros; apply fL_nonneg.
  - apply ks_in. exact LT.
Qed.
Lemma class_gD_le k : lsum (gD b) (dc_codes (dcl k)) <= vP b.
Proof.
  destruct (le_lt_dec nDC k) as [GE|LT]; [rewrite dclass_nil by exact GE; cbn; unfold vP; pose proof (scount_nonneg (fun s => match s with OLit _ => false | OPair _ _ => true end) syms); lia|].
  rewrite <- sum_gD. rewrite <- (gsum_classesD (gD b)).
  apply (gsum_ge_member (fun k => lsum (gD b) (dc_codes (dcl k))) (ks nDC) k).
  - intros k' _. apply lsum_nonneg. intros; apply gD_nonneg.
  - apply ks_in. exact LT.
Qed.

Lemma costs_range s0 : In s0 syms -> 0 <= dcostS b s0 <= 48 /\ 0 <= scostS s0 <= 31 /\ 0 <= exS b s0 <= 24.
Proof.
  intros I. pose proof (in_syms_fL _ I) as U.
  destruct (keyL_range s0 I) as [(R & c & ->)|(R & lc & dc & -> & Rd)]; cbn [dcostS scostS keyL] in *; unfold exS; cbn [dcostS].
  - pose proof (lenL_used c ltac:(lia) ltac:(lia)). unfold sl_of_code. destruct (Z.ltb_spec c 144); destruct (Z.ltb_spec c 256); destruct (Z.ltb_spec c 280); lia.
  - pose proof (lenL_used lc ltac:(lia) ltac:(lia)). pose proof (in_syms_gD _ _ I) as UD.
    pose proof (lenD_used dc ltac:(lia) ltac:(unfold usedDb; rewrite (proj2 (Z.ltb_lt 0 (gD b dc))) by lia; reflexivity)).
    assert (XL : 0 <= xl_of_lcode lc <= 5).
    { unfold xl_of_lcode. clear - R. assert (Hn : (Z.to_nat (lc - 257) < 29)%nat) by lia.
      generalize dependent (Z.to_nat (lc - 257)). intros n Hn. do 29 (destruct n as [|n]; [cbn; lia|]). lia. }
    assert (XD : 0 <= xd_of_dcode dc <= 13).
    { unfold xd_of_dcode. clear - Rd. assert (Hn : (Z.to_nat dc < 30)%nat) by lia.
      generalize dependent (Z.to_nat dc). intros n Hn. do 30 (destruct n as [|n]; [cbn; lia|]). lia. }
    unfold sl_of_code. destruct (Z.ltb_spec lc 144); destruct (Z.ltb_spec lc 256); destruct (Z.ltb_spec lc 280); lia.
Qed.

Lemma ssum_bound (f : osym -> Z) (lo hi : Z) : (forall s0, In s0 syms -> lo <= f s0 <= hi) -> lo * NSYM b <= ssum f syms <= hi * NSYM b.
Proof.
  intros H. unfold NSYM. induction (ob_syms b) as [|x r IH]; [cbn; lia|].
  cbn [ssum length]. rewrite Nat2Z.inj_succ. pose proof (H x (or_introl eq_refl)). specialize (IH ltac:(intros; apply H; right; assumption)). lia.
Qed.

Lemma var_ok v : vwfb v = true -> 0 <= oval b v <= ubound prm v.
Proof.
  intros WFv. pose proof (ok_N b _ OK) as HN. pose proof (po_lbs prm _ b PRM) as PL. pose proof (ok_lbs b _ OK) as L128.
  pose proof Hc1_bounds as (H0 & HE & HB). pose proof WB'_le as [_ W316].
  assert (BCle : forall x, 0 <= x < 19 -> 0 <= BC x <= vWB b).
  { intros x Hx. pose proof (BC_nonneg x Hx). split; [lia|]. unfold vWB. apply (zsum_ge_point BC 0 19 x); [|lia]. intros i Hi. apply BC_nonneg. lia. }
  destruct v; cbn [oval ubound vwfb] in *.
  - unfold vU1, cellL. pose proof (countZ_nonneg (fun c => (fL b c =? 1) && (lenL c =? l)) (lc_codes (lcl k))). pose proof (countZ_le_len (fun c => (fL b c =? 1) && (lenL c =? l)) (lc_codes (lcl k))). pose proof (lclass_len k). lia.
  - unfold vU2, cellL. pose proof (countZ_nonneg (fun c => (fL b c =? 2) && (lenL c =? l)) (lc_codes (lcl k))). pose proof (countZ_le_len (fun c => (fL b c =? 2) && (lenL c =? l)) (lc_codes (lcl k))). pose proof (lclass_len k). lia.
  - unfold vU3, cellL. pose proof (countZ_nonneg (fun c => (3 <=? fL b c) && (lenL c =? l)) (lc_codes (lcl k))). pose proof (countZ_le_len (fun c => (3 <=? fL b c) && (lenL c =? l)) (lc_codes (lcl k))). pose proof (lclass_len k). lia.
  - unfold vF3. pose proof (class_fL_le k). split.
    + apply lsum_nonneg. intros c _. pose proof (fL_nonneg c). destruct (_ && _); lia.
    + etransitivity; [|etransitivity; [exact H|lia]]. apply lsum_le. intros c _. pose proof (fL_nonneg c). destruct (_ && _); lia.
  - unfold vV1, cellD. pose proof (countZ_nonneg (fun d => (gD b d =? 1) && (lenD d =? m)) (dc_codes (dcl k))). pose proof (countZ_le_len (fun d => (gD b d =? 1) && (lenD d =? m)) (dc_codes (dcl k))). pose proof (dclass_len k). lia.
  - unfold vV2, cellD. pose proof (countZ_nonneg (fun d => (gD b d =? 2) && (lenD d =? m)) (dc_codes (dcl k))). pose proof (countZ_le_len (fun d => (gD b d =? 2) && (lenD d =? m)) (dc_codes (dcl k))). pose proof (dclass_len k). lia.
  - unfold vV3, cellD. pose proof (countZ_nonneg (fun d => (3 <=? gD b d) && (lenD d =? m)) (dc_codes (dcl k))). pose proof (countZ_le_len (fun d => (3 <=? gD b d) && (lenD d =? m)) (dc_codes (dcl k))). pose proof (dclass_len k). lia.
  - unfold vG3. pose proof (class_gD_le k). unfold vP in *. pose proof (scount_le_len (fun s => match s with OLit _ => false | OPair _ _ => true end) syms). unfold NSYM in *. split.
    + apply lsum_nonneg. intros d _. pose proof (gD_nonneg d). destruct (_ && _); lia.
    + etransitivity; [|etransitivity; [exact H|lia]]. apply lsum_le. intros d _. pose proof (gD_nonneg d). destruct (_ && _); lia.
  - unfold vVF. destruct forced_facts as (_ & LF & _). pose proof (countZ_nonneg (fun d => lenD d =? m) (ob_forced b)). pose proof (countZ_le_len (fun d => lenD d =? m) (ob_forced b)). lia.
  - unfold vP. pose proof (scount_nonneg (fun s => match s with OLit _ => false | OPair _ _ => true end) syms). pose proof (scount_le_len (fun s => match s with OLit _ => false | OPair _ _ => true end) syms). unfold NSYM in *. lia.
  - unfold vNLIT. pose proof (scount_nonneg (fun s => match s with OLit _ => true | OPair _ _ => false end) syms). pose proof (scount_le_len (fun s => match s with OLit _ => true | OPair _ _ => false end) syms). unfold NSYM in *. lia.
  - unfold NSYM in *. lia.
  -   pose proof (ok_dyn b lbs OK) as DY. unfold vSV.
    rewrite (ssum_ext (fun s0 => scostS s0 - dcostS b s0) (fun s0 => scostS s0 + (-1) * dcostS b s0)) by (intros; lia). rewrite ssum_add, ssum_scale.
    pose proof (ssum_bound scostS 0 31 ltac:(intros s0 I0; pose proof (costs_range s0 I0); lia)).
    pose proof (ssum_bound (dcostS b) 0 48 ltac:(intros s0 I0; pose proof (costs_range s0 I0); lia)).
    pose proof (lenL_used 256 ltac:(lia) ltac:(rewrite fL_256; lia)). lia.
  - unfold vEX. pose proof (ssum_bound (exS b) 0 24 ltac:(intros s0 I0; pose proof (costs_range s0 I0); lia)). lia.
  - unfold vH. pose proof (BCle 16 ltac:(lia)). pose proof (BCle 17 ltac:(lia)). pose proof (BCle 18 ltac:(lia)). pose proof (ok_blc b lbs OK) as [BL _].
    change (2 ^ 18) with 262144. lia.
  - unfold vU. pose proof (countZ_nonneg (fun c => 0 <? fL b c) (zrange 0 286)). pose proof (countZ_le_len (fun c => 0 <? fL b c) (zrange 0 286)). rewrite ?zrange_length in *. lia.
  - rewrite vV_used. destruct forced_facts as (_ & LF & _). pose proof (countZ_nonneg (usedDb b) (zrange 0 30)). pose proof (countZ_le_len (usedDb b) (zrange 0 30)). rewrite ?zrange_length in *. lia.
  - unfold vNLITC. pose proof (countZ_nonneg (fun c => 0 <? fL b c) (zrange 0 256)). pose proof (countZ_le_len (fun c => 0 <? fL b c) (zrange 0 256)). rewrite ?zrange_length in *. lia.
  - unfold vNLENC. pose proof (countZ_nonneg (fun c => 0 <? fL b c) (zrange 257 29)). pose proof (countZ_le_len (fun c => 0 <? fL b c) (zrange 257 29)). rewrite ?zrange_length in *. lia.
  - unfold vPI. pose proof (scount_nonneg (fun s => (pairA b s =? a) && (pairB b s =? c)) syms). pose proof (scount_le_len (fun s => (pairA b s =? a) && (pairB b s =? c)) syms). unfold NSYM in *. lia.
  - unfold vBC. apply andb_prop in WFv. destruct WFv as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. pose proof (BCle x ltac:(lia)). lia.
  - pose proof WB_nonneg. lia.
  - lia.
  - pose proof reg1 as (A1 & A2 & A3 & A4). pose proof reg2 as (B1 & B2). pose proof reg3 as (C1 & C2). destruct runs1_facts as (D1 & _). destruct runs2_facts as (D2' & _). destruct runs3_facts as (D3 & _).
    pose proof (var_ok_R r) as X. exact (proj1 X).
  - pose proof (var_ok_R r) as X. exact (proj1 (proj2 X)).
  - pose proof (var_ok_R r) as X. exact (proj1 (proj2 (proj2 X))).
  - pose proof (var_ok_R r) as X. exact (proj2 (proj2 (proj2 X))).
  - pose proof reg1 as (A1 & A2 & A3 & A4). pose proof (var_ok_R 1) as X. lia.
Qed.

Theorem orows_sound T : forallb tpl_okb T = true -> forallb vwfb (all_vars prm) = true -> Forall (oholds b) (orows prm T).
Proof.
  intros HT HV. unfold orows.
  apply Forall_app2; [apply rows_class_sound|]. apply Forall_app2; [apply rows_dmin_sound|].
  apply Forall_app2; [apply rows_cells_sound|]. apply Forall_app2; [apply rows_kraft_sound|].
  apply Forall_app2; [apply rows_defs_sound|]. apply Forall_app2; [apply rows_case_sound|].
  apply Forall_app2; [apply rows_ex_sound|]. apply Forall_app2; [apply rows_bc_sound|].
  apply Forall_app2; [apply rows_runs_sound|]. apply Forall_app2; [apply rows_tpl_sound; exact HT|].
  apply Forall_app2; [apply rows_hdr_sound|].
  apply Forall_map_iff. intros v Iv. apply oholds_le. cbn [oeval]. rewrite forallb_forall in HV. pose proof (var_ok v (HV v Iv)). lia.
Qed.

Lemma index_of_ge v vs : forall i, (Pos.to_nat i <= Pos.to_nat (index_of v vs i))%nat.
Proof. induction vs as [|w r IH]; intros i; cbn [index_of]; [lia|]. destruct (ovar_eqb v w); [lia|]. specialize (IH (Pos.succ i)). rewrite Pos2Nat.inj_succ in IH. lia. Qed.

Lemma index_of_nth v vs : forall i, (Pos.to_nat (index_of v vs i) < Pos.to_nat i + length vs)%nat ->
  nth (Pos.to_nat (index_of v vs i) - Pos.to_nat i) vs OP = v.
Proof.
  induction vs as [|w r IH]; intros i H; cbn [index_of length] in *; [lia|].
  destruct (ovar_eqb v w) eqn:E.
  - apply ovar_eqb_eq in E. subst. rewrite Nat.sub_diag. reflexivity.
  - pose proof (index_of_ge v r (Pos.succ i)) as G. rewrite Pos2Nat.inj_succ in G.
    specialize (IH (Pos.succ i) ltac:(rewrite Pos2Nat.inj_succ; lia)). rewrite Pos2Nat.inj_succ in IH.
    replace (Pos.to_nat (index_of v r (Pos.succ i)) - Pos.to_nat i)%nat with (S (Pos.to_nat (index_of v r (Pos.succ i)) - S (Pos.to_nat i)))%nat by lia.
    cbn [nth]. exact IH.
Qed.

Lemma tr_lin_eval vs l : vars_in (tr_lin vs l) (N.of_nat (length vs)) = true ->
  leval (fun p => oval b (nth (Nat.pred (Pos.to_nat p)) vs OP)) (tr_lin vs l) = oeval b l.
Proof.
  induction l as [|[v a] r IH]; [reflexivity|]. cbn [tr_lin map vars_in leval oeval]. intros H.
  apply andb_prop in H. destruct H as [H1 H2]. apply N.leb_le in H1.
  unfold tr_lin in IH. rewrite (IH H2). f_equal. f_equal. f_equal.
  pose proof (index_of_nth v vs 1%positive ltac:(change (Pos.to_nat 1) with 1%nat; lia)) as X.
  change (Pos.to_nat 1) with 1%nat in X. rewrite <- X at 2. f_equal. lia.
Qed.

Lemma tr_rows_hold vs rows : rows_vars_in (map (tr_row vs) rows) (N.of_nat (length vs)) = true -> Forall (oholds b) rows ->
  Forall (holds (fun p => oval b (nth (Nat.pred (Pos.to_nat p)) vs OP))) (map (tr_row vs) rows).
Proof.
  induction rows as [|[[l c] rhs] rs IH]; intros V F; [constructor|]. cbn [map rows_vars_in tr_row] in *.
  apply andb_prop in V. destruct V as [V1 V2]. inversion F; subst. constructor; [|apply IH; assumption].
  unfold holds. cbn [r_cmp r_lhs r_rhs]. cbn [r_lhs] in V1. rewrite (tr_lin_eval vs l V1). exact H1.
Qed.

Theorem lp_bound T ys D : forallb tpl_okb T = true -> forallb vwfb (all_vars prm) = true ->
  lp_check (to_lp prm T) ys D = true -> vH b + vEX b <= 8 * lbs - 10.
Proof.
  intros HT HV CH.
  pose proof (lp_check_sound (to_lp prm T) ys D (xval prm b) CH) as S.
  unfold lp_check in CH. apply andb_prop in CH. destruct CH as [CH _]. apply andb_prop in CH. destruct CH as [CH _].
  apply andb_prop in CH. destruct CH as [CH _]. apply andb_prop in CH. destruct CH as [CH VO]. apply andb_prop in CH. destruct CH as [_ VR].
  cbn [to_lp lp_nv lp_rows lp_obj lp_bound] in S, VO, VR.
  assert (NN : forall k, (k < length (all_vars prm))%nat -> 0 <= xval prm b (pos_of k)).
  { intros k Hk. unfold xval, pos_of. rewrite SuccNat2Pos.id_succ. cbn [Nat.pred].
    refine (proj1 (var_ok _ _)). rewrite forallb_forall in HV. apply HV. apply nth_In. exact Hk. }
  specialize (S NN).
  specialize (S (tr_rows_hold (all_vars prm) (orows prm T) VR (orows_sound T HT HV))).
  unfold xval in S. rewrite (tr_lin_eval (all_vars prm) (oobj) VO) in S. unfold oobj in S. cbn [oeval oval] in S.
  unfold obound in S. rewrite (po_lbs prm _ b PRM) in S. lia.
Qed.

End Sound.
