(*                         (B2): generic lemmas for evaluating S5's overlay-LP rows (OverlayRows) at a block:
   [oeval] over appends / concatenations / scalings, a sum over code lengths collapsing to a sum over codes, and the
   class tables read off by computation (the classes partition the codes; each class's base length, extra bits and
   kind agree with the per-code functions).  NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayLP
  OverlayBlock OverlayRows.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** sums over any list *)
Fixpoint hsum {A} (f : A -> Z) (L : list A) : Z := match L with [] => 0 | x :: r => f x + hsum f r end.

Lemma hsum_ext {A} (f g : A -> Z) L : (forall x, In x L -> f x = g x) -> hsum f L = hsum g L.
Proof. induction L as [|x r IH]; cbn; intros H; [reflexivity|]. rewrite H, IH; auto. Qed.
Lemma hsum_add {A} (f g : A -> Z) L : hsum (fun x => f x + g x) L = hsum f L + hsum g L.
Proof. induction L as [|x r IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.
Lemma hsum_scale {A} c (f : A -> Z) L : hsum (fun x => c * f x) L = c * hsum f L.
Proof. induction L as [|x r IH]; cbn; [lia|]. rewrite IH. lia. Qed.
Lemma hsum_app {A} (f : A -> Z) L1 L2 : hsum f (L1 ++ L2) = hsum f L1 + hsum f L2.
Proof. induction L1 as [|x r IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.
Lemma hsum_le {A} (f g : A -> Z) L : (forall x, In x L -> f x <= g x) -> hsum f L <= hsum g L.
Proof. induction L as [|x r IH]; cbn; intros H; [lia|]. pose proof (H x (or_introl eq_refl)). pose proof (IH (fun y Hy => H y (or_intror Hy))). lia. Qed.
Lemma hsum_zero {A} (L : list A) : hsum (fun _ => 0) L = 0.
Proof. induction L; cbn; lia. Qed.
Lemma hsum_nonneg {A} (f : A -> Z) L : (forall x, In x L -> 0 <= f x) -> 0 <= hsum f L.
Proof. intros H. pose proof (hsum_le (fun _ => 0) f L H) as X. rewrite hsum_zero in X. exact X. Qed.
Lemma hsum_lsum (f : Z -> Z) L : hsum f L = lsum f L.
Proof. induction L as [|x r IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma hsum_map {A B} (f : B -> Z) (g : A -> B) L : hsum f (map g L) = hsum (fun x => f (g x)) L.
Proof. induction L as [|x r IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma hsum_concat {A} (f : A -> Z) (LL : list (list A)) : hsum f (concat LL) = hsum (hsum f) LL.
Proof. induction LL as [|l r IH]; cbn; [reflexivity|]. rewrite hsum_app, IH. reflexivity. Qed.
Lemma hsum_swap {A B} (f : A -> B -> Z) (L1 : list A) (L2 : list B) :
  hsum (fun x => hsum (f x) L2) L1 = hsum (fun y => hsum (fun x => f x y) L1) L2.
Proof.
  induction L1 as [|x r IH]; cbn.
  - symmetry. apply hsum_zero.
  - rewrite IH, <- hsum_add. reflexivity.
Qed.

(** ** [oeval] *)
Lemma oeval_app b l1 l2 : oeval b (l1 ++ l2) = oeval b l1 + oeval b l2.
Proof. induction l1 as [|[v a] r IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.
Lemma oeval_hsum b l : oeval b l = hsum (fun va => snd va * oval b (fst va)) l.
Proof. induction l as [|[v a] r IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma oeval_cat {A} b (f : A -> list (ovar * Z)) (L : list A) :
  oeval b (cat (map f L)) = hsum (fun x => oeval b (f x)) L.
Proof.
  unfold cat. induction L as [|x r IH]; cbn; [reflexivity|]. rewrite oeval_app, IH. reflexivity.
Qed.
Lemma oeval_scale b c l : oeval b (scale c l) = c * oeval b l.
Proof. unfold scale. induction l as [|[v a] r IH]; cbn; [lia|]. rewrite IH. lia. Qed.
Lemma oeval_map1 {A} b (v : A -> ovar) (L : list A) :
  oeval b (map (fun x => (v x, 1)) L) = hsum (fun x => oval b (v x)) L.
Proof. induction L as [|x r IH]; cbn [map oeval hsum]; [reflexivity|]. rewrite IH. lia. Qed.

(** ** a sum over code lengths collapses to a sum over codes *)
Lemma zrange_in' lo n x : In x (zrange lo n) <-> lo <= x < lo + Z.of_nat n.
Proof.
  unfold zrange. rewrite in_map_iff. split.
  - intros (k & <- & Hk). apply in_seq in Hk. lia.
  - intros H. exists (Z.to_nat (x - lo)). split; [lia|]. apply in_seq. lia.
Qed.

Lemma hsum_point (Ls : list Z) (v w : Z) : NoDup Ls -> In v Ls -> hsum (fun l => if v =? l then w else 0) Ls = w.
Proof.
  induction Ls as [|x r IH]; cbn; intros ND I; [contradiction|]. inversion ND as [|x0 r0 NI ND']; subst.
  destruct I as [E|I].
  - subst x. rewrite Z.eqb_refl. rewrite (hsum_ext _ (fun _ => 0)); [rewrite hsum_zero; lia|].
    intros l Il. destruct (Z.eqb_spec v l); [subst; contradiction|reflexivity].
  - destruct (Z.eqb_spec v x); [subst; contradiction|]. rewrite IH; auto.
Qed.

Lemma hsum_point_out (Ls : list Z) (v w : Z) : ~ In v Ls -> hsum (fun l => if v =? l then w else 0) Ls = 0.
Proof.
  intros N. rewrite (hsum_ext _ (fun _ => 0)); [apply hsum_zero|]. intros l Il. destruct (Z.eqb_spec v l); [subst; contradiction|reflexivity].
Qed.

(** the general shape: for codes [C], a predicate [P], a length [len], a weight [w] *)
Lemma lens_collapse (Ls C : list Z) (P : Z -> bool) (len w : Z -> Z) :
  NoDup Ls -> (forall c, In c C -> P c = true -> In (len c) Ls) ->
  hsum (fun l => lsum (fun c => if P c && (len c =? l) then w c else 0) C) Ls = lsum (fun c => if P c then w c else 0) C.
Proof.
  intros ND H. rewrite <- !hsum_lsum. rewrite (hsum_ext _ (fun l => hsum (fun c => if P c && (len c =? l) then w c else 0) C))
    by (intros; rewrite hsum_lsum; reflexivity).
  rewrite hsum_swap. apply hsum_ext. intros c Ic. destruct (P c) eqn:Pc; cbn.
  - apply hsum_point; [exact ND|]. apply H; assumption.
  - apply hsum_zero.
Qed.

Lemma zrange_nodup' lo n : NoDup (zrange lo n).
Proof. unfold zrange. apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup]. intros x y _ _ E. lia. Qed.

(** ** the class tables, by computation *)
Lemma lclasses_cover : concat (map (fun k => lc_codes (lcl k)) (ks nLC)) = zrange 0 286.
Proof. vm_compute. reflexivity. Qed.
Lemma lclasses_lit : concat (map (fun k => if is_lit k then lc_codes (lcl k) else []) (ks nLC)) = zrange 0 256.
Proof. vm_compute. reflexivity. Qed.
Lemma lclasses_len : concat (map (fun k => if is_len k then lc_codes (lcl k) else []) (ks nLC)) = zrange 257 29.
Proof. vm_compute. reflexivity. Qed.
Lemma dclasses_cover : concat (map (fun k => dc_codes (dcl k)) (ks nDC)) = zrange 0 30.
Proof. vm_compute. reflexivity. Qed.

Definition lc_tab_ok : bool :=
  forallb (fun k => forallb (fun c => (lc_SL (lcl k) =? sl_of_code c)
                                     && (negb (is_len k) || (lc_xl (lcl k) =? xl_of_lcode c))
                                     && (Bool.eqb (is_eob k) (c =? 256))) (lc_codes (lcl k))) (ks nLC).
Lemma lc_tab : lc_tab_ok = true. Proof. vm_compute. reflexivity. Qed.

Lemma lc_facts k c : In k (ks nLC) -> In c (lc_codes (lcl k)) ->
  lc_SL (lcl k) = sl_of_code c /\ (is_len k = true -> lc_xl (lcl k) = xl_of_lcode c) /\ (is_eob k = true <-> c = 256).
Proof.
  intros Ik Ic. pose proof lc_tab as T. unfold lc_tab_ok in T. rewrite forallb_forall in T.
  specialize (T k Ik). rewrite forallb_forall in T. specialize (T c Ic).
  apply andb_true_iff in T as [T T3]. apply andb_true_iff in T as [T1 T2].
  apply Z.eqb_eq in T1. split; [exact T1|]. split.
  - intros L. rewrite L in T2. cbn in T2. apply Z.eqb_eq. exact T2.
  - apply Bool.eqb_prop in T3. rewrite T3. split; intros E; [apply Z.eqb_eq; exact E|apply Z.eqb_eq in E; exact E].
Qed.

Definition dc_tab_ok : bool :=
  forallb (fun k => forallb (fun d => dc_xd (dcl k) =? xd_of_dcode d) (dc_codes (dcl k))) (ks nDC).
Lemma dc_tab : dc_tab_ok = true. Proof. vm_compute. reflexivity. Qed.
Lemma dc_facts k d : In k (ks nDC) -> In d (dc_codes (dcl k)) -> dc_xd (dcl k) = xd_of_dcode d.
Proof.
  intros Ik Id. pose proof dc_tab as T. unfold dc_tab_ok in T. rewrite forallb_forall in T.
  specialize (T k Ik). rewrite forallb_forall in T. specialize (T d Id). apply Z.eqb_eq. exact T.
Qed.

Lemma ks_in k n : In k (ks n) <-> (k < n)%nat.
Proof. unfold ks. rewrite in_seq. lia. Qed.

(** sums over the classes' codes are sums over the code range *)
Lemma lsum_lclasses (f : Z -> Z) : hsum (fun k => lsum f (lc_codes (lcl k))) (ks nLC) = lsum f (zrange 0 286).
Proof. rewrite <- lclasses_cover, <- hsum_lsum, hsum_concat, hsum_map. apply hsum_ext. intros. rewrite hsum_lsum. reflexivity. Qed.
Lemma lsum_lclasses_lit (f : Z -> Z) :
  hsum (fun k => if is_lit k then lsum f (lc_codes (lcl k)) else 0) (ks nLC) = lsum f (zrange 0 256).
Proof.
  rewrite <- lclasses_lit, <- hsum_lsum, hsum_concat, hsum_map. apply hsum_ext. intros k _.
  destruct (is_lit k); cbn; [rewrite hsum_lsum; reflexivity|reflexivity].
Qed.
Lemma lsum_lclasses_len (f : Z -> Z) :
  hsum (fun k => if is_len k then lsum f (lc_codes (lcl k)) else 0) (ks nLC) = lsum f (zrange 257 29).
Proof.
  rewrite <- lclasses_len, <- hsum_lsum, hsum_concat, hsum_map. apply hsum_ext. intros k _.
  destruct (is_len k); cbn; [rewrite hsum_lsum; reflexivity|reflexivity].
Qed.
Lemma lsum_dclasses (f : Z -> Z) : hsum (fun k => lsum f (dc_codes (dcl k))) (ks nDC) = lsum f (zrange 0 30).
Proof. rewrite <- dclasses_cover, <- hsum_lsum, hsum_concat, hsum_map. apply hsum_ext. intros. rewrite hsum_lsum. reflexivity. Qed.

Lemma lcl_codes_range k c : In k (ks nLC) -> In c (lc_codes (lcl k)) -> 0 <= c < 286.
Proof.
  intros Ik Ic. assert (In c (zrange 0 286)).
  { rewrite <- lclasses_cover. apply in_concat. exists (lc_codes (lcl k)). split; [|exact Ic]. apply (in_map (fun k => lc_codes (lcl k))). exact Ik. }
  apply zrange_in' in H. lia.
Qed.
Lemma dcl_codes_range k d : In k (ks nDC) -> In d (dc_codes (dcl k)) -> 0 <= d < 30.
Proof.
  intros Ik Id. assert (In d (zrange 0 30)).
  { rewrite <- dclasses_cover. apply in_concat. exists (dc_codes (dcl k)). split; [|exact Id]. apply (in_map (fun k => dc_codes (dcl k))). exact Ik. }
  apply zrange_in' in H. lia.
Qed.
