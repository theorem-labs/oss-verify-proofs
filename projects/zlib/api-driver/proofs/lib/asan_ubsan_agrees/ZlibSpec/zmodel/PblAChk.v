(*         (lane A, P3;           ): the Farkas certificate checker for the bl tree's overflow repair, and its
   soundness. For a profile h (the optimal depths, sorted), its repair r = REP 7 h (HuffSpec.bt_pen's repaired
   lengths), a comparison q and frequencies f (sorted down, all >= 1, h optimal against every valid code p), a
   certificate (D, sort multipliers, ylow, p multipliers) with D (r - q) <= V pointwise and -ylow < (A + 1) D gives
   sum f (r - q) <= A (the allowance; the tables meet A = 0), where V = sum of the multiplied rows:
     sort row (i, y): y (f_{i+1} - f_i) <= 0;  low row: -ylow f_{K-1} <= -ylow;  p row (p, y): y (f.h - f.p) <= 0.
   The checker re-checks every p it uses (length K, depths 0..15, Kraft <= 1), so it trusts nothing in the tables.
   chk_tab runs it over ovf K (PblAProf) aligned with a table of certificates; p3_core is the closed statement. *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface HuffTree HuffBuild HuffPen PblAProf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition zat (l : list Z) (j : Z) : Z := nth (Z.to_nat j) l 0.
Definition jsum (K : Z) (g : Z -> Z) : Z := zsum (map g (ziota 0 (Z.to_nat K))).

(** zlib's repaired lengths of a sorted profile, the exact term of bt_pen's last conjunct *)
Definition REP (ML : Z) (h : list Z) : list Z :=
  lens_asc (arr_get (arepair (Z.to_nat (zsum (map (fun x => 2 ^ (ML - x)) (map (fun x => Z.min x ML) h)) - 2 ^ ML))
                             ML (bc_of (map (fun x => Z.min x ML) h)))) ML.

Record pcert : Type := PC { pD : Z; pys : list (Z * Z); pyl : Z; pps : list (Z * Z) }.

Definition sortc (i y j : Z) : Z := if j =? i + 1 then y else if j =? i then - y else 0.
Definition lowc (K y j : Z) : Z := if j =? K - 1 then - y else 0.
Definition pget (P : list (list Z)) (i : Z) : list Z := nth (Z.to_nat i) P [].

Definition Vat (K : Z) (h : list Z) (P : list (list Z)) (c : pcert) (j : Z) : Z :=
  zsum (map (fun iy => sortc (fst iy) (snd iy) j) (pys c)) + lowc K (pyl c) j
  + zsum (map (fun py => snd py * (zat h j - zat (pget P (fst py)) j)) (pps c)).

Definition pvalid (K : Z) (p : list Z) : bool :=
  (zlen p =? K) && forallb (fun x => (0 <=? x) && (x <=? 15)) p && (zsum (map (fun x => 2 ^ (15 - x)) p) <=? 2 ^ 15).

Definition chk (A K : Z) (h r q : list Z) (P : list (list Z)) (c : pcert) : bool :=
  (0 <? pD c)
  && forallb (fun iy => (0 <=? fst iy) && (fst iy + 1 <? K) && (0 <=? snd iy)) (pys c)
  && (0 <=? pyl c)
  && forallb (fun py => (0 <=? snd py) && pvalid K (pget P (fst py))) (pps c)
  && forallb (fun j => pD c * (zat r j - zat q j) <=? Vat K h P c j) (ziota 0 (Z.to_nat K))
  && (- pyl c <? (A + 1) * pD c).

(* ---- sums over 0 .. K-1 ---- *)

Lemma jsum_add : forall K g1 g2, jsum K (fun j => g1 j + g2 j) = jsum K g1 + jsum K g2.
Proof. intros. unfold jsum. apply zsum_map_add. Qed.

Lemma jsum_mul : forall K a g, jsum K (fun j => a * g j) = a * jsum K g.
Proof. intros. unfold jsum. apply zsum_map_mul. Qed.

Lemma jsum_ext : forall K g1 g2, (forall j, 0 <= j < K -> g1 j = g2 j) -> jsum K g1 = jsum K g2.
Proof.
  intros K g1 g2 H. unfold jsum. apply zsum_map_ext. intros j Hj. apply ziota_In in Hj. apply H. lia.
Qed.

Lemma jsum_le : forall K g1 g2, (forall j, 0 <= j < K -> g1 j <= g2 j) -> jsum K g1 <= jsum K g2.
Proof.
  intros K g1 g2 H. unfold jsum. apply zsum_map_le. intros j Hj. apply ziota_In in Hj. apply H. lia.
Qed.

Lemma zsum_ind_gen : forall (g : Z -> Z) a c n b,
  zsum (map (fun j => g j * (if j =? a then c else 0)) (ziota b n))
  = if (b <=? a) && (a <? b + Z.of_nat n) then g a * c else 0.
Proof.
  intros g a c n. induction n as [|n IH]; intros b; cbn [ziota map zsum].
  - destruct ((b <=? a) && (a <? b + Z.of_nat 0)) eqn:E; [|lia].
    apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
  - rewrite IH. destruct (Z.eqb_spec b a) as [->|NE].
    + replace ((a + 1 <=? a) && (a <? a + 1 + Z.of_nat n)) with false by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
      replace ((a <=? a) && (a <? a + Z.of_nat (S n))) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      lia.
    + destruct ((b + 1 <=? a) && (a <? b + 1 + Z.of_nat n)) eqn:E1;
      destruct ((b <=? a) && (a <? b + Z.of_nat (S n))) eqn:E2; try lia;
      repeat match goal with
             | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
             | H : (_ && _) = false |- _ => apply andb_false_iff in H as [?|?]
             | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
             | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
             | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
             | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
             end; lia.
Qed.

Lemma jsum_ind : forall K g a c, 0 <= a < K -> jsum K (fun j => g j * (if j =? a then c else 0)) = g a * c.
Proof.
  intros K g a c Ha. unfold jsum. rewrite zsum_ind_gen.
  replace ((0 <=? a) && (a <? 0 + Z.of_nat (Z.to_nat K))) with true; [reflexivity|].
  symmetry. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
Qed.

Lemma zsum_map_zero : forall {A} (g : A -> Z) l, (forall x, In x l -> g x = 0) -> zsum (map g l) = 0.
Proof.
  intros A g l. induction l as [|x l IH]; intros H; cbn [map zsum]; [reflexivity|].
  rewrite H by now left. rewrite IH by (intros; apply H; now right). reflexivity.
Qed.

Lemma zsum_map_nonpos : forall {A} (g : A -> Z) l, (forall x, In x l -> g x <= 0) -> zsum (map g l) <= 0.
Proof.
  intros A g l. induction l as [|x l IH]; intros H; cbn [map zsum]; [lia|].
  specialize (H x (or_introl eq_refl)) as Hx. specialize (IH (fun y Hy => H y (or_intror Hy))). lia.
Qed.

Lemma jsum_swap : forall {A} K (g : Z -> Z) (G : A -> Z -> Z) (L : list A),
  jsum K (fun j => g j * zsum (map (fun x => G x j) L)) = zsum (map (fun x => jsum K (fun j => g j * G x j)) L).
Proof.
  intros A K g G L. induction L as [|x L IH]; cbn [map zsum].
  - unfold jsum. apply zsum_map_zero. intros. lia.
  - rewrite <- IH, <- jsum_add. apply jsum_ext. intros. lia.
Qed.

Lemma zat_In : forall f j, 0 <= j < zlen f -> In (zat f j) f.
Proof. intros f j Hj. unfold zat, zlen in *. apply nth_In. lia. Qed.

(* ---- the soundness of one certificate ---- *)

Theorem chk_sound : forall A K h r q P c f,
  chk A K h r q P c = true -> 1 <= K -> zlen f = K ->
  noninc f -> (forall x, In x f -> 1 <= x) ->
  (forall p, pvalid K p = true -> jsum K (fun j => zat f j * zat h j) <= jsum K (fun j => zat f j * zat p j)) ->
  jsum K (fun j => zat f j * (zat r j - zat q j)) <= A.
Proof.
  intros A K h r q P c f CH K1 LF NI F1 OPT.
  unfold chk in CH. repeat rewrite andb_true_iff in CH.
  destruct CH as [[[[[D0 YS] YL] PS] PT] BD].
  apply Z.ltb_lt in D0. apply Z.leb_le in YL. apply Z.ltb_lt in BD.
  rewrite forallb_forall in YS, PS, PT.
  assert (FJ : forall j, 0 <= j < K -> 1 <= zat f j) by (intros j Hj; apply F1, zat_In; lia).
  (* D * lhs <= sum f V *)
  assert (S1 : pD c * jsum K (fun j => zat f j * (zat r j - zat q j)) <= jsum K (fun j => zat f j * Vat K h P c j)).
  { rewrite <- jsum_mul. apply jsum_le. intros j Hj.
    assert (Hp : pD c * (zat r j - zat q j) <= Vat K h P c j).
    { apply Z.leb_le. apply PT. apply ziota_In. lia. }
    specialize (FJ j Hj). nia. }
  (* split sum f V into the three kinds of rows *)
  assert (S2 : jsum K (fun j => zat f j * Vat K h P c j)
               = zsum (map (fun iy => jsum K (fun j => zat f j * sortc (fst iy) (snd iy) j)) (pys c))
                 + jsum K (fun j => zat f j * lowc K (pyl c) j)
                 + zsum (map (fun py => jsum K (fun j => zat f j * (snd py * (zat h j - zat (pget P (fst py)) j)))) (pps c))).
  { rewrite <- !jsum_swap, <- !jsum_add. apply jsum_ext. intros j Hj. unfold Vat. lia. }
  (* sort rows *)
  assert (S3 : zsum (map (fun iy => jsum K (fun j => zat f j * sortc (fst iy) (snd iy) j)) (pys c)) <= 0).
  { apply zsum_map_nonpos. intros [i y] Hiy.
    specialize (YS (i, y) Hiy). cbn [fst snd] in *. repeat rewrite andb_true_iff in YS.
    destruct YS as [[I0 I1] Y0]. apply Z.leb_le in I0. apply Z.ltb_lt in I1. apply Z.leb_le in Y0.
    assert (E : jsum K (fun j => zat f j * sortc i y j)
                = jsum K (fun j => zat f j * (if j =? i + 1 then y else 0)) + jsum K (fun j => zat f j * (if j =? i then - y else 0))).
    { rewrite <- jsum_add. apply jsum_ext. intros j _. unfold sortc.
      destruct (Z.eqb_spec j (i + 1)), (Z.eqb_spec j i); lia. }
    rewrite E, !jsum_ind by lia.
    assert (zat f (i + 1) <= zat f i).
    { unfold zat. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply noninc_nth; [exact NI| lia| unfold zlen in LF; lia]. }
    nia. }
  (* the low row *)
  assert (S4 : jsum K (fun j => zat f j * lowc K (pyl c) j) <= - pyl c).
  { unfold lowc. rewrite jsum_ind by lia. specialize (FJ (K - 1) ltac:(lia)). nia. }
  (* p rows *)
  assert (S5 : zsum (map (fun py => jsum K (fun j => zat f j * (snd py * (zat h j - zat (pget P (fst py)) j)))) (pps c)) <= 0).
  { apply zsum_map_nonpos. intros [pi y] Hpy.
    specialize (PS (pi, y) Hpy). cbn [fst snd] in *. apply andb_true_iff in PS as [Y0 PV]. apply Z.leb_le in Y0.
    specialize (OPT _ PV).
    assert (E : jsum K (fun j => zat f j * (y * (zat h j - zat (pget P pi) j)))
                = y * jsum K (fun j => zat f j * zat h j) + (- y) * jsum K (fun j => zat f j * zat (pget P pi) j)).
    { rewrite <- !jsum_mul, <- jsum_add. apply jsum_ext. intros. lia. }
    rewrite E. nia. }
  nia.
Qed.

(* ---- a table of certificates aligned with ovf K ---- *)

Definition chk_tab (A ML K : Z) (q : list Z) (cs : list pcert) : bool :=
  let P := profiles K in
  let H := ovf K in
  Nat.eqb (length H) (length cs) && forallb (fun hc => chk A K (fst hc) (REP ML (fst hc)) q P (snd hc)) (combine H cs).

Lemma In_combine_l : forall {A B} (l : list A) (m : list B) x,
  length l = length m -> In x l -> exists y, In (x, y) (combine l m).
Proof.
  intros A B l. induction l as [|a l IH]; intros m x LM Hx; [destruct Hx|].
  destruct m as [|b m]; [discriminate|]. cbn in LM |- *.
  destruct Hx as [<-|Hx]; [exists b; now left|].
  destruct (IH m x ltac:(lia) Hx) as (y & Hy). exists y. now right.
Qed.

Lemma chk_tab_ok : forall A ML K q cs h, chk_tab A ML K q cs = true -> In h (ovf K) ->
  exists c, chk A K h (REP ML h) q (profiles K) c = true.
Proof.
  intros A ML K q cs h CT Hh. unfold chk_tab in CT. apply andb_true_iff in CT as [LN AL].
  apply Nat.eqb_eq in LN. destruct (In_combine_l _ _ _ LN Hh) as (c & Hc).
  exists c. rewrite forallb_forall in AL. exact (AL _ Hc).
Qed.

(** the closed statement over a family of tables, one per K = 9 .. Kmax (tabs's K-th entry at index K - 9) *)
Definition chk_all (A ML Kmax : Z) (SR : list Z) (tabs : list (list pcert)) : bool :=
  forallb (fun K => chk_tab A ML K (firstn (Z.to_nat K) SR) (nth (Z.to_nat (K - 9)) tabs [])) (ziota 9 (Z.to_nat (Kmax - 8))).

Theorem p3_core : forall A ML Kmax SR tabs, chk_all A ML Kmax SR tabs = true ->
  forall K h f, 9 <= K <= Kmax -> zlen h = K -> nondec h -> (forall x, In x h -> 1 <= x <= K - 1) ->
  zsum (map (fun x => 2 ^ (K - x)) h) = 2 ^ K -> (exists x, In x h /\ 8 <= x) ->
  zlen f = K -> noninc f -> (forall x, In x f -> 1 <= x) ->
  (forall p, pvalid K p = true -> jsum K (fun j => zat f j * zat h j) <= jsum K (fun j => zat f j * zat p j)) ->
  jsum K (fun j => zat f j * (zat (REP ML h) j - zat (firstn (Z.to_nat K) SR) j)) <= A.
Proof.
  intros A ML Kmax SR tabs CA K h f KR LH ND RG KF X8 LF NI F1 OPT.
  unfold chk_all in CA. rewrite forallb_forall in CA.
  specialize (CA K ltac:(apply ziota_In; lia)).
  destruct (chk_tab_ok _ _ _ _ _ h CA (ovf_complete K h ltac:(lia) LH ND RG KF X8)) as (c & Hc).
  exact (chk_sound A K h _ _ _ c f Hc ltac:(lia) LF NI F1 OPT).
Qed.

(* ---- insertion sort, for the sorted reference lengths ---- *)

Fixpoint zinsert (x : Z) (l : list Z) : list Z :=
  match l with [] => [x] | y :: r => if x <=? y then x :: l else y :: zinsert x r end.
Fixpoint zisort (l : list Z) : list Z := match l with [] => [] | x :: r => zinsert x (zisort r) end.

Lemma zinsert_perm : forall x l, Permutation (zinsert x l) (x :: l).
Proof.
  intros x l. induction l as [|y l IH]; cbn; [constructor; constructor|].
  destruct (x <=? y); [reflexivity|].
  eapply perm_trans; [apply perm_skip, IH| apply perm_swap].
Qed.

Lemma zisort_perm : forall l, Permutation (zisort l) l.
Proof.
  induction l as [|x l IH]; cbn; [constructor|].
  eapply perm_trans; [apply zinsert_perm| apply perm_skip, IH].
Qed.

Lemma zinsert_In : forall x l y, In y (zinsert x l) -> y = x \/ In y l.
Proof.
  intros x l y H. apply (Permutation_in _ (zinsert_perm x l)) in H. destruct H as [<-|H]; [now left| now right].
Qed.

Lemma zinsert_nondec : forall x l, nondec l -> nondec (zinsert x l).
Proof.
  intros x l. induction l as [|y l IH]; intros ND; cbn; [split; exact I|].
  destruct (Z.leb_spec x y) as [LE|GT].
  - apply nondec_cons; [exact ND|]. intros z [<-|Hz]; [lia|].
    apply nondec_cons_inv in ND as [_ Hy]. specialize (Hy z Hz). lia.
  - apply nondec_cons_inv in ND as [ND Hy]. apply nondec_cons; [exact (IH ND)|].
    intros z Hz. apply zinsert_In in Hz as [->|Hz]; [lia| exact (Hy z Hz)].
Qed.

Lemma zisort_nondec : forall l, nondec (zisort l).
Proof. induction l as [|x l IH]; cbn; [exact I| apply zinsert_nondec, IH]. Qed.
