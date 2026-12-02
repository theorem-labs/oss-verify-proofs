(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation byte := (bv 8).
#[local] Abbreviation b0 := (Z_to_bv 8 0).

Lemma nth_skipn_r : forall (A : Type) (l : list A) (i j : nat) (d : A), nth i (skipn j l) d = nth (j + i) l d.
Proof.
  intros A l i j. revert l. induction j as [|j IH]; intros l d; [reflexivity|].
  destruct l as [|x l]; [destruct i; reflexivity|]. cbn [skipn]. rewrite IH. reflexivity.
Qed.

Lemma nth_firstn_r : forall (A : Type) (l : list A) (i n : nat) (d : A), (i < n)%nat -> nth i (firstn n l) d = nth i l d.
Proof.
  intros A l. induction l as [|x l IH]; intros i n d H.
  - destruct n; reflexivity.
  - destruct n as [|n]; [lia|]. destruct i as [|i]; [reflexivity|]. cbn [firstn nth]. apply IH. lia.
Qed.

Lemma nth_zbytes : forall (l : list Z) (j : nat), nth j (GzStateP.zbytes l) b0 = Z_to_bv 8 (nth j l 0).
Proof. intros l j. unfold GzStateP.zbytes. apply (map_nth (Z_to_bv 8) l 0 j). Qed.

 
Lemma window_eq : forall (X Y : list byte) (lo n : nat), (lo + n <= length X)%nat -> (lo + n <= length Y)%nat ->
  (forall j, (lo <= j < lo + n)%nat -> nth j X b0 = nth j Y b0) -> firstn n (skipn lo X) = firstn n (skipn lo Y).
Proof.
  intros X Y lo n HX HY HA. apply (nth_ext _ _ b0 b0).
  - rewrite !length_firstn, !length_skipn. lia.
  - intros k Hk. rewrite length_firstn, length_skipn in Hk.
    rewrite !nth_firstn_r by lia. rewrite !nth_skipn_r. apply HA. lia.
Qed.

Lemma map_firstn_skipn : forall (A B : Type) (f : A -> B) (n k : nat) (l : list A),
  map f (firstn n (skipn k l)) = firstn n (skipn k (map f l)).
Proof.
  intros A B f n k. revert n. induction k as [|k IH]; intros n l.
  - change (map f (firstn n l) = firstn n (map f l)).
    revert l. induction n as [|n IHn]; intros l; [reflexivity|].
    destruct l as [|x l]; [reflexivity|]. cbn [firstn map]. f_equal. apply IHn.
  - destruct l as [|x l]; [destruct n; reflexivity|]. cbn [skipn map]. apply IH.
Qed.

 
Lemma live_after_load : forall (ii bs : list Z) (E J1 J2 : list byte) (q ai : nat),
  (ai + length bs <= length ii)%nat -> (q + ai <= length ii)%nat -> length E = length ii ->
  length J1 = q -> E = J1 ++ GzStateP.zbytes (firstn ai (skipn q ii)) ++ J2 ->
  firstn ai (skipn q (GzStateP.zbytes (firstn ai ii) ++ GzStateP.zbytes bs ++ skipn (length bs) (skipn ai E)))
  = GzStateP.zbytes (firstn ai (skipn q (GzReadM.write_at ii ai bs))).
Proof.
  intros ii bs E J1 J2 q ai H1 H2 HEL HJ1 HE.
  rewrite (GzReadFacts.write_at_eq ii ai bs H1).
  unfold GzStateP.zbytes in *.
  rewrite map_firstn_skipn.
  assert (LP : length (firstn ai ii) = ai) by (rewrite length_firstn; lia).
  assert (LC : length (map (Z_to_bv 8) (firstn ai ii ++ bs)) = (ai + length bs)%nat)
    by (rewrite length_map, length_app, LP; reflexivity).
  apply window_eq.
  - rewrite !length_app, !length_map, !length_skipn, LP. lia.
  - rewrite !length_map, !length_app, !length_skipn, LP. lia.
  - intros j Hj. rewrite skipn_skipn.
    rewrite (app_assoc (map (Z_to_bv 8) (firstn ai ii)) (map (Z_to_bv 8) bs)).
    rewrite <- (map_app (Z_to_bv 8) (firstn ai ii) bs).
    rewrite (app_assoc (firstn ai ii) bs (skipn (ai + length bs) ii)).
    rewrite (map_app (Z_to_bv 8) (firstn ai ii ++ bs)).
    destruct (Nat.lt_ge_cases j (ai + length bs)) as [Hlt | Hge].
    + rewrite !app_nth1 by (rewrite LC; exact Hlt). reflexivity.
    + rewrite !app_nth2 by (rewrite LC; exact Hge). rewrite LC.
      rewrite nth_skipn_r, map_nth, nth_skipn_r.
      replace (length bs + ai + (j - (ai + length bs)))%nat with j by lia.
      replace (ai + length bs + (j - (ai + length bs)))%nat with j by lia.
       
      rewrite HE. rewrite app_nth2 by lia. rewrite app_nth1.
      2: { rewrite length_map, length_firstn, length_skipn. lia. }
      rewrite map_nth, nth_firstn_r by lia. rewrite nth_skipn_r. f_equal. f_equal. lia.
Qed.
