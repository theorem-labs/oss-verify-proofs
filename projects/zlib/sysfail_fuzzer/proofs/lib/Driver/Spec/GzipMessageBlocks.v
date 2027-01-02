(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From stdpp Require Import list.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA LibBlkMapKeepA.
Import ListNotations.
Open Scope Z_scope.
Local Notation block := (AsanCtrl.aptr * Z * Z)%type.
Local Notation table := (list (N * (AsanCtrl.aptr * Z))).
Lemma existing_before (bl : table) (x : N) e n :
  ZHooksD.blk_lookup x bl = Some e -> List.Forall (fun r => Z.of_N (fst r) < n) bl -> Z.of_N x < n.
Proof.
  induction bl as [|[i v] rest IH]; simpl; [discriminate|]. destruct (N.eqb_spec i x) as [->|neq].
  - intros _ H. inversion H; subst. assumption.
  - intros entry H. apply IH; [exact entry|inversion H; assumption].
Qed.

Lemma add (bl : table) (LBL : list block) (fresh : block) n size g err out :
  let id := Z.to_N n in let old := bmapA bl LBL in
  let bl' := (id,(fst (fst fresh),size)) :: bl in let new := bmapA bl' (fresh::LBL) in
  gz_msg g = GzNoMsg -> 0 <= n -> List.Forall (fun r => Z.of_N (fst r) < n) bl -> lbl_relA bl LBL ->
  gz_in_heapA old g LBL -> (forall k, List.In k LBL -> fst (fst fresh) <> fst (fst k)) ->
  new id = Some fresh /\ (forall b k, old b = Some k -> new b = Some k) /\
  (forall b v, ZHooksD.blk_lookup b bl = Some v -> ZHooksD.blk_lookup b bl' = Some v) /\
  gz_in_heapA new (gz_set_errmsg err (GzMsg id out) g) (fresh::LBL).
Proof.
  intros id old bl' new no_old positive ids paired (nd & listed & injective) separate.
  assert (young : forall b v, ZHooksD.blk_lookup b bl = Some v -> b <> id).
  { intros b v valid ->. pose proof (existing_before _ _ _ _ valid ids) as smaller.
    unfold id in smaller. rewrite Z2N.id in smaller by lia. lia. }
  assert (old_id : forall b k, old b = Some k -> b <> id).
  { intros b k valid. exact (young b _ (bmapA_lookup _ _ _ _ paired valid)). }
  assert (new_at : new id = Some fresh) by (unfold new, bl'; cbn [bmapA]; now rewrite N.eqb_refl).
  assert (preserved : forall b k, old b = Some k -> new b = Some k).
  { intros b k old_at. unfold new,bl'. cbn [bmapA]. destruct (N.eqb_spec id b) as [->|diff]; [exfalso; exact (old_id b k old_at eq_refl)|exact old_at]. }
  split; [exact new_at|]. split; [exact preserved|]. split.
  - intros b v valid. unfold bl'. cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec id b) as [->|]; [exfalso; exact (young b v valid eq_refl)|exact valid].
  - assert (perm : Permutation (id :: gz_blks g) (gz_blks (gz_set_errmsg err (GzMsg id out) g))).
    { unfold gz_blks. rewrite no_old. cbn [gz_set_errmsg gz_set_err gz_set_msg gz_self gz_path_blk gz_in gz_out gz_strm gz_msg app].
      rewrite !app_assoc. match goal with |- Permutation (id :: ?a :: ?b :: ?l ++ ?r) _ => exact (Permutation_middle (a :: b :: l) r id) end. }
    assert (fresh_in : ~ List.In id (gz_blks g)).
    { intros seen. destruct (listed id seen) as (k & lookup & _). exact (old_id _ _ lookup eq_refl). }
    assert (cases : forall b, List.In b (gz_blks (gz_set_errmsg err (GzMsg id out) g)) -> id = b \/ List.In b (gz_blks g)).
    { intros b inside. exact (Permutation_in b (Permutation_sym perm) inside). }
    split; [apply NoDup_ListNoDup; apply (Permutation_NoDup perm); constructor; [exact fresh_in|now apply NoDup_ListNoDup]|]. split.
    + intros b present. destruct (cases b present) as [<-|existing].
      * exists fresh. split; [exact new_at|now left].
      * destruct (listed b existing) as (k & at_b & member). exists k. split; [exact (preserved _ _ at_b)|now right].
    + intros b1 b2 k1 k2 has1 has2 at1 at2 eq.
      destruct (cases b1 has1) as [<-|old1], (cases b2 has2) as [<-|old2]; [reflexivity| | |].
      * rewrite new_at in at1. injection at1 as <-. destruct (listed b2 old2) as (k & orig & member).
        rewrite (preserved _ _ orig) in at2. injection at2 as <-. contradiction (separate _ member).
      * rewrite new_at in at2. injection at2 as <-. destruct (listed b1 old1) as (k & orig & member).
        rewrite (preserved _ _ orig) in at1. injection at1 as <-. exfalso. exact (separate _ member (eq_sym eq)).
      * destruct (listed b1 old1) as (x & orig1 & _), (listed b2 old2) as (y & orig2 & _).
        rewrite (preserved _ _ orig1) in at1. rewrite (preserved _ _ orig2) in at2. injection at1 as <-. injection at2 as <-.
        exact (injective b1 b2 x y old1 old2 orig1 orig2 eq).
Qed.

 
Lemma ranges : forall (g : gzst) (err : Z) (b : N) (s : list Z),
  gz_ranges g -> gz_s32 err -> Forall (fun c => 0 < c < 256) s -> gz_ranges (gz_set_errmsg err (GzMsg b s) g).
Proof.
  intros g err b s Hr He Hs. unfold gz_ranges, gz_bytes_ok, gz_posbound in *.
  cbn [gz_set_errmsg gz_set_msg gz_set_err gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how
       gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
       gz_path gz_msg gz_in gz_out].
  repeat match goal with | H : _ /\ _ |- _ => destruct H end.
  repeat first [assumption|split].
Qed.

 
Lemma owned : forall (g : gzst) (err : Z) (b : N) (s : list Z) (b0 : N),
  gz_msg g = GzNoMsg -> In b0 (gz_ownedA (gz_set_errmsg err (GzMsg b s) g)) -> b0 = b \/ In b0 (gz_ownedA g).
Proof.
  intros g err b s b0 Em H. unfold gz_ownedA, gz_blks in *. rewrite Em. cbn in H |- *.
  destruct H as [H|H]; [right; left; exact H|].
  destruct (in_app_or _ _ _ H) as [H1|H1]; [right; right; apply in_or_app; left; exact H1|].
  destruct (in_app_or _ _ _ H1) as [H2|H2]; [right; right; apply in_or_app; right; apply in_or_app; left; exact H2|].
  destruct H2 as [H2|H2]; [left; symmetry; exact H2|].
  right; right; apply in_or_app; right; apply in_or_app; right; exact H2.
Qed.
