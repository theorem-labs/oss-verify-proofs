(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
Import ListNotations.

Local Lemma disjoint_lists {A} (left right:list A) x : List.NoDup (left++right) -> In x left -> In x right -> False.
Proof.
 induction left as [|y tail ih]; cbn; intros nodup found other; [exact found|].
 inversion nodup as [|? ? absent tail_ok];subst. destruct found as [->|later].
 - apply absent,in_app_iff;now right.
 - exact (ih tail_ok later other).
Qed.

  Lemma lrems_perm : forall F (bl : list (N * (AsanCtrl.aptr * Z))) LBL, lbl_relA bl LBL -> List.NoDup (map fst bl) ->
    exists R, Permutation (R ++ lremsA F bl LBL) LBL /\ (forall b blk, In b F -> bmapA bl LBL b = Some blk -> In blk R).
  Proof.
    induction F as [|b F IH]; intros bl LBL Hr ND; cbn [lremsA].
    - exists []. split; [apply Permutation_refl| intros b blk []].
    - pose proof (lremA_bremA_rel b bl LBL Hr) as Hr'. pose proof (NoDup_bremA b bl ND) as ND'.
      destruct (IH _ _ Hr' ND') as (R' & P' & IN').
      assert (KEEP : forall b0, b0 <> b -> bmapA (bremA b bl) (lremA b bl LBL) b0 = bmapA bl LBL b0).
      { intros b0 NE. rewrite bremA_remove. apply bmapA_rem; [exact ND| exact NE| exact Hr]. }
      destruct (bmapA bl LBL b) as [blk|] eqn:Eb.
      + exists (blk :: R'). split.
        * cbn [app]. etransitivity; [apply perm_skip; exact P'| exact (lremA_perm b bl LBL blk Hr Eb)].
        * intros b0 blk0 [<-|Hb0] Hm; [rewrite Eb in Hm; injection Hm as <-; left; reflexivity|].
          destruct (N.eq_dec b0 b) as [->|NE]; [rewrite Eb in Hm; injection Hm as <-; left; reflexivity|].
          right. apply (IN' b0 blk0 Hb0). rewrite (KEEP b0 NE). exact Hm.
      + exists R'. split.
        * etransitivity; [exact P'| rewrite (lremA_none b bl LBL Hr Eb); apply Permutation_refl].
        * intros b0 blk0 [<-|Hb0] Hm; [rewrite Eb in Hm; discriminate Hm|].
          destruct (N.eq_dec b0 b) as [->|NE]; [rewrite Eb in Hm; discriminate Hm|].
          apply (IN' b0 blk0 Hb0). rewrite (KEEP b0 NE). exact Hm.
  Qed.
  Lemma lrems_notin : forall F (bl : list (N * (AsanCtrl.aptr * Z))) LBL b blk, lbl_relA bl LBL -> List.NoDup (map fst bl) -> List.NoDup LBL ->
    In b F -> bmapA bl LBL b = Some blk -> ~ In blk (lremsA F bl LBL).
  Proof.
    intros F bl LBL b blk Hr ND NDL Hb Hm Hin. destruct (lrems_perm F bl LBL Hr ND) as (R & P & IN).
    apply (disjoint_lists R (lremsA F bl LBL) blk); [| exact (IN b blk Hb Hm)| exact Hin].
    eapply Permutation_NoDup; [symmetry; exact P| exact NDL].
  Qed.
  Lemma lrems_sub : forall F (bl : list (N * (AsanCtrl.aptr * Z))) LBL x, lbl_relA bl LBL -> List.NoDup (map fst bl) ->
    In x (lremsA F bl LBL) -> In x LBL.
  Proof.
    intros F bl LBL x Hr ND Hin. destruct (lrems_perm F bl LBL Hr ND) as (R & P & _).
    eapply Permutation_in; [exact P| apply in_or_app; right; exact Hin].
  Qed.

Lemma bmap_key : forall bl LBL key block, bmapA bl LBL key = Some block -> In key (map fst bl).
Proof.
 induction bl as [|[id v] bl ih];intros [|b blocks] key block found;try discriminate.
 cbn [bmapA] in found. destruct (N.eqb_spec id key) as [->|ne];[now left|].
 right;eapply ih;exact found.
Qed.
Lemma key_for_member : forall bl LBL block, lbl_relA bl LBL -> NoDup (map fst bl) -> In block LBL ->
 exists key,bmapA bl LBL key=Some block.
Proof.
 induction bl as [|[id [p size]] bl ih];intros [|b rest] block rel nd member;try contradiction.
 destruct member as [<-|member].
 - exists id;cbn [bmapA];now rewrite N.eqb_refl.
 - cbn [lbl_relA] in rel. destruct rel as (_ & _ & rel). inversion nd as [|? ? absent nd'];subst.
   destruct (ih rest block rel nd' member) as (key & found).
   assert (ne:id<>key) by (intros ->;apply absent;eapply bmap_key;exact found).
   exists key;cbn [bmapA];rewrite (proj2 (N.eqb_neq _ _) ne);exact found.
Qed.
Lemma brems_keys : forall released bl, NoDup (map fst bl) -> NoDup (map fst (bremsA released bl)).
Proof. induction released;intros bl ok;cbn [bremsA];[exact ok|apply IHreleased,NoDup_bremA;exact ok]. Qed.
Lemma incl_after_free : forall owned freed bl LBL block, incl freed owned -> lbl_relA bl LBL -> NoDup (map fst bl) ->
 NoDup LBL -> In block (lremsA owned bl LBL) -> In block (lremsA freed bl LBL).
Proof.
 intros ow fr bl lbl block subset rel nd unique live.
 pose proof (lrems_sub ow bl lbl block rel nd live) as old.
 destruct (key_for_member bl lbl block rel nd old) as (id & found).
 apply (bmapA_In (bremsA fr bl) (lremsA fr bl lbl) id).
 rewrite bmapA_rems;[exact found|exact nd| |exact rel].
 intros freed. exact (lrems_notin ow bl lbl id block rel nd unique (subset id freed) found live).
Qed.
