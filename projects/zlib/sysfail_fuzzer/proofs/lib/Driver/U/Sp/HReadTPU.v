(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtLawsU ZtHrepU ZtTfpSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HReadTU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

                                                                                                                              
Lemma hd_lookup_in20 : forall (l : list (Z * gz_header)) id g, NoDup (map fst l) -> In (id, g) l -> hd_lookup l id = g.
Proof.
  induction l as [|[i h] l IH]; intros id g ND IN; [destruct IN|]. cbn [map fst] in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [hd_lookup]. destruct IN as [E|IN].
  - injection E as -> ->. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [| apply IH; assumption].
    exfalso. apply (in_map fst) in IN. cbn [fst] in IN.
    first [exact (NI IN)| apply NI; apply elem_of_list_In; exact IN| apply NI; apply list_elem_of_In; exact IN| rewrite elem_of_list_In in NI; exact (NI IN)].
Qed.
Lemma ib_lookup_in20 : forall (l : list (Z * ibufs)) id b, NoDup (map fst l) -> In (id, b) l -> ib_lookup l id = b.
Proof.
  induction l as [|[i h] l IH]; intros id b ND IN; [destruct IN|]. cbn [map fst] in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [ib_lookup]. destruct IN as [E|IN].
  - injection E as -> ->. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [| apply IH; assumption].
    exfalso. apply (in_map fst) in IN. cbn [fst] in IN.
    first [exact (NI IN)| apply NI; apply elem_of_list_In; exact IN| apply NI; apply list_elem_of_In; exact IN| rewrite elem_of_list_In in NI; exact (NI IN)].
Qed.
Lemma flat_map_hd_update20 : forall (f : Z * gz_header -> list (Z * Z)) l id g' r,
  In id (map fst l) -> (forall r, In r (f (id, g')) -> In r (f (id, hd_lookup l id))) ->
  In r (flat_map f (hd_update l id g')) -> In r (flat_map f l).
Proof.
  intros f l id g' r. induction l as [|[i x] l IH]; intros Hid Hf Hr; [destruct Hid|].
  cbn [hd_update hd_lookup map fst In] in *. destruct (Z.eqb_spec i id) as [->|NE].
  - cbn [flat_map] in Hr |- *. apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; apply Hf; exact Hr| right; exact Hr].
  - cbn [flat_map] in Hr |- *. apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; exact Hr| right].
    destruct Hid as [E|Hid]; [exfalso; exact (NE E)|]. exact (IH Hid Hf Hr).
Qed.
Lemma ib_update_in20 : forall (l : list (Z * ibufs)) id v i b, In (i, b) (ib_update l id v) -> (i = id /\ b = v) \/ In (i, b) l.
Proof.
  induction l as [|[j x] l IH]; intros id v i b H; cbn [ib_update In] in *.
  - destruct H as [E|[]]. injection E as -> ->. left. auto.
  - destruct (Z.eqb_spec j id) as [->|NE]; cbn [In] in H.
    + destruct H as [E|H]; [injection E as -> ->; left; auto| right; right; exact H].
    + destruct H as [E|H]; [right; left; exact E|]. destruct (IH id v i b H) as [X|X]; [left; exact X| right; right; exact X].
Qed.
Lemma hd_lookup_update_same20 : forall (l : list (Z * gz_header)) id g, hd_lookup (hd_update l id g) id = g.
Proof.
  induction l as [|[i x] l IH]; intros id g; cbn [hd_update hd_lookup]; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec i id) as [->|NE]; cbn [hd_lookup]; [rewrite Z.eqb_refl; reflexivity|].
  rewrite (proj2 (Z.eqb_neq i id) NE). apply IH.
Qed.
Lemma hd_lookup_update_other20 : forall (l : list (Z * gz_header)) id g k, k <> id -> hd_lookup (hd_update l id g) k = hd_lookup l k.
Proof.
  induction l as [|[i x] l IH]; intros id g k NE; cbn [hd_update hd_lookup].
  - rewrite (proj2 (Z.eqb_neq id k)) by congruence. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NI]; cbn [hd_lookup].
    + rewrite (proj2 (Z.eqb_neq id k)) by congruence. reflexivity.
    + destruct (i =? k); [reflexivity| apply IH; exact NE].
Qed.

 
Lemma obuf_range_arena20 : forall m LA HA key o r, ZtRepU.obuf_cells m LA HA key o -> In r (ZtRepU.obuf_range HA key o) ->
  LibRepP.in_lib_arena LA (fst r) (snd r).
Proof.
  intros m LA HA key [l|] r H Hr; cbn in H, Hr; [| destruct Hr].
  destruct H as (p & Hp & IL & _). rewrite Hp in Hr. destruct Hr as [<-|[]]. exact IL.
Qed.
Lemma head_ranges_arena20 : forall m LA HA id g r, ZtRepU.head_rep m LA HA (id, g) -> In r (ZtRepU.head_ranges HA (id, g)) ->
  LibRepP.in_lib_arena LA (fst r) (snd r).
Proof.
  intros m LA HA id g r (IDP & (s & HAs & ILs & _) & OE & ON & OC) Hr.
  unfold ZtRepU.head_ranges in Hr. rewrite HAs in Hr. apply in_app_or in Hr.
  destruct Hr as [[<-|[]]|Hr]; [exact ILs|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena20 _ _ _ _ _ _ OE Hr)|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena20 _ _ _ _ _ _ ON Hr)| exact (obuf_range_arena20 _ _ _ _ _ _ OC Hr)].
Qed.

 
Lemma ranges_apart_mid20 : forall P B Q, ZtRepU.ranges_apart (P ++ B ++ Q) -> ZtRepU.ranges_apart B.
Proof.
  intros P B Q H i j a b Hij Ha Hb.
  apply (H (length P + i)%nat (length P + j)%nat a b); [lia| |].
  - rewrite nth_error_app2 by lia. replace (length P + i - length P)%nat with i by lia.
    rewrite nth_error_app1; [exact Ha|]. apply nth_error_Some. rewrite Ha. discriminate.
  - rewrite nth_error_app2 by lia. replace (length P + j - length P)%nat with j by lia.
    rewrite nth_error_app1; [exact Hb|]. apply nth_error_Some. rewrite Hb. discriminate.
Qed.

 
Lemma head_ranges_apart20 : forall m t LA HA e, ZtRepU.trep m t LA HA -> In e (zt_heads t) ->
  ZtRepU.ranges_apart (ZtRepU.head_ranges HA e).
Proof.
  intros m t LA HA e (_ & _ & _ & _ & _ & AP & _) HIn. unfold ZtRepU.trep_ranges in AP.
  destruct (in_split _ _ HIn) as (l1 & l2 & El). rewrite El in AP. rewrite flat_map_app in AP. cbn [flat_map] in AP.
  rewrite !app_assoc in AP. rewrite <- (app_assoc _ (ZtRepU.head_ranges HA e)) in AP.
  exact (ranges_apart_mid20 _ _ _ AP).
Qed.
Lemma head_ranges_tfp20 : forall t LA HA e r a, In e (zt_heads t) -> In r (ZtRepU.head_ranges HA e) ->
  fst r <= a < fst r + snd r -> ZtRepU.tfp t LA HA a.
Proof.
  intros t LA HA e r a HIn Hr Ra. right. exists r. split; [| exact Ra].
  unfold ZtRepU.trep_ranges. apply in_or_app; right. apply in_or_app; right. apply in_flat_map. exists e. split; assumption.
Qed.

 
Lemma head_rep_lookup20 : forall m t LA HA id, ZtRepU.trep m t LA HA -> In id (map fst (zt_heads t)) ->
  ZtRepU.head_rep m LA HA (id, hd_lookup (zt_heads t) id).
Proof.
  intros m t LA HA id (_ & _ & HR & ND & _) HIn.
  apply in_map_iff in HIn. destruct HIn as [[id' g] [Eid HIg]]. cbn [fst] in Eid. subst id'.
  rewrite (hd_lookup_in20 _ _ _ ND HIg). exact (proj1 (Forall_forall _ _) HR _ HIg).
Qed.

                                                       
 
 
 
 
Lemma field_range_sub : forall HA key (og og' ov : option (list Z)) r, ZtLawsU.buf_kept og og' ->
  (forall l, og = Some l -> ov = Some l) ->
  In r (ZtRepU.obuf_range HA key (ZtRepU.cleared og' ov)) ->
  In r (ZtRepU.obuf_range HA key (ZtRepU.cleared og ov)) \/ In r (ZtRepU.obuf_range HA key og).
Proof.
  intros HA key og [l'|] ov r BK SY Hr; cbn [ZtRepU.cleared] in Hr; [cbn in Hr; destruct Hr|].
  destruct og as [l|]; cbn [ZtRepU.cleared]; [right; rewrite (SY l eq_refl) in Hr; exact Hr| left; exact Hr].
Qed.
Lemma obuf_range_kept : forall HA key (o o' : option (list Z)) r, ZtLawsU.buf_kept o o' ->
  In r (ZtRepU.obuf_range HA key o') -> In r (ZtRepU.obuf_range HA key o).
Proof.
  intros HA key o [l'|] r BK Hr; [| cbn in Hr; destruct Hr].
  destruct BK as (l & -> & EL). unfold ZtRepU.obuf_range in *. rewrite EL in Hr. exact Hr.
Qed.
Lemma ib_lookup_none : forall (l : list (Z * ibufs)) id, ~ In id (map fst l) -> ib_lookup l id = ib_empty.
Proof.
  induction l as [|[i b] l IH]; intros id H; [reflexivity|]. cbn [ib_lookup map fst In] in *.
  destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply H; left; reflexivity| apply IH; intros X; apply H; right; exact X].
Qed.

Lemma tfp_put_sync_sub : forall m t LA HA id g' a, ZtRepU.trep m t LA HA -> In id (map fst (zt_heads t)) ->
  ZtLawsU.bufs_kept (hd_lookup (zt_heads t) id) g' -> ZtRepU.tfp (ZtLawsU.put_sync t id g') LA HA a -> ZtRepU.tfp t LA HA a.
Proof.
  intros m t LA HA id g' a TR Hid BK [IH|(r & Hr & Ra)]; [left; exact IH| right; exists r; split; [| exact Ra]].
  destruct TR as (_ & _ & HRs & NDH & _ & _ & SY & _ & NDV).
  assert (GIN : In (id, hd_lookup (zt_heads t) id) (zt_heads t)).
  { pose proof Hid as Hid'. apply in_map_iff in Hid'. destruct Hid' as [[i x] [Ei Hx]]. cbn [fst] in Ei. subst i.
    rewrite (hd_lookup_in20 _ _ _ NDH Hx). exact Hx. }
  destruct BK as (KE & KN & KC & KCAP).
  unfold ZtRepU.trep_ranges, ZtLawsU.put_sync in *. cbn [zt_set_ibufs zt_set_heads zt_ibufs zt_heads] in Hr.
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [apply in_or_app; left; exact Hr|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr].
  -   apply in_or_app. right.
    apply in_flat_map in Hr. destruct Hr as [[i b] [Hib Hr]].
     
    assert (OLD : forall b0, In (id, b0) (zt_ibufs t) ->
              forall r0, In r0 (ZtRepU.obuf_range HA (ZtRepU.hkey id 1) (ZtRepU.cleared (gzh_extra g') (ib_extra b0))
                               ++ ZtRepU.obuf_range HA (ZtRepU.hkey id 2) (ZtRepU.cleared (gzh_name g') (ib_name b0))
                               ++ ZtRepU.obuf_range HA (ZtRepU.hkey id 3) (ZtRepU.cleared (gzh_comment g') (ib_comm b0))) ->
              In r0 (flat_map (ZtRepU.view_ranges HA t) (zt_ibufs t) ++ flat_map (ZtRepU.head_ranges HA) (zt_heads t))).
    { intros b0 Hb0 r0 Hr0. pose proof (SY id b0 Hb0) as (SE & SN & SC). cbv zeta in SE, SN, SC.
      assert (VIEW : forall r1, In r1 (ZtRepU.view_ranges HA t (id, b0)) -> In r1 (flat_map (ZtRepU.view_ranges HA t) (zt_ibufs t))).
      { intros r1 H1. apply in_flat_map. exists (id, b0). split; [exact Hb0| exact H1]. }
      assert (HEAD : forall r1, In r1 (ZtRepU.head_ranges HA (id, hd_lookup (zt_heads t) id)) -> In r1 (flat_map (ZtRepU.head_ranges HA) (zt_heads t))).
      { intros r1 H1. apply in_flat_map. exists (id, hd_lookup (zt_heads t) id). split; [exact GIN| exact H1]. }
      unfold ZtRepU.view_ranges in VIEW. unfold ZtRepU.head_ranges in HEAD.
      apply in_app_or in Hr0. destruct Hr0 as [Hr0|Hr0]; [| apply in_app_or in Hr0; destruct Hr0 as [Hr0|Hr0]].
      - destruct (field_range_sub _ _ _ _ _ _ KE SE Hr0) as [X|X];
          [apply in_or_app; left; apply VIEW; apply in_or_app; left; exact X
          | apply in_or_app; right; apply HEAD; apply in_or_app; right; apply in_or_app; left; exact X].
      - destruct (field_range_sub _ _ _ _ _ _ KN SN Hr0) as [X|X];
          [apply in_or_app; left; apply VIEW; apply in_or_app; right; apply in_or_app; left; exact X
          | apply in_or_app; right; apply HEAD; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact X].
      - destruct (field_range_sub _ _ _ _ _ _ KC SC Hr0) as [X|X];
          [apply in_or_app; left; apply VIEW; apply in_or_app; right; apply in_or_app; right; exact X
          | apply in_or_app; right; apply HEAD; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact X]. }
    destruct (Z.eq_dec i id) as [->|NE].
    + unfold ZtRepU.view_ranges in Hr. rewrite hd_lookup_update_same20 in Hr.
      destruct (ib_update_in20 _ _ _ _ _ Hib) as [[_ ->]|Hb0].
      *  
        destruct (in_dec Z.eq_dec id (map fst (zt_ibufs t))) as [HV|HV].
        -- apply in_map_iff in HV. destruct HV as [[i0 b0] [Ei0 Hb0]]. cbn [fst] in Ei0. subst i0.
           rewrite (ib_lookup_in20 _ _ _ NDV Hb0) in Hr.
           apply OLD with (b0 := b0); [exact Hb0|]. unfold ib_sync in Hr. cbn [ib_extra ib_name ib_comm] in Hr.
           destruct (gzh_extra g'), (gzh_name g'), (gzh_comment g'); cbn [ZtRepU.cleared] in Hr |- *; exact Hr.
        -- rewrite (ib_lookup_none _ _ HV) in Hr. unfold ib_sync, ib_empty in Hr. cbn [ib_extra ib_name ib_comm] in Hr.
           exfalso. destruct (gzh_extra g'), (gzh_name g'), (gzh_comment g'); cbn in Hr; destruct Hr.
      * exact (OLD _ Hb0 r Hr).
    + destruct (ib_update_in20 _ _ _ _ _ Hib) as [[E _]|Hb]; [exfalso; exact (NE E)|].
      apply in_or_app. left. apply in_flat_map. exists (i, b). split; [exact Hb|].
      unfold ZtRepU.view_ranges in Hr |- *. rewrite (hd_lookup_update_other20 _ _ _ _ NE) in Hr. exact Hr.
  -  
    apply in_or_app. right. apply in_or_app. right.
    eapply flat_map_hd_update20; [exact Hid| | exact Hr].
    intros r0 H0. unfold ZtRepU.head_ranges in H0 |- *.
    destruct (HA id); apply in_app_or in H0; (destruct H0 as [H0|H0]; [apply in_or_app; left; exact H0|]); apply in_or_app; right;
      apply in_app_or in H0; (destruct H0 as [H0|H0]; [apply in_or_app; left; exact (obuf_range_kept _ _ _ _ _ KE H0)|]); apply in_or_app; right;
      apply in_app_or in H0; (destruct H0 as [H0|H0]; [apply in_or_app; left; exact (obuf_range_kept _ _ _ _ _ KN H0)| apply in_or_app; right; exact (obuf_range_kept _ _ _ _ _ KC H0)]).
Qed.

 
Lemma hd_lookup_In20 : forall (l : list (Z * GzHeader.gz_header)) id, In id (map fst l) -> In (id, hd_lookup l id) l.
Proof.
  induction l as [|[i h] l IH]; intros id Hin; [destruct Hin|].
  cbn [map fst] in Hin. cbn [hd_lookup]. destruct (Z.eqb_spec i id) as [->|NE].
  - left. reflexivity.
  - right. apply IH. destruct Hin as [E|Hin]; [exfalso; exact (NE E)| exact Hin].
Qed.

 
Theorem hread_tU_ok :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.HReadTU.HREAD_TU ZtRepU.trep ZtRepU.tfp ZtTfpSU.hfp ZtHrepU.hrep.
Proof.
  intros m t LA HA id TR Hid. cbv zeta.
  pose proof (head_rep_lookup20 m t LA HA id TR Hid) as HR.
  pose proof (hd_lookup_In20 _ _ Hid) as GIN.
  split; [exact (ZtHrepU.hrep_of_head_rep _ _ _ _ _ HR)|].
  split; [intros r Hr; exact (head_ranges_arena20 _ _ _ _ _ _ HR Hr)|].
  split; [exact (head_ranges_apart20 _ _ _ _ _ TR GIN)|].
  split.
  - intros r a Hr Ra. split; [exact (head_ranges_tfp20 _ _ _ _ _ _ GIN Hr Ra)|].
    exists (hd_lookup (DslZlibS.zt_heads t) id). split; [exact GIN|]. exists r. split; [exact Hr| exact Ra].
  - intros g' a BK Ht. exact (tfp_put_sync_sub m t LA HA id g' a TR Hid BK Ht).
Qed.
