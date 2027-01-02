(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzCloseRunS GzRunS GzCloseM GzRunNoWf GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftSFacts ZLiftSFactsP ZKillFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillGzFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 
Lemma blk_lookup_fst_perm : forall b (bs : list (N * (bptr * Z))) pq,
  blk_lookup b bs = Some pq -> Permutation (map fst bs) (b :: map fst (blk_remove b bs)).
Proof.
  intros b bs. induction bs as [|[b' pq'] bs IH]; cbn; intros pq Hl; [discriminate|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [apply Permutation_refl|]. cbn.
  etransitivity; [apply perm_skip; exact (IH pq Hl)| apply perm_swap].
Qed.

Lemma blk_lookup_in_fst : forall b (bs : list (N * (bptr * Z))), In b (map fst bs) -> exists pq, blk_lookup b bs = Some pq.
Proof.
  intros b bs. induction bs as [|[b' pq'] bs IH]; cbn; intros H; [contradiction|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [exists pq'; reflexivity|]. destruct H as [E|H]; [congruence| exact (IH H)].
Qed.

Lemma blk_lookup_notin_fst : forall b (bs : list (N * (bptr * Z))), ~ In b (map fst bs) -> blk_lookup b bs = None.
Proof.
  intros b bs. induction bs as [|[b' pq'] bs IH]; cbn; intros H; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [exfalso; apply H; left; reflexivity|]. apply IH. intros H'. apply H. right. exact H'.
Qed.

Lemma gz_rem1_perm : forall b l, In b l -> Permutation l (b :: GzRunS.gz_rem1 b l).
Proof.
  intros b l. induction l as [|x l IH]; cbn; intros H; [contradiction|].
  destruct (N.eqb_spec x b) as [->|Hne]; [apply Permutation_refl|].
  destruct H as [E|H]; [congruence|]. etransitivity; [apply perm_skip; exact (IH H)| apply perm_swap].
Qed.

Lemma gz_rem1_notin : forall b l, ~ In b l -> GzRunS.gz_rem1 b l = l.
Proof.
  intros b l. induction l as [|x l IH]; cbn; intros H; [reflexivity|].
  destruct (N.eqb_spec x b) as [->|Hne]; [exfalso; apply H; left; reflexivity|]. f_equal. apply IH. intros H'. apply H. right. exact H'.
Qed.

Lemma gz_rem1_incl : forall b l x, In x (GzRunS.gz_rem1 b l) -> In x l.
Proof.
  intros b l. induction l as [|y l IH]; cbn; intros x H; [exact H|].
  destruct (N.eqb y b); [right; exact H|]. destruct H as [E|H]; [left; exact E| right; exact (IH x H)].
Qed.

 
Lemma rapply_entry : forall es ps (bs : list (N * (bptr * Z))) x,
  In x (rapply es ps bs) -> In x bs \/ In (fst x) (DinvKeepD.za_list es).
Proof.
  induction es as [|[b r|t|b] es IH]; intros ps bs x H; cbn [rapply DinvKeepD.za_list] in *; [left; exact H| | |].
  - destruct ps as [|p ps]; [left; exact H|]. destruct (IH ps _ x H) as [[E|H']|H']; [right; left; subst x; reflexivity| left; exact H'| right; right; exact H'].
  - exact (IH ps bs x H).
  - destruct (blk_lookup b bs); destruct (IH ps _ x H) as [H'|H']; [left; exact (DinvKeepD.blk_remove_sub b bs x H')| right; exact H'| left; exact H'| right; exact H'].
Qed.

 
 
 
Lemma rapply_gz : forall es t own gr live rest ps (bs : list (N * (bptr * Z))) t0,
  GzRunS.gz_events_ok t own gr es -> length ps = nZA es ->
  Permutation (map fst bs) (rest ++ live) -> List.NoDup (map fst bs) ->
  (forall b, In b rest -> Z.of_N b < t0) -> (forall b, In b own -> Z.of_N b < t0) -> (forall b, In b own -> ~ In b rest) ->
  (forall b, In b live -> In b own \/ In b gr) -> (forall b, In b gr -> t0 <= Z.of_N b < t) ->
  0 <= t0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^31 ->
  Permutation (map fst (rapply es ps bs)) (rest ++ GzRunS.gz_kept live es).
Proof.
  induction es as [|[b r|i|b] es IH]; intros t own gr live rest ps bs t0 E Hl P ND Rr Ro Dj Lv Gr Ht Hn;
    cbn [rapply GzRunS.gz_events_ok nZA GzRunS.gz_ntick] in *; unfold GzRunS.gz_kept in *; cbn [fold_left] in *.
  - exact P.
  - destruct E as [-> E]. rewrite DinvKeepGz.m32_succ in E by lia.
    destruct ps as [|p ps]; [discriminate Hl|]. injection Hl as Hl.
    assert (Hb : ~ In (Z.to_N t) (map fst bs)).
    { intros Hin. apply (Permutation_in _ P) in Hin. apply in_app_or in Hin as [Hin|Hin].
      - pose proof (Rr _ Hin). rewrite Z2N.id in H by lia. lia.
      - destruct (Lv _ Hin) as [Ho|Hg]; [pose proof (Ro _ Ho)| pose proof (Gr _ Hg)]; rewrite Z2N.id in H by lia; lia. }
    apply (IH (t + 1) own (Z.to_N t :: gr) (live ++ [Z.to_N t]) rest ps ((Z.to_N t, (p, r)) :: bs) t0 E Hl); try assumption.
    + cbn. rewrite app_assoc. etransitivity; [apply perm_skip; exact P|]. apply Permutation_cons_append.
    + cbn. constructor; [exact Hb| exact ND].
    + intros x Hx. apply in_app_or in Hx as [Hx|[<-|[]]]; [destruct (Lv x Hx); [left| right; right]; assumption| right; left; reflexivity].
    + intros x [<-|Hx]; [rewrite Z2N.id by lia; lia| pose proof (Gr x Hx); lia].
    + lia.
    + lia.
  - destruct E as [-> E]. rewrite DinvKeepGz.m32_succ in E by lia.
    apply (IH (t + 1) own gr live rest ps bs t0 E Hl P ND Rr Ro Dj Lv); [intros x Hx; pose proof (Gr x Hx); lia| lia| lia].
  - destruct E as [Hown E].
    assert (Nr : ~ In b rest).
    { intros Hr. destruct Hown as [Ho|Hg]; [exact (Dj b Ho Hr)| pose proof (Gr b Hg); pose proof (Rr b Hr); lia]. }
    destruct (in_dec N.eq_dec b live) as [Hin|Hnin].
    + destruct (blk_lookup_in_fst b bs) as [pq Ep]; [apply (Permutation_in _ (Permutation_sym P)); apply in_or_app; right; exact Hin|].
      rewrite Ep. pose proof (blk_lookup_fst_perm b bs pq Ep) as PB.
      apply (IH t own gr (GzRunS.gz_rem1 b live) rest ps (blk_remove b bs) t0 E Hl); try assumption.
      * apply (Permutation_cons_inv (a := b)). etransitivity; [symmetry; exact PB|]. etransitivity; [exact P|].
        etransitivity; [apply Permutation_app_head; exact (gz_rem1_perm b live Hin)|]. symmetry. apply Permutation_middle.
      * apply (Permutation_NoDup PB) in ND. inversion ND; assumption.
      * intros x Hx. exact (Lv x (gz_rem1_incl b live x Hx)).
    + assert (Nb : ~ In b (map fst bs)).
      { intros H. apply (Permutation_in _ P) in H. apply in_app_or in H as [H|H]; [exact (Nr H)| exact (Hnin H)]. }
      rewrite (blk_lookup_notin_fst b bs Nb), (gz_rem1_notin b live Hnin). exact (IH t own gr live rest ps bs t0 E Hl P ND Rr Ro Dj Lv Gr Ht Hn).
Qed.

Lemma nodup_app_disj {A} : forall (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l2 -> ~ In x l1.
Proof.
  induction l1 as [|a l1 IH]; intros l2 x ND H2 H1; [exact H1|]. cbn in ND. inversion ND as [|? ? Ha ND']; subst.
  destruct H1 as [<-|H1]; [apply Ha; apply in_or_app; right; exact H2| exact (IH l2 x ND' H2 H1)].
Qed.

 
 
 
Theorem AK_specP_gz_ok : forall libinv : DS -> Prop, AK_specP_gz_ok_stmt libinv.
Proof.
  intros libinv RUN LG LK g d X i Hd Hl Hr Hp. unfold zkillD_gzP, zkillD_gz. rewrite <- (ZKillFacts.dheld_hclr i d).
  destruct (LG d i g Hd Hl Hp) as [Hok (rest & HPm)].
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (di_ids _ Hd) as [Fi NDd].
  assert (Hdc : dinv (hclr i d)) by exact (dinv_clear_slot d i Hd).
  assert (Ec : d_blocks (hclr i d) = d_blocks d) by (destruct d; reflexivity).
  assert (Ea : d_alloc_n (hclr i d) = d_alloc_n d) by (destruct d; reflexivity).
  destruct (RUN g Hok (ZHooksS.gs0 (hclr i d)) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & Hreq & _ & Hkept).
  cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev. rewrite Ea in Htk, Hev. cbv beta in Hkept.
  assert (Hn' : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= GZCLOSE_TICKS_S) by (unfold GzCloseM.GZCLOSE_TICKS_S, GZCLOSE_TICKS_S in *; lia).
  unfold GZCLOSE_TICKS_S in Hn', Hr.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
   
  assert (Rr : forall b, In b rest -> Z.of_N b < d_alloc_n d).
  { intros b Hb. assert (Hin : In b (map fst (d_blocks d))) by (apply (Permutation_in _ (Permutation_sym HPm)); apply in_or_app; left; exact Hb).
    apply in_map_iff in Hin as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Ro : forall b, In b (GzStateS.gz_blks g) -> Z.of_N b < d_alloc_n d).
  { intros b Hb. assert (Hin : In b (map fst (d_blocks d))) by (apply (Permutation_in _ (Permutation_sym HPm)); apply in_or_app; right; exact Hb).
    apply in_map_iff in Hin as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Dj : forall b, In b (GzStateS.gz_blks g) -> ~ In b rest).
  { intros b Hb. apply (nodup_app_disj rest (GzStateS.gz_blks g) b); [exact (Permutation_NoDup HPm NDd)| exact Hb]. }
  apply (ZKillFacts.dspecP_at _ X (hclr i d)
           (fun (_ : unit) d' s mo => GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ kill_frame_gz (hclr i d) d')).
  eapply dspecP_bind.
  { eapply ZLiftSFactsP.zliftS_G; [exact Erun| apply req_okT_P_all; exact Hreq]. }
  intros a'. cbv beta. unfold DslPrimD.ret. apply dspecP_ret. intros d1 s mo (-> & (ps & Hlen & ->) & HG).
   
  assert (PB : Permutation (map fst (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks (hclr i d)))) rest).
  { pose proof (rapply_gz (rev (ZHooksS.gs_log gh')) (d_alloc_n d) (GzStateS.gz_blks g) [] (GzStateS.gz_blks g) rest ps
                  (d_blocks (hclr i d)) (d_alloc_n d) Hev ltac:(rewrite nZA_rev; exact Hlen)) as R.
    rewrite Hkept, app_nil_r in R. rewrite Ec. apply R; clear R; try assumption.
    - intros b Hb. left. exact Hb.
    - intros b [].
    - lia.
    - rewrite DinvKeepGz.gz_ntick_rev. lia. }
  assert (KF : kill_frame_gz (hclr i d) (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' (hclr i d))).
  { constructor.
    - unfold ZLiftSFacts.zapplyS. destruct (hclr i d); reflexivity.
    - unfold ZLiftSFacts.zapplyS. cbn. intros x Hx.
      destruct (rapply_entry _ _ _ x Hx) as [H|H]; [exact H|]. exfalso.
      pose proof (proj1 (Forall_forall _ _) FZ _ H) as H1. cbv beta in H1.
      assert (Hin : In (fst x) rest) by (apply (Permutation_in _ PB); apply in_map; exact Hx).
      pose proof (Rr _ Hin). lia.
    - unfold ZLiftSFacts.zapplyS. cbn. unfold GZCLOSE_TICKS_S. lia. }
  split; [exact HG|]. split; [| split; [| exact KF]].
  - pose proof (DinvKeepD.dinv_zapply_ids (hclr i d) (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hdc
                  ltac:(rewrite Ea, Htk; split; assumption) ltac:(rewrite Ea; lia)) as D'.
    unfold ZLiftSFacts.zapplyS. destruct D' as [W L' A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption.
  - apply (LK d i g _ Hd Hl Hp KF). unfold gz_kill_blocks.
    assert (E1 : d_blocks (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' (hclr i d)) = rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks (hclr i d)))
      by (unfold ZLiftSFacts.zapplyS; destruct (hclr i d); reflexivity).
    rewrite E1. etransitivity; [apply Permutation_app_tail; exact PB|]. symmetry. exact HPm.
Qed.

 
 
 


Lemma lib_transient_15 : forall (j : nat) bs, lib_facts bs -> Z.of_nat j <= 15 -> lib_transient j bs.
Proof.
  intros j bs [LS LC LB] Hj. unfold lib_transient, LIB_CAP, SLACK, BIG_CAP, LIB_BIG_CAP in *. split; [exact LS| lia].
Qed.

 
Lemma nZA_le_ntick : forall l, (nZA l <= GzRunS.gz_ntick l)%nat.
Proof. induction l as [|e l IH]; [cbn; lia|]. destruct e; cbn; lia. Qed.

Theorem AK_live_gz_ok : forall libinv : DS -> Prop, AK_live_gz_ok_stmt libinv.
Proof.
  intros libinv RUN LG LK LF g d X i Hd Hl Hr HX Hp. unfold zkillD_gzP, zkillD_gz.
  replace (QD X d) with (QD X (hclr i d)) by (unfold QD; rewrite ZKillFacts.held_hclr; reflexivity).
  destruct (LG d i g Hd Hl Hp) as [Hok (rest & HPm)].
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (di_ids _ Hd) as [Fi NDd].
  assert (Hdc : dinv (hclr i d)) by exact (dinv_clear_slot d i Hd).
  assert (Ec : d_blocks (hclr i d) = d_blocks d) by (destruct d; reflexivity).
  assert (Ea : d_alloc_n (hclr i d) = d_alloc_n d) by (destruct d; reflexivity).
  destruct (RUN g Hok (ZHooksS.gs0 (hclr i d)) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & Hreq & _ & Hkept).
  cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev. rewrite Ea in Htk, Hev. cbv beta in Hkept.
  assert (Hn' : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= GZCLOSE_TICKS_S) by (unfold GzCloseM.GZCLOSE_TICKS_S, GZCLOSE_TICKS_S in *; lia).
  assert (HT : lib_transient (nZA (ZHooksS.gs_log gh')) (d_blocks (hclr i d))).
  { apply lib_transient_15; [rewrite Ec; exact (LF d Hd Hl)|].
    pose proof (nZA_le_ntick (ZHooksS.gs_log gh')) as Hle. unfold GZCLOSE_TICKS_S in Hn'. lia. }
  unfold GZCLOSE_TICKS_S in Hn', Hr.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  assert (Rr : forall b, In b rest -> Z.of_N b < d_alloc_n d).
  { intros b Hb. assert (Hin : In b (map fst (d_blocks d))) by (apply (Permutation_in _ (Permutation_sym HPm)); apply in_or_app; left; exact Hb).
    apply in_map_iff in Hin as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Ro : forall b, In b (GzStateS.gz_blks g) -> Z.of_N b < d_alloc_n d).
  { intros b Hb. assert (Hin : In b (map fst (d_blocks d))) by (apply (Permutation_in _ (Permutation_sym HPm)); apply in_or_app; right; exact Hb).
    apply in_map_iff in Hin as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Dj : forall b, In b (GzStateS.gz_blks g) -> ~ In b rest).
  { intros b Hb. apply (nodup_app_disj rest (GzStateS.gz_blks g) b); [exact (Permutation_NoDup HPm NDd)| exact Hb]. }
  apply (ZKillFacts.dspecL_at _ X (hclr i d)
           (fun (_ : unit) d' s mo => QD X d' s mo /\ dinv d' /\ libinv d' /\ kill_frame_gz (hclr i d) d')); [| exact HX].
  eapply dspecL_bind.
  { eapply ZLiftSFactsP.zliftS_L; [exact Erun| exact Hreq| exact Hdc| exact HT]. }
  intros a'. cbv beta. unfold DslPrimD.ret. apply dspecL_ret. intros d1 s mo (-> & (ps & Hlen & ->) & [HQ _]).
  assert (PB : Permutation (map fst (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks (hclr i d)))) rest).
  { clear HQ HX HT.    
    pose proof (rapply_gz (rev (ZHooksS.gs_log gh')) (d_alloc_n d) (GzStateS.gz_blks g) [] (GzStateS.gz_blks g) rest ps
                  (d_blocks (hclr i d)) (d_alloc_n d) Hev ltac:(rewrite nZA_rev; exact Hlen)) as R.
    rewrite Hkept, app_nil_r in R. rewrite Ec. apply R; clear R; try assumption.
    - intros b Hb. left. exact Hb.
    - intros b [].
    - lia.
    - rewrite DinvKeepGz.gz_ntick_rev. lia. }
  assert (KF : kill_frame_gz (hclr i d) (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' (hclr i d))).
  { constructor.
    - unfold ZLiftSFacts.zapplyS. destruct (hclr i d); reflexivity.
    - unfold ZLiftSFacts.zapplyS. cbn. intros x Hx.
      destruct (rapply_entry _ _ _ x Hx) as [H|H]; [exact H|]. exfalso.
      pose proof (proj1 (Forall_forall _ _) FZ _ H) as H1. cbv beta in H1.
      assert (Hin : In (fst x) rest) by (apply (Permutation_in _ PB); apply in_map; exact Hx).
      pose proof (Rr _ Hin). lia.
    - unfold ZLiftSFacts.zapplyS. cbn. unfold GZCLOSE_TICKS_S. lia. }
  split; [exact HQ|]. split; [| split; [| exact KF]].
  - pose proof (DinvKeepD.dinv_zapply_ids (hclr i d) (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hdc
                  ltac:(rewrite Ea, Htk; split; assumption) ltac:(rewrite Ea; lia)) as D'.
    unfold ZLiftSFacts.zapplyS. destruct D' as [W L' A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption.
  - apply (LK d i g _ Hd Hl Hp KF). unfold gz_kill_blocks.
    assert (E1 : d_blocks (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' (hclr i d)) = rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks (hclr i d)))
      by (unfold ZLiftSFacts.zapplyS; destruct (hclr i d); reflexivity).
    rewrite E1. etransitivity; [apply Permutation_app_tail; exact PB|]. symmetry. exact HPm.
Qed.
