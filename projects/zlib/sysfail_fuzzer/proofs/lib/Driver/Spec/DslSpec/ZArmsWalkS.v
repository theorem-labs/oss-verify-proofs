(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD ZArmsD ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure SpineFactsP LiveD SpineFactsL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsModelSD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitP ArmKitL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftSFacts ZLiftSFactsP ZKillGzFactsP ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD DinvKeepGz DinvKeep35 ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD BudKeepA DinvKeepS DinvKeepZ ZKillGzFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzReadM GzWrite_m GzRunBig GzCloseM GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 
 
Lemma wk_sd_h_blocks : forall (d : DS) hs, d_blocks (sd_h d hs) = d_blocks d.
Proof. intros [] hs. reflexivity. Qed.
Lemma wk_sd_h_h : forall (d : DS) hs, d_h (sd_h d hs) = hs.
Proof. intros [] hs. reflexivity. Qed.
Lemma wk_sd_blocks_blocks : forall (d : DS) bs, d_blocks (sd_blocks d bs) = bs.
Proof. intros [] bs. reflexivity. Qed.
Lemma wk_dheld_sd_h : forall (d : DS) hs, dheld (sd_h d hs) = dheld d.
Proof. intros [] hs. reflexivity. Qed.
Lemma wk_held_sd_h : forall (d : DS) hs, held (sd_h d hs) = held d.
Proof. intros [] hs. reflexivity. Qed.
Lemma wk_zapplyS_h : forall l ps (gh : ZHooksS.zgS) (d : DS), d_h (ZLiftSFacts.zapplyS l ps gh d) = d_h d.
Proof. intros l ps gh []. reflexivity. Qed.
Lemma wk_zapplyS_blocks : forall l ps (gh : ZHooksS.zgS) (d : DS), d_blocks (ZLiftSFacts.zapplyS l ps gh d) = rapply l ps (d_blocks d).
Proof. intros l ps gh []. reflexivity. Qed.
Lemma wk_libinvS_same : forall (x y : DS), libinvSD x -> d_h y = d_h x -> d_blocks y = d_blocks x -> libinvSD y.
Proof. intros [] [] H Eh Eb. cbn in Eh, Eb. subst. exact H. Qed.

 
 
 
Lemma wk_nodup_app : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Ha N1']; subst. cbn [app]. constructor.
  - intros H. apply in_app_or in H as [H|H]; [exact (Ha H)| exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros x Hx; exact (D x (or_intror Hx))].
Qed.
Lemma wk_nodup_app_r : forall (l1 l2 : list N), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof. induction l1 as [|x l1 IH]; intros l2 H; [exact H|]. inversion H; subst. apply IH; assumption. Qed.

 
Lemma wk_rapply_sizes : forall es ps (bs : list (N * (bptr * Z))),
  Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
  Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) bs -> Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) (rapply es ps bs).
Proof.
  induction es as [|[b r|t|b] es IH]; intros ps bs HF HB; cbn [rapply]; [exact HB| | |];
    inversion HF as [|? ? Hr HF']; subst.
  - destruct ps as [|p ps]; cbv beta iota; [exact HB|]. apply IH; [exact HF'|]. constructor; [exact Hr| exact HB].
  - apply IH; assumption.
  - apply IH; [exact HF'|]. destruct (blk_lookup b bs); [| exact HB].
    apply Forall_forall. intros x Hx. exact (proj1 (Forall_forall _ _) HB x (DinvKeepD.blk_remove_sub b bs x Hx)).
Qed.

 
Lemma wk_nbigE_rapply_le : forall es ps (bs : list (N * (bptr * Z))) ids,
  (forall b, In b (DinvKeepD.za_list es) -> ~ In b ids) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps bs) ids
   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE bs ids)%nat.
Proof.
  induction es as [|[b r|t|b] es IH]; intros ps bs ids Hf; cbn [rapply DinvKeepD.za_list] in *.
  - apply le_n.
  - destruct ps as [|p ps]; cbv beta iota; [apply le_n|].
    etransitivity; [apply IH; intros b' Hb'; apply Hf; right; exact Hb'|].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE_cons. cbn [fst].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb b ids) eqn:E.
    + exfalso. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb_In in E. exact (Hf b (or_introl eq_refl) E).
    + rewrite andb_false_r. apply le_n.
  - apply IH. exact Hf.
  - etransitivity; [apply IH; exact Hf|].
    destruct (blk_lookup b bs); [| apply le_n]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.filter_remove_le.
Qed.

Lemma wk_nbigE_incl : forall bs ids1 ids2, incl ids1 ids2 ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE bs ids1
   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE bs ids2)%nat.
Proof.
  intros bs ids1 ids2 Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE.
  induction bs as [|x bs IH]; [apply le_n|]. cbn [List.filter].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.bigE x
            && OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb (fst x) ids1) eqn:E1.
  - apply andb_prop in E1 as [E1 E2]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb_In in E2.
    rewrite E1, (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb_In _ _) (Hi _ E2)). cbn [andb length]. lia.
  - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.bigE x
              && OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb (fst x) ids2); cbn [length]; lia.
Qed.

 
 
 
Lemma wk_slot_OI : forall (d : DS) slot g, libinvSD d -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
  OIdef.OI_D (ZO_gz g).
Proof.
  intros d slot g (_ & O & _ & _) Hp. pose proof (ZKillGzFactsP.slot_in_range _ _ _ Hp) as Hi.
  rewrite nthN_nth in Hp. exact (proj1 (Forall_forall _ _) O _ (nth_In _ h_empty Hi) _ Hp eq_refl).
Qed.

Lemma wk_slot_big : forall (d : DS) slot g, libinvSD d -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (d_blocks d) (GzStateS.gz_blks g) <= 5)%nat.
Proof.
  intros d slot g (_ & _ & _ & B) Hp. pose proof (ZKillGzFactsP.slot_in_range _ _ _ Hp) as Hi.
  rewrite nthN_nth in Hp. pose proof (proj1 (Forall_forall _ _) B _ (nth_In _ h_empty Hi)) as H. cbv beta in H.
  rewrite Hp in H. exact H.
Qed.

 
Lemma wk_slot_in_table : forall (d : DS) slot g b, libinvSD d -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
  In b (GzStateS.gz_blks g) -> In b (map fst (d_blocks d)).
Proof.
  intros d slot g b (P & _ & _ & _) Hp Hb. pose proof (ZKillGzFactsP.slot_in_range _ _ _ Hp) as Hi.
  apply (Permutation_in _ (Permutation_sym P)). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks.
  apply in_flat_map. exists (nthN slot (d_h d) h_empty). split; [rewrite nthN_nth; apply nth_In; exact Hi|].
  cbv beta. rewrite Hp. exact Hb.
Qed.

 
Lemma wk_kept_nodup : forall (d : DS) slot g es, dinv d -> libinvSD d -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
  GzRunS.gz_events_ok (d_alloc_n d) (GzStateS.gz_blks g) [] es -> d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31 ->
  List.NoDup (GzRunS.gz_kept (GzStateS.gz_blks g) es).
Proof.
  intros d slot g es Hd L Hp Hev Hn.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (di_ids _ Hd) as [Fi _].
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) Hn) as [FZ NZ].
  pose proof (proj1 (proj1 (OIdef.OI_D_gz g) (wk_slot_OI d slot g L Hp))) as NDg.
  apply DinvKeep35.gz_kept_nodup. apply wk_nodup_app; [exact NDg| exact NZ|].
  intros b Hb Hz. pose proof (proj1 (Forall_forall _ _) FZ _ Hz) as H1. cbv beta in H1.
  apply (wk_slot_in_table d slot g b L Hp) in Hb. apply in_map_iff in Hb as (x & <- & Hx).
  pose proof (proj1 (Forall_forall _ _) Fi x Hx) as H2. cbv beta in H2. lia.
Qed.

 
Lemma wk_ntick0_za : forall es, GzRunS.gz_ntick es = 0%nat -> DinvKeepD.za_list es = [].
Proof.
  induction es as [|[b r|t|b] es IH]; cbn [GzRunS.gz_ntick DinvKeepD.za_list]; intros H;
    [reflexivity| discriminate H| discriminate H| exact (IH H)].
Qed.
Lemma wk_kept_incl0 : forall es own, GzRunS.gz_ntick es = 0%nat -> incl (GzRunS.gz_kept own es) own.
Proof.
  induction es as [|[b r|t|b] es IH]; intros own H; cbn [GzRunS.gz_ntick] in H; [apply incl_refl| discriminate H| discriminate H|].
  unfold GzRunS.gz_kept in *. cbn [fold_left].
  intros x Hx. apply (ZKillGzFactsQ.gz_rem1_incl b own x). exact (IH (GzRunS.gz_rem1 b own) H x Hx).
Qed.
Lemma wk_big_notick : forall (d : DS) slot g g1 es ps,
  libinvSD d -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> GzRunS.gz_ntick es = 0%nat ->
  Permutation (GzStateS.gz_blks g1) (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d)) (GzStateS.gz_blks g1) <= 5)%nat.
Proof.
  intros d slot g g1 es ps L Hp H0 Hperm.
  eapply Nat.le_trans; [apply wk_nbigE_rapply_le; rewrite (wk_ntick0_za es H0); intros b []|].
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE_perm _ _ _ Hperm).
  eapply Nat.le_trans; [apply wk_nbigE_incl; apply (wk_kept_incl0 es _ H0)|].
  exact (wk_slot_big d slot g L Hp).
Qed.

Lemma wk_events_nil : forall es t, GzRunS.gz_events_ok t [] [] es -> GzRunS.gz_ntick es = 0%nat -> es = [].
Proof.
  intros [|[b r|i|b] es] t E H; cbn [GzRunS.gz_events_ok GzRunS.gz_ntick] in *; [reflexivity| discriminate H| discriminate H|].
  destruct E as [[[]|[]] _].
Qed.

 
 
 
Lemma refile_gzS : forall (d : DS) i g g1 es ps n,
  dinv d -> libinvSD d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
  GzRunS.gz_events_ok (d_alloc_n d) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
  d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31 ->
  Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
  Permutation (GzStateS.gz_blks g1) (GzRunS.gz_kept (GzStateS.gz_blks g) es) -> OIdef.OI_D (ZO_gz g1) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d)) (GzStateS.gz_blks g1) <= 5)%nat ->
  libinvSD (sd_h (sd_blocks d (rapply es ps (d_blocks d)))
                (set_nthN i (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |})).
Proof.
  intros d i g g1 es ps n Hd (P & O & S & B) Hp Hev Hlen Hn Hreq Hk1 HOI Hbig.
  pose proof (ZKillGzFactsP.slot_in_range _ _ _ Hp) as Hi.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (di_ids _ Hd) as [Fi NDd].
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) Hn) as [FZ NZ].
  set (e' := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |}).
  set (rest := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (set_nthN i (d_h d) h_empty)).
  assert (HR : Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) (rest ++ GzStateS.gz_blks g)).
  { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h d) i h_empty Hi) as HQ.
    rewrite Hp in HQ.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p h_empty)) with (@nil N) in HQ.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (ZO_gz g))) with (GzStateS.gz_blks g) in HQ.
    rewrite app_nil_r in HQ. symmetry. exact HQ. }
  assert (HT : Permutation (map fst (d_blocks d)) (rest ++ GzStateS.gz_blks g)) by (etransitivity; [exact P| exact HR]).
  assert (Hlt : forall b, In b (map fst (d_blocks d)) -> Z.of_N b < d_alloc_n d).
  { intros b Hb. apply in_map_iff in Hb as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Rr : forall b, In b rest -> Z.of_N b < d_alloc_n d).
  { intros b Hb. apply Hlt. apply (Permutation_in _ (Permutation_sym HT)). apply in_or_app. left. exact Hb. }
  assert (Ro : forall b, In b (GzStateS.gz_blks g) -> Z.of_N b < d_alloc_n d).
  { intros b Hb. apply Hlt. apply (Permutation_in _ (Permutation_sym HT)). apply in_or_app. right. exact Hb. }
  assert (Dj : forall b, In b (GzStateS.gz_blks g) -> ~ In b rest).
  { intros b Hb. apply (ZKillGzFactsQ.nodup_app_disj rest (GzStateS.gz_blks g) b); [exact (Permutation_NoDup HT NDd)| exact Hb]. }
  assert (PB : Permutation (map fst (rapply es ps (d_blocks d))) (rest ++ GzRunS.gz_kept (GzStateS.gz_blks g) es)).
  { apply (ZKillGzFactsQ.rapply_gz es (d_alloc_n d) (GzStateS.gz_blks g) [] (GzStateS.gz_blks g) rest ps (d_blocks d)
             (d_alloc_n d) Hev Hlen HT NDd Rr Ro Dj); [intros b Hb; left; exact Hb| intros b []| lia| exact Hn]. }
  apply (wk_libinvS_same (sd_h (sd_blocks d (rapply es ps (d_blocks d))) (set_nthN i (d_h d) e')));
    [| reflexivity| reflexivity].
  unfold libinvSD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD.
  rewrite wk_sd_h_blocks, wk_sd_blocks_blocks, wk_sd_h_h.
  split; [| split; [| split]].
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h d) i e' Hi) as HQ2.
    rewrite Hp in HQ2.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (ZO_gz g))) with (GzStateS.gz_blks g) in HQ2.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e')) with (GzStateS.gz_blks g1) in HQ2.
    assert (HS : Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (set_nthN i (d_h d) e'))
                             (rest ++ GzStateS.gz_blks g1)).
    { apply Permutation_app_inv_r with (l := GzStateS.gz_blks g).
      etransitivity; [exact HQ2|]. etransitivity; [apply Permutation_app_tail; exact HR|].
      rewrite <- (app_assoc rest (GzStateS.gz_blks g)), <- (app_assoc rest (GzStateS.gz_blks g1)).
      apply Permutation_app_head. apply Permutation_app_comm. }
    etransitivity; [exact PB|]. etransitivity; [| symmetry; exact HS]. apply Permutation_app_head. symmetry. exact Hk1.
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact O|].
    intros o E _. assert (E2 : Some (ZO_gz g1) = Some o) by exact E. injection E2 as <-. exact HOI.
  - apply wk_rapply_sizes; [exact Hreq| exact S].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [| exact Hbig].
    apply Forall_forall. intros e He.
    eapply Nat.le_trans; [apply wk_nbigE_rapply_le| exact (proj1 (Forall_forall _ _) B e He)].
    intros b Hb Hin. pose proof (proj1 (Forall_forall _ _) FZ b Hb) as H1. cbv beta in H1.
    assert (Hin2 : In b (map fst (d_blocks d))).
    { apply (Permutation_in _ (Permutation_sym P)). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks.
      apply in_flat_map. exists e. split; assumption. }
    pose proof (Hlt b Hin2). lia.
Qed.

 
 
 
Lemma wk_dinv_zapplyS : forall (d : DS) l ps (gh : ZHooksS.zgS), dinv d ->
  DinvKeepD.logIdsOK (d_alloc_n d) (ZHooksS.gs_tick gh) l -> d_alloc_n d <= ZHooksS.gs_tick gh < 2^31 ->
  dinv (ZLiftSFacts.zapplyS l ps gh d).
Proof.
  intros d l ps gh Hd HI Ht. pose proof (DinvKeepD.dinv_zapply_ids d l ps (ZHooksS.gs_tick gh) Hd HI Ht) as D'.
  unfold ZLiftSFacts.zapplyS. destruct D' as [W L' A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption.
Qed.

Lemma wk_dinv_store_gz : forall (d : DS) slot g1 n, dinv d -> 0 <= n < 2^64 ->
  dinv (sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |})).
Proof.
  intros d slot g1 n D Hn. assert (HK : K_GZ = 5) by reflexivity.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D))| | |].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth;
      [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth;
      [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth;
      [exact (di_bytes _ D)| intros bs [E|E]; discriminate E].
Qed.

Lemma wk_mf_zapplyS_h : forall kk nt (d0 d1 : DS) l ps (gh : ZHooksS.zgS) hs,
  ArmKitP.mf kk d0 d1 -> 0 <= nt -> d_alloc_n d1 <= ZHooksS.gs_tick gh <= d_alloc_n d1 + nt ->
  ArmKitP.mf (kk + nt) d0 (sd_h (ZLiftSFacts.zapplyS l ps gh d1) hs).
Proof. intros kk nt d0 d1 l ps gh hs F Hnt Ht. unfold ZLiftSFacts.zapplyS. destruct F. destruct d1; cbn in *. constructor; cbn; try assumption; lia. Qed.
Lemma wk_mfL_zapplyS_h : forall kk nt (d0 d1 : DS) l ps (gh : ZHooksS.zgS) hs,
  ArmKitL.mfL kk d0 d1 -> 0 <= nt -> d_alloc_n d1 <= ZHooksS.gs_tick gh <= d_alloc_n d1 + nt ->
  ArmKitL.mfL (kk + nt) d0 (sd_h (ZLiftSFacts.zapplyS l ps gh d1) hs).
Proof. intros kk nt d0 d1 l ps gh hs F Hnt Ht. unfold ZLiftSFacts.zapplyS. destruct F. destruct d1; cbn in *. constructor; cbn; try assumption; lia. Qed.
Lemma wk_mf_zapplyS0 : forall kk (d0 d1 : DS) l ps (gh : ZHooksS.zgS),
  ArmKitP.mf kk d0 d1 -> ZHooksS.gs_tick gh = d_alloc_n d1 -> ArmKitP.mf kk d0 (ZLiftSFacts.zapplyS l ps gh d1).
Proof. intros kk d0 d1 l ps gh F Ht. unfold ZLiftSFacts.zapplyS. destruct F. destruct d1; cbn in *. constructor; cbn; try assumption; lia. Qed.
Lemma wk_mfL_zapplyS0 : forall kk (d0 d1 : DS) l ps (gh : ZHooksS.zgS),
  ArmKitL.mfL kk d0 d1 -> ZHooksS.gs_tick gh = d_alloc_n d1 -> ArmKitL.mfL kk d0 (ZLiftSFacts.zapplyS l ps gh d1).
Proof. intros kk d0 d1 l ps gh F Ht. unfold ZLiftSFacts.zapplyS. destruct F. destruct d1; cbn in *. constructor; cbn; try assumption; lia. Qed.

 
 
 
Definition lift_at {A} (nt : Z) (garb : Z -> Z -> Z) (m : GH -> SMG A) (own : list N) (R : A -> list N -> Prop) (d1 : DS) : Prop :=
  exists a gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh')
    /\ GzRunS.gz_events_ok (d_alloc_n d1) own [] (rev (ZHooksS.gs_log gh'))
    /\ ZHooksS.gs_tick gh' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (d_alloc_n d1)
    /\ Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= nt
    /\ Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksS.gs_log gh')
    /\ R a (GzRunS.gz_kept own (rev (ZHooksS.gs_log gh'))).

Lemma lift_at_nowf : forall {A} nt j garb (m : GH -> SMG A) own R (d1 : DS),
  GzRunNoWf.gz_runS_nowf nt j garb m own R -> lift_at nt garb m own R d1.
Proof.
  intros A nt j garb m own R d1 RUN.
  destruct (RUN (ZHooksS.gs0 d1) eq_refl) as (a & gh' & Erun & _ & _ & Hev & Htk & Hntk & Hreq & _ & Hkept).
  exists a, gh'. split; [exact Erun|]. split; [exact Hev|]. split; [exact Htk|]. split; [exact Hntk|]. split; [exact Hreq| exact Hkept].
Qed.

Lemma lift_at_wf : forall {A} nt j garb (m : GH -> SMG A) own R (d1 : DS),
  SysState.sys_wf (zt_sys (d_t d1)) -> GzRunS.gz_runS nt j garb m own R -> lift_at nt garb m own R d1.
Proof.
  intros A nt j garb m own R d1 Hwf RUN.
  destruct (RUN (ZHooksS.gs0 d1) eq_refl Hwf) as (a & gh' & Erun & _ & _ & Hev & Htk & Hntk & Hreq & _ & _ & Hkept).
  exists a, gh'. split; [exact Erun|]. split; [exact Hev|]. split; [exact Htk|]. split; [exact Hntk|]. split; [exact Hreq| exact Hkept].
Qed.

 
Lemma wk_lib_transient_20 : forall (j : nat) bs, lib_facts bs -> Z.of_nat j <= 20 -> lib_transient j bs.
Proof. intros j bs [LS LC LB] Hj. unfold lib_transient, LIB_CAP, SLACK, BIG_CAP, LIB_BIG_CAP in *. split; [exact LS| lia]. Qed.

 
 
Lemma wk_runS_conjS : forall {A} n j garb (m : GH -> SMG A) own (R1 R2 : A -> list N -> Prop),
  GzRunS.gz_runS n j garb m own R1 -> GzRunS.gz_runS n j garb m own R2 ->
  GzRunS.gz_runS n j garb m own (fun a k => R1 a k /\ R2 a k).
Proof.
  intros A n j garb m own R1 R2 H1 H2 gh L0 SW.
  destruct (H1 gh L0 SW) as (a & gh' & E & S1 & S2 & EV & TK & NT & RQ & PK & SW' & HR1).
  destruct (H2 gh L0 SW) as (a2 & gh2 & E2 & _ & _ & _ & _ & _ & _ & _ & _ & HR2).
  rewrite E in E2. injection E2 as <- <-.
  exists a, gh'. split; [exact E|]. split; [exact S1|]. split; [exact S2|]. split; [exact EV|]. split; [exact TK|].
  split; [exact NT|]. split; [exact RQ|]. split; [exact PK|]. split; [exact SW'|]. split; [exact HR1| exact HR2].
Qed.

Lemma wk_runS_mfact : forall {A} n j garb (m : GH -> SMG A) own (R : A -> list N -> Prop) (P : A -> Prop),
  GzRunS.gz_runS n j garb m own R ->
  (forall gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> P a) ->
  GzRunS.gz_runS n j garb m own (fun a k => R a k /\ P a).
Proof.
  intros A n j garb m own R P H HP gh L0 SW.
  destruct (H gh L0 SW) as (a & gh' & E & S1 & S2 & EV & TK & NT & RQ & PK & SW' & HR).
  exists a, gh'. split; [exact E|]. split; [exact S1|]. split; [exact S2|]. split; [exact EV|]. split; [exact TK|].
  split; [exact NT|]. split; [exact RQ|]. split; [exact PK|]. split; [exact SW'|]. split; [exact HR| exact (HP gh a gh' E)].
Qed.

 
Lemma wk_runS_conjL : forall {A} n j n2 j2 garb (m : GH -> SMG A) own (R1 R2 : A -> list N -> Prop),
  GzRunS.gz_runS n j garb m own R1 -> GzRunFacts.gz_runL n2 j2 garb m own R2 ->
  GzRunS.gz_runS n j garb m own (fun a k => R1 a k /\ R2 a k).
Proof.
  intros A n j n2 j2 garb m own R1 R2 H1 H2 gh L0 SW.
  destruct (H1 gh L0 SW) as (a & gh' & E & S1 & S2 & EV & TK & NT & RQ & PK & SW' & HR1).
  destruct (H2 gh SW) as (a2 & gh2 & es & E2 & LOG & _ & _ & _ & _ & _ & _ & _ & _ & HR2).
  rewrite E in E2. injection E2 as <- <-. rewrite L0, app_nil_r in LOG.
  exists a, gh'. split; [exact E|]. split; [exact S1|]. split; [exact S2|]. split; [exact EV|]. split; [exact TK|].
  split; [exact NT|]. split; [exact RQ|]. split; [exact PK|]. split; [exact SW'|]. split; [exact HR1|].
  rewrite LOG, rev_involutive. exact HR2.
Qed.

 
 
 
Lemma wk_hstore_core : forall {A B} (m : GH -> SMG A) (sel : A -> GzStateS.gzst) (k : A -> MDP B) X kk nt (d0 d1 : DS) garb slot n g
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  lift_at nt garb m (GzStateS.gz_blks g) R d1 ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (sel a)) kept /\ OIdef.OI_D (ZO_gz (sel a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (sel a)) <= 5)%nat) ->
  (forall a d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k a) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun a => bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz (sel a)) n)
                       (fun _ => k a))) Q.
Proof.
  intros A B m sel k X kk nt d0 d1 garb slot n g R Q (D1 & L1 & F1) Hkk Hnt Hkn Hroom Hn Hp
    (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) HR HB Hk.
  pose proof (ArmKitP.mf_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  pose proof (wk_kept_nodup d1 slot g _ D1 L1 Hp Hev ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as HND.
  eapply dspecP_bind.
  { eapply ZLiftSFactsP.zliftS_G; [exact Erun| apply req_okT_P_all; exact Hreq]. }
  intros a'. apply dspecP_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HG).
  destruct (HR a _ Hkept HND) as [Hperm HOI].
  set (d1' := ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
  set (e' := {| h_kind := K_GZ; h_p := Some (ZO_gz (sel a)); h_n := n |}).
  eapply (bind_G _ _ X _ tt (sd_h d1' (set_nthN slot (d_h d1') e'))).
  { eapply dspecP_pre; [apply (modify_G (fun d : DS => sd_h d (set_nthN slot (d_h d) e')) X d1'); exact (wk_dheld_sd_h _ _)|].
    intros d s mo (-> & -> & ->). split; [reflexivity| exact HG]. }
  apply (Hk a).
  assert (Eh : d_h d1' = d_h d1) by (unfold d1'; apply wk_zapplyS_h).
  split; [| split].
  - apply wk_dinv_store_gz; [| exact Hn]. unfold d1'. apply wk_dinv_zapplyS; [exact D1| | rewrite Htk; lia].
    rewrite Htk. split; assumption.
  - apply (wk_libinvS_same (sd_h (sd_blocks d1 (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks d1))) (set_nthN slot (d_h d1) e'))).
    + apply (refile_gzS d1 slot g (sel a) (rev (ZHooksS.gs_log gh')) ps n); [exact D1| exact L1| exact Hp| exact Hev| rewrite nZA_rev; exact Hlen|
                         rewrite DinvKeepGz.gz_ntick_rev; lia| apply Forall_rev; exact Hreq| exact Hperm| exact HOI|].
      apply (HB a); [exists gh'; split; [exact Erun| reflexivity]| exact Hev| rewrite nZA_rev; exact Hlen| rewrite DinvKeepGz.gz_ntick_rev; exact Hntk|
                     apply Forall_rev; exact Hreq| exact Hkept].
    + rewrite !wk_sd_h_h, Eh. reflexivity.
    + rewrite !wk_sd_h_blocks, wk_sd_blocks_blocks. unfold d1'. apply wk_zapplyS_blocks.
  - unfold d1'. apply wk_mf_zapplyS_h; [exact F1| exact Hnt| rewrite Htk; lia].
Qed.

Lemma wk_hstore_coreL : forall {A B} (m : GH -> SMG A) (sel : A -> GzStateS.gzst) (k : A -> MDP B) X kk nt (d0 d1 : DS) garb slot n g
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  lift_at nt garb m (GzStateS.gz_blks g) R d1 ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (sel a)) kept /\ OIdef.OI_D (ZO_gz (sel a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (sel a)) <= 5)%nat) ->
  (forall a d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k a) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun a => bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz (sel a)) n)
                       (fun _ => k a))) Q.
Proof.
  intros A B m sel k X kk nt d0 d1 garb slot n g R Q (D1 & L1 & F1) Hkk Hnt Hn15 Hkn Hroom Hn Hp
    (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) HR HB Hk.
  pose proof (ArmKitL.mfL_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  pose proof (wk_kept_nodup d1 slot g _ D1 L1 Hp Hev ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as HND.
  assert (HT : lib_transient (nZA (ZHooksS.gs_log gh')) (d_blocks d1)).
  { apply wk_lib_transient_20;
      [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_facts_ok OIdef.OI_D d1 D1 L1)|].
    pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log gh')). lia. }
  eapply dspecL_bind.
  { eapply ZLiftSFactsP.zliftS_L; [exact Erun| exact Hreq| exact D1| exact HT]. }
  intros a'. apply dspecL_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HQC).
  destruct (HR a _ Hkept HND) as [Hperm HOI].
  set (d1' := ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
  set (e' := {| h_kind := K_GZ; h_p := Some (ZO_gz (sel a)); h_n := n |}).
  eapply (bind_Q _ _ X _ tt (sd_h d1' (set_nthN slot (d_h d1') e'))).
  { eapply dspecL_pre; [apply (modify_Q (fun d : DS => sd_h d (set_nthN slot (d_h d) e')) X d1'); exact (wk_held_sd_h _ _)|].
    intros d s mo (-> & -> & ->). split; [reflexivity| exact HQC]. }
  apply (Hk a).
  assert (Eh : d_h d1' = d_h d1) by (unfold d1'; apply wk_zapplyS_h).
  split; [| split].
  - apply wk_dinv_store_gz; [| exact Hn]. unfold d1'. apply wk_dinv_zapplyS; [exact D1| | rewrite Htk; lia].
    rewrite Htk. split; assumption.
  - apply (wk_libinvS_same (sd_h (sd_blocks d1 (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks d1))) (set_nthN slot (d_h d1) e'))).
    + apply (refile_gzS d1 slot g (sel a) (rev (ZHooksS.gs_log gh')) ps n); [exact D1| exact L1| exact Hp| exact Hev| rewrite nZA_rev; exact Hlen|
                         rewrite DinvKeepGz.gz_ntick_rev; lia| apply Forall_rev; exact Hreq| exact Hperm| exact HOI|].
      apply (HB a); [exists gh'; split; [exact Erun| reflexivity]| exact Hev| rewrite nZA_rev; exact Hlen| rewrite DinvKeepGz.gz_ntick_rev; exact Hntk|
                     apply Forall_rev; exact Hreq| exact Hkept].
    + rewrite !wk_sd_h_h, Eh. reflexivity.
    + rewrite !wk_sd_h_blocks, wk_sd_blocks_blocks. unfold d1'. apply wk_zapplyS_blocks.
  - unfold d1'. apply wk_mfL_zapplyS_h; [exact F1| exact Hnt| rewrite Htk; lia].
Qed.

 
Lemma wk_hstore_core2 : forall {A B} (m : GH -> SMG (A * GzStateS.gzst)) (k : A -> GzStateS.gzst -> MDP B) X kk nt (d0 d1 : DS) garb slot n g
    (R : A * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  lift_at nt garb m (GzStateS.gz_blks g) R d1 ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r g1 d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k r g1) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r g1))) Q.
Proof.
  intros A B m k X kk nt d0 d1 garb slot n g R Q (D1 & L1 & F1) Hkk Hnt Hkn Hroom Hn Hp
    (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) HR HB Hk.
  pose proof (ArmKitP.mf_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  pose proof (wk_kept_nodup d1 slot g _ D1 L1 Hp Hev ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as HND.
  eapply dspecP_bind.
  { eapply ZLiftSFactsP.zliftS_G; [exact Erun| apply req_okT_P_all; exact Hreq]. }
  intros a'. apply dspecP_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HG).
  destruct (HR a _ Hkept HND) as [Hperm HOI].
  pose proof (HB a (rev (ZHooksS.gs_log gh')) ps (ex_intro _ gh' (conj Erun eq_refl)) Hev ltac:(rewrite nZA_rev; exact Hlen)
                ltac:(rewrite DinvKeepGz.gz_ntick_rev; exact Hntk) ltac:(apply Forall_rev; exact Hreq) Hkept) as Hbig.
  destruct a as [r g1]. cbn [snd] in Hperm, HOI, Hbig. cbv beta iota.
  set (d1' := ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
  set (e' := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |}).
  eapply (bind_G _ _ X _ tt (sd_h d1' (set_nthN slot (d_h d1') e'))).
  { eapply dspecP_pre; [apply (modify_G (fun d : DS => sd_h d (set_nthN slot (d_h d) e')) X d1'); exact (wk_dheld_sd_h _ _)|].
    intros d s mo (-> & -> & ->). split; [reflexivity| exact HG]. }
  apply (Hk r g1).
  assert (Eh : d_h d1' = d_h d1) by (unfold d1'; apply wk_zapplyS_h).
  split; [| split].
  - apply wk_dinv_store_gz; [| exact Hn]. unfold d1'. apply wk_dinv_zapplyS; [exact D1| | rewrite Htk; lia].
    rewrite Htk. split; assumption.
  - apply (wk_libinvS_same (sd_h (sd_blocks d1 (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks d1))) (set_nthN slot (d_h d1) e'))).
    + apply (refile_gzS d1 slot g g1 (rev (ZHooksS.gs_log gh')) ps n); [exact D1| exact L1| exact Hp| exact Hev| rewrite nZA_rev; exact Hlen|
                         rewrite DinvKeepGz.gz_ntick_rev; lia| apply Forall_rev; exact Hreq| exact Hperm| exact HOI| exact Hbig].
    + rewrite !wk_sd_h_h, Eh. reflexivity.
    + rewrite !wk_sd_h_blocks, wk_sd_blocks_blocks. unfold d1'. apply wk_zapplyS_blocks.
  - unfold d1'. apply wk_mf_zapplyS_h; [exact F1| exact Hnt| rewrite Htk; lia].
Qed.

Lemma wk_hstore_core2L : forall {A B} (m : GH -> SMG (A * GzStateS.gzst)) (k : A -> GzStateS.gzst -> MDP B) X kk nt (d0 d1 : DS) garb slot n g
    (R : A * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  lift_at nt garb m (GzStateS.gz_blks g) R d1 ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r g1 d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k r g1) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r g1))) Q.
Proof.
  intros A B m k X kk nt d0 d1 garb slot n g R Q (D1 & L1 & F1) Hkk Hnt Hn15 Hkn Hroom Hn Hp
    (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) HR HB Hk.
  pose proof (ArmKitL.mfL_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  pose proof (wk_kept_nodup d1 slot g _ D1 L1 Hp Hev ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as HND.
  assert (HT : lib_transient (nZA (ZHooksS.gs_log gh')) (d_blocks d1)).
  { apply wk_lib_transient_20;
      [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_facts_ok OIdef.OI_D d1 D1 L1)|].
    pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log gh')). lia. }
  eapply dspecL_bind.
  { eapply ZLiftSFactsP.zliftS_L; [exact Erun| exact Hreq| exact D1| exact HT]. }
  intros a'. apply dspecL_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HQC).
  destruct (HR a _ Hkept HND) as [Hperm HOI].
  pose proof (HB a (rev (ZHooksS.gs_log gh')) ps (ex_intro _ gh' (conj Erun eq_refl)) Hev ltac:(rewrite nZA_rev; exact Hlen)
                ltac:(rewrite DinvKeepGz.gz_ntick_rev; exact Hntk) ltac:(apply Forall_rev; exact Hreq) Hkept) as Hbig.
  destruct a as [r g1]. cbn [snd] in Hperm, HOI, Hbig. cbv beta iota.
  set (d1' := ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
  set (e' := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |}).
  eapply (bind_Q _ _ X _ tt (sd_h d1' (set_nthN slot (d_h d1') e'))).
  { eapply dspecL_pre; [apply (modify_Q (fun d : DS => sd_h d (set_nthN slot (d_h d) e')) X d1'); exact (wk_held_sd_h _ _)|].
    intros d s mo (-> & -> & ->). split; [reflexivity| exact HQC]. }
  apply (Hk r g1).
  assert (Eh : d_h d1' = d_h d1) by (unfold d1'; apply wk_zapplyS_h).
  split; [| split].
  - apply wk_dinv_store_gz; [| exact Hn]. unfold d1'. apply wk_dinv_zapplyS; [exact D1| | rewrite Htk; lia].
    rewrite Htk. split; assumption.
  - apply (wk_libinvS_same (sd_h (sd_blocks d1 (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks d1))) (set_nthN slot (d_h d1) e'))).
    + apply (refile_gzS d1 slot g g1 (rev (ZHooksS.gs_log gh')) ps n); [exact D1| exact L1| exact Hp| exact Hev| rewrite nZA_rev; exact Hlen|
                         rewrite DinvKeepGz.gz_ntick_rev; lia| apply Forall_rev; exact Hreq| exact Hperm| exact HOI| exact Hbig].
    + rewrite !wk_sd_h_h, Eh. reflexivity.
    + rewrite !wk_sd_h_blocks, wk_sd_blocks_blocks. unfold d1'. apply wk_zapplyS_blocks.
  - unfold d1'. apply wk_mfL_zapplyS_h; [exact F1| exact Hnt| rewrite Htk; lia].
Qed.

 
 
 
Lemma zliftS_hstore_mf : forall {A B} (m : GH -> SMG A) (sel : A -> GzStateS.gzst) (k : A -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  GzRunNoWf.gz_runS_nowf nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (sel a)) kept /\ OIdef.OI_D (ZO_gz (sel a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (sel a)) <= 5)%nat) ->
  (forall a d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k a) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun a => bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz (sel a)) n)
                       (fun _ => k a))) Q.
Proof.
  intros A B m sel k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp RUN.
  exact (wk_hstore_core m sel k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp (lift_at_nowf nt j garb m _ R d1 RUN)).
Qed.

Lemma zliftS_hstore_mfL : forall {A B} (m : GH -> SMG A) (sel : A -> GzStateS.gzst) (k : A -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  GzRunNoWf.gz_runS_nowf nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (sel a)) kept /\ OIdef.OI_D (ZO_gz (sel a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (sel a)) <= 5)%nat) ->
  (forall a d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k a) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun a => bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz (sel a)) n)
                       (fun _ => k a))) Q.
Proof.
  intros A B m sel k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp RUN.
  exact (wk_hstore_coreL m sel k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp (lift_at_nowf nt j garb m _ R d1 RUN)).
Qed.

Lemma zliftS_hstore_mfW : forall {A B} (m : GH -> SMG A) (sel : A -> GzStateS.gzst) (k : A -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  SysState.sys_wf (zt_sys (d_t d1)) -> GzRunS.gz_runS nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (sel a)) kept /\ OIdef.OI_D (ZO_gz (sel a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (sel a)) <= 5)%nat) ->
  (forall a d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k a) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun a => bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz (sel a)) n)
                       (fun _ => k a))) Q.
Proof.
  intros A B m sel k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp Hwf RUN.
  exact (wk_hstore_core m sel k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp (lift_at_wf nt j garb m _ R d1 Hwf RUN)).
Qed.

Lemma zliftS_hstore_mfLW : forall {A B} (m : GH -> SMG A) (sel : A -> GzStateS.gzst) (k : A -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  SysState.sys_wf (zt_sys (d_t d1)) -> GzRunS.gz_runS nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (sel a)) kept /\ OIdef.OI_D (ZO_gz (sel a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (sel a)) <= 5)%nat) ->
  (forall a d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k a) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun a => bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz (sel a)) n)
                       (fun _ => k a))) Q.
Proof.
  intros A B m sel k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp Hwf RUN.
  exact (wk_hstore_coreL m sel k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp (lift_at_wf nt j garb m _ R d1 Hwf RUN)).
Qed.

Lemma zliftS_hstore_mf2 : forall {A B} (m : GH -> SMG (A * GzStateS.gzst)) (k : A -> GzStateS.gzst -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : A * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  GzRunNoWf.gz_runS_nowf nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r g1 d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k r g1) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r g1))) Q.
Proof.
  intros A B m k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp RUN.
  exact (wk_hstore_core2 m k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp (lift_at_nowf nt j garb m _ R d1 RUN)).
Qed.

Lemma zliftS_hstore_mfL2 : forall {A B} (m : GH -> SMG (A * GzStateS.gzst)) (k : A -> GzStateS.gzst -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : A * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  GzRunNoWf.gz_runS_nowf nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r g1 d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k r g1) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r g1))) Q.
Proof.
  intros A B m k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp RUN.
  exact (wk_hstore_core2L m k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp (lift_at_nowf nt j garb m _ R d1 RUN)).
Qed.

Lemma zliftS_hstore_mf2W : forall {A B} (m : GH -> SMG (A * GzStateS.gzst)) (k : A -> GzStateS.gzst -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : A * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  SysState.sys_wf (zt_sys (d_t d1)) -> GzRunS.gz_runS nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r g1 d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k r g1) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r g1))) Q.
Proof.
  intros A B m k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp Hwf RUN.
  exact (wk_hstore_core2 m k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp (lift_at_wf nt j garb m _ R d1 Hwf RUN)).
Qed.

Lemma zliftS_hstore_mfL2W : forall {A B} (m : GH -> SMG (A * GzStateS.gzst)) (k : A -> GzStateS.gzst -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : A * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  SysState.sys_wf (zt_sys (d_t d1)) -> GzRunS.gz_runS nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r g1 d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k r g1) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r g1))) Q.
Proof.
  intros A B m k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp Hwf RUN.
  exact (wk_hstore_core2L m k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp (lift_at_wf nt j garb m _ R d1 Hwf RUN)).
Qed.

 
 
 
Lemma wk_hstore_core3 : forall {B} (m : GH -> SMG (Z * list Z * GzStateS.gzst)) (k : Z -> list Z -> GzStateS.gzst -> MDP B) X kk nt (d0 d1 : DS) garb slot n g
    (R : Z * list Z * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  lift_at nt garb m (GzStateS.gz_blks g) R d1 ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r bz g1 d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k r bz g1) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, bz, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r bz g1))) Q.
Proof.
  intros B m k X kk nt d0 d1 garb slot n g R Q (D1 & L1 & F1) Hkk Hnt Hkn Hroom Hn Hp
    (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) HR HB Hk.
  pose proof (ArmKitP.mf_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  pose proof (wk_kept_nodup d1 slot g _ D1 L1 Hp Hev ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as HND.
  eapply dspecP_bind.
  { eapply ZLiftSFactsP.zliftS_G; [exact Erun| apply req_okT_P_all; exact Hreq]. }
  intros a'. apply dspecP_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HG).
  destruct (HR a _ Hkept HND) as [Hperm HOI].
  pose proof (HB a (rev (ZHooksS.gs_log gh')) ps (ex_intro _ gh' (conj Erun eq_refl)) Hev ltac:(rewrite nZA_rev; exact Hlen)
                ltac:(rewrite DinvKeepGz.gz_ntick_rev; exact Hntk) ltac:(apply Forall_rev; exact Hreq) Hkept) as Hbig.
  destruct a as [[r bz] g1]. cbn [snd] in Hperm, HOI, Hbig. cbv beta iota.
  set (d1' := ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
  set (e' := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |}).
  eapply (bind_G _ _ X _ tt (sd_h d1' (set_nthN slot (d_h d1') e'))).
  { eapply dspecP_pre; [apply (modify_G (fun d : DS => sd_h d (set_nthN slot (d_h d) e')) X d1'); exact (wk_dheld_sd_h _ _)|].
    intros d s mo (-> & -> & ->). split; [reflexivity| exact HG]. }
  apply (Hk r bz g1).
  assert (Eh : d_h d1' = d_h d1) by (unfold d1'; apply wk_zapplyS_h).
  split; [| split].
  - apply wk_dinv_store_gz; [| exact Hn]. unfold d1'. apply wk_dinv_zapplyS; [exact D1| | rewrite Htk; lia].
    rewrite Htk. split; assumption.
  - apply (wk_libinvS_same (sd_h (sd_blocks d1 (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks d1))) (set_nthN slot (d_h d1) e'))).
    + apply (refile_gzS d1 slot g g1 (rev (ZHooksS.gs_log gh')) ps n); [exact D1| exact L1| exact Hp| exact Hev| rewrite nZA_rev; exact Hlen|
                         rewrite DinvKeepGz.gz_ntick_rev; lia| apply Forall_rev; exact Hreq| exact Hperm| exact HOI| exact Hbig].
    + rewrite !wk_sd_h_h, Eh. reflexivity.
    + rewrite !wk_sd_h_blocks, wk_sd_blocks_blocks. unfold d1'. apply wk_zapplyS_blocks.
  - unfold d1'. apply wk_mf_zapplyS_h; [exact F1| exact Hnt| rewrite Htk; lia].
Qed.

Lemma wk_hstore_core3L : forall {B} (m : GH -> SMG (Z * list Z * GzStateS.gzst)) (k : Z -> list Z -> GzStateS.gzst -> MDP B) X kk nt (d0 d1 : DS) garb slot n g
    (R : Z * list Z * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  lift_at nt garb m (GzStateS.gz_blks g) R d1 ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r bz g1 d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k r bz g1) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, bz, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r bz g1))) Q.
Proof.
  intros B m k X kk nt d0 d1 garb slot n g R Q (D1 & L1 & F1) Hkk Hnt Hn15 Hkn Hroom Hn Hp
    (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) HR HB Hk.
  pose proof (ArmKitL.mfL_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  pose proof (wk_kept_nodup d1 slot g _ D1 L1 Hp Hev ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as HND.
  assert (HT : lib_transient (nZA (ZHooksS.gs_log gh')) (d_blocks d1)).
  { apply wk_lib_transient_20;
      [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_facts_ok OIdef.OI_D d1 D1 L1)|].
    pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log gh')). lia. }
  eapply dspecL_bind.
  { eapply ZLiftSFactsP.zliftS_L; [exact Erun| exact Hreq| exact D1| exact HT]. }
  intros a'. apply dspecL_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HQC).
  destruct (HR a _ Hkept HND) as [Hperm HOI].
  pose proof (HB a (rev (ZHooksS.gs_log gh')) ps (ex_intro _ gh' (conj Erun eq_refl)) Hev ltac:(rewrite nZA_rev; exact Hlen)
                ltac:(rewrite DinvKeepGz.gz_ntick_rev; exact Hntk) ltac:(apply Forall_rev; exact Hreq) Hkept) as Hbig.
  destruct a as [[r bz] g1]. cbn [snd] in Hperm, HOI, Hbig. cbv beta iota.
  set (d1' := ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
  set (e' := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |}).
  eapply (bind_Q _ _ X _ tt (sd_h d1' (set_nthN slot (d_h d1') e'))).
  { eapply dspecL_pre; [apply (modify_Q (fun d : DS => sd_h d (set_nthN slot (d_h d) e')) X d1'); exact (wk_held_sd_h _ _)|].
    intros d s mo (-> & -> & ->). split; [reflexivity| exact HQC]. }
  apply (Hk r bz g1).
  assert (Eh : d_h d1' = d_h d1) by (unfold d1'; apply wk_zapplyS_h).
  split; [| split].
  - apply wk_dinv_store_gz; [| exact Hn]. unfold d1'. apply wk_dinv_zapplyS; [exact D1| | rewrite Htk; lia].
    rewrite Htk. split; assumption.
  - apply (wk_libinvS_same (sd_h (sd_blocks d1 (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks d1))) (set_nthN slot (d_h d1) e'))).
    + apply (refile_gzS d1 slot g g1 (rev (ZHooksS.gs_log gh')) ps n); [exact D1| exact L1| exact Hp| exact Hev| rewrite nZA_rev; exact Hlen|
                         rewrite DinvKeepGz.gz_ntick_rev; lia| apply Forall_rev; exact Hreq| exact Hperm| exact HOI| exact Hbig].
    + rewrite !wk_sd_h_h, Eh. reflexivity.
    + rewrite !wk_sd_h_blocks, wk_sd_blocks_blocks. unfold d1'. apply wk_zapplyS_blocks.
  - unfold d1'. apply wk_mfL_zapplyS_h; [exact F1| exact Hnt| rewrite Htk; lia].
Qed.

Lemma zliftS_hstore_mf3W : forall {B} (m : GH -> SMG (Z * list Z * GzStateS.gzst)) (k : Z -> list Z -> GzStateS.gzst -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : Z * list Z * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  SysState.sys_wf (zt_sys (d_t d1)) -> GzRunS.gz_runS nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r bz g1 d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k r bz g1) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, bz, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r bz g1))) Q.
Proof.
  intros B m k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp Hwf RUN.
  exact (wk_hstore_core3 m k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hkn Hroom Hn Hp (lift_at_wf nt j garb m _ R d1 Hwf RUN)).
Qed.

Lemma zliftS_hstore_mfL3W : forall {B} (m : GH -> SMG (Z * list Z * GzStateS.gzst)) (k : Z -> list Z -> GzStateS.gzst -> MDP B) X kk nt j (d0 d1 : DS) garb slot n g
    (R : Z * list Z * GzStateS.gzst -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 20 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  0 <= n < 2^64 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  SysState.sys_wf (zt_sys (d_t d1)) -> GzRunS.gz_runS nt j garb m (GzStateS.gz_blks g) R ->
  (forall a kept, R a kept -> List.NoDup kept -> Permutation (GzStateS.gz_blks (snd a)) kept /\ OIdef.OI_D (ZO_gz (snd a))) ->
  (forall a es ps, (exists gh', m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = Prog.MRet (a, gh') /\ es = rev (ZHooksS.gs_log gh')) ->
     GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
     Z.of_nat (GzRunS.gz_ntick es) <= nt -> Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es ->
     R a (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d1)) (GzStateS.gz_blks (snd a)) <= 5)%nat) ->
  (forall r bz g1 d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k r bz g1) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun res => let '(r, bz, g1) := res in
          bindD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) n)
                (fun _ => k r bz g1))) Q.
Proof.
  intros B m k X kk nt j d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp Hwf RUN.
  exact (wk_hstore_core3L m k X kk nt d0 d1 garb slot n g R Q M Hkk Hnt Hn15 Hkn Hroom Hn Hp (lift_at_wf nt j garb m _ R d1 Hwf RUN)).
Qed.

 
 
 
Lemma zliftS_mf0 : forall {A B} (m : GH -> SMG A) (k : A -> MDP B) X kk j (d0 d1 : DS) garb
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  GzRunNoWf.gz_runS_nowf 0 j garb m [] R ->
  (forall a d2, ArmKitP.MP libinvSD kk d0 d2 -> dspecP (atG X d2) (k a) Q) ->
  dspecP (atG X d1) (bindD (ZHooksS.zliftS raw_malloc raw_free garb m) k) Q.
Proof.
  intros A B m k X kk j d0 d1 garb R Q (D1 & L1 & F1) Hkk Hroom RUN Hk.
  pose proof (ArmKitP.mf_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  destruct (lift_at_nowf 0 j garb m [] R d1 RUN) as (a & gh' & Erun & Hev & Htk & Hntk & Hreq & _).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  assert (Hnil : rev (ZHooksS.gs_log gh') = []).
  { apply (wk_events_nil _ (d_alloc_n d1) Hev). rewrite DinvKeepGz.gz_ntick_rev. lia. }
  assert (Ht : ZHooksS.gs_tick gh' = d_alloc_n d1) by lia.
  eapply dspecP_bind.
  { eapply ZLiftSFactsP.zliftS_G; [exact Erun| apply req_okT_P_all; exact Hreq]. }
  intros a'. apply dspecP_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HG).
  eapply dspecP_pre; [apply (Hk a)|].
  2:{ intros d s mo (-> & -> & ->). split; [reflexivity| exact HG]. }
  rewrite Hnil. split; [| split].
  - apply wk_dinv_zapplyS; [exact D1| rewrite Ht; split; constructor| rewrite Ht; lia].
  - apply (wk_libinvS_same d1); [exact L1| apply wk_zapplyS_h| rewrite wk_zapplyS_blocks; reflexivity].
  - apply wk_mf_zapplyS0; [exact F1| exact Ht].
Qed.

Lemma zliftS_mfL0 : forall {A B} (m : GH -> SMG A) (k : A -> MDP B) X kk j (d0 d1 : DS) garb
    (R : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  GzRunNoWf.gz_runS_nowf 0 j garb m [] R ->
  (forall a d2, ArmKitL.MPL libinvSD kk d0 d2 -> dspecL (atQ X d2) (k a) Q) ->
  dspecL (atQ X d1) (bindD (ZHooksS.zliftS raw_malloc raw_free garb m) k) Q.
Proof.
  intros A B m k X kk j d0 d1 garb R Q (D1 & L1 & F1) Hkk Hroom RUN Hk.
  pose proof (ArmKitL.mfL_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  destruct (lift_at_nowf 0 j garb m [] R d1 RUN) as (a & gh' & Erun & Hev & Htk & Hntk & Hreq & _).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  assert (Hnil : rev (ZHooksS.gs_log gh') = []).
  { apply (wk_events_nil _ (d_alloc_n d1) Hev). rewrite DinvKeepGz.gz_ntick_rev. lia. }
  assert (Hl0 : ZHooksS.gs_log gh' = []).
  { apply (f_equal (@rev _)) in Hnil. rewrite rev_involutive in Hnil. exact Hnil. }
  assert (Ht : ZHooksS.gs_tick gh' = d_alloc_n d1) by lia.
  assert (HT : lib_transient (nZA (ZHooksS.gs_log gh')) (d_blocks d1)).
  { rewrite Hl0. apply wk_lib_transient_20;
      [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_facts_ok OIdef.OI_D d1 D1 L1)| cbn; lia]. }
  eapply dspecL_bind.
  { eapply ZLiftSFactsP.zliftS_L; [exact Erun| exact Hreq| exact D1| exact HT]. }
  intros a'. apply dspecL_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HQC).
  eapply dspecL_pre; [apply (Hk a)|].
  2:{ intros d s mo (-> & -> & ->). split; [reflexivity| exact HQC]. }
  rewrite Hnil. split; [| split].
  - apply wk_dinv_zapplyS; [exact D1| rewrite Ht; split; constructor| rewrite Ht; lia].
  - apply (wk_libinvS_same d1); [exact L1| apply wk_zapplyS_h| rewrite wk_zapplyS_blocks; reflexivity].
  - apply wk_mfL_zapplyS0; [exact F1| exact Ht].
Qed.

 
 
 
Lemma walkP_specP : forall X K (d0 : DS) (m : MDP Z), 239 * K <= ARM_OUT_MAX ->
  dspecP (atG X d0) m (stGv X (fun rc d' => ArmKitP.MP libinvSD K d0 d' /\ 0 <= rc <= 2)) ->
  mspecP (GI (dheld d0 ++ X)) (m d0)
         (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinvSD d' /\ arm_frame d0 d' /\ 0 <= rc <= 2).
Proof.
  intros X K d0 m HK H.
  eapply mspecP_conseq; [exact (H d0)| intros s mo HG; split; [reflexivity| exact HG]|].
  intros [rc d'] s mo [[(D' & L' & F') Hrc] HG]. cbn in *. split; [exact HG|]. split; [exact D'|]. split; [exact L'|].
  split; [| exact Hrc]. eapply ArmKitP.mf_arm_frame; [exact F'| exact HK].
Qed.

Lemma walkL_specL : forall X K (d0 : DS) (m : MDP Z), callerX X -> 239 * K <= ARM_OUT_MAX ->
  dspecL (atQ X d0) m (stQv X (fun rc d' => ArmKitL.MPL libinvSD K d0 d' /\ 0 <= rc <= 2)) ->
  mspecL LBUDGET (QD X d0) (m d0)
         (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinvSD d' /\ arm_frame d0 d' /\ 0 <= rc <= 2).
Proof.
  intros X K d0 m HX HK H.
  eapply mspecL_conseq; [exact (H d0)| intros s mo HG; split; [reflexivity| split; [exact HG| exact HX]]|].
  intros [rc d'] s mo [[(D' & L' & F') Hrc] [HG _]]. cbn in *. split; [exact HG|]. split; [exact D'|]. split; [exact L'|].
  split; [| exact Hrc]. eapply ArmKitL.mfL_arm_frame; [exact F'| exact HK].
Qed.

Lemma ret_v_mf : forall {A} X k K (d0 d1 : DS) (a : A), ArmKitP.MP libinvSD k d0 d1 -> k <= K ->
  dspecP (atG X d1) (ret a) (stGv X (fun _ d' => ArmKitP.MP libinvSD K d0 d')).
Proof.
  intros A X k K d0 d1 a (D & L & F) Hk. eapply resG_stGv; [apply ret_G|].
  split; [exact D|]. split; [exact L| eapply ArmKitP.mf_mono; [exact F| lia]].
Qed.

Lemma ret_v_mfL : forall {A} X k K (d0 d1 : DS) (a : A), ArmKitL.MPL libinvSD k d0 d1 -> k <= K ->
  dspecL (atQ X d1) (ret a) (stQv X (fun _ d' => ArmKitL.MPL libinvSD K d0 d')).
Proof.
  intros A X k K d0 d1 a (D & L & F) Hk. eapply resQ_stQv; [apply ret_Q|].
  split; [exact D|]. split; [exact L| eapply ArmKitL.mfL_mono; [exact F| lia]].
Qed.

 
 
 

 
 
 
 
Lemma wk_etwl_tall : forall {A} B (t : itree node (exc A)) mo (Q : A -> Model -> Prop) (Phi : A -> Prop),
  etwl B t mo Q -> tall Phi t -> etwl B t mo (fun a mo1 => Q a mo1 /\ Phi a).
Proof.
  intros A B t. induction t as [r|n k IH]; intros mo Q Phi H Ht; unfold etwl in *; cbn [twl tall] in *.
  - destruct r as [|a]; cbn in *; [exact H| split; [exact H| exact Ht]].
  - destruct H as [HN Hk]. split; [exact HN|]. intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as [HB Hk'].
    split; [exact HB|]. apply IH; [exact Hk'| apply Ht].
Qed.

 
Lemma wk_dspecP_dT : forall {A} (P : dassn PState bptr zt zobj) (m : MDP A) (Q : A -> dassn PState bptr zt zobj)
    (R : DS -> Prop) (R' : A -> DS -> Prop),
  dspecP P m Q -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.dT R m R' ->
  dspecP (fun d s mo => P d s mo /\ R d) m (fun a d s mo => Q a d s mo /\ R' a d).
Proof.
  intros A P m Q R R' Hm HT d s mo [HP HR].
  pose proof (etwfP_tall _ _ _ _ (Hm d s mo HP) (HT d s HR)) as H3.
  eapply etwfP_mono; [exact H3|]. intros p mo1 [Hq Hr]. split; [exact Hq| exact Hr].
Qed.

Lemma wk_dspecL_dT : forall {A} (P : dassn PState bptr zt zobj) (m : MDP A) (Q : A -> dassn PState bptr zt zobj)
    (R : DS -> Prop) (R' : A -> DS -> Prop),
  dspecL P m Q -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.dT R m R' ->
  dspecL (fun d s mo => P d s mo /\ R d) m (fun a d s mo => Q a d s mo /\ R' a d).
Proof.
  intros A P m Q R R' Hm HT d s mo [HP HR].
  pose proof (wk_etwl_tall _ _ _ _ _ (Hm d s mo HP) (HT d s HR)) as H3.
  eapply etwl_mono; [exact H3|]. intros p mo1 [Hq Hr]. split; [exact Hq| exact Hr].
Qed.

 
Lemma wk_step_keepP : forall {A} (m : MDP A) X (d0 : DS) (K : A -> DS -> Prop),
  dspecP (atG X d0) m (stGv X K) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH m -> DinvKeepS.KB m ->
  dspecP (atG X d0) m (stGv X (fun a d' => K a d' /\ d_h d' = d_h d0 /\ d_blocks d' = d_blocks d0 /\ d_t d' = d_t d0)).
Proof.
  intros A m X d0 K Hm HH HB.
  pose proof (wk_dspecP_dT _ _ _ _ _ Hm (HH (d_h d0))) as H1.
  pose proof (wk_dspecP_dT _ _ _ _ _ H1 (HB (d_blocks d0, d_t d0))) as H2.
  eapply dspecP_pre; [eapply dspecP_post; [exact H2|]|].
  - intros a d s mo [[[HK HG] Eh] Ebt]. injection Ebt as Eb Et.
    split; [| exact HG]. split; [exact HK| split; [exact Eh| split; [exact Eb| exact Et]]].
  - intros d s mo [-> HG]. split; [split; [split; [reflexivity| exact HG]| reflexivity]| reflexivity].
Qed.

Lemma wk_step_keepL : forall {A} (m : MDP A) X (d0 : DS) (K : A -> DS -> Prop),
  dspecL (atQ X d0) m (stQv X K) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH m -> DinvKeepS.KB m ->
  dspecL (atQ X d0) m (stQv X (fun a d' => K a d' /\ d_h d' = d_h d0 /\ d_blocks d' = d_blocks d0 /\ d_t d' = d_t d0)).
Proof.
  intros A m X d0 K Hm HH HB.
  pose proof (wk_dspecL_dT _ _ _ _ _ Hm (HH (d_h d0))) as H1.
  pose proof (wk_dspecL_dT _ _ _ _ _ H1 (HB (d_blocks d0, d_t d0))) as H2.
  eapply dspecL_pre; [eapply dspecL_post; [exact H2|]|].
  - intros a d s mo [[[HK HG] Eh] Ebt]. injection Ebt as Eb Et.
    split; [| exact HG]. split; [exact HK| split; [exact Eh| split; [exact Eb| exact Et]]].
  - intros d s mo [-> HG]. split; [split; [split; [reflexivity| exact HG]| reflexivity]| reflexivity].
Qed.


 
 
 
 
Fixpoint wk_nbigreq (es : list zev) : nat :=
  match es with
  | [] => 0%nat
  | ZA _ r :: es' => ((if (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.MMAP_THRESHOLD <=? r)%Z then 1 else 0) + wk_nbigreq es')%nat
  | _ :: es' => wk_nbigreq es'
  end.
Definition gz_bigok_n (g : GzStateS.gzst) (es : list zev) : Prop :=
  (wk_nbigreq es <= (if (GzStateS.gz_size g =? 0)%Z then 2 else 0))%nat.

 
Lemma wk_nbigreq_eq : forall es, wk_nbigreq es = GzRunBig.gz_nbig es.
Proof.
  unfold GzRunBig.gz_nbig. induction es as [|[b r|t|b] es IH]; cbn [wk_nbigreq List.filter GzRunBig.big_req]; [reflexivity| | exact IH| exact IH].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.MMAP_THRESHOLD <=? r)%Z; cbn [length]; rewrite IH; reflexivity.
Qed.
Lemma wk_nbigreq_app : forall l1 l2, wk_nbigreq (l1 ++ l2) = (wk_nbigreq l1 + wk_nbigreq l2)%nat.
Proof. induction l1 as [|[b r|t|b] l1 IH]; intros l2; cbn [app wk_nbigreq]; [reflexivity| rewrite IH; lia| apply IH| apply IH]. Qed.
Lemma wk_nbigreq_rev : forall l, wk_nbigreq (rev l) = wk_nbigreq l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [rev]. rewrite wk_nbigreq_app, IH.
  destruct x as [b r|t|b]; cbn [wk_nbigreq]; lia.
Qed.
Lemma gz_bigok_rev_n : forall g l, GzRunBig.gz_bigok g l -> gz_bigok_n g (rev l).
Proof. intros g l H. unfold gz_bigok_n, GzRunBig.gz_bigok in *. rewrite wk_nbigreq_rev, wk_nbigreq_eq. exact H. Qed.

 
Lemma wk_nbigE_rapply_add : forall es ps (bs : list (N * (bptr * Z))) ids,
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps bs) ids
   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE bs ids + wk_nbigreq es)%nat.
Proof.
  induction es as [|[b r|t|b] es IH]; intros ps bs ids; cbn [rapply wk_nbigreq].
  - lia.
  - destruct ps as [|p ps]; cbv beta iota; [lia|].
    etransitivity; [apply IH|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE_cons. cbn [fst].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.bigE. cbn [snd].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.MMAP_THRESHOLD <=? r); cbn [andb];
      [destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb b ids)|]; cbv beta iota; lia.
  - apply IH.
  - etransitivity; [apply IH|]. destruct (blk_lookup b bs); cbv beta iota; [| lia].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.filter_remove_le
                  (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.bigE x
                            && OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb (fst x) ids) b bs).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE. lia.
Qed.

Lemma wk_granted_za : forall es, GzRunS.gz_granted es = DinvKeepD.za_list es.
Proof. induction es as [|[b r|t|b] es IH]; cbn; [reflexivity| rewrite IH; reflexivity| exact IH| exact IH]. Qed.

 
Lemma wk_nbigE_incl_bs : forall (bs : list (N * (bptr * Z))) ids1 ids2,
  (forall x, In x bs -> In (fst x) ids1 -> In (fst x) ids2) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE bs ids1
   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE bs ids2)%nat.
Proof.
  intros bs ids1 ids2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE.
  induction bs as [|x bs IH]; intros Hi; [apply le_n|]. cbn [List.filter].
  assert (IH' := IH (fun y Hy => Hi y (or_intror Hy))).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.bigE x
            && OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb (fst x) ids1) eqn:E1.
  - apply andb_prop in E1 as [E1 E2]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb_In in E2.
    rewrite E1, (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb_In _ _) (Hi x (or_introl eq_refl) E2)).
    cbn [andb length]. lia.
  - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.bigE x
              && OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb (fst x) ids2); cbn [length]; lia.
Qed.

Lemma wk_nodup_map_filter : forall (f : N * (bptr * Z) -> bool) (bs : list (N * (bptr * Z))),
  List.NoDup (map fst bs) -> List.NoDup (map fst (List.filter f bs)).
Proof.
  intros f. induction bs as [|x bs IH]; intros ND; cbn [List.filter map] in *; [constructor|].
  inversion ND as [|? ? Hn ND']; subst.
  destruct (f x); cbn [map]; [constructor; [| exact (IH ND')]| exact (IH ND')].
  intros Hin. apply Hn. apply in_map_iff in Hin as (y & Ey & Hy). apply filter_In in Hy as [Hy _].
  rewrite <- Ey. apply in_map. exact Hy.
Qed.

 
Lemma wk_nbigE_le_len : forall (bs : list (N * (bptr * Z))) ids, List.NoDup (map fst bs) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE bs ids <= length ids)%nat.
Proof.
  intros bs ids ND. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE.
  rewrite <- (length_map fst). apply NoDup_incl_length; [apply wk_nodup_map_filter; exact ND|].
  intros y Hy. apply in_map_iff in Hy as (x & <- & Hx). apply filter_In in Hx as [_ Hf].
  apply andb_prop in Hf as [_ Hi]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inb_In. exact Hi.
Qed.

 
Lemma wk_blks_size0 : forall g, OIdef.OI_D (ZO_gz g) -> GzStateS.gz_size g = 0 -> (length (GzStateS.gz_blks g) <= 3)%nat.
Proof.
  intros g H H0. apply OIdef.OI_D_gz in H as (_ & M & _).
  assert (E : GzStateS.gz_in g = None /\ GzStateS.gz_out g = None /\ GzStateS.gz_strm g = GzStateS.GzNoStrm).
  { destruct M as [(_ & Rh & _)|(_ & Wk & _)].
    - destruct Rh as (_ & _ & R3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R16 & _).
      destruct R3 as [(_ & Hi & Ho)|(Hlt & _)]; [| lia]. split; [exact Hi|]. split; [exact Ho| exact (R16 H0)].
    - repeat match goal with
             | Hw : GzWriteRun.gz_wokw _ |- _ => unfold GzWriteRun.gz_wokw in Hw
             | Hw : GzWrite_m.gz_wok _ |- _ => unfold GzWrite_m.gz_wok in Hw
             | Hw : _ /\ _ |- _ => let A := fresh "W" in let C := fresh "W" in destruct Hw as [A C]
             end.
      match goal with Hz : GzStateS.gz_size g = 0 -> _ |- _ => destruct (Hz H0) as (Hi & Ho & Hs & _) end.
      split; [exact Hi|]. split; [exact Ho| exact Hs]. }
  destruct E as (Hi & Ho & Hs). unfold GzStateS.gz_blks. rewrite Hi, Ho, Hs.
  destruct (GzStateS.gz_msg g); cbn; lia.
Qed.

 
 
 
Lemma big_bigok : forall (d : DS) slot g g1 es ps,
  dinv d -> libinvSD d -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
  GzRunS.gz_events_ok (d_alloc_n d) (GzStateS.gz_blks g) [] es -> d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31 ->
  Permutation (GzStateS.gz_blks g1) (GzRunS.gz_kept (GzStateS.gz_blks g) es) ->
  gz_bigok_n g es ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (rapply es ps (d_blocks d)) (GzStateS.gz_blks g1) <= 5)%nat.
Proof.
  intros d slot g g1 es ps Hd L Hp Hev Hn Hperm Hbig.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (di_ids _ Hd) as [Fi NDd].
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) Hn) as [FZ _].
  pose proof (wk_nbigE_rapply_add es ps (d_blocks d) (GzStateS.gz_blks g1)) as H1.
  assert (H2 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (d_blocks d) (GzStateS.gz_blks g1)
                <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.nbigE (d_blocks d) (GzStateS.gz_blks g))%nat).
  { apply wk_nbigE_incl_bs. intros x Hx Hin.
    apply (Permutation_in _ Hperm) in Hin. destruct (GzRunFacts.gz_kept_incl _ _ _ Hin) as [Ho|Hg]; [exact Ho|].
    exfalso. rewrite wk_granted_za in Hg. pose proof (proj1 (Forall_forall _ _) FZ _ Hg) as H3. cbv beta in H3.
    pose proof (proj1 (Forall_forall _ _) Fi x Hx) as H4. cbv beta in H4. lia. }
  pose proof (wk_slot_big d slot g L Hp) as H5.
  unfold gz_bigok_n in Hbig.
  destruct (GzStateS.gz_size g =? 0) eqn:Es.
  - apply Z.eqb_eq in Es.
    pose proof (wk_blks_size0 g (wk_slot_OI d slot g L Hp) Es) as H6.
    pose proof (wk_nbigE_le_len (d_blocks d) (GzStateS.gz_blks g) NDd) as H7. lia.
  - lia.
Qed.

 
 
 
Lemma wk_MP_join : forall k1 k2 (d0 d1 d2 : DS), ArmKitP.MP libinvSD k1 d0 d1 -> ArmKitP.MP libinvSD k2 d1 d2 -> 0 <= k1 -> 0 <= k2 ->
  ArmKitP.MP libinvSD (k1 + k2) d0 d2.
Proof.
  intros k1 k2 d0 d1 d2 (_ & _ & F1) (D2 & L2 & F2) H1 H2.
  split; [exact D2|]. split; [exact L2| exact (ArmKitP.mf_trans k1 k2 d0 d1 d2 F1 F2 H1 H2)].
Qed.

Lemma wk_MPL_join : forall k1 k2 (d0 d1 d2 : DS), ArmKitL.MPL libinvSD k1 d0 d1 -> ArmKitL.MPL libinvSD k2 d1 d2 -> 0 <= k1 -> 0 <= k2 ->
  ArmKitL.MPL libinvSD (k1 + k2) d0 d2.
Proof.
  intros k1 k2 d0 d1 d2 (_ & _ & F1) (D2 & L2 & F2) H1 H2.
  split; [exact D2|]. split; [exact L2| exact (ArmKitL.mfL_trans k1 k2 d0 d1 d2 F1 F2 H1 H2)].
Qed.

 
Lemma wk_wokw_of_OI : forall g, OIdef.OI_D (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g.
Proof.
  intros g H Mw. apply OIdef.OI_D_gz in H as (_ & [(Mr & _)|(_ & Wk)] & _); [| first [exact Wk| exact (proj1 Wk)]].
  exfalso. rewrite Mw in Mr. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in Mr. lia.
Qed.





Lemma wk_OI_wokw_g : forall g g' kept, OIdef.OI_D (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
  GzWriteRun.gz_wokw g' -> GzStateS.gz_have g' = GzStateS.gz_have g ->
  Permutation (GzStateS.gz_blks g') kept -> List.NoDup kept -> OIdef.OI_D (ZO_gz g').
Proof.
  intros g g' kept HOI Mw Wk Hh Hperm ND.
  apply OIdef.OI_D_gz in HOI as (_ & M & _).
  destruct M as [(Mr & _)|Wd]; [exfalso; rewrite Mw in Mr; unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in Mr; lia|].
  apply OIdef.OI_D_gz.
  split; [exact (Permutation_NoDup (Permutation_sym Hperm) ND)|].
  split; [| exact (proj1 (proj2 Wk))].
  right. first [ split; [exact (proj1 (proj1 Wk))| exact Wk]
               | split; [exact (proj1 (proj1 Wk))| split; [exact Wk| rewrite Hh; exact (proj2 (proj2 Wd))]] ].
Qed.

Lemma wk_OI_wrel_g : forall g r kept, OIdef.OI_D (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
  GzWriteRun.wrel g r kept -> GzStateS.gz_have (snd r) = GzStateS.gz_have g -> List.NoDup kept ->
  Permutation (GzStateS.gz_blks (snd r)) kept /\ OIdef.OI_D (ZO_gz (snd r)).
Proof.
  intros g r kept HOI Mw (Wk & Hperm & _) Hh ND. split; [exact Hperm|].
  exact (wk_OI_wokw_g g (snd r) kept HOI Mw Wk Hh Hperm ND).
Qed.



Lemma wk_OI_wokw_h : forall g' kept, GzWriteRun.gz_wokw g' -> GzStateS.gz_have g' = 0 ->
  Permutation (GzStateS.gz_blks g') kept -> List.NoDup kept -> OIdef.OI_D (ZO_gz g').
Proof.
  intros g' kept Wk Hv Hperm ND. apply OIdef.OI_D_gz.
  split; [exact (Permutation_NoDup (Permutation_sym Hperm) ND)|].
  split; [right; first [split; [exact (proj1 (proj1 Wk))| exact Wk]
                      | split; [exact (proj1 (proj1 Wk))| split; [exact Wk| exact Hv]]]
         | exact (proj1 (proj2 Wk))].
Qed.

Lemma wk_OI_wrel_h : forall g r kept, GzWriteRun.wrel g r kept -> GzStateS.gz_have (snd r) = 0 -> List.NoDup kept ->
  Permutation (GzStateS.gz_blks (snd r)) kept /\ OIdef.OI_D (ZO_gz (snd r)).
Proof. intros g r kept (Wk & Hperm & _) Hv ND. split; [exact Hperm| exact (wk_OI_wokw_h (snd r) kept Wk Hv Hperm ND)]. Qed.

 
Lemma wk_copy_bytes : forall p, Forall (fun b => 0 <= b < 256) (map byte_of p ++ repeatN 1 0).
Proof.
  intros p. apply Forall_app. split.
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _). unfold byte_of.
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound b (2^8) ltac:(lia)). lia.
  - assert (R : repeatN 1 0 = [0]) by reflexivity. rewrite R. constructor; [lia| constructor].
Qed.


 
 
 
Lemma wk_nth_in : forall (l : list (handle zobj)) n o, h_p (nthN n l h_empty) = Some o -> In (nthN n l h_empty) l.
Proof.
  induction l as [|x t IH]; intros n o H; cbn [nthN] in *; [discriminate H|].
  destruct (n =? 0)%N; [left; reflexivity| right; exact (IH _ _ H)].
Qed.

Lemma wk_lift_at_conv : forall {A} nt garb (m m' : GH -> SMG A) own R (d1 : DS),
  m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) = m' (ZHooksS.hooksS garb) (ZHooksS.gs0 d1) ->
  lift_at nt garb m own R d1 -> lift_at nt garb m' own R d1.
Proof. intros A nt garb m m' own R d1 E (a & gh' & Erun & H). exists a, gh'. split; [rewrite <- E; exact Erun| exact H]. Qed.

 
Lemma wk_forget_hclr : forall (d1 : DS) l ps (gh : ZHooksS.zgS) slot,
  sd_h (ZLiftSFacts.zapplyS l ps gh d1) (DslZlibS.forget_slot slot (d_h (ZLiftSFacts.zapplyS l ps gh d1)))
  = ZLiftSFacts.zapplyS l ps gh (hclr slot d1).
Proof. intros d1 l ps gh slot. unfold ZLiftSFacts.zapplyS, hclr, DslZlibS.forget_slot. destruct d1; reflexivity. Qed.

 
Lemma wk_forget_post : forall (d1 : DS) slot g es ps (gh' : ZHooksS.zgS) nt,
  dinv d1 -> libinvSD d1 -> h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  GzRunS.gz_events_ok (d_alloc_n d1) (GzStateS.gz_blks g) [] es -> length ps = nZA es ->
  ZHooksS.gs_tick gh' = d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es) -> Z.of_nat (GzRunS.gz_ntick es) <= nt -> nt <= 15 ->
  d_alloc_n d1 + nt < 2^31 ->
  GzRunS.gz_kept (GzStateS.gz_blks g) es = [] ->
  dinv (ZLiftSFacts.zapplyS es ps gh' (hclr slot d1)) /\ libinvSD (ZLiftSFacts.zapplyS es ps gh' (hclr slot d1)).
Proof.
  intros d1 slot g es ps gh' nt D1 L1 Hp Hev Hlen Htk Hntk Hn15 Hr Hkept.
  destruct (ZKillGzFactsP.LIBG_libinvD OIdef.OI_D (fun o H => H) d1 slot g D1 L1 Hp) as [_ (rest & HPm)].
  pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha. pose proof (di_ids _ D1) as [Fi NDd].
  assert (Hdc : dinv (hclr slot d1)) by exact (dinv_clear_slot d1 slot D1).
  assert (Ec : d_blocks (hclr slot d1) = d_blocks d1) by (destruct d1; reflexivity).
  assert (Ea : d_alloc_n (hclr slot d1) = d_alloc_n d1) by (destruct d1; reflexivity).
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(lia)) as [FZ NZ].
  assert (Rr : forall b, In b rest -> Z.of_N b < d_alloc_n d1).
  { intros b Hb. assert (Hin : In b (map fst (d_blocks d1))) by (apply (Permutation_in _ (Permutation_sym HPm)); apply in_or_app; left; exact Hb).
    apply in_map_iff in Hin as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Ro : forall b, In b (GzStateS.gz_blks g) -> Z.of_N b < d_alloc_n d1).
  { intros b Hb. assert (Hin : In b (map fst (d_blocks d1))) by (apply (Permutation_in _ (Permutation_sym HPm)); apply in_or_app; right; exact Hb).
    apply in_map_iff in Hin as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Dj : forall b, In b (GzStateS.gz_blks g) -> ~ In b rest).
  { intros b Hb. apply (ZKillGzFactsQ.nodup_app_disj rest (GzStateS.gz_blks g) b); [exact (Permutation_NoDup HPm NDd)| exact Hb]. }
  assert (PB : Permutation (map fst (rapply es ps (d_blocks (hclr slot d1)))) rest).
  { pose proof (ZKillGzFactsQ.rapply_gz es (d_alloc_n d1) (GzStateS.gz_blks g) [] (GzStateS.gz_blks g) rest ps
                  (d_blocks (hclr slot d1)) (d_alloc_n d1) Hev Hlen) as R.
    rewrite Hkept, app_nil_r in R. rewrite Ec. apply R; clear R; try assumption.
    - intros b Hb. left. exact Hb.
    - intros b [].
    - lia.
    - lia. }
  assert (KF : kill_frame_gz (hclr slot d1) (ZLiftSFacts.zapplyS es ps gh' (hclr slot d1))).
  { constructor.
    - unfold ZLiftSFacts.zapplyS. destruct (hclr slot d1); reflexivity.
    - unfold ZLiftSFacts.zapplyS. cbn. intros x Hx.
      destruct (ZKillGzFactsQ.rapply_entry _ _ _ x Hx) as [H|H]; [exact H|]. exfalso.
      pose proof (proj1 (Forall_forall _ _) FZ _ H) as H1. cbv beta in H1.
      assert (Hin : In (fst x) rest) by (apply (Permutation_in _ PB); apply in_map; exact Hx).
      pose proof (Rr _ Hin). lia.
    - unfold ZLiftSFacts.zapplyS. cbn. try rewrite Ea. unfold GZCLOSE_TICKS_S. lia. }
  split.
  - pose proof (DinvKeepD.dinv_zapply_ids (hclr slot d1) es ps (ZHooksS.gs_tick gh') Hdc
                  ltac:(rewrite Ea, Htk; split; assumption) ltac:(rewrite Ea; lia)) as D'.
    unfold ZLiftSFacts.zapplyS. destruct D' as [W L' A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption.
  - apply (ZKillGzFactsP.LIBK_gz_libinvD OIdef.OI_D d1 slot g _ D1 L1 Hp KF). unfold ZKillGzFacts.gz_kill_blocks.
    assert (E1 : d_blocks (ZLiftSFacts.zapplyS es ps gh' (hclr slot d1)) = rapply es ps (d_blocks (hclr slot d1)))
      by (unfold ZLiftSFacts.zapplyS; destruct (hclr slot d1); reflexivity).
    rewrite E1. etransitivity; [apply Permutation_app_tail; exact PB|]. symmetry. exact HPm.
Qed.

 
Lemma wk_forget_core : forall {B} (m : GH -> SMG Z) (k : Z -> MDP B) X kk nt (d0 d1 : DS) garb slot g (Q : B -> DS -> assn PState),
  ArmKitP.MP libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 15 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  lift_at nt garb m (GzStateS.gz_blks g) (fun _ kept => kept = []) d1 ->
  (forall r d2, ArmKitP.MP libinvSD (kk + nt) d0 d2 -> dspecP (atG X d2) (k r) Q) ->
  dspecP (atG X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun r => bindD (modify (fun d : DS => sd_h d (DslZlibS.forget_slot slot (d_h d)))) (fun _ => k r))) Q.
Proof.
  intros B m k X kk nt d0 d1 garb slot g Q (D1 & L1 & F1) Hkk Hnt Hn15 Hkn Hroom Hp
    (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) Hk.
  cbv beta in Hkept.
  pose proof (ArmKitP.mf_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  assert (HT64 : ARM_TICKS_MAX = 64) by reflexivity.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  eapply dspecP_bind.
  { eapply ZLiftSFactsP.zliftS_G; [exact Erun| apply req_okT_P_all; exact Hreq]. }
  intros a'. apply dspecP_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HG).
  set (d1' := ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in *.
  eapply (bind_G _ _ X _ tt (sd_h d1' (DslZlibS.forget_slot slot (d_h d1')))).
  { eapply dspecP_pre; [apply (modify_G (fun d : DS => sd_h d (DslZlibS.forget_slot slot (d_h d))) X d1'); exact (wk_dheld_sd_h _ _)|].
    intros d s mo (-> & -> & ->). split; [reflexivity| exact HG]. }
  apply (Hk a).
  destruct (wk_forget_post d1 slot g (rev (ZHooksS.gs_log gh')) ps gh' nt D1 L1 Hp Hev ltac:(rewrite nZA_rev; exact Hlen)
              ltac:(rewrite DinvKeepGz.gz_ntick_rev; exact Htk) ltac:(rewrite DinvKeepGz.gz_ntick_rev; exact Hntk) Hn15 ltac:(lia) Hkept)
    as [Dd Ld].
  unfold d1'. rewrite wk_forget_hclr.
  split; [exact Dd| split; [exact Ld|]].
  rewrite <- wk_forget_hclr. apply wk_mf_zapplyS_h; [exact F1| exact Hnt| rewrite Htk; lia].
Qed.

Lemma wk_forget_coreL : forall {B} (m : GH -> SMG Z) (k : Z -> MDP B) X kk nt (d0 d1 : DS) garb slot g (Q : B -> DS -> assn PState),
  ArmKitL.MPL libinvSD kk d0 d1 -> 0 <= kk -> 0 <= nt -> nt <= 15 -> kk + nt <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) ->
  lift_at nt garb m (GzStateS.gz_blks g) (fun _ kept => kept = []) d1 ->
  (forall r d2, ArmKitL.MPL libinvSD (kk + nt) d0 d2 -> dspecL (atQ X d2) (k r) Q) ->
  dspecL (atQ X d1)
    (bindD (ZHooksS.zliftS raw_malloc raw_free garb m)
       (fun r => bindD (modify (fun d : DS => sd_h d (DslZlibS.forget_slot slot (d_h d)))) (fun _ => k r))) Q.
Proof.
  intros B m k X kk nt d0 d1 garb slot g Q (D1 & L1 & F1) Hkk Hnt Hn15 Hkn Hroom Hp
    (a & gh' & Erun & Hev & Htk & Hntk & Hreq & Hkept) Hk.
  cbv beta in Hkept.
  pose proof (ArmKitL.mfL_alloc_n _ _ _ F1) as Ha1. pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha.
  assert (HT64 : ARM_TICKS_MAX = 64) by reflexivity.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  assert (HT : lib_transient (nZA (ZHooksS.gs_log gh')) (d_blocks d1)).
  { apply ZKillGzFactsQ.lib_transient_15;
      [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_facts_ok OIdef.OI_D d1 D1 L1)|].
    pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log gh')). lia. }
  eapply dspecL_bind.
  { eapply ZLiftSFactsP.zliftS_L; [exact Erun| exact Hreq| exact D1| exact HT]. }
  intros a'. apply dspecL_pointwise. intros dd s0 mo0 (-> & (ps & Hlen & ->) & HQC).
  set (d1' := ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' d1) in *.
  eapply (bind_Q _ _ X _ tt (sd_h d1' (DslZlibS.forget_slot slot (d_h d1')))).
  { eapply dspecL_pre; [apply (modify_Q (fun d : DS => sd_h d (DslZlibS.forget_slot slot (d_h d))) X d1'); exact (wk_held_sd_h _ _)|].
    intros d s mo (-> & -> & ->). split; [reflexivity| exact HQC]. }
  apply (Hk a).
  destruct (wk_forget_post d1 slot g (rev (ZHooksS.gs_log gh')) ps gh' nt D1 L1 Hp Hev ltac:(rewrite nZA_rev; exact Hlen)
              ltac:(rewrite DinvKeepGz.gz_ntick_rev; exact Htk) ltac:(rewrite DinvKeepGz.gz_ntick_rev; exact Hntk) Hn15 ltac:(lia) Hkept)
    as [Dd Ld].
  unfold d1'. rewrite wk_forget_hclr.
  split; [exact Dd| split; [exact Ld|]].
  rewrite <- wk_forget_hclr. apply wk_mfL_zapplyS_h; [exact F1| exact Hnt| rewrite Htk; lia].
Qed.

 
Lemma wk_gzclose_r : forall {G} (hk : ZHooksS.gzhooks G) g (s : G), GzStateS.gz_mode g = GzStateS.GZ_READ ->
  GzCloseM.gzclose_m hk g s = GzCloseM.gzclose_r_m hk g s.
Proof. intros G hk g s Mr. unfold GzCloseM.gzclose_m. rewrite Mr, Z.eqb_refl. reflexivity. Qed.
Lemma wk_gzclose_w : forall {G} (hk : ZHooksS.gzhooks G) g (s : G), GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
  GzCloseM.gzclose_m hk g s = GzCloseM.gzclose_w_m hk g s.
Proof.
  intros G hk g s Mw. unfold GzCloseM.gzclose_m. rewrite Mw.
  replace (GzStateS.GZ_WRITE =? GzStateS.GZ_READ) with false by reflexivity. rewrite Z.eqb_refl. reflexivity.
Qed.

Section Handle.
  Variable zstepD : N -> MDP Z.
  Hypothesis AM : arm_model zstepD ZKD ZKI ZKG libinvSD.

   
  Lemma gzq_handle_mfv : forall X (d0 : DS), dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (@ArmsGzqS.gzq_handle PState bptr) (stGv X (fun _ d' => ArmKitP.MP libinvSD 0 d0 d')).
  Proof using AM.
    intros X d0 D L P. unfold ArmsGzqS.gzq_handle.
    eapply (ArmKitP.stepv_mf libinvSD _ _ X 0 d0 d0 (fun _ => True)).
    - split; [exact D| split; [exact L| apply ArmKitP.mf_refl; lia]].
    - intros d D' L' P'. eapply dspecP_post; [apply (ArmKitP.dsl_hget_mfv zstepD ZKD ZKI ZKG libinvSD AM X d K_GZ D' L' P')|].
      intros g d1 s mo [[M _] G]. split; [split; [exact I| exact M]| exact G].
    - intros w d2 _ M2. destruct w as [[slot e]|]; [destruct (h_p e) as [[]|]|]; eapply ret_v_mf; eauto; lia.
  Qed.

  Lemma gzq_handle_mfL : forall X (d0 : DS), dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@ArmsGzqS.gzq_handle PState bptr) (stQv X (fun _ d' => ArmKitL.MPL libinvSD 0 d0 d')).
  Proof using AM.
    intros X d0 D L P. unfold ArmsGzqS.gzq_handle.
    eapply (ArmKitL.stepv_mf libinvSD _ _ X 0 d0 d0 (fun _ => True)).
    - split; [exact D| split; [exact L| apply ArmKitL.mfL_refl; lia]].
    - intros d D' L' P'. eapply dspecL_post; [apply (ArmKitL.dsl_hget_mfv zstepD ZKD ZKI ZKG libinvSD AM X d K_GZ D' L' P')|].
      intros g d1 s mo [[M _] G]. split; [split; [exact I| exact M]| exact G].
    - intros w d2 _ M2. destruct w as [[slot e]|]; [destruct (h_p e) as [[]|]|]; eapply ret_v_mfL; eauto; lia.
  Qed.

   
  Lemma wk_dsl_hget_slot : forall X (d0 : DS) kind, dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (dsl_hget Lz kind)
      (stGv X (fun w d' => ArmKitP.MP libinvSD 0 d0 d' /\ forall slot e, w = Some (slot, e) ->
                           e = nthN slot (d_h d') h_empty /\ 0 <= h_n e < 2^64)).
  Proof using AM.
    intros X d0 kind Hd Hl Hpc. unfold dsl_hget.
    eapply bind_stG; [apply (ArmKitP.dsl_choice_mf zstepD ZKD ZKI ZKG libinvSD AM); auto|].
    intros start d1 (D1 & L1 & F1).
    eapply resG_stGv; [apply pure_G; cbn [fst snd]; destruct (hscan _ _ _ _ _ _); reflexivity|]. cbn [fst snd].
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|]; cbn [fst snd].
    - split; [split; [exact D1| split; [exact L1| exact F1]]|]. intros slot' e E. inversion E; subst. split; [reflexivity|].
      rewrite nthN_nth. destruct (nth_in_or_default (N.to_nat slot') (d_h d1) h_empty) as [Hin| ->]; [| cbn; lia].
      exact (proj2 (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) _ Hin)).
    - split; [split; [exact D1| split; [exact L1| exact F1]]|]. intros slot' e E. discriminate.
  Qed.

  Lemma wk_dsl_hget_slotL : forall X (d0 : DS) kind, dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (dsl_hget Lz kind)
      (stQv X (fun w d' => ArmKitL.MPL libinvSD 0 d0 d' /\ forall slot e, w = Some (slot, e) ->
                           e = nthN slot (d_h d') h_empty /\ 0 <= h_n e < 2^64)).
  Proof using AM.
    intros X d0 kind Hd Hl Hpc. unfold dsl_hget.
    eapply bind_stQ; [apply (ArmKitL.dsl_choice_mf zstepD ZKD ZKI ZKG libinvSD AM); auto|].
    intros start d1 (D1 & L1 & F1).
    eapply resQ_stQv; [apply pure_Q; cbn [fst snd]; destruct (hscan _ _ _ _ _ _); reflexivity|]. cbn [fst snd].
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|]; cbn [fst snd].
    - split; [split; [exact D1| split; [exact L1| exact F1]]|]. intros slot' e E. inversion E; subst. split; [reflexivity|].
      rewrite nthN_nth. destruct (nth_in_or_default (N.to_nat slot') (d_h d1) h_empty) as [Hin| ->]; [| cbn; lia].
      exact (proj2 (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) _ Hin)).
    - split; [split; [exact D1| split; [exact L1| exact F1]]|]. intros slot' e E. discriminate.
  Qed.

  Lemma wk_gzq_handle_slot : forall X (d0 : DS), dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (@ArmsGzqS.gzq_handle PState bptr)
      (stGv X (fun h d' => ArmKitP.MP libinvSD 0 d0 d' /\ forall slot n g, h = Some (slot, n, g) ->
                           h_p (nthN slot (d_h d') h_empty) = Some (ZO_gz g) /\ 0 <= n < 2^64)).
  Proof using AM.
    intros X d0 D L P. unfold ArmsGzqS.gzq_handle.
    eapply bind_stGv; [apply (wk_dsl_hget_slot X d0 K_GZ D L P)|].
    intros w d1 (M1 & HW). destruct w as [[slot e]|].
    - destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        (eapply resG_stGv; [apply ret_G|]); (split; [exact M1|]); intros slot' n' g' E; try discriminate E.
      injection E as <- <- <-. split; [exact Ho| exact Hn].
    - eapply resG_stGv; [apply ret_G|]. split; [exact M1|]. intros slot' n' g' E. discriminate E.
  Qed.

  Lemma wk_gzq_handle_slotL : forall X (d0 : DS), dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@ArmsGzqS.gzq_handle PState bptr)
      (stQv X (fun h d' => ArmKitL.MPL libinvSD 0 d0 d' /\ forall slot n g, h = Some (slot, n, g) ->
                           h_p (nthN slot (d_h d') h_empty) = Some (ZO_gz g) /\ 0 <= n < 2^64)).
  Proof using AM.
    intros X d0 D L P. unfold ArmsGzqS.gzq_handle.
    eapply bind_stQv; [apply (wk_dsl_hget_slotL X d0 K_GZ D L P)|].
    intros w d1 (M1 & HW). destruct w as [[slot e]|].
    - destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        (eapply resQ_stQv; [apply ret_Q|]); (split; [exact M1|]); intros slot' n' g' E; try discriminate E.
      injection E as <- <- <-. split; [exact Ho| exact Hn].
    - eapply resQ_stQv; [apply ret_Q|]. split; [exact M1|]. intros slot' n' g' E. discriminate E.
  Qed.
   
  Lemma wk_cstr_mfv : forall X (d0 : DS) cap, dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap)
      (stGv X (fun so d' => ArmKitP.MP libinvSD 0 d0 d' /\ forall cs, so = Some cs -> Forall (fun b => 0 <= b < 256) cs)).
  Proof using AM.
    intros X d0 cap Hd Hl Hpc. unfold dsl_cstr.
    eapply bind_stGv; [apply (ArmKitP.dsl_take_mfv zstepD ZKD ZKI ZKG libinvSD AM X d0 cap Hd Hl Hpc)|].
    intros p d1 [_ M1]. pose proof M1 as (D1 & L1 & _).
    eapply dspecP_post; [apply (ArmKitP.dsl_dup_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 p 1 D1 L1 (ArmKitP.MP_pc _ _ _ _ M1))|].
    intros q d' s mo [[M2 Hq] HG]. split; [| exact HG]. split.
    - exact (wk_MP_join 0 0 d0 d1 d' M1 M2 ltac:(lia) ltac:(lia)).
    - intros cs E. rewrite (Hq cs E). apply wk_copy_bytes.
  Qed.

  Lemma wk_cstr_mfvL : forall X (d0 : DS) cap, dinv d0 -> libinvSD d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (dsl_cstr (T:=zt) (H:=zobj) raw_malloc Lz cap)
      (stQv X (fun so d' => ArmKitL.MPL libinvSD 0 d0 d' /\ forall cs, so = Some cs -> Forall (fun b => 0 <= b < 256) cs)).
  Proof using AM.
    intros X d0 cap Hd Hl Hpc. unfold dsl_cstr.
    eapply bind_stQv; [apply (ArmKitL.dsl_take_mfv zstepD ZKD ZKI ZKG libinvSD AM X d0 cap Hd Hl Hpc)|].
    intros p d1 [_ M1]. pose proof M1 as (D1 & L1 & _).
    eapply dspecL_post; [apply (ArmKitL.dsl_dup_mfv zstepD ZKD ZKI ZKG libinvSD AM X d1 p 1 D1 L1 (ArmKitL.MPL_pc _ _ _ _ M1))|].
    intros q d' s mo [[M2 Hq] HG]. split; [| exact HG]. split.
    - exact (wk_MPL_join 0 0 d0 d1 d' M1 M2 ltac:(lia) ltac:(lia)).
    - intros cs E. rewrite (Hq cs E). apply wk_copy_bytes.
  Qed.

End Handle.

 
 
 
Definition ZDUMMYD : N -> MDP Z := fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret 0.

Lemma AM0D : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  arm_model ZDUMMYD ZKD ZKI ZKG libinvSD.
Proof.
  intros GZ.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LIBK_def_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_def) as LKD.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LIBK_inf_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_inf) as LKI.
  assert (LG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillGzFacts.LIBG_law libinvSD) by (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillGzFactsP.LIBG_libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (fun o H => H))).
  assert (LK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillGzFacts.LIBK_gz_law libinvSD) by (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillGzFactsP.LIBK_gz_libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D)).
  assert (LF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillGzFacts.LIBF_law libinvSD) by (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_facts_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D)).
  assert (AFR : forall d : DS, d_pc d <= d_fe d -> arm_frame d d)
    by (intros d Hpc; constructor; try reflexivity; try (exists []; reflexivity);
        unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia).
  constructor.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_vm_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_clear_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_put_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_empty_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_init_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.LI_facts_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D).
  - intros k d X _ _ _ _ _ (_ & _ & Hru) Hd Hl (Hpc & _ & _). unfold ZDUMMYD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD.
    apply mspecP_ret. intros s mo HG. cbn beta iota.
    split; [exact HG|]. split; [exact Hd|]. split; [exact Hl|]. split; [apply AFR; exact Hpc|]. split; [lia|].
    intros slot g Hp. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS_proof.gz_runU_mono (d_steps d - 1) (d_steps d) g ltac:(lia) (Hru slot g Hp)).
  - intros k d X _ _ _ _ _ (_ & _ & Hru) Hd Hl (Hpc & _ & _) HX. unfold ZDUMMYD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD.
    apply mspecL_ret. intros s mo HQ. cbn beta iota.
    split; [exact HQ|]. split; [exact Hd|]. split; [exact Hl|]. split; [apply AFR; exact Hpc|]. split; [lia|].
    intros slot g Hp. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS_proof.gz_runU_mono (d_steps d - 1) (d_steps d) g ltac:(lia) (Hru slot g Hp)).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.AK_specP_def_ok libinvSD LKD).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.AK_live_def_ok libinvSD LKD).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.AK_specP_inf_ok libinvSD LKI).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.AK_live_inf_ok libinvSD LKI).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillGzFactsQ.AK_specP_gz_ok libinvSD GZ LG LK).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillGzFactsQ.AK_live_gz_ok libinvSD GZ LG LK LF).
Qed.
