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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzCloseM GzCloseRunS GzRunS GzRunNoWf GzCloseRunNoWf GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokPrimSA J3CapSitesSA J3CapLawsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
Section Counts.
  Context {P : Type}.

   
  Lemma cnt_blk_remove_found : forall b (L : list (N * (P * Z))) x, blk_lookup b L = Some x ->
    S (length (blk_remove b L)) = length L /\
    forall b', count_occ N.eq_dec (map fst (blk_remove b L)) b' =
               (if N.eqb b b' then pred (count_occ N.eq_dec (map fst L) b') else count_occ N.eq_dec (map fst L) b').
  Proof.
    intros b L. induction L as [|[b0 pq] L IH]; intros x HL; [cbn [blk_lookup] in HL; discriminate|].
    cbn [blk_lookup] in HL. cbn [blk_remove]. destruct (N.eqb b0 b) eqn:E0; try rewrite E0 in HL.
    - apply N.eqb_eq in E0. subst b0. split; [reflexivity|]. intros b'. cbn [map fst count_occ].
      destruct (N.eq_dec b b') as [<-|Hn].
      + rewrite N.eqb_refl. reflexivity.
      + apply N.eqb_neq in Hn. rewrite Hn. reflexivity.
    - apply N.eqb_neq in E0. destruct (IH x HL) as [HLen HC]. split; [cbn [length]; rewrite HLen; reflexivity|].
      intros b'. cbn [map fst count_occ]. rewrite HC.
      destruct (N.eq_dec b0 b') as [E1|E1]; destruct (N.eqb_spec b b') as [E2|E2]; subst; try reflexivity.
      exfalso. apply E0. reflexivity.
  Qed.

   
  Lemma cnt_blk_lookup_none : forall b (L : list (N * (P * Z))), blk_lookup b L = None ->
    count_occ N.eq_dec (map fst L) b = 0%nat.
  Proof.
    intros b L. induction L as [|[b0 pq] L IH]; intros HL; [reflexivity|].
    cbn [blk_lookup] in HL. cbn [map fst count_occ].
    destruct (N.eqb b0 b) eqn:E0; try rewrite E0 in HL; [discriminate|].
    apply N.eqb_neq in E0. destruct (N.eq_dec b0 b) as [E1|E1]; [contradiction|]. exact (IH HL).
  Qed.
End Counts.

 
Lemma cnt_rem1 : forall b (K : list N) b', count_occ N.eq_dec (GzRunS.gz_rem1 b K) b' =
  (if N.eqb b b' then pred (count_occ N.eq_dec K b') else count_occ N.eq_dec K b').
Proof.
  intros b K b'. induction K as [|x K IH]; cbn [GzRunS.gz_rem1]; [destruct (N.eqb b b'); reflexivity|].
  destruct (N.eqb x b) eqn:E0.
  - apply N.eqb_eq in E0. subst x. cbn [count_occ].
    destruct (N.eq_dec b b') as [<-|Hn]; [rewrite N.eqb_refl; reflexivity| apply N.eqb_neq in Hn; rewrite Hn; reflexivity].
  - apply N.eqb_neq in E0. cbn [count_occ]. rewrite IH.
    destruct (N.eq_dec x b') as [E1|E1]; destruct (N.eqb_spec b b') as [E2|E2]; subst; try reflexivity.
    exfalso. apply E0. reflexivity.
Qed.

Lemma cnt_nil : forall O : list N, (forall b, (count_occ N.eq_dec O b <= 0)%nat) -> O = [].
Proof.
  intros [|x O] H; [reflexivity|]. specialize (H x). cbn [count_occ] in H.
  destruct (N.eq_dec x x) as [_|Hn]; [lia| exfalso; apply Hn; reflexivity].
Qed.

Lemma rem1_len : forall b (O : list N), In b O -> S (length (GzRunS.gz_rem1 b O)) = length O.
Proof.
  intros b O HI. pose proof (ZKillGzFactsQ.gz_rem1_perm b O HI) as HP. apply Permutation_length in HP.
  cbn [length] in HP. lia.
Qed.

 
 
 
#[local] Notation tripleA := (bptr * aptr * Z)%type.



Definition CAP_K (live : Z) (A : list tripleA) (B : list (N * tripleA)) (E : list tripleA) : Prop :=
  J3CapLawsSA.CAP_A live A [] E /\ Forall (fun b => 1 <= snd b <= J3CapSitesSA.LIBREQ) (map snd B)
  /\ Z.of_nat (length B) <= J3CapSitesSA.LIBB.

Lemma CAP_A_K : forall live A B E, J3CapLawsSA.CAP_A live A B E -> CAP_K live A B E.
Proof.
  intros live A B E (HA & Hs & Hl & HB & HBn & HE & HEn & HK). pose proof J3CapLawsSA.KGZ_TK_nonneg.
  split; [| split; [exact HB| exact HBn]].
  unfold J3CapLawsSA.CAP_A. split; [exact HA|]. split; [exact Hs|]. split; [exact Hl|]. split; [constructor|].
  split; [cbn [length]; lia|]. split; [exact HE|]. split; [exact HEn| cbn [length]; lia].
Qed.

Lemma CAP_K_A : forall live A B E, CAP_K live A B E ->
  Z.of_nat (length B) + MokPrimSA.KGZ_TK <= J3CapSitesSA.LIBB -> J3CapLawsSA.CAP_A live A B E.
Proof.
  intros live A B E ((HA & Hs & Hl & _ & _ & HE & HEn & _) & HB & HBn) HK.
  unfold J3CapLawsSA.CAP_A. repeat split; assumption.
Qed.

 
Lemma DH_lib_K : forall live A B E req, CAP_K live A B E -> Z.of_nat (length B) + 1 <= J3CapSitesSA.LIBB ->
  1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.LIBREQ_D -> J3CapLawsSA.RXcapA (A ++ map snd B ++ E) req.
Proof.
  intros live A B E req ((HA & Hs & Hl & _ & _ & HE & HEn & _) & HB & HBn) HR Hr. rewrite J3CapLawsSA.LIBREQ_eq in Hr.
  unfold J3CapLawsSA.RXcapA.
  apply J3CapSitesSA.rxcap_lib; [exact HA| lia| exact HB| rewrite length_map; lia| exact HE| exact HEn| exact Hr].
Qed.

Lemma CAP_lpush_K : forall live A B E b pq req, CAP_K live A B E -> Z.of_nat (length B) + 1 <= J3CapSitesSA.LIBB ->
  1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.LIBREQ_D -> CAP_K live A ((b, (pq, req)) :: B) E.
Proof.
  intros live A B E b pq req (H0 & HB & HBn) HR Hr. rewrite J3CapLawsSA.LIBREQ_eq in Hr.
  split; [exact H0|]. cbn [map length]. split; [constructor; [cbn; lia| exact HB]| lia].
Qed.

Lemma CAP_sub_K : forall live A B B' E, incl (map snd B') (map snd B) -> (length B' <= length B)%nat ->
  CAP_K live A B E -> CAP_K live A B' E.
Proof.
  intros live A B B' E Hi Hlen (H0 & HB & HBn). split; [exact H0|]. split; [| lia].
  rewrite Forall_forall in HB |- *. intros x Hx. exact (HB x (Hi x Hx)).
Qed.

 
Lemma GZT_KGZ : GzCloseM.GZCLOSE_TICKS_S = MokPrimSA.KGZ_TK.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Section KillGzA.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variables (malloc1 : Z -> Monad.M S1 (option bptr)) (malloc2 : Z -> Monad.M S2 (option aptr)).
Variables (free1 : bptr -> Monad.M S1 unit) (free2 : aptr -> Monad.M S2 unit).
Variable RX : list tripleA -> rel S1 S2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> J3CapLawsSA.RXcapA X n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Hypothesis HF : forall X p q n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q)
    (fun _ _ => RX X).
#[local] Abbreviation T := zt.
#[local] Abbreviation H := zobj.
#[local] Abbreviation W := (dstate (bptr * aptr) zt zobj).
#[local] Abbreviation RSDatK := (RSimD.RSDat (CAP:=CAP_K) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RWK := (RSimD.RW (CAP:=CAP_K) RX).
#[local] Abbreviation rsim := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2).
Implicit Types (w : W) (E : list tripleA).

 
Lemma free_pair_K b p q n E w : blk_lookup b (d_blocks w) = Some (p, q, n) ->
  rsim (RWK E w) (free1 p) (free2 q) (fun _ _ => RWK E (ZArmsFactsR.wremb b w)).
Proof.
  intros HL.
  eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HX HC]; exact (conj HC HX)].
  apply rsim_pure. intros HC.
  eapply rsim_post.
  - eapply rsim_pre; [apply (HF (d_arena w ++ map snd (blk_remove b (d_blocks w)) ++ E) p q n)|].
    intros s1 mo1 s2 mo2 HR. eapply HXperm; [| exact HR]. unfold wblocks. rewrite <- !app_assoc.
    etransitivity; [apply Permutation_app_head; apply Permutation_app; [apply (ZArmsFactsR.blk_lookup_perm b _ _ HL)| apply Permutation_refl]|].
    cbn. apply Permutation_sym. apply Permutation_middle.
  - intros [] [] s1 mo1 s2 mo2 HR. cbv beta. unfold RSimD.RW, wblocks, ZArmsFactsR.wremb. cbn [d_live d_arena d_blocks sd_blocks].
    split; [rewrite <- app_assoc; exact HR|].
    exact (CAP_sub_K _ _ _ _ _ (ZArmsFactsR.blk_remove_incl b _) (ZArmsFactsR.blk_remove_length b _) HC).
Qed.



Lemma replayD_K : forall (l : list zev), Forall req_okT l -> forall E w (B0 : nat) (O K : list N),
  Z.of_nat (length (d_blocks w)) + Z.of_nat (nZA l) <= J3CapSitesSA.LIBB ->
  (forall b, (count_occ N.eq_dec O b <= count_occ N.eq_dec (map fst (d_blocks w)) b)%nat) ->
  (forall b, (count_occ N.eq_dec O b <= count_occ N.eq_dec K b)%nat) ->
  GzRunS.gz_kept K l = [] ->
  (length (d_blocks w) <= B0 + length O)%nat ->
  RSDatK E w (replayD malloc1 free1 (T:=T) (H:=H) l) (replayD malloc2 free2 l)
         (fun w' a1 a2 => a1 = a2 /\ (length (d_blocks w') <= B0)%nat).
Proof.
  induction l as [|e l IH]; intros Hok E w B0 O K HR0 HOB HOK HK HLen; cbn [replayD].
  - apply RSDat_retg. cbv beta. split; [reflexivity|].
    unfold GzRunS.gz_kept in HK. cbn [fold_left] in HK. subst K.
    assert (HO : O = []) by (apply cnt_nil; intros b; specialize (HOK b); cbn [count_occ] in HOK; lia).
    subst O. cbn [length] in HLen. lia.
  - apply Forall_cons_iff in Hok as [He Hl]. destruct e as [b req| tick| b]; cbn [nZA req_okT] in HR0, He.
    +  
      unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
          snd r1 = dmap fst w /\ snd r2 = dmap snd w /\
          match fst r1, fst r2 with
          | Some p, Some q => RWK E (ZArmsFactsR.wpushb b p q req w) s1 mo1 s2 mo2
          | _, _ => False
          end).
      * eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HX HC]; exact (conj HC HX)].
        apply rsim_pure. intros HC.
        eapply rsim_bind.
        { apply (HM (wblocks w ++ E) req); [pose proof ZArmsFactsR.LIBREQ_le_D; lia|].
          unfold wblocks. rewrite <- app_assoc. exact (DH_lib_K _ _ _ _ _ HC ltac:(lia) He). }
        intros r1 r2. apply rsim_ret. intros s1 mo1 s2 mo2 HQ. cbn [Datatypes.fst Datatypes.snd].
        split; [reflexivity|]. split; [reflexivity|].
        destruct r1 as [p|], r2 as [q|]; cbn [QM] in HQ; [| destruct HQ| destruct HQ| destruct HQ].
        cbv beta iota. unfold RSimD.RW. split.
        -- unfold wblocks, ZArmsFactsR.wpushb. cbn [d_arena d_blocks sd_blocks map Datatypes.snd].
           eapply HXperm; [| exact HQ]. rewrite <- !app_assoc. cbn. apply Permutation_middle.
        -- unfold ZArmsFactsR.wpushb. cbn [d_live d_arena d_blocks sd_blocks].
           exact (CAP_lpush_K _ _ _ _ b (p, q) req HC ltac:(lia) He).
      * intros [r1 d1] [r2 d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
        destruct r1 as [p|], r2 as [q|]; [| apply rsim_false| apply rsim_false| apply rsim_false].
        apply (rsim_extm _ _ _ _ _ _ (replayD malloc1 free1 l (dmap fst (ZArmsFactsR.wpushb b p q req w))) _
                 (replayD malloc2 free2 l (dmap snd (ZArmsFactsR.wpushb b p q req w))));
          [intros s; reflexivity| intros s; reflexivity|].
        eapply rsim_pre; [apply (IH Hl E (ZArmsFactsR.wpushb b p q req w) B0 (b :: O) (K ++ [b]))| intros s1 mo1 s2 mo2 HR; exact HR].
        -- unfold ZArmsFactsR.wpushb. cbn [d_blocks sd_blocks length]. lia.
        -- intros b'. unfold ZArmsFactsR.wpushb. cbn [d_blocks sd_blocks map fst count_occ]. specialize (HOB b').
           destruct (N.eq_dec b b'); lia.
        -- intros b'. rewrite count_occ_app. cbn [count_occ]. specialize (HOK b'). destruct (N.eq_dec b b'); lia.
        -- exact HK.
        -- unfold ZArmsFactsR.wpushb. cbn [d_blocks sd_blocks length]. lia.
    +  
      exact (IH Hl E w B0 O K HR0 HOB HOK HK HLen).
    +  
      apply RSDat_getD_bind. rewrite !d_blocks_dmap, !ZArmsFactsR.blk_lookup_map.
      destruct (blk_lookup b (d_blocks w)) as [[[p q] n]|] eqn:HL; cbn [Datatypes.fst Datatypes.snd].
      * destruct (cnt_blk_remove_found b (d_blocks w) _ HL) as [HLr HCr].
        unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
        eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
            snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RWK E (ZArmsFactsR.wremb b w) s1 mo1 s2 mo2).
        -- eapply rsim_bind; [exact (free_pair_K b p q n E w HL)|].
           intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbn [Datatypes.fst Datatypes.snd]. auto.
        -- intros [[] d1] [[] d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
           apply (rsim_extm _ _ _ _ _ _ (replayD malloc1 free1 l (dmap fst (ZArmsFactsR.wremb b w))) _
                    (replayD malloc2 free2 l (dmap snd (ZArmsFactsR.wremb b w)))).
           ++ intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. rewrite Monad.mbind_mret.
              cbn [Datatypes.fst Datatypes.snd].
              unfold ZArmsFactsR.wremb. rewrite d_blocks_dmap, ZArmsFactsR.blk_remove_map, ZArmsFactsR.sd_blocks_dmap'. reflexivity.
           ++ intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. rewrite Monad.mbind_mret.
              cbn [Datatypes.fst Datatypes.snd].
              unfold ZArmsFactsR.wremb. rewrite d_blocks_dmap, ZArmsFactsR.blk_remove_map, ZArmsFactsR.sd_blocks_dmap'. reflexivity.
           ++ eapply rsim_pre; [apply (IH Hl E (ZArmsFactsR.wremb b w) B0 (GzRunS.gz_rem1 b O) (GzRunS.gz_rem1 b K))
                               | intros s1 mo1 s2 mo2 HR; exact HR].
              ** unfold ZArmsFactsR.wremb. cbn [d_blocks sd_blocks]. lia.
              ** intros b'. rewrite cnt_rem1. unfold ZArmsFactsR.wremb. cbn [d_blocks sd_blocks]. rewrite HCr.
                 specialize (HOB b'). destruct (N.eqb b b'); lia.
              ** intros b'. rewrite !cnt_rem1. specialize (HOK b'). destruct (N.eqb b b'); lia.
              ** exact HK.
              ** unfold ZArmsFactsR.wremb. cbn [d_blocks sd_blocks].
                 destruct (in_dec N.eq_dec b O) as [HI|HI].
                 --- pose proof (rem1_len b O HI). lia.
                 --- rewrite (ZKillGzFactsQ.gz_rem1_notin b O HI). lia.
      * assert (HbO : ~ In b O).
        { intros HI. apply (count_occ_In N.eq_dec) in HI. specialize (HOB b).
          rewrite (cnt_blk_lookup_none b (d_blocks w) HL) in HOB. lia. }
        apply (IH Hl E w B0 O (GzRunS.gz_rem1 b K) HR0 HOB).
        -- intros b'. rewrite cnt_rem1. specialize (HOK b'). destruct (N.eqb_spec b b') as [<-|_].
           ++ apply (count_occ_not_In N.eq_dec) in HbO. rewrite HbO. lia.
           ++ exact HOK.
        -- exact HK.
        -- exact HLen.
Qed.



Theorem zliftS_K {A} (n j : Z) (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) (own : list N) :
  GzRunNoWf.gz_runS_nowf n j garb m own (fun _ kept => kept = []) ->
  forall E w, Z.of_nat (length (d_blocks w)) + n <= J3CapSitesSA.LIBB ->
  RSDatK E w (@ZHooksS.zliftS S1 bptr malloc1 free1 A garb m) (@ZHooksS.zliftS S2 aptr malloc2 free2 A garb m)
         (fun w' a1 a2 => a1 = a2 /\ (length (d_blocks w') <= length (d_blocks w))%nat).
Proof.
  intros RUN E w Hroom. unfold ZHooksS.zliftS. apply RSDat_getD_bind. unfold ZHooksS.gs0. autorewrite with rdmap.
  destruct (RUN (ZHooksS.mkGS (d_alloc_n w) (d_sched32 w) (d_cfg w) (zt_sys (d_t w)) (zt_errno (d_t w)) []) eq_refl)
    as (a & g & Hm & _ & _ & _ & _ & Hnt & Hreq & _ & Hkept).
  rewrite Hm.
  eapply RSDat_bind.
  { apply (replayD_K (rev (ZHooksS.gs_log g)) ltac:(apply Forall_rev; exact Hreq) E w (length (d_blocks w)) [] own).
    - rewrite nZA_rev. pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log g)). lia.
    - intros b. cbn [count_occ]. lia.
    - intros b. cbn [count_occ]. lia.
    - exact Hkept.
    - cbn [length]. lia. }
  intros w' a1 a2 [_ Hlen].
  unfold RSimD.RSDat.
  set (f := fun d : W => sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (ZHooksS.gs_sys g)) (ZHooksS.gs_errno g)))
                                    (ZHooksS.gs_tick g)).
  apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (f w'))) _ (mret (a, dmap snd (f w'))));
    [intros s; reflexivity| intros s; reflexivity|].
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (f w'). cbn [Datatypes.fst Datatypes.snd].
  splits; [reflexivity| exact Hlen| reflexivity| reflexivity| exact HR].
Qed.

 
Lemma zkillD_gz_K (g : GzStateS.gzst) : GzCloseRunS.gzclose_ok g ->
  forall E w, Z.of_nat (length (d_blocks w)) + GzCloseM.GZCLOSE_TICKS_S <= J3CapSitesSA.LIBB ->
  RSDatK E w (ZArmsD.zkillD_gz malloc1 free1 g) (ZArmsD.zkillD_gz malloc2 free2 g)
         (fun w' a1 a2 => a1 = a2 /\ (length (d_blocks w') <= length (d_blocks w))%nat).
Proof.
  intros Hok E w Hroom. unfold ZArmsD.zkillD_gz.
  eapply RSDat_bind; [exact (zliftS_K _ _ _ _ _ (GzCloseRunNoWfPf.gzclose_run_nowf_pf g Hok) E w Hroom)|].
  intros w' a1 a2 [_ Hlen]. apply RSDat_retg. split; [reflexivity| exact Hlen].
Qed.

 
Theorem zkillD_gz_RCk : forall g : GzStateS.gzst, GzCloseRunS.gzclose_ok g ->
  RSimD.RSD (CAP:=J3CapLawsSA.CAP_A) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX
    (ZArmsD.zkillD_gz malloc1 free1 g) (ZArmsD.zkillD_gz malloc2 free2 g).
Proof.
  intros g Hok E w. unfold RSimD.RSDat.
  eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HX HC]; exact (conj HC (conj HX (CAP_A_K _ _ _ _ HC)))].
  apply rsim_pure. intros HC.
  pose proof (J3CapLawsSA.CAP_A_kgz _ _ _ _ HC) as HK.
  assert (Hroom : Z.of_nat (length (d_blocks w)) + GzCloseM.GZCLOSE_TICKS_S <= J3CapSitesSA.LIBB) by (rewrite GZT_KGZ; exact HK).
  eapply rsim_post; [exact (zkillD_gz_K g Hok E w Hroom)|].
  intros r1 r2 s1 mo1 s2 mo2 (w' & (Ha & Hlen) & H1 & H2 & HX & HCK). exists w'.
  split; [exact Ha|]. split; [exact H1|]. split; [exact H2|]. split; [exact HX|].
  apply CAP_K_A; [exact HCK| lia].
Qed.

 
Theorem zkillD_gz_RRk : forall k, 0 <= k -> forall g : GzStateS.gzst, GzCloseRunS.gzclose_ok g ->
  RSimD.RSD (CAP:=RSimD.CAPr (CAP:=J3CapLawsSA.CAP_A) (LROOM:=J3CapLawsSA.LROOM_A) k) (T:=zt) (H:=zobj)
    step1 step2 Phi1 Phi2 RX (ZArmsD.zkillD_gz malloc1 free1 g) (ZArmsD.zkillD_gz malloc2 free2 g).
Proof.
  intros k Hk g Hok E w. unfold RSimD.RSDat.
  eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HX [HC HR]]; exact (conj (conj HC HR) (conj HX (CAP_A_K _ _ _ _ HC)))].
  apply rsim_pure. intros [HC HR].
  pose proof (J3CapLawsSA.CAP_A_kgz _ _ _ _ HC) as HK.
  assert (Hroom : Z.of_nat (length (d_blocks w)) + GzCloseM.GZCLOSE_TICKS_S <= J3CapSitesSA.LIBB) by (rewrite GZT_KGZ; exact HK).
  eapply rsim_post; [exact (zkillD_gz_K g Hok E w Hroom)|].
  intros r1 r2 s1 mo1 s2 mo2 (w' & (Ha & Hlen) & H1 & H2 & HX & HCK). exists w'.
  split; [exact Ha|]. split; [exact H1|]. split; [exact H2|]. split; [exact HX|].
  split; [apply CAP_K_A; [exact HCK| lia]|]. unfold J3CapLawsSA.LROOM_A in HR |- *. lia.
Qed.
End KillGzA.
