(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation BLT := (list (N * (ProgDeps.bptr * Z))).

 
 
 
Lemma brem_cons_ne : forall b b' x (l : BLT), b' <> b -> LibBlkMap.brem b ((b', x) :: l) = (b', x) :: LibBlkMap.brem b l.
Proof.
  intros b b' x l NE. unfold LibBlkMap.brem. cbn [ZHooksD.blk_lookup ZHooksD.blk_remove].
  rewrite (proj2 (N.eqb_neq b' b) NE). destruct (ZHooksD.blk_lookup b l); reflexivity.
Qed.

Lemma brem_cons_eq : forall b x (l : BLT), LibBlkMap.brem b ((b, x) :: l) = l.
Proof. intros b x l. unfold LibBlkMap.brem. cbn [ZHooksD.blk_lookup ZHooksD.blk_remove]. rewrite N.eqb_refl. reflexivity. Qed.

Lemma brem_notin : forall b (l : BLT), ~ In b (map fst l) -> LibBlkMap.brem b l = l.
Proof.
  intros b l. induction l as [|[b' x] l IH]; intros NI; [reflexivity|].
  cbn [map fst] in NI. rewrite brem_cons_ne by (intros E; apply NI; left; exact E).
  f_equal. apply IH. intros H; apply NI; right; exact H.
Qed.

Lemma brem_app_l : forall b (G R : BLT), In b (map fst G) -> LibBlkMap.brem b (G ++ R) = LibBlkMap.brem b G ++ R.
Proof.
  intros b G R. induction G as [|[b' x] G IH]; intros Hin; [destruct Hin|].
  cbn [map fst] in Hin. destruct (N.eq_dec b' b) as [->|NE].
  - cbn [app]. rewrite !brem_cons_eq. reflexivity.
  - cbn [app]. rewrite !brem_cons_ne by exact NE. rewrite IH; [reflexivity|].
    destruct Hin as [E|H]; [exact (False_ind _ (NE E))| exact H].
Qed.

Lemma brem_app_r : forall b (G R : BLT), ~ In b (map fst G) -> LibBlkMap.brem b (G ++ R) = G ++ LibBlkMap.brem b R.
Proof.
  intros b G R. induction G as [|[b' x] G IH]; intros NI; [reflexivity|].
  cbn [app]. cbn [map fst] in NI. rewrite brem_cons_ne by (intros E; apply NI; left; exact E).
  rewrite IH; [reflexivity| intros H; apply NI; right; exact H].
Qed.

Lemma brem_comm : forall a b (l : BLT), LibBlkMap.brem a (LibBlkMap.brem b l) = LibBlkMap.brem b (LibBlkMap.brem a l).
Proof.
  intros a b l. induction l as [|[c x] l IH]; [reflexivity|].
  destruct (N.eq_dec c a) as [Ea|NEa]; destruct (N.eq_dec c b) as [Eb|NEb].
  - subst a. subst b. reflexivity.
  - subst a. rewrite (brem_cons_ne b c x l NEb), !brem_cons_eq. reflexivity.
  - subst b. rewrite (brem_cons_ne a c x l NEa), !brem_cons_eq. reflexivity.
  - rewrite (brem_cons_ne b c x l NEb), (brem_cons_ne a c x l NEa), (brem_cons_ne a c x _ NEa), (brem_cons_ne b c x _ NEb), IH.
    reflexivity.
Qed.

Lemma brems_app : forall F1 F2 (l : BLT), LibBlkMap.brems (F1 ++ F2) l = LibBlkMap.brems F2 (LibBlkMap.brems F1 l).
Proof. induction F1 as [|b F1 IH]; intros F2 l; cbn [app LibBlkMap.brems]; [reflexivity| apply IH]. Qed.

Lemma brems_perm : forall F F', Permutation F F' -> forall (l : BLT), LibBlkMap.brems F l = LibBlkMap.brems F' l.
Proof.
  intros F F' P. induction P as [|x F F' P IH|x y F|F F' F'' P1 IH1 P2 IH2]; intros l; cbn [LibBlkMap.brems].
  - reflexivity.
  - apply IH.
  - rewrite brem_comm. reflexivity.
  - rewrite IH1. apply IH2.
Qed.

 
 
 
Lemma ids_brem : forall b (G : BLT), map fst (LibBlkMap.brem b G) = GzRunS.gz_rem1 b (map fst G).
Proof.
  intros b G. induction G as [|[b' x] G IH]; [reflexivity|].
  destruct (N.eq_dec b' b) as [->|NE].
  - rewrite brem_cons_eq. cbn [map fst GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
  - rewrite brem_cons_ne by exact NE. cbn [map fst GzRunS.gz_rem1]. rewrite (proj2 (N.eqb_neq b' b) NE). rewrite IH.
    reflexivity.
Qed.

Lemma rem1_notin : forall b (l : list N), ~ In b l -> GzRunS.gz_rem1 b l = l.
Proof.
  intros b l. induction l as [|x l IH]; intros NI; [reflexivity|]. cbn [GzRunS.gz_rem1].
  destruct (N.eqb_spec x b) as [E|NE]; [exfalso; apply NI; left; exact E|].
  rewrite IH; [reflexivity| intros H; apply NI; right; exact H].
Qed.

Lemma rem1_app_in_l : forall b (A B : list N), In b A -> GzRunS.gz_rem1 b (A ++ B) = GzRunS.gz_rem1 b A ++ B.
Proof.
  intros b A B. induction A as [|x A IH]; intros H; [destruct H|]. cbn [app GzRunS.gz_rem1].
  destruct (N.eqb_spec x b) as [E|NE]; [reflexivity|]. rewrite IH; [reflexivity|].
  destruct H as [E|H]; [exact (False_ind _ (NE E))| exact H].
Qed.

Lemma rem1_app_notin_l : forall b (A B : list N), ~ In b A -> GzRunS.gz_rem1 b (A ++ B) = A ++ GzRunS.gz_rem1 b B.
Proof.
  intros b A B. induction A as [|x A IH]; intros NI; [reflexivity|]. cbn [app GzRunS.gz_rem1].
  destruct (N.eqb_spec x b) as [E|NE]; [exfalso; apply NI; left; exact E|].
  rewrite IH; [reflexivity| intros H; apply NI; right; exact H].
Qed.

Lemma rem1_in : forall b x (l : list N), In x (GzRunS.gz_rem1 b l) -> In x l.
Proof.
  intros b x l. induction l as [|y l IH]; cbn [GzRunS.gz_rem1]; [auto|].
  destruct (N.eqb y b); intros H; [right; exact H|]. destruct H as [H|H]; [left; exact H| right; apply IH; exact H].
Qed.

Lemma rem1_nodup : forall b (l : list N), List.NoDup l -> List.NoDup (GzRunS.gz_rem1 b l).
Proof.
  intros b l. induction l as [|y l IH]; intros ND; [constructor|].
  inversion ND as [|y' l' NI ND' HY]; subst. cbn [GzRunS.gz_rem1].
  destruct (N.eqb y b); [exact ND'|]. constructor; [intros H; apply NI; exact (rem1_in _ _ _ H)| exact (IH ND')].
Qed.

Lemma rem1_perm : forall b (l l' : list N), Permutation l l' -> Permutation (GzRunS.gz_rem1 b l) (GzRunS.gz_rem1 b l').
Proof.
  intros b l l' P. induction P as [|x l l' P IH|x y l|l l' l'' P1 IH1 P2 IH2]; cbn [GzRunS.gz_rem1].
  - constructor.
  - destruct (N.eqb x b); [exact P| apply perm_skip; exact IH].
  - destruct (N.eqb_spec y b) as [Ey|NEy]; destruct (N.eqb_spec x b) as [Ex|NEx].
    + subst y. subst x. apply Permutation_refl.
    + apply Permutation_refl.
    + apply Permutation_refl.
    + apply perm_swap.
  - eapply perm_trans; eauto.
Qed.

Lemma notin_rem1_self : forall b (l : list N), List.NoDup l -> ~ In b (GzRunS.gz_rem1 b l).
Proof.
  intros b l. induction l as [|x l IH]; intros ND; [intros []|].
  inversion ND as [|x' l' NI ND' HX]; subst. cbn [GzRunS.gz_rem1].
  destruct (N.eqb_spec x b) as [->|NE]; [exact NI|].
  intros [E|H]; [exact (NE E)| exact (IH ND' H)].
Qed.

Lemma in_brems_sub : forall F (l : BLT) c, In c (map fst (LibBlkMap.brems F l)) -> In c (map fst l).
Proof.
  induction F as [|b F IH]; intros l c H; cbn [LibBlkMap.brems] in H; [exact H|].
  apply IH in H. rewrite ids_brem in H. exact (rem1_in _ _ _ H).
Qed.

Lemma nodup_brem58 : forall b (l : BLT), List.NoDup (map fst l) -> List.NoDup (map fst (LibBlkMap.brem b l)).
Proof. intros b l ND. rewrite ids_brem. apply rem1_nodup. exact ND. Qed.

Lemma notin_brems_mem : forall F (l : BLT) c, List.NoDup (map fst l) -> In c F -> ~ In c (map fst (LibBlkMap.brems F l)).
Proof.
  induction F as [|b F IH]; intros l c ND H; [destruct H|]. cbn [LibBlkMap.brems].
  destruct H as [E|H].
  - subst c. intros Hin. apply in_brems_sub in Hin. rewrite ids_brem in Hin. exact (notin_rem1_self b _ ND Hin).
  - apply IH; [apply nodup_brem58; exact ND| exact H].
Qed.

 
 
 
Definition fown (rm own : list N) : list N := filter (fun x => negb (existsb (N.eqb x) rm)) own.

Lemma in_fown : forall rm own x, In x (fown rm own) <-> In x own /\ ~ In x rm.
Proof.
  intros rm own x. unfold fown. rewrite filter_In. rewrite negb_true_iff.
  split; intros [H1 H2]; split; try exact H1.
  - intros H. rewrite (proj2 (existsb_exists _ _) (ex_intro _ x (conj H (N.eqb_refl x)))) in H2. discriminate H2.
  - destruct (existsb (N.eqb x) rm) eqn:E; [|reflexivity]. exfalso. apply existsb_exists in E.
    destruct E as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y. exact (H2 Hy).
Qed.

Lemma fown_nil : forall own, fown [] own = own.
Proof. intros own. unfold fown. induction own as [|x own IH]; cbn [filter]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma existsb_snoc : forall y rm b, existsb (N.eqb y) (rm ++ [b]) = existsb (N.eqb y) rm || N.eqb y b.
Proof. intros y rm b. rewrite existsb_app. cbn [existsb]. rewrite orb_false_r. reflexivity. Qed.

Lemma filter_ext_in58 : forall (f g : N -> bool) (l : list N), (forall y, In y l -> f y = g y) -> filter f l = filter g l.
Proof.
  intros f g l. induction l as [|y l IH]; intros H; [reflexivity|]. cbn [filter].
  rewrite (H y (or_introl eq_refl)). rewrite IH; [reflexivity| intros z Hz; apply H; right; exact Hz].
Qed.

Lemma rem1_fown : forall b rm own, List.NoDup own -> In b own -> ~ In b rm ->
  GzRunS.gz_rem1 b (fown rm own) = fown (rm ++ [b]) own.
Proof.
  intros b rm own. unfold fown. induction own as [|x own IH]; intros ND Hb Hr; [destruct Hb|].
  inversion ND as [|x' own' NI ND' HX]; subst.
  cbn [filter]. rewrite existsb_snoc.
  destruct (N.eqb_spec x b) as [->|NE].
  - assert (E : existsb (N.eqb b) rm = false).
    { destruct (existsb (N.eqb b) rm) eqn:E; [|reflexivity]. exfalso. apply existsb_exists in E.
      destruct E as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y. exact (Hr Hy). }
    rewrite E. cbn [negb orb GzRunS.gz_rem1]. rewrite N.eqb_refl.
    apply filter_ext_in58. intros y Hy. rewrite existsb_snoc.
    destruct (N.eqb_spec y b) as [Ey|NEy]; [subst y; contradiction|]. rewrite orb_false_r. reflexivity.
  - rewrite orb_false_r. destruct Hb as [E|Hb]; [exact (False_ind _ (NE E))|].
    destruct (existsb (N.eqb x) rm); cbn [negb].
    + apply IH; assumption.
    + cbn [GzRunS.gz_rem1]. rewrite (proj2 (N.eqb_neq x b) NE). f_equal. apply IH; assumption.
Qed.

 
 
 
Lemma nZA_app : forall l1 l2, ZLiftFacts.nZA (l1 ++ l2) = (ZLiftFacts.nZA l1 + ZLiftFacts.nZA l2)%nat.
Proof. induction l1 as [|e l1 IH]; intros l2; [reflexivity|]. destruct e; cbn [app ZLiftFacts.nZA]; rewrite IH; reflexivity. Qed.

Lemma nZA_rev : forall l, ZLiftFacts.nZA (rev l) = ZLiftFacts.nZA l.
Proof.
  induction l as [|e l IH]; [reflexivity|]. cbn [rev]. rewrite nZA_app, IH.
  destruct e; cbn [ZLiftFacts.nZA]; lia.
Qed.

Lemma ntick_app : forall l1 l2, GzRunS.gz_ntick (l1 ++ l2) = (GzRunS.gz_ntick l1 + GzRunS.gz_ntick l2)%nat.
Proof. induction l1 as [|e l1 IH]; intros l2; [reflexivity|]. destruct e; cbn [app GzRunS.gz_ntick]; rewrite IH; reflexivity. Qed.

Lemma ntick_rev : forall l, GzRunS.gz_ntick (rev l) = GzRunS.gz_ntick l.
Proof.
  induction l as [|e l IH]; [reflexivity|]. cbn [rev]. rewrite ntick_app, IH.
  destruct e; cbn [GzRunS.gz_ntick]; lia.
Qed.

Lemma m32_small : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
Proof.
  intros x Hx. unfold DslBytes.m32. replace DslBytes.ones32 with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

 
 
 
Section Replay.
  Variables (own : list N) (BL0 : BLT) (t0 : Z).
  Hypothesis NDO : List.NoDup own.
  Hypothesis OWN : forall b, In b own -> In b (map fst BL0).
  Hypothesis NDB : List.NoDup (map fst BL0).
  Hypothesis OLD : forall x, In x (map fst BL0) -> Z.of_N x < t0.
  Hypothesis T0 : 0 <= t0.

  Lemma own_lt : forall b, In b own -> Z.of_N b < t0.
  Proof. intros b H. apply OLD. apply OWN. exact H. Qed.

   
  Lemma rapply_inv58 : forall es t ps (G : BLT) rm live granted,
    GzRunS.gz_events_ok t own granted es -> length ps = ZLiftFacts.nZA es ->
    t0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
    (forall x, In x (map fst G) -> t0 <= Z.of_N x < t) ->
    (forall x, In x granted -> t0 <= Z.of_N x < t) ->
    List.NoDup (map fst G) -> List.NoDup rm -> (forall x, In x rm -> In x own) ->
    Permutation live (fown rm own ++ map fst G) ->
    exists G' rm', ZLiftFacts.rapply es ps (G ++ LibBlkMap.brems rm BL0) = G' ++ LibBlkMap.brems rm' BL0
      /\ List.NoDup rm' /\ (forall x, In x rm' -> In x own)
      /\ Permutation (GzRunS.gz_kept live es) (fown rm' own ++ map fst G').
  Proof.
    induction es as [|e es IH]; intros t ps G rm live granted EV LEN Tt TB HG HGR NDG NDR RMO PL.
    - exists G, rm. split; [reflexivity|]. split; [exact NDR|]. split; [exact RMO|]. exact PL.
    - destruct e as [b req|i|b].
      +  
        destruct EV as [Eb EV]. destruct ps as [|p ps]; [discriminate LEN|]. cbn [length ZLiftFacts.nZA] in LEN.
        injection LEN as LEN. cbn [GzRunS.gz_ntick] in TB. rewrite Nat2Z.inj_succ in TB.
        rewrite m32_small in EV by lia.
        assert (BZ : Z.of_N b = t) by (subst b; apply Z2N.id; lia).
        destruct (IH (t + 1) ps ((b, (p, req)) :: G) rm (live ++ [b]) (b :: granted) EV LEN ltac:(lia) ltac:(lia))
          as (G' & rm' & E & NDR' & RMO' & PL').
        * intros x Hx. cbn [map fst] in Hx. destruct Hx as [Hx|Hx]; [subst x; lia| specialize (HG x Hx); lia].
        * intros x [Hx|Hx]; [subst x; lia| specialize (HGR x Hx); lia].
        * cbn [map fst]. constructor; [| exact NDG]. intros Hin. specialize (HG b Hin). lia.
        * exact NDR.
        * exact RMO.
        * cbn [map fst]. eapply perm_trans; [apply Permutation_app_tail; exact PL|]. rewrite <- app_assoc.
          apply Permutation_app_head. apply Permutation_sym. apply Permutation_cons_append.
        * exists G', rm'. split; [exact E|]. split; [exact NDR'|]. split; [exact RMO'|]. exact PL'.
      +  
        destruct EV as [Ei EV]. cbn [ZLiftFacts.nZA] in LEN. cbn [GzRunS.gz_ntick] in TB. rewrite Nat2Z.inj_succ in TB.
        rewrite m32_small in EV by lia.
        destruct (IH (t + 1) ps G rm live granted EV LEN ltac:(lia) ltac:(lia)) as (G' & rm' & E & NDR' & RMO' & PL').
        * intros x Hx. specialize (HG x Hx). lia.
        * intros x Hx. specialize (HGR x Hx). lia.
        * exact NDG.
        * exact NDR.
        * exact RMO.
        * exact PL.
        * exists G', rm'. split; [exact E|]. split; [exact NDR'|]. split; [exact RMO'|]. exact PL'.
      +  
        destruct EV as [Hb EV]. cbn [ZLiftFacts.nZA] in LEN. cbn [GzRunS.gz_ntick] in TB.
        change (ZLiftFacts.rapply (ZHooksD.ZF b :: es) ps (G ++ LibBlkMap.brems rm BL0))
          with (ZLiftFacts.rapply es ps (LibBlkMap.brem b (G ++ LibBlkMap.brems rm BL0))).
        change (GzRunS.gz_kept live (ZHooksD.ZF b :: es)) with (GzRunS.gz_kept (GzRunS.gz_rem1 b live) es).
        destruct (in_dec N.eq_dec b (map fst G)) as [IG|NIG].
        *  
          rewrite brem_app_l by exact IG.
          assert (NF : ~ In b (fown rm own)).
          { intros Hf. apply in_fown in Hf. destruct Hf as [Ho _]. specialize (own_lt b Ho). specialize (HG b IG). lia. }
          apply (IH t ps (LibBlkMap.brem b G) rm (GzRunS.gz_rem1 b live) granted EV LEN Tt TB).
          -- intros x Hx. rewrite ids_brem in Hx. apply HG. exact (rem1_in _ _ _ Hx).
          -- exact HGR.
          -- apply nodup_brem58. exact NDG.
          -- exact NDR.
          -- exact RMO.
          -- eapply perm_trans; [apply rem1_perm; exact PL|]. rewrite rem1_app_notin_l by exact NF. rewrite ids_brem.
             apply Permutation_refl.
        * rewrite brem_app_r by exact NIG.
          destruct (in_dec N.eq_dec b own) as [IO|NIO]; [destruct (in_dec N.eq_dec b rm) as [IR|NIR]|].
          --  
             assert (NR : ~ In b (map fst (LibBlkMap.brems rm BL0))) by (apply notin_brems_mem; [exact NDB| exact IR]).
             rewrite (brem_notin b _ NR).
             assert (NL : ~ In b live).
             { intros Hl. apply (Permutation_in _ PL) in Hl. apply in_app_or in Hl. destruct Hl as [Hl|Hl].
               - apply in_fown in Hl. destruct Hl as [_ Hl]. exact (Hl IR).
               - exact (NIG Hl). }
             rewrite (rem1_notin b live NL).
             exact (IH t ps G rm live granted EV LEN Tt TB HG HGR NDG NDR RMO PL).
          --  
             replace (LibBlkMap.brem b (LibBlkMap.brems rm BL0)) with (LibBlkMap.brems (rm ++ [b]) BL0)
               by (rewrite brems_app; reflexivity).
             apply (IH t ps G (rm ++ [b]) (GzRunS.gz_rem1 b live) granted EV LEN Tt TB HG HGR NDG).
             ++ apply (Permutation_NoDup (Permutation_cons_append rm b)). constructor; [exact NIR| exact NDR].
             ++ intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx|[Hx|[]]]; [exact (RMO x Hx)| subst x; exact IO].
             ++ eapply perm_trans; [apply rem1_perm; exact PL|].
                rewrite rem1_app_in_l by (apply in_fown; split; [exact IO| exact NIR]).
                rewrite (rem1_fown b rm own NDO IO NIR). apply Permutation_refl.
          --  
             assert (IGR : In b granted) by (destruct Hb as [Hb|Hb]; [exact (False_ind _ (NIO Hb))| exact Hb]).
             assert (NR : ~ In b (map fst (LibBlkMap.brems rm BL0))).
             { intros Hin. apply in_brems_sub in Hin. specialize (OLD b Hin). specialize (HGR b IGR). lia. }
             rewrite (brem_notin b _ NR).
             assert (NL : ~ In b live).
             { intros Hl. apply (Permutation_in _ PL) in Hl. apply in_app_or in Hl. destruct Hl as [Hl|Hl].
               - apply in_fown in Hl. destruct Hl as [Hl _]. exact (NIO Hl).
               - exact (NIG Hl). }
             rewrite (rem1_notin b live NL).
             exact (IH t ps G rm live granted EV LEN Tt TB HG HGR NDG NDR RMO PL).
  Qed.

   
  Theorem rapply_brems_kept0 : forall es ps,
    GzRunS.gz_events_ok t0 own [] es -> length ps = ZLiftFacts.nZA es ->
    t0 + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
    GzRunS.gz_kept own es = [] ->
    ZLiftFacts.rapply es ps BL0 = LibBlkMap.brems own BL0.
  Proof.
    intros es ps EV LEN TB K0.
    destruct (rapply_inv58 es t0 ps [] [] own [] EV LEN ltac:(lia) TB) as (G' & rm' & E & NDR' & RMO' & PL').
    - intros x [].
    - intros x [].
    - constructor.
    - constructor.
    - intros x [].
    - rewrite fown_nil, app_nil_r. apply Permutation_refl.
    - rewrite K0 in PL'. apply Permutation_nil in PL'. apply app_eq_nil in PL'. destruct PL' as [F0 G0].
      apply map_eq_nil in G0. subst G'.
      transitivity (LibBlkMap.brems rm' BL0); [exact E|]. apply brems_perm.
      apply NoDup_Permutation; [exact NDR'| exact NDO|]. intros x. split; [apply RMO'|].
      intros Hx. destruct (in_dec N.eq_dec x rm') as [Hr|Hr]; [exact Hr|].
      exfalso. assert (Hf : In x (fown rm' own)) by (apply in_fown; split; [exact Hx| exact Hr]). rewrite F0 in Hf. exact Hf.
  Qed.
End Replay.

 
Theorem rapply_brems_kept0_log : forall own (BL0 : BLT) t0 (log : list ZHooksD.zev) ps,
  List.NoDup own -> (forall b, In b own -> In b (map fst BL0)) -> List.NoDup (map fst BL0) ->
  (forall x, In x (map fst BL0) -> Z.of_N x < t0) -> 0 <= t0 ->
  GzRunS.gz_events_ok t0 own [] (rev log) -> length ps = ZLiftFacts.nZA log ->
  t0 + Z.of_nat (GzRunS.gz_ntick log) < 2^32 ->
  GzRunS.gz_kept own (rev log) = [] ->
  ZLiftFacts.rapply (rev log) ps BL0 = LibBlkMap.brems own BL0.
Proof.
  intros own BL0 t0 log ps NDO OWN NDB OLD T0 EV LEN TB K0.
  apply (rapply_brems_kept0 own BL0 t0 NDO OWN NDB OLD T0 (rev log) ps EV).
  - rewrite nZA_rev. exact LEN.
  - rewrite ntick_rev. exact TB.
  - exact K0.
Qed.

Print Assumptions rapply_brems_kept0_log.
