(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_StmtA.v, SHA-256
   a942518d5ec779025ded67a6b8bf89eee85088bfc3600f6b8438046941ac0a76 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Count.v, SHA-256
   11eb13c4a292db7f378fe2901a6f2abbed7319c3edfe3dec942871d1de6de6cf and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WAMeta.v, SHA-256
   91deae91e6195a9c71dac2bea8caded619f1322c786b0073632563456c787c70 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WSlot.v, SHA-256
   8268759866db25e50dec290d3688160ed97fef9d5e65b5028a6adcda38a34629 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Raw.v, SHA-256
   6e24e281c3d515ed6f37184d66813332a2b81ead99a20b40adf1850ba87c6951 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_PCaps.v, SHA-256
   32f0589f4d86878890416a309e6d6825fa7671343d8a6183aa4c59180c599097 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Hist.v, SHA-256
   a5bddb3cdd7f886e3ee2b9b3f50df26453f65a91533646273df1925aaadd92bb and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Proph.v, SHA-256
   37f3f452081adc5796fe895ef2f92ba8de85f9f362bb2f528c7678265b784228; 8 files joined in one, each a module with its old
   name; names of files that are joined now; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WSlotAnd7More.v, SHA-256
   1020e13e9372cc9fa11a5c92b9ae545b2abefebc017862ef178e9b907acc7f37; with the module paths of this target. *)
(* 8 modules, each named after the file that it was; other files name them LB_WSlotAnd7More.<module>: LB_StmtA,
   LB_Count, LB_WAMeta, LB_WSlot, LB_Raw, LB_PCaps, LB_Hist, LB_Proph. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation Vectors.FinFun.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general
  MallocngStepsAndInvariant_AllocMeta_general MI_Cnt_general LB_WFree_general LB_WSlot_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  KInv MI_Tree MI_Inv MallocngStepsAndInvariant_AllocMeta CRSimAnd7More LB_Inv LB_KernelAndEKPlace LB_WNtfAnd7More
  MI_KitAnd2More MallocngInvariant_MGeom MI_CntAnd2More MallocngSteps MI_WFree2And2More KStepAnd2More RSimAnd8More KEv
  RSimProgAnd5More LB_Bound MallocCtrl MallocngInvariant_ListsAndTreesAndMExt MI_Pres4
  MallocngStepsAndInvariant_AllocMeta_facts LB_QM_data LB_WTryAndLB_WSlot_facts LB_WFreeAndLB_AG Prelim StdioAnd5More
  Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require ProgDeps.

Module LB_StmtA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import stdpp.gmap.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc KInv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv.

Import MallocngStepsAndInvariant_AllocMeta_general.MI_TF2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_TF2.
Import CRSimAnd7More.LB_Inv_data.LB_Inv.
Import MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
  LB_KernelAndEKPlace.LB_Kernel LB_WNtfAnd7More.LB_Embed LB_WNtfAnd7More.LB_Tree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition bigb (n : Z) : Z := if MMAP_THRESHOLD <=? n then round_up_pg (n + IB + UNIT) else 0.

Definition NREQ : Z := 2^29 - 2^16.

Definition ROOM (BL : list blk) (P : Z -> Z) (n : Z) : Prop :=
  (n < MMAP_THRESHOLD -> LR BL (size_to_class n) + 1 <= P (size_to_class n))
  /\ (MMAP_THRESHOLD <= n -> n63 BL + 1 <= P 63).

Definition CORE_POSTQ (n : Z) (BL : list blk) (P : Z -> Z) (L1 : mled) (r : mstate * option (aptr * Z)) : Prop :=
  match snd r with
  | None => SINV x0 (fst r) BL /\ AQ (fst r) BL P
  | Some (g, idx) => forall bg off, hosts (fst r) bg g ->
      SINV x0 (fst r) ((((fst bg, sstart (MR (fst r) g) idx), off), n) :: BL)
      /\ AQ (fst r) ((((fst bg, sstart (MR (fst r) g) idx), off), n) :: BL) P
  end.

Definition malloc_core_fq_stmt : Prop :=
  forall st L BL LS P n B,
    INVL x0 st L BL LS -> TF0 st -> SINV x0 st BL -> AQ st BL P -> 0 <= n -> n <= NREQ -> ROOM BL P n ->
    PHI P + R63 BL + bigb n <= B + 3 * PGSZ ->
    fqtree B L (malloc_core full_lay st n) (CORE_POSTQ n BL P).
End LB_StmtA.

Module LB_Count.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc KInv
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import MI_Cnt_general.MI_Cnt.
Import MI_CntAnd2More.MI_Cnt.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres1.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngSteps.MI_WKill.
Import MI_CntAnd2More.LB_Tables_data.LB_Tables.
Import CRSimAnd7More.LB_Inv_data.LB_Inv.
Import MI_WFree2And2More.MI_WFree2 KStepAnd2More.KStep RSimAnd8More.KLink KEv MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  LB_KernelAndEKPlace.LB_Kernel LB_Bound.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma zlen_zrange' lo n : 0 <= n -> zlen (zrange lo n) = n.
Proof. intros Hn. unfold zlen, zrange. rewrite length_map, length_seq. lia. Qed.

Lemma nodup_range_zlen (l : list Z) s : 0 <= s -> List.NoDup l -> (forall j, In j l -> 1 <= j <= s) -> zlen l <= s.
Proof.
  intros Hs ND Hr. rewrite <- (zlen_zrange' 1 s Hs). unfold zlen. apply inj_le.
  apply (List.NoDup_incl_length ND). intros j Hj. apply in_zrange; [lia|]. pose proof (Hr j Hj). lia.
Qed.

Section COUNT.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis SI : SINV X st BL.
Hypothesis HAQ : AQ st BL P.
Let IR := proj1 INV.
Let IG : inv_G X st LS := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS : inv_S X st BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Definition mappedb (mb : aptr * aptr) : bool := negb (m_maplen (MR st (fst mb)) =? 0).


Lemma groups_le_mapped : x_pend X = None ->
  zlen (ld_groups L) <= zcount mappedb (gmetas st) + 1.
Proof.
  intros HP. rewrite (zlen_perm _ _ (ir_groups _ _ _ IR)).
  set (regs := map_to_list (s_regions st)).
  assert (STEP : forall rs : list (N * region), List.NoDup (map fst rs) ->
            (forall kr, In kr rs -> s_regions st !! fst kr = Some (snd kr)) ->
            (forall kr, In kr rs -> r_kind (snd kr) = RKGroup -> x_orph X <> Some (fst kr)) ->
            zlen (List.filter isGb rs) <= zcount mappedb (gmetas st)).
  { intros rs ND Hrs NO. rewrite zcount_eq_zsum. unfold zlen.
    replace (Z.of_nat (length (List.filter isGb rs))) with (zsum (map (fun _ => 1) (List.filter isGb rs))) by (rewrite zsum_map_const; unfold zlen; lia).
    apply (zsum_inj_le (dec_pair) _ _ (topof st)).
    - apply List.NoDup_filter. revert ND. clear. induction rs as [|kr rs IH]; cbn; intros ND; [constructor|]. inversion ND; subst. constructor; [| apply IH; assumption].
      intros Hin. apply H1. apply in_map_iff. exists kr. auto.
    - intros [rid r] Hin. apply filter_In in Hin as [Hin K]. unfold isGb in K. cbn in K. specialize (Hrs _ Hin). cbn in Hrs.
      assert (Kg : r_kind r = RKGroup) by (destruct (r_kind r); try discriminate; reflexivity).
      destruct (ig_top _ _ _ IG rid r Hrs Kg (NO _ Hin Kg)) as (m & [ai Hm] & Hml).
      unfold topof. cbn [fst snd]. rewrite Hm. cbn. split; [apply gmetas_in; exists ai; exact Hm|].
      unfold mappedb. cbn [fst]. destruct (Z.eqb_spec (m_maplen (MR st m)) 0); [contradiction| cbn; lia].
    - intros [rid1 r1] [rid2 r2] H1 H2 E. unfold topof in E. cbn in E. apply filter_In in H1 as [H1 _]. apply filter_In in H2 as [H2 _].
      assert (rid1 = rid2) by (inversion E; reflexivity). subst rid2. pose proof (Hrs _ H1) as A1. pose proof (Hrs _ H2) as A2. cbn in A1, A2. rewrite A1 in A2. inversion A2. reflexivity.
    - intros y _. destruct (mappedb y); lia. }
  assert (FL : forall rs : list (N * region),
            zlen (map (fun kr : N * region => (r_base (snd kr), r_len (snd kr))) (List.filter (fun kr => match r_kind (snd kr) with RKGroup => true | _ => false end) rs))
            = zlen (List.filter isGb rs)).
  { intros rs. rewrite zlen_map. reflexivity. }
  rewrite FL.
  destruct (x_orph X) as [orid|] eqn:HO.
  - destruct (s_regions st !! orid) as [ro|] eqn:Hro.
    + subst regs. rewrite (zlen_perm _ _ (Permutation_filter _ _ _ (mtl_delete (s_regions st) orid ro Hro))) || idtac.
      assert (PF : Permutation (List.filter isGb (map_to_list (s_regions st))) (List.filter isGb ((orid, ro) :: map_to_list (delete orid (s_regions st))))).
      { pose proof (mtl_delete (s_regions st) orid ro Hro) as PM. clear -PM. induction PM; cbn; [constructor| | |].
        - destruct (isGb x); [apply perm_skip|]; assumption.
        - destruct (isGb y); destruct (isGb x); try apply perm_swap; try apply perm_skip; try apply Permutation_refl.
        - etransitivity; eassumption. }
      rewrite (zlen_perm _ _ PF). cbn [List.filter].
      assert (R : zlen (List.filter isGb (map_to_list (delete orid (s_regions st)))) <= zcount mappedb (gmetas st)).
      { apply STEP.
        - apply mtl_nodup_keys.
        - intros [q rq] Hin. cbn. apply mtl_in in Hin. rewrite lookup_delete_Some in Hin. tauto.
        - intros [q rq] Hin _ E. cbn in E. inversion E; subst. apply mtl_in in Hin. rewrite lookup_delete_eq in Hin. discriminate. }
      destruct (isGb (orid, ro)); [rewrite zlen_cons|]; lia.
    + pose proof (STEP regs (mtl_nodup_keys _) ltac:(intros [q rq] Hin; apply mtl_in; exact Hin)
                   ltac:(intros [q rq] Hin _ E; cbn in E; inversion E; subst; apply mtl_in in Hin; cbn in Hin; rewrite Hro in Hin; discriminate)). lia.
  - pose proof (STEP regs (mtl_nodup_keys _) ltac:(intros [q rq] Hin; apply mtl_in; exact Hin) ltac:(intros kr _ _; discriminate)). lia.
Qed.


Definition is63b (mb : aptr * aptr) : bool := m_sizeclass (MR st (fst mb)) =? 63.
Definition isstdb (mb : aptr * aptr) : bool := (m_sizeclass (MR st (fst mb)) <? 48) && stdg st (fst mb) && mappedb mb.
Definition issmb (mb : aptr * aptr) : bool := (m_sizeclass (MR st (fst mb)) <? 48) && negb (stdg st (fst mb)).

Lemma mapped_split : zcount mappedb (gmetas st) <= zcount is63b (gmetas st) + zcount isstdb (gmetas st) + zcount issmb (gmetas st).
Proof.
  rewrite !zcount_eq_zsum, <- !zsum_map_add. apply zsum_map_le. intros [m b] Hin.
  destruct (gfacts X st L BL LS INV m b Hin) as (_ & _ & CL). unfold is63b, isstdb, issmb, mappedb. cbn [fst].
  destruct CL as [Hc|(Hc & _)].
  - replace (m_sizeclass (MR st m) =? 63) with false by (symmetry; apply Z.eqb_neq; lia). replace (m_sizeclass (MR st m) <? 48) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [andb]. destruct (stdg st m); cbn; destruct (negb _); lia.
  - rewrite Hc. cbn. destruct (negb _); lia.
Qed.

Lemma count63 : x_pend X = None -> zcount is63b (gmetas st) <= P 63.
Proof.
  intros HP. transitivity (n63 BL); [| exact (aq_big _ _ _ HAQ)]. unfold n63.
  rewrite (zcount_eq_zsum isbig BL). unfold zcount.
  replace (zlen (List.filter is63b (gmetas st))) with (zsum (map (fun _ => 1) (List.filter is63b (gmetas st)))) by (rewrite zsum_map_const; lia).
  apply (zsum_inj_le (fun x y : blk => decide (x = y)) _ _ (blk_of st BL)).
  - apply List.NoDup_filter. apply gmetas_nodup.
  - intros [m b] Hin. apply filter_In in Hin as [Hin Hc]. unfold is63b in Hc. cbn in Hc. apply Z.eqb_eq in Hc.
    destruct (blk63 X st L BL LS INV SI m b HP Hin Hc) as (Hk & _ & BIG & _). split; [exact Hk|]. rewrite BIG. lia.
  - intros [m1 b1] [m2 b2] H1 H2 E. apply filter_In in H1 as [H1 C1]. apply filter_In in H2 as [H2 C2]. unfold is63b in C1, C2. cbn in C1, C2. apply Z.eqb_eq in C1. apply Z.eqb_eq in C2.
    destruct (blk63 X st L BL LS INV SI m1 b1 HP H1 C1) as (_ & S1 & _). destruct (blk63 X st L BL LS INV SI m2 b2 HP H2 C2) as (_ & S2 & _). rewrite E in S1. rewrite S1 in S2.
    destruct (gmetas_ok X st L BL LS INV m1 b1 H1) as (ai1 & Hg1 & G1). destruct (gmetas_ok X st L BL LS INV m2 b2 H2) as (ai2 & Hg2 & G2).
    destruct (slot_key_inj _ _ _ IS b1 m1 b2 m2 0 0 (ex_intro _ ai1 Hg1) (ex_intro _ ai2 Hg2) ltac:(pose proof (g_li _ _ _ _ _ _ G1); lia) ltac:(pose proof (g_li _ _ _ _ _ _ G2); lia) S2) as [<- _].
    rewrite (gmetas_meta_inj X st L BL LS INV m1 b1 b2 H1 H2). reflexivity.
  - intros k _. destruct (isbig k); lia.
Qed.

Lemma countstd : zcount isstdb (gmetas st) <= NGM P.
Proof.
  unfold NGM. rewrite zcount_eq_zsum.
  rewrite (zsum_by_class (cf st) _ (gmetas st) (cf_range X st L BL LS INV)). apply zsum_map_le. intros c Hc. apply In_classes in Hc.
  pose proof (tab_basic_ok c Hc) as (TB1 & TB2 & TB3 & TB4 & TB5).
  assert (PT : forall m b, In (m, b) (gmetas st) -> cf st (m, b) = c -> stdg st m = true ->
            (m_maplen (MR st m) = 0 <-> std_nested c = true) /\ m_sizeclass (MR st m) = c /\ cnt_of (MR st m) = cmax c).
  { intros m b Hin Ecf SG. destruct (gmetas_ok X st L BL LS INV m b Hin) as (ai & Hg & G).
    pose proof (std_lt48 X st L BL LS INV m b Hin SG) as L48.
    assert (Ec : m_sizeclass (MR st m) = c) by (unfold cf in Ecf; cbn in Ecf; destruct (Z.ltb_spec (m_sizeclass (MR st m)) 48); [exact Ecf| lia]).
    destruct (qg_std _ _ _ SI b m ai Hg SG) as (Q1 & Q2 & Q3). rewrite Ec in Q1.
    unfold stdg in SG. apply andb_prop in SG as [SG _]. apply Z.eqb_eq in SG. unfold cls in SG. rewrite Ec in SG. auto. }
  destruct (std_nested c) eqn:NS.
  - apply Z.eq_le_incl. transitivity (zsum (map (fun _ : aptr * aptr => 0) (gmetas st))); [| rewrite zsum_map_const; lia].
    apply zsum_map_ext. intros [m b] Hin. destruct (Z.eqb_spec (cf st (m, b)) c) as [E|NE]; [| reflexivity].
    unfold isstdb, mappedb. cbn [fst]. destruct (stdg st m) eqn:SG; [| rewrite andb_false_r; reflexivity].
    destruct (PT m b Hin E SG) as (Q1 & Ec & _). rewrite (proj2 Q1 eq_refl). cbn. rewrite andb_false_r. reflexivity.
  - set (CNT := zcount (fun mb : aptr * aptr => (m_sizeclass (MR st (fst mb)) =? c) && stdg st (fst mb)) (gmetas st)).
    transitivity CNT.
    + unfold CNT. rewrite zcount_eq_zsum. apply zsum_map_le. intros [m b] Hin. unfold isstdb. cbn [fst].
      destruct (Z.eqb_spec (cf st (m, b)) c) as [E|NE].
      * destruct (stdg st m) eqn:SG.
        -- destruct (PT m b Hin E SG) as (Q1 & Ec & _). rewrite Ec, Z.eqb_refl. replace (c <? 48) with true by (symmetry; apply Z.ltb_lt; lia).
           cbn [andb]. destruct (mappedb (m, b)); lia.
        -- rewrite !andb_false_r. cbn [andb]. lia.
      * destruct ((m_sizeclass (MR st m) =? c) && stdg st m); lia.
    + apply Zdiv_le_lower_bound; [lia|].
      transitivity (gcnt st c); [| exact (aq_slots _ _ _ HAQ c Hc)].
      rewrite gcnt_gmetas. unfold CNT. rewrite zcount_eq_zsum, Z.mul_comm, <- zsum_map_mul. apply zsum_map_le. intros [m b] Hin. cbn [fst].
      destruct (Z.eqb_spec (m_sizeclass (MR st m)) c) as [Ec|NE]; cbn [andb]; [| lia].
      destruct (stdg st m) eqn:SG; [| destruct (gfacts X st L BL LS INV m b Hin) as ([? ?] & _); lia].
      destruct (PT m b Hin ltac:(unfold cf; cbn; rewrite Ec; replace (c <? 48) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity) SG) as (_ & _ & Ecnt). rewrite Ecnt. lia.
Qed.

Lemma countsmall : zcount issmb (gmetas st) <= 48 * 159.
Proof.
  rewrite zcount_eq_zsum.
  rewrite (zsum_by_class (cf st) _ (gmetas st) (cf_range X st L BL LS INV)).
  transitivity (zsum (map (fun _ : Z => 159) classes)); [| rewrite zsum_map_const; replace (zlen classes) with 48 by reflexivity; lia].
  apply zsum_map_le. intros c Hc. apply In_classes in Hc.
  pose proof (qg_small _ _ _ SI c Hc) as SM.
  transitivity (nsc st c); [| lia].
  unfold nsc. apply zsum_map_le. intros [m b] Hin. unfold issmb, cls. cbn [fst].
  destruct (gfacts X st L BL LS INV m b Hin) as (CNT & ML & _).
  unfold cf. cbn [fst]. destruct (Z.ltb_spec (m_sizeclass (MR st m)) 48) as [LT|GE]; cbn [andb].
  - destruct (Z.eqb_spec (m_sizeclass (MR st m)) c) as [E|NE]; cbn [andb].
    + destruct (stdg st m); cbn [negb]; lia.
    + destruct (Z.eqb_spec 0 c); [subst c|]; lia.
  - destruct (0 =? c); destruct ((m_sizeclass (MR st m) =? c) && negb (stdg st m)); lia.
Qed.


Lemma count_metas : NCAP P <= 2^40 -> zlen (ld_metas L) <= 34.
Proof.
  intros HNC. rewrite (zlen_perm _ _ (ir_metas _ _ _ IR)), zlen_map.
  set (ms := List.filter (fun kr : N * region => match r_kind (snd kr) with RKMeta => true | _ => false end) (map_to_list (s_regions st))).
  assert (ND : List.NoDup ms) by (subst ms; apply List.NoDup_filter; apply mtl_nodup).
  assert (MS : forall kr, In kr ms -> s_regions st !! fst kr = Some (snd kr) /\ r_kind (snd kr) = RKMeta).
  { intros [rid r] Hin. subst ms. apply filter_In in Hin as [Hin K]. apply mtl_in in Hin. cbn in K |- *. split; [exact Hin|]. destruct (r_kind r); try discriminate; reflexivity. }
  assert (NC : 0 <= ncarved st) by (unfold ncarved; apply zlen_nonneg).
  pose proof (aq_carved _ _ _ HAQ) as AC.
  destruct (Z.lt_ge_cases (c_meta_alloc_shift (s_ctx st)) 1) as [S0|S1].
  -
    destruct ms as [|[rid r] l] eqn:E; [unfold zlen; cbn [length]; lia|]. exfalso.
    destruct (MS (rid, r) ltac:(left; reflexivity)) as [Hin K]. cbn in Hin, K.
    destruct (meta_region_j X st BL SI rid r Hin K) as [[J1 J2] _]. lia.
  - pose proof (qm_shift _ _ _ SI S1) as QS.
    assert (SH : c_meta_alloc_shift (s_ctx st) <= 34).
    { destruct (Z.le_gt_cases (c_meta_alloc_shift (s_ctx st)) 34) as [|GT]; [assumption|]. exfalso.
      assert (2 ^ 35 <= 2 ^ c_meta_alloc_shift (s_ctx st)) by (apply Z.pow_le_mono_r; lia). lia. }
    rewrite <- (zlen_map j_of). apply nodup_range_zlen; [lia| |].
    +
      assert (INJ : forall a b, In a ms -> In b ms -> j_of a = j_of b -> a = b).
      { intros [q1 r1] [q2 r2] H1 H2 E. destruct (MS _ H1) as [A1 M1]. destruct (MS _ H2) as [A2 M2]. cbn in A1, A2, M1, M2.
        destruct (meta_region_j X st BL SI q1 r1 A1 M1) as [_ E1]. destruct (meta_region_j X st BL SI q2 r2 A2 M2) as [_ E2].
        destruct (N.eq_dec q1 q2) as [->|NE]; [rewrite A1 in A2; inversion A2; reflexivity|].
        exfalso. apply (qm_dist _ _ _ SI q1 q2 r1 r2 A1 A2 M1 M2 NE). rewrite E1, E2, E. reflexivity. }
      revert ND INJ. clear. intros ND INJ.
      induction ms as [|a l IH]; cbn; [constructor|]. inversion ND; subst. constructor.
      * intros Hin. apply in_map_iff in Hin as (b & E & Hb). rewrite (INJ a b ltac:(left; reflexivity) ltac:(right; exact Hb) (eq_sym E)) in H1. exact (H1 Hb).
      * apply IH; [assumption|]. intros x y Hx Hy. apply INJ; right; assumption.
    + intros j Hj. apply in_map_iff in Hj as ([rid r] & <- & Hin). destruct (MS _ Hin) as [A K]. cbn in A, K.
      pose proof (proj1 (meta_region_j X st BL SI rid r A K)). lia.
Qed.


Theorem ledger_count : x_pend X = None -> NCAP P <= 2^40 ->
  zlen (ld_groups L) + zlen (ld_metas L) <= NCNT P.
Proof.
  intros HP HNC. unfold NCNT.
  pose proof (groups_le_mapped HP). pose proof mapped_split. pose proof (count63 HP). pose proof countstd. pose proof countsmall. pose proof (count_metas HNC).
  lia.
Qed.
End COUNT.
End LB_Count.

Module LB_WAMeta.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc MallocCtrl KInv KStepAnd2More.KStep RSimAnd8More.KLink KEv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocAnd3More.MI_Arith.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.
Import MI_WFree2And2More.MI_Ext2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres1.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres2.
Import MI_WFree2And2More.MI_Pres3 MI_Pres4 MI_WFree2And2More.MI_WFree2.

Import MallocngStepsAndInvariant_AllocMeta_general.MI_Ledger
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_Ledger.

Import MallocngStepsAndInvariant_AllocMeta_facts.MI_WAMeta
  MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WAMeta.
Import MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WAMeta2.
Import CRSimAnd7More.LB_Inv_data.LB_Inv.
Import LB_QM_data.LB_QM.
Import MI_CntAnd2More.MI_Cnt MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  LB_KernelAndEKPlace.LB_Kernel LB_WNtfAnd7More.LB_KCount LB_WNtfAnd7More.LB_Embed LB_Bound LB_WNtfAnd7More.LB_WNtf
  LB_WNtfAnd7More.LB_XferF LB_WNtfAnd7More.LB_Tree LB_WNtfAnd7More.LB_QM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Lemma gmetas_ext st st1 : s_groups st1 = s_groups st -> gmetas st1 = gmetas st.
Proof. intros E. unfold gmetas, groups_l. rewrite E. reflexivity. Qed.

Lemma gcnt_frame st st1 c : s_groups st1 = s_groups st ->
  (forall m, (exists b, hosts st b m) -> geom (MR st1 m) = geom (MR st m)) -> gcnt st1 c = gcnt st c.
Proof.
  intros EG GEO. rewrite !gcnt_gmetas, (gmetas_ext st st1 EG). apply zsum_map_ext. intros [m b] Hin. cbn.
  apply gmetas_in in Hin as [ai Hb]. pose proof (GEO m (ex_intro _ b (ex_intro _ ai Hb))) as G. unfold geom in G. inversion G.
  unfold cnt_of. rewrite H1, H2. reflexivity.
Qed.

Lemma AQ_frame st st1 BL P : s_groups st1 = s_groups st ->
  (forall m, (exists b, hosts st b m) -> geom (MR st1 m) = geom (MR st m)) -> ncarved st1 <= NCAP P ->
  AQ st BL P -> AQ st1 BL P.
Proof.
  intros EG GEO NC A. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  intros c Hc. rewrite (gcnt_frame st st1 c EG GEO). exact (A2 c Hc).
Qed.

Lemma am_bytes X st L BL LS d : INVL X st L BL LS -> QM X st d ->
  gm L + BB L <= group_bytes st + PGSZ * (5 * (ncarved st / 101) + 6)
  /\ meta_bytes st <= PGSZ * (if c_meta_alloc_shift (s_ctx st) <? 1 then 0 else 2 ^ (c_meta_alloc_shift (s_ctx st) + 1) - 2)
  /\ PGSZ * brk_pages st <= PGSZ * (ncarved st / 101 + 2)
  /\ gm L + BB L <= group_bytes st + meta_bytes st + PGSZ * brk_pages st.
Proof.
  intros INV Q. pose proof (proj1 INV) as IR. destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6].
  pose proof (ledger_bound X st L BL LS INV) as LB.
  pose proof (meta_bytes_bound4 st Q4 Q5 Q6) as M4. pose proof (meta_bytes_pow st Q4 Q5) as MP.
  pose proof (brk_pages_boundQ X st L IR Q3) as BP. unfold PGSZ in *. lia.
Qed.

Lemma div101_mono n N : 0 <= n <= N -> 5 * (n / 101) <= 5 * N / 101.
Proof. intros H. apply Z.div_le_lower_bound; [lia|]. pose proof (Z.div_mod n 101 ltac:(lia)). pose proof (Z.mod_pos_bound n 101 ltac:(lia)). pose proof (Z.div_le_mono n N 101 ltac:(lia) ltac:(lia)). nia. Qed.


Section AMQ.
Variables (T : Type) (BL : list blk) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop) (k : mstate -> optr -> M T) (bail : M T).
Variables (X : extras) (st0 : mstate) (L0 : mled) (LS0 : lhead -> list aptr).
Hypothesis INV0 : INVL X st0 L0 BL LS0.
Hypothesis SG0 : SG st0 BL.
Hypothesis HAQ0 : AQ st0 BL P.
Hypothesis ROOM0 : c_free_meta_head (s_ctx st0) = None -> ncarved st0 + 1 <= NCAP P.
Hypothesis HB : group_bytes st0 + PGSZ * (5 * NCAP P / 101 + 8) <= B.
Hypothesis HCNT0 : zlen (ld_groups L0) + zlen (ld_metas L0) + 3 <= 2^17.
Hypothesis KN : forall st1 L1 LS1, INVL X st1 L1 BL LS1 -> AM_frame st0 st1 -> L_frame L0 L1 ->
  SINV X st1 BL -> AQ st1 BL P -> (forall c, gcnt st1 c = gcnt st0 c) ->
  (forall m, (exists b, hosts st0 b m) -> geom (MR st1 m) = geom (MR st0 m)) -> fqtree B L1 (k st1 None) Post.
Hypothesis KS : forall st1 L1 LS1 m, INVL (xidle X (m :: x_idle X)) st1 L1 BL LS1 -> ~ In m (x_idle X) -> AM_frame st0 st1 -> L_frame L0 L1 ->
  SINV (xidle X (m :: x_idle X)) st1 BL -> AQ st1 BL P -> ncarved st1 <= ncarved st0 + 1 -> (forall c, gcnt st1 c = gcnt st0 c) ->
  (forall x, (exists b, hosts st0 b x) -> geom (MR st1 x) = geom (MR st0 x)) ->
  fqtree B L1 (k st1 (Some m)) Post.

Definition QT (Y : extras) (st : mstate) (d : Z) : Prop :=
  QM Y st d /\ ncarved st = ncarved st0 /\ group_bytes st = group_bytes st0
  /\ (forall m, (exists b, hosts st0 b m) -> geom (MR st m) = geom (MR st0 m)).

Lemma SV0 : forall s m i, s_slots st0 !! s = Some (m, i) -> exists b, hosts st0 b m.
Proof. intros s m i H. exact (proj1 (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV0)))))) _ _ _ H)). Qed.

Lemma SG_of st : AM_frame st0 st -> (forall m, (exists b, hosts st0 b m) -> geom (MR st m) = geom (MR st0 m)) -> SG st BL.
Proof. intros AF GEO. apply (SG_frame st0 st BL (amf_groups _ _ AF) (amf_slots _ _ AF) GEO SV0 SG0). Qed.

Lemma exit_none st L LS : INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L -> QT X st 0 -> fqtree B L (k st None) Post.
Proof.
  intros INV AF LF (Q & NC & GB & GEO). apply (KN st L LS INV AF LF).
  - apply SINV_split. split; [exact (SG_of st AF GEO)| exact Q].
  - apply (AQ_frame st0 st BL P (amf_groups _ _ AF) GEO); [rewrite NC; exact (aq_carved _ _ _ HAQ0)| exact HAQ0].
  - intros c. exact (gcnt_frame st0 st c (amf_groups _ _ AF) GEO).
  - exact GEO.
Qed.

Lemma bound_of st L LS d extra : INVL X st L BL LS -> QT X st d -> 0 <= extra <= 2 * PGSZ ->
  gm L + BB L + extra <= B.
Proof.
  intros INV (Q & NC & GB & GEO) HE. destruct (am_bytes X st L BL LS d INV Q) as (A & _).
  rewrite NC, GB in A. pose proof (div101_mono (ncarved st0) (NCAP P) ltac:(pose proof (ncarved_nonneg st0); pose proof (aq_carved _ _ _ HAQ0); lia)). unfold PGSZ in *. lia.
Qed.

Lemma am_take_fq st L LS : ncarved st0 + 1 <= NCAP P -> INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L ->
  0 < c_avail_meta_count (s_ctx st) -> QT X st 0 -> fqtree B L (am_take st k bail) Post.
Proof.
  intros ROOM INV AF LF HC (Q & NC & GB & GEO).
  destruct (ia_avail _ (proj1 (proj2 INV))) as [A1 A2]. destruct (A2 HC) as (a & Ht & Ea & FREE).
  set (m := mslot a (NSLOTS - c_avail_meta_count (s_ctx st))) in *.
  pose proof (take_fresh X st L BL LS m INV HC Ea) as FRm.
  rewrite (am_take_unfold st m k bail Ea).
  destruct (am_take_ok X st L BL LS INV HC (fun s o => ret (s, o)) (ret (st, @None aptr))) as (m' & st2 & E2 & INV2 & AF2 & NI).
  rewrite (am_take_unfold st m _ _ Ea) in E2. assert (Em : m' = m) by (inversion E2; reflexivity). assert (Es : st2 = take_st st m) by (inversion E2; reflexivity). subst m' st2.
  destruct (QM_take X st m 0 FRm Q) as (Q2 & NC2 & RG2 & AP2 & MR2).
  assert (GEO2 : forall x, (exists b, hosts st0 b x) -> geom (MR (take_st st m) x) = geom (MR st0 x)).
  { intros x Hx. rewrite MR2; [exact (GEO x Hx)|]. intros ->.
    destruct Hx as [b [ai Hb]]. pose proof (im_hdr _ _ _ (proj1 (proj2 (proj2 INV0))) _ _ Hb) as (m1 & Em1 & MEM & _). cbn in Em1. assert (m1 = m) by congruence. subst m1.
    pose proof (GEO m (ex_intro _ b (ex_intro _ ai Hb))) as G. assert (Z0 : m_mem (MR st m) = None) by (unfold MR, get_meta_rec; rewrite FRm; reflexivity). unfold geom in G. rewrite Z0, MEM in G. congruence. }
  apply (KS (take_st st m) L LS m INV2 NI (amf_trans _ _ _ AF AF2) LF).
  - apply SINV_split. split; [| exact Q2]. exact (SG_of (take_st st m) (amf_trans _ _ _ AF AF2) GEO2).
  - apply (AQ_frame st0 (take_st st m) BL P (amf_groups _ _ (amf_trans _ _ _ AF AF2)) GEO2); [| exact HAQ0].
    rewrite NC2, NC. exact ROOM.
  - rewrite NC2, NC. lia.
  - intros c. exact (gcnt_frame st0 (take_st st m) c (amf_groups _ _ (amf_trans _ _ _ AF AF2)) GEO2).
  - exact GEO2.
Qed.

Lemma am_carve_fq s p L LS : ncarved st0 + 1 <= NCAP P -> INVL X s L BL LS ->
  c_avail_meta_areas (s_ctx s) = Some (aadd p 4096) -> s_areas s !! p = None -> (forall k, 0 <= k < NSLOTS -> s_metas s !! mslot p k = None) ->
  PGSZ <= snd p -> snd p mod PGSZ = 0 -> c_init_done (s_ctx s) = 1 ->
  AM_frame st0 s -> L_frame L0 L -> QT X s 101 -> c_avail_meta_count (s_ctx s) = 0 ->
  fqtree B L (am_take (carve_rest s p) k bail) Post.
Proof.
  intros ROOM INV H1 H2 H3 H4 H5 H6 AF LF (Q & NC & GB & GEO) HK.
  destruct (INVL_carve X s L BL LS p INV H1 H2 H3 H4 H5 H6) as (INV' & AF' & HC).
  destruct (carve_rest_q s p) as (R1 & R2 & R3 & R4 & R5 & R6).
  eapply am_take_fq; [exact ROOM| exact INV'| exact (amf_trans _ _ _ AF AF')| exact LF| exact HC|].
  split; [exact (QM_carve_rest X s p 101 Q HK ltac:(lia))|]. split; [rewrite (ncarved_ext s _ R2); exact NC|].
  split; [rewrite (group_bytes_ext s _ R1); exact GB|]. intros m Hm. rewrite <- (GEO m Hm). unfold MR, get_meta_rec. rewrite R2. reflexivity.
Qed.

Lemma am_finish_fq st L LS : ncarved st0 + 1 <= NCAP P -> INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L ->
  0 < c_avail_meta_area_count (s_ctx st) -> c_init_done (s_ctx st) = 1 -> QT X st 0 -> c_avail_meta_count (s_ctx st) = 0 ->
  fqtree B L (am_finish st true k bail) Post.
Proof.
  intros ROOM INV AF LF HC HI QT0 HK. pose proof QT0 as (Q & NC & GB & GEO).
  destruct (ir_cursor _ _ _ (proj1 INV)) as (C1 & C2 & C3).
  destruct (c_avail_meta_areas (ctx st)) as [[rid off]|] eqn:EC; [| exfalso; exact (C2 HC EC)].
  destruct (C3 _ _ EC) as (r & Hr & K & P1 & P2 & P3 & P4).
  unfold am_finish. rewrite EC. cbn [snd]. rewrite (proj2 (Z.eqb_eq _ _) P2). cbn [negb].
  apply fqtree_vis; [reflexivity| reflexivity| exact (ma_event_pre X st L BL LS rid off INV EC HC)| exact I| | |].
  - intros z Hz. unfold event_post. pose proof (bound_of st L LS 0 0 INV QT0 ltac:(unfold PGSZ; lia)) as B0.
    destruct ((z =? 0) || (z =? TWO64 - ENOSYS)); [rewrite gm_bump, BB_set_metas|]; lia.
  - intros a Ha. cbn in Ha. rewrite Ha. cbn [negb].
    change (if (a =? 0) || (a =? TWO64 - ENOSYS) then am_carve st (rid, off) k bail else k st None)
      with (if (a =? 0) || (a =? TWO64 - ENOSYS) then am_carve st (rid, off) k bail else k st None).
    cbn [event_post]. destruct ((a =? 0) || (a =? TWO64 - ENOSYS)).
    + rewrite am_carve_eq.
      destruct (INVL_meta_adv X st L BL LS rid off INV EC HC) as (INV' & F1 & F2 & F3 & F4 & F5 & F6 & AF').
      eapply am_carve_fq; [exact ROOM| exact INV'| exact F1| exact F2| exact F3| exact F4| exact F5| rewrite F6; exact HI| exact (amf_trans _ _ _ AF AF')| | |].
      * destruct LF; constructor; assumption.
      * split; [| split; [exact NC| split; [exact GB| exact GEO]]].
        replace 101 with (0 + 101) by reflexivity. apply (QM_adv X st L rid off r 0 (proj1 INV) EC Hr K P2 Q).
      * exact HK.
    + eapply exit_none; [exact INV| exact AF| exact LF| exact QT0].
  - intros a Ha. cbn in Ha. rewrite Ha. exact I.
Qed.

Lemma am_after_brk_fq st L LS : ncarved st0 + 1 <= NCAP P -> INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L ->
  ld_metas L = ld_metas L0 ->
  c_init_done (s_ctx st) = 1 -> QT X st 0 -> c_avail_meta_count (s_ctx st) = 0 ->
  fqtree B L (am_after_brk st true k bail) Post.
Proof.
  intros ROOM INV AF LF EM HI QT0 HK. pose proof QT0 as (Q & NC & GB & GEO). unfold am_after_brk.
  destruct (Z.eqb_spec (c_avail_meta_area_count (ctx st)) 0) as [HC|HC].
  -
    assert (HQB : QB L (EMmap 0 (Z.shiftl 2 (c_meta_alloc_shift (ctx st)) * PGSZ) PROT_NONE (MAP_PRIVATE + MAP_ANON)) B).
    { intros _. split.
      - rewrite (mmap_len_of_aligned (Z.shiftl 2 (c_meta_alloc_shift (ctx st)) * PGSZ)) by
          (first [unfold PGSZ; rewrite Z.shiftl_mul_pow2 by (pose proof (proj1 (ir_shift _ _ _ (proj1 INV))); unfold ctx; lia); lia
                | unfold PGSZ; apply Z_mod_mult]).
        pose proof (proj1 (ir_shift _ _ _ (proj1 INV))) as SH0. unfold ctx.
        rewrite Z.shiftl_mul_pow2 by lia.
        pose proof (aq_pq _ _ _ HAQ0) as [PQ1 _]. pose proof (aq_carved _ _ _ HAQ0) as AC.
        assert (SH : c_meta_alloc_shift (s_ctx st) <= 16).
        { destruct (Z.lt_ge_cases (c_meta_alloc_shift (s_ctx st)) 1) as [S0|S1]; [lia|].
          pose proof (qm_shift _ _ _ (proj2 (SINV_split X st BL) (conj (SG_of st AF GEO) Q)) S1) as QS. rewrite NC in QS.
          destruct (Z.le_gt_cases (c_meta_alloc_shift (s_ctx st)) 16) as [|GT]; [assumption|]. exfalso.
          assert (2 ^ 17 <= 2 ^ c_meta_alloc_shift (s_ctx st)) by (apply Z.pow_le_mono_r; lia). lia. }
        unfold RMAX, PGSZ. assert (2 ^ c_meta_alloc_shift (s_ctx st) <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia). lia.
      - rewrite (lf_groups _ _ LF), EM. unfold NMAX. unfold zlen in HCNT0. lia. }
    apply fqtree_vis; [reflexivity| reflexivity| exact (nm_event_pre X st L BL LS INV)| exact HQB| | |].
    +
      intros z Hz. unfold event_post. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_NONE =? PROT_NONE) with true. cbn iota.
      destruct (am_bytes X st L BL LS 0 INV Q) as (A1 & A2 & A3 & A4).
      destruct (nm_n X st L BL LS INV) as [En N2].
      pose proof (div101_mono (ncarved st0) (NCAP P) ltac:(pose proof (ncarved_nonneg st0); pose proof (aq_carved _ _ _ HAQ0); lia)) as DM.
      assert (LEN : mmap_len (Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)) * PGSZ) = Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)) * PGSZ).
      { apply mmap_len_of_aligned; [unfold PGSZ; lia| unfold PGSZ; apply Z_mod_mult]. }
      assert (MAIN : gm L + BB L + Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)) * PGSZ <= B).
      { rewrite En in *. rewrite Z.pow_add_r in * by (try lia; pose proof (proj1 (ir_shift _ _ _ (proj1 INV))); lia). change (2 ^ 1) with 2 in *.
        rewrite NC, GB in *.
        destruct (Z.ltb_spec (c_meta_alloc_shift (s_ctx st)) 1) as [S0|S1].
        - assert (E0 : c_meta_alloc_shift (s_ctx st) = 0) by (pose proof (proj1 (ir_shift _ _ _ (proj1 INV))); lia). rewrite E0 in *. cbn in *. unfold PGSZ in *. lia.
        - pose proof (exhausted_shift X st L 0 (proj1 INV) Q (ltac:(unfold ctx in HC; exact HC)) HK ltac:(lia) S1) as EX. rewrite NC in EX.
          set (t := 2 ^ c_meta_alloc_shift (s_ctx st)) in *.
          assert (TQ : t - 1 <= ncarved st0 / 101) by (apply Z.div_le_lower_bound; lia).
          unfold PGSZ in *. lia. }
      pose proof (proj2 (nm_n X st L BL LS INV)) as N2'.
      destruct (is_err z); [unfold PGSZ in *; lia|]. rewrite gm_add_meta, BB_set_metas. unfold ctx. rewrite LEN. lia.
    + intros a Ha. unfold answer_ok in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [andb] in Ha.
      rewrite (mmap_answer_ok_eq X st L (proj1 INV)) in Ha. unfold ctx. rewrite Ha. cbn [negb].
      unfold event_post. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_NONE =? PROT_NONE) with true. cbn [andb].
      destruct (is_err a) eqn:NE.
      * eapply exit_none; [exact INV| exact AF| exact LF| exact QT0].
      * destruct (INVL_new_meta X st L BL LS a INV HC Ha NE) as (INV' & HC' & HI' & AF').
        destruct (QM_new_meta X st L BL LS a 0 INV HC HK Q ltac:(lia)) as (Q2 & NC2 & AP2 & GB2 & MB2 & BP2 & MR2 & SH2 & EX2).
        eapply am_finish_fq; [exact ROOM| exact INV'| exact (amf_trans _ _ _ AF AF')| destruct LF; constructor; assumption| exact HC'| rewrite HI'; exact HI| | reflexivity || exact HK].
        split; [exact Q2|]. split; [rewrite NC2; exact NC|]. split; [rewrite GB2; exact GB|]. intros m Hm. rewrite MR2. exact (GEO m Hm).
    + intros a Ha. unfold answer_ok in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [andb] in Ha.
      rewrite (mmap_answer_ok_eq X st L (proj1 INV)) in Ha. unfold ctx. rewrite Ha. exact I.
  - eapply am_finish_fq; [exact ROOM| exact INV| exact AF| exact LF| pose proof (proj1 (ir_cursor _ _ _ (proj1 INV))); unfold ctx in HC; lia| exact HI| exact QT0| exact HK].
Qed.

Lemma QT_am_init Y st d : QT Y st d -> QT Y (am_init st) d.
Proof.
  intros (Q & NC & GB & GEO). unfold am_init. destruct (c_init_done (ctx st) =? 0); [| split; auto].
  split; [| split; [exact NC| split; [exact GB| exact GEO]]].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]; constructor; cbn -[apages ncarved]; auto.
  all: replace (apages (upd_ctx (fun c => set_init_done 1 (set_secret (s_secret st) c)) st)) with (apages st) by (apply apages_ext; reflexivity); exact Q2.
Qed.

Lemma QT_brk_dead Y st d : QT Y st d -> QT Y (upd_ctx (set_brk BrkDead) st) d.
Proof.
  intros (Q & NC & GB & GEO). split; [| split; [exact NC| split; [exact GB| exact GEO]]].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]; constructor; cbn -[apages ncarved]; auto.
  all: replace (apages (upd_ctx (set_brk BrkDead) st)) with (apages st) by (apply apages_ext; reflexivity); exact Q2.
Qed.

Theorem alloc_meta_fq st L LS : INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L -> QT X st 0 ->
  c_free_meta_head (s_ctx st) = c_free_meta_head (s_ctx st0) ->
  ld_metas L = ld_metas L0 ->
  fqtree B L (alloc_meta st k bail) Post.
Proof.
  intros INV1 AF0 LF QT1 EFH0 EM.
  assert (EFH1 : c_free_meta_head (s_ctx (am_init st)) = c_free_meta_head (s_ctx st0)) by (unfold am_init; destruct (c_init_done (ctx st) =? 0); exact EFH0).
  destruct (INVL_am_init X st L BL LS INV1) as (INV & HI & AFi).
  pose proof (amf_trans _ _ _ AF0 AFi) as AF. pose proof (QT_am_init X st 0 QT1) as QT0. clear AF0 AFi INV1 QT1.
  unfold alloc_meta. fold (am_init st). set (s := am_init st) in *. clearbody s.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH). pose proof QT0 as (Q & NC & GB & GEO).
  destruct (c_free_meta_head (ctx s)) as [m|] eqn:EFH.
  { pose proof (il_head _ _ IL LFree) as HH. cbn in HH. unfold ctx in EFH. rewrite EFH in HH.
    destruct (LS LFree) as [|m' rest] eqn:ELS; [discriminate|]. cbn in HH. inversion HH. subst m'.
    pose proof (INVL_dequeue X (xidle X (m :: x_idle X)) s L BL LS m LFree [] rest INV ltac:(rewrite ELS; reflexivity) ltac:(right; split; reflexivity)) as INV2.
    destruct (dequeue_frame LFree m s) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & FC).
    destruct (am_reuse_q X s L BL LS m rest 0 INV ELS Q) as (Q2 & NC2 & RG2 & AP2 & DD).
    assert (AF2 : AM_frame st0 (dequeue LFree m s)).
    { eapply amf_trans; [exact AF|]. destruct FC. constructor; auto; try congruence.
      all: try (intros sc; change (active (dequeue LFree m s) sc) with (get_head (dequeue LFree m s) (LActive sc)); rewrite dequeue_head;
                destruct (decide (LActive sc = LFree)); [discriminate| reflexivity]).
      all: try (intros sc; unfold usage, ctx; rewrite cb_usage; reflexivity).
      all: try (intros rid r H _; rewrite F1; exact H).
      all: rewrite ?F3; lia. }
    assert (GEO2 : forall x, (exists b, hosts st0 b x) -> geom (MR (dequeue LFree m s) x) = geom (MR st0 x)).
    { intros x Hx. rewrite <- (GEO x Hx). apply geom_data. apply DD. }
    eapply KS; [exact INV2| | exact AF2| exact LF| | | | | exact GEO2].
    - intros Hin. apply (proj2 (im_idle _ _ _ IM m Hin)). exists LFree. rewrite ELS. left. reflexivity.
    - apply SINV_split. split; [exact (SG_of _ AF2 GEO2)| exact Q2].
    - apply (AQ_frame st0 _ BL P (amf_groups _ _ AF2) GEO2); [rewrite NC2, NC; exact (aq_carved _ _ _ HAQ0)| exact HAQ0].
    - rewrite NC2, NC. lia.
    - intros c. exact (gcnt_frame st0 _ c (amf_groups _ _ AF2) GEO2). }
  assert (ROOM : ncarved st0 + 1 <= NCAP P) by (apply ROOM0; rewrite <- EFH1; unfold ctx in EFH; exact EFH).
  destruct (Z.eqb_spec (c_avail_meta_count (ctx s)) 0) as [HAC|HAC]; cbn [negb].
  2:{ eapply am_take_fq; [exact ROOM| exact INV| exact AF| exact LF| pose proof (proj1 (ia_avail _ IA)); unfold ctx in HAC; lia| exact QT0]. }
  destruct (Z.eqb_spec (c_avail_meta_area_count (ctx s)) 0) as [HC|HC]; cbn [andb].
  2:{ eapply am_after_brk_fq; [exact ROOM| exact INV| exact AF| exact LF| exact EM| exact HI| exact QT0| unfold ctx in HAC; exact HAC]. }
  pose proof (ir_brk _ _ _ IR) as IBK. unfold ctx. destruct (c_brk (s_ctx s)) as [| |rid off] eqn:EBRK; cbn [negb].
  -
    destruct IBK as [BP NB].
    assert (BR0 : ld_brkreg L = None).
    { destruct (ld_brkreg L) as [[b l]|] eqn:E; [| reflexivity]. exfalso.
      destruct (proj1 (ir_brkreg _ _ _ IR b l) E) as (q & rq & Hq & Kq & _). exact (NB q rq Hq Kq). }
    assert (BB0 : BB L = 0) by (unfold BB; rewrite BP, BR0; reflexivity).
    pose proof (bound_of s L LS 0 (2 * PGSZ) INV QT0 ltac:(unfold PGSZ; lia)) as BND. rewrite BB0 in BND. unfold PGSZ in BND.
    apply fqtree_vis; [reflexivity| reflexivity| left; auto| exact I| | |].
    { intros cur Hc. cbn [event_post Z.eqb]. rewrite gm_set_brkph. unfold BB. cbn. rewrite BR0. lia. }
    2:{ intros cur Hc. cbn in Hc. rewrite Hc. exact I. }
    intros cur Hc. cbn in Hc. rewrite Hc. cbn [negb]. cbn [event_post Z.eqb].
    set (L1 := KInv.set_brkph (BPQueried cur) L).
    set (base := round_up_pg cur). set (new := base + 2 * PGSZ).
    assert (NZ : (new =? 0) = false).
    { apply Z.eqb_neq. unfold new, base. pose proof (round_up_ge cur). unfold brk0_answer_ok in Hc.
      apply Bool.andb_true_iff in Hc as [Hc _]. apply Bool.andb_true_iff in Hc as [Hc _]. apply Z.ltb_lt in Hc. unfold PGSZ. lia. }
    apply fqtree_vis; [reflexivity| reflexivity| right; left; exists cur; split; reflexivity| exact I| | |].
    { intros z Hz. unfold event_post. rewrite NZ. unfold L1. cbn [KInv.ld_brk KInv.set_brkph].
      destruct (z =? new); unfold BB; cbn; rewrite ?BR0; unfold gm in BND |- *; cbn in BND |- *; unfold PGSZ in *; lia. }
    + intros r Hr. unfold answer_ok in Hr. rewrite NZ in Hr. unfold L1 in Hr. cbn [KInv.ld_brk KInv.set_brkph] in Hr.
      apply Bool.andb_true_iff in Hr as [Hb Hp]. rewrite Hb. cbn [negb].
      unfold event_post. rewrite NZ. unfold L1. cbn [KInv.ld_brk KInv.set_brkph].
      destruct (Z.eqb_spec r new) as [->|NE]; cbn [negb].
      * cbn [negb orb] in Hp.
        rewrite (lbrk_pages_ok_ext (KInv.set_brkph (BPQueried cur) L) L) in Hp by reflexivity.
        rewrite (brk_pages_ok_eq X s L IR) in Hp. fold base in Hp. rewrite Hp. cbn [negb].
        apply fqtree_vis; [reflexivity| reflexivity| right; exists cur; cbn; repeat split; reflexivity| intros HF; cbv in HF; discriminate| | |].
        { intros z Hz. unfold event_post. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false. cbn [andb].
          unfold BB, gm in BND |- *. cbn in BND |- *. unfold PGSZ in *. lia. }
        -- intros rg Hg. unfold answer_ok in Hg. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false in Hg. cbn [andb] in Hg.
           fold base in Hg. rewrite Hg. cbn [negb]. unfold event_post. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false. cbn [andb].
           set (st1 := new_region RKBrk base (2 * PGSZ) s). destruct st1 as [s1 rid] eqn:ES1.
           assert (Erid : rid = s_next_rid s) by (unfold st1, new_region in ES1; inversion ES1; reflexivity).
           assert (Es1 : s1 = fst (new_region RKBrk base (2 * PGSZ) s)) by (unfold st1 in ES1; rewrite <- ES1 || idtac; unfold new_region in *; inversion ES1; reflexivity).
           subst rid s1.
           unfold am_after_brk, ctx. cbn [c_avail_meta_area_count s_ctx upd_ctx set_avail_meta_area_count set_avail_meta_areas set_brk Z.eqb].
           unfold am_finish, ctx. cbn [c_avail_meta_areas s_ctx upd_ctx set_avail_meta_area_count set_avail_meta_areas set_brk snd].
           change (PGSZ mod PGSZ =? 0) with true. cbn [negb].
           rewrite am_carve_eq.
           destruct (INVL_brk_first X s L BL LS cur INV EBRK HC ltac:(exact Hp) (KInv.set_brkph (BPGuard cur) (KInv.set_brkph (BPQueried cur) L)) ltac:(repeat split; reflexivity))
             as (INV' & G1 & G2 & G3 & G4 & G5 & G6 & AF').
           destruct (QM_brk_first X s L BL LS cur 0 INV EBRK HC HAC Q ltac:(lia)) as (Q3 & NC3 & AP3 & GB3 & MB3 & BP3 & MR3 & CK3 & _).
           eapply am_carve_fq; [exact ROOM| exact INV'| exact G1| exact G2| exact G3| exact G4| exact G5| rewrite G6; exact HI| exact (amf_trans _ _ _ AF AF')| | | exact CK3].
           ++ destruct LF; constructor; assumption.
           ++ split; [exact Q3|]. split; [rewrite NC3; exact NC|]. split; [rewrite GB3; exact GB|]. intros x Hx. rewrite MR3. exact (GEO x Hx).
        -- intros rg Hg. unfold answer_ok in Hg. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false in Hg. cbn [andb] in Hg.
           fold base in Hg. rewrite Hg. exact I.
      * destruct (INVL_brk_dead X s L (KInv.set_brkph BPDead (KInv.set_brkph (BPQueried cur) L)) BL LS INV eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [INV' AF'].
        eapply am_after_brk_fq; [exact ROOM| exact INV'| exact (amf_trans _ _ _ AF AF')| destruct LF; constructor; assumption| exact EM| cbn; exact HI| apply QT_brk_dead; exact QT0| cbn; exact HAC].
    + intros r Hr. unfold answer_ok in Hr. rewrite NZ in Hr. unfold L1 in Hr. cbn [KInv.ld_brk KInv.set_brkph] in Hr.
      apply Bool.andb_false_iff in Hr. destruct Hr as [Hb|Hp].
      * rewrite Hb. exact I.
      * destruct (brk_answer_ok cur new r); [| exact I]. cbn [negb].
        apply Bool.orb_false_iff in Hp as [Hn Hp]. apply Bool.negb_false_iff in Hn. rewrite Hn. cbn [negb].
        rewrite (lbrk_pages_ok_ext (KInv.set_brkph (BPQueried cur) L) L) in Hp by reflexivity.
        rewrite (brk_pages_ok_eq X s L IR) in Hp. fold base in Hp. rewrite Hp. exact I.
  - eapply am_after_brk_fq; [exact ROOM| exact INV| exact AF| exact LF| exact EM| exact HI| exact QT0| exact HAC].
  -
    destruct IBK as [BP (r & Hr & K & Elen)].
    pose proof (bg_event_pre X s L BL LS rid off INV EBRK) as PRE.
    set (old := conc s (rid, off)) in *. set (new := old + PGSZ) in *.
    assert (NZ : (new =? 0) = false).
    { apply Z.eqb_neq. unfold new, old, conc, get_region. rewrite Hr. cbn [fst snd]. pose proof (ir_shape _ _ _ IR _ _ Hr) as (S1 & _ & S3 & _). unfold PGSZ. lia. }
    assert (BR : ld_brkreg L = Some (r_base r, off)).
    { apply (proj2 (ir_brkreg _ _ _ IR (r_base r) off)). exists rid, r. auto. }
    assert (Eold : old = r_base r + off) by (unfold old, conc, get_region; rewrite Hr; cbn [fst snd]; reflexivity).
    pose proof (bound_of s L LS 0 PGSZ INV QT0 ltac:(unfold PGSZ; lia)) as BND.
    apply fqtree_vis; [reflexivity| reflexivity| exact PRE| exact I| | |].
    { intros z Hz. unfold event_post. rewrite NZ, BP, BR.
      assert (BBL : BB L = off) by (unfold BB; rewrite BP, BR; reflexivity). rewrite BBL in BND.
      destruct (z =? new).
      - rewrite gm_set_brkreg. unfold BB. cbn [ld_brk ld_brkreg set_brkreg]. rewrite BP. unfold PGSZ in *. lia.
      - rewrite gm_set_brkph. unfold BB. cbn [ld_brk ld_brkreg set_brkph]. rewrite BR. unfold PGSZ in *. lia. }
    + intros z Hz. unfold answer_ok in Hz. rewrite NZ, BP, BR in Hz. rewrite <- Eold in Hz.
      apply Bool.andb_true_iff in Hz as [Hb Hp]. rewrite Hb. cbn [negb].
      unfold event_post. rewrite NZ, BP, BR.
      destruct (Z.eqb_spec z new) as [->|NE]; cbn [negb].
      * cbn [negb orb] in Hp. rewrite (brk_pages_ok_eq X s L IR) in Hp. rewrite Hp. cbn [negb].
        unfold am_after_brk, ctx. cbn [c_avail_meta_area_count s_ctx upd_ctx set_avail_meta_area_count set_avail_meta_areas set_brk Z.eqb].
        unfold am_finish, ctx. cbn [c_avail_meta_areas s_ctx upd_ctx set_avail_meta_area_count set_avail_meta_areas set_brk snd].
        destruct (bg_region X s L BL LS rid off INV EBRK) as (r' & _ & _ & _ & _ & _ & _ & _ & OM & _).
        rewrite (proj2 (Z.eqb_eq _ _) OM). cbn [negb].
        rewrite am_carve_eq.
        destruct (INVL_brk_grow X s L BL LS rid off INV EBRK HC ltac:(exact Hp)) as (INV' & G1 & G2 & G3 & G4 & G5 & G6 & AF').
        replace (conc s (rid, off) - off) with (r_base r) in INV' by (unfold conc, get_region; rewrite Hr; cbn [fst snd]; lia).
        destruct (QM_brk_grow X s L BL LS rid off 0 INV EBRK HC HAC Q ltac:(lia)) as (Q3 & NC3 & AP3 & GB3 & MB3 & BP3 & MR3 & CK3 & _).
        eapply am_carve_fq; [exact ROOM| exact INV'| exact G1| exact G2| exact G3| exact G4| exact G5| rewrite G6; exact HI| exact (amf_trans _ _ _ AF AF')| | | exact CK3].
        -- destruct LF; constructor; assumption.
        -- split; [exact Q3|]. split; [rewrite NC3; exact NC|]. split; [rewrite GB3; exact GB|]. intros x Hx. rewrite MR3. exact (GEO x Hx).
      * destruct (INVL_brk_dead X s L (KInv.set_brkph BPDead L) BL LS INV eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [INV' AF'].
        eapply am_after_brk_fq; [exact ROOM| exact INV'| exact (amf_trans _ _ _ AF AF')| destruct LF; constructor; assumption| exact EM| cbn; exact HI| apply QT_brk_dead; exact QT0| cbn; exact HAC].
    + intros z Hz. unfold answer_ok in Hz. rewrite NZ, BP, BR in Hz. rewrite <- Eold in Hz.
      apply Bool.andb_false_iff in Hz. destruct Hz as [Hb|Hp].
      * rewrite Hb. exact I.
      * destruct (brk_answer_ok old new z); [| exact I]. cbn [negb].
        apply Bool.orb_false_iff in Hp as [Hn Hp]. apply Bool.negb_false_iff in Hn. rewrite Hn. cbn [negb].
        rewrite (brk_pages_ok_eq X s L IR) in Hp. rewrite Hp. exact I.
Qed.
End AMQ.
End LB_WAMeta.

Module LB_WSlot.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc MallocCtrl KInv KStepAnd2More.KStep RSimAnd8More.KLink KEv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocAnd3More.MI_Arith.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.
Import MI_WFree2And2More.MI_Ext2 MI_KitAnd2More.MI_Shadow.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres1.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres2.
Import MI_WFree2And2More.MI_Pres3 MI_Pres4 MI_WFree2And2More.MI_WFree2.

Import MallocngStepsAndInvariant_AllocMeta_facts.MI_Ledger
  MallocngStepsAndInvariant_AllocMeta_general.MI_Ledger
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_Ledger.
Import MallocngStepsAndInvariant_AllocMeta_facts.MI_WAMeta
  MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WAMeta.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WAMeta2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WTry.
Import MallocngStepsAndInvariant_AllocMeta_general.MI_WTry2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WTry2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WGroup.
Import MI_Cnt_general.MI_Cnt.
Import MI_CntAnd2More.MI_Cnt.
Import MallocngStepsAndInvariant_AllocMeta_general.MI_TF2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_TF2.
Import MallocngStepsAndInvariant_AllocMeta_general.MI_WCreate2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WCreate2.
Import MallocngStepsAndInvariant_AllocMeta_facts.MI_WSlot
  MallocngStepsAndInvariant_AllocMeta_general.MI_WSlot
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WSlot.
Import MallocngStepsAndInvariant_AllocMeta_general.MI_WSlot2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WSlot2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WSlot3.
Import MI_CntAnd2More.LB_Tables_data.LB_Tables.
Import CRSimAnd7More.LB_Inv_data.LB_Inv.
Import LB_QM_data.LB_QM.
Import LB_WFree_general.LB_AG.
Import MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  LB_KernelAndEKPlace.LB_Kernel LB_WNtfAnd7More.LB_KCount LB_WNtfAnd7More.LB_Embed LB_Bound LB_Count
  LB_WNtfAnd7More.LB_WNtf LB_WNtfAnd7More.LB_XferF LB_WNtfAnd7More.LB_Tree LB_WNtfAnd7More.LB_QM LB_WAMeta
  LB_WTryAndLB_WSlot_facts.LB_WTry LB_WNtfAnd7More.LB_Cnt LB_WFreeAndLB_AG.LB_AG LB_WFreeAndLB_AG.LB_WFree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Definition QPOST (P : Z -> Z) (idle : list aptr) (BL : list blk) (st : mstate) : Prop :=
  SG st BL /\ QM (X_as idle) st 0 /\ AQ st BL P.

Lemma QPOST_SINV P idle BL st X : x_idle X = idle -> QPOST P idle BL st -> SINV X st BL /\ AQ st BL P.
Proof. intros E (S & Q & A). split; [| exact A]. apply SINV_split. split; [exact S|]. apply (QM_X (X_as idle)); [rewrite E; reflexivity| exact Q]. Qed.

Lemma SINV_QPOST P idle BL st X : x_idle X = idle -> SINV X st BL -> AQ st BL P -> QPOST P idle BL st.
Proof. intros E S A. apply SINV_split in S as [S Q]. split; [exact S|]. split; [| exact A]. apply (QM_X X); [cbn; symmetry; exact E| exact Q]. Qed.

Import LB_WSlot_general.LB_WSlot.
Lemma QPOST_qsame P idle BL st st1 X L LS : INVL X st L BL LS -> qsame st st1 -> QPOST P idle BL st -> QPOST P idle BL st1.
Proof.
  intros INV [EG ES EM ER EC EA EH] (S & Q & A).
  assert (MRx : forall x, MR st1 x = MR st x) by (intros x; unfold MR, get_meta_rec; rewrite EM; reflexivity).
  assert (GEO : forall x, (exists b, hosts st b x) -> geom (MR st1 x) = geom (MR st x)) by (intros x _; rewrite MRx; reflexivity).
  split; [| split].
  - apply (SG_frame st st1 BL EG ES GEO); [| exact S]. intros s x i Hs. exact (proj1 (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV)))))) _ _ _ Hs)).
  - destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; rewrite ?EM, ?ER, ?EC, ?EH, ?(ncarved_ext st st1 EM), ?(apages_ext st st1 ER EA); auto.
  - apply (AQ_frame st st1 BL P EG GEO); [rewrite (ncarved_ext st st1 EM); exact (aq_carved _ _ _ A)| exact A].
Qed.

Lemma qsame_step_seq st : qsame st (step_seq st).
Proof. unfold step_seq. destruct (c_seq (ctx st) =? 255); constructor; reflexivity. Qed.
Lemma qsame_account_bounce sc st : qsame st (account_bounce sc st).
Proof. unfold account_bounce. destruct (sc_in_seq_range sc); [destruct (negb _ && _); [destruct (_ <? 100)|]|]; constructor; reflexivity. Qed.

Import LB_WTryAndLB_WSlot_facts.LB_WSlot_facts.LB_WSlot.
Lemma BLF_geo X st st1 L BL LS : INVL X st L BL LS -> s_slots st1 = s_slots st ->
  (forall m, (exists b, hosts st b m) -> geom (MR st1 m) = geom (MR st m)) -> BLF st st1 BL.
Proof. intros INV ES GEO k _. exact (scl_geo X st st1 L BL LS INV ES GEO (bslot k)). Qed.
Lemma BLF_ffr X2 st1 st2 L2 BL LS2 : INVL X2 st2 L2 BL LS2 -> FFR st1 st2 -> BLF st1 st2 BL.
Proof. intros INV F k Hk. exact (x_slotcls X2 st1 st2 L2 BL LS2 INV F k Hk). Qed.
Lemma BLF_old X st0 st1 L BL LS : INVL X st0 L BL LS -> (forall s, s_slots st0 !! s <> None -> slotcls st1 s = slotcls st0 s) -> BLF st0 st1 BL.
Proof.
  intros INV H k Hk. apply H. destruct (is_blocks _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV)))))) k Hk) as (x & i & Hs & _). rewrite Hs. discriminate.
Qed.
Lemma BLF_MIS st0 st1 BL c : BLF st0 st1 BL -> MIS st1 BL c = MIS st0 BL c.
Proof. intros H. unfold MIS. apply zcount_ext. intros k Hk. rewrite (H k Hk). reflexivity. Qed.

Lemma free_idle_q idle m st L BL LS P : INVL (X_as (m :: idle)) st L BL LS -> ~ In m idle ->
  QPOST P (m :: idle) BL st -> QPOST P idle BL (fm_st st m).
Proof.
  intros INV NIm (S & Q & A).
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof (fi_metas idle m st L BL LS INV) as Hm.
  assert (PUT : put_meta m meta0 st = st) by (apply (fi_put idle m st L BL LS INV)).
  unfold fm_st. rewrite PUT.
  destruct (queue_frame LFree m st) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & FC).
  pose proof (queue_data LFree m st) as DD.
  assert (GEO : forall x, (exists b, hosts st b x) -> geom (MR (queue_st LFree m st) x) = geom (MR st x)) by (intros x _; apply geom_data; apply DD).
  assert (DOM : forall x, s_metas (queue_st LFree m st) !! x <> None <-> s_metas st !! x <> None).
  { intros x. split; [| apply queue_keys_mono]. intros Hx. destruct (queue_keys LFree m st x Hx) as [H'|[->|[Hh|(a & Hh & Hpv)]]]; [exact H'| rewrite Hm; discriminate| |].
    - apply (listed_present _ _ _ _ _ INV x LFree). exact (head_listed _ _ _ _ _ INV LFree x Hh).
    - apply (listed_present _ _ _ _ _ INV x LFree). exact (prev_listed _ _ _ _ _ INV LFree a x (head_listed _ _ _ _ _ INV LFree a Hh) Hpv). }
  pose proof (ncarved_dom st (queue_st LFree m st) DOM) as NC.
  split; [| split].
  - apply (SG_frame st _ BL F5 F6 GEO); [| exact S]. intros s x i Hs. exact (proj1 (is_valid _ _ _ IS _ _ _ Hs)).
  - destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. destruct FC. constructor; rewrite ?F1, ?NC; auto.
    + intros x mr Hx Z0.
      assert (Px : s_metas st !! x <> None) by (apply DOM; rewrite Hx; discriminate).
      destruct (s_metas st !! x) as [mr0|] eqn:E0; [| congruence].
      pose proof (DD x) as Dx. rewrite (MR_of_lookup _ _ _ Hx), (MR_of_lookup _ _ _ E0) in Dx. apply data_of_eq in Dx as (Em & _).
      pose proof (queue_next LFree m st x) as QN. rewrite (MR_of_lookup _ _ _ Hx) in QN.
      destruct (aptr_eq_dec x m) as [->|NE].
      * left. rewrite QN. cbn [get_head]. destruct (c_free_meta_head (ctx st)) as [a|] eqn:HH.
        -- destruct (aptr_eqb_spec m a) as [->|NEa].
           { exfalso. apply (proj2 (im_idle _ _ _ IM a ltac:(left; reflexivity))). exists LFree. exact (head_listed _ _ _ _ _ INV LFree a HH). }
           destruct (optr_eqb _ _); [discriminate|]. rewrite aptr_eqb_refl. discriminate.
        -- rewrite aptr_eqb_refl. discriminate.
      * destruct (Q1 x mr0 E0 ltac:(congruence)) as [N0|I0].
        -- left. rewrite QN. cbn [get_head]. destruct (c_free_meta_head (ctx st)) as [a|].
           ++ destruct (aptr_eqb_spec x a) as [->|NEa].
              ** destruct (optr_eqb _ _); [discriminate|]. destruct (aptr_eqb_spec a m); [congruence|]. rewrite (MR_of_lookup _ _ _ E0). exact N0.
              ** destruct (optr_eqb _ _); [discriminate|]. destruct (aptr_eqb_spec x m); [congruence|]. rewrite (MR_of_lookup _ _ _ E0). exact N0.
           ++ destruct (aptr_eqb_spec x m); [congruence|]. rewrite (MR_of_lookup _ _ _ E0). exact N0.
        -- destruct I0 as [->|I1]; [congruence| right; exact I1].
    + rewrite (apages_ext st (queue_st LFree m st) F1 cb_amas), cb_amc. exact Q2.
    + rewrite cb_shift. exact Q4.
    + rewrite cb_shift. exact Q6.
  - apply (AQ_frame st _ BL P F5 GEO); [rewrite NC; exact (aq_carved _ _ _ A)| exact A].
Qed.

Lemma BLF_free_idle idle m st L BL LS : INVL (X_as (m :: idle)) st L BL LS -> BLF st (fm_st st m) BL.
Proof.
  intros INV. apply (BLF_geo _ st _ L BL LS INV).
  - unfold fm_st. rewrite (fi_put idle m st L BL LS INV). destruct (queue_frame LFree m st) as (_ & _ & _ & _ & _ & F6 & _). exact F6.
  - intros x _. apply geom_data. unfold fm_st. rewrite (fi_put idle m st L BL LS INV). apply queue_data.
Qed.


Lemma state_bytes_B X st L BL LS P B : INVL X st L BL LS -> x_pend X = None -> x_orph X = None ->
  SINV X st BL -> AQ st BL P -> PHI P + R63 BL <= B + 3 * PGSZ -> gm L + BB L <= B.
Proof.
  intros INV HP HO SI HAQ HB. pose proof (ledger_bound X st L BL LS INV) as L1. pose proof (regions_bound X st L BL LS P INV SI HAQ HP) as R1.
  unfold ORPH in R1. rewrite HO in R1. unfold PGSZ in *. lia.
Qed.

Lemma group_bytes_B X st L BL LS P B : INVL X st L BL LS -> x_pend X = None -> x_orph X = None ->
  SINV X st BL -> AQ st BL P -> PHI P + R63 BL <= B + 3 * PGSZ -> group_bytes st + PGSZ * (5 * NCAP P / 101 + 8) <= B.
Proof.
  intros INV HP HO SI HAQ HB. pose proof (group_bytes_bound X st L BL LS P INV SI HAQ HP) as R1.
  unfold ORPH in R1. rewrite HO in R1. unfold PGSZ in *. lia.
Qed.

Definition AGK (T : Type) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop) (idle : list aptr) (sc req : Z) (st0 : mstate) (L0 : mled) (BL : list blk)
  (k : mstate -> optr -> M T) : Prop :=
  forall st2 go L2 LS2, AG_POST idle sc req st0 L0 BL st2 go L2 LS2 -> QPOST P idle BL st2 ->
  (forall c, 0 <= c < sc -> gcnt st2 c <= gcnt st0 c) -> BLF st0 st2 BL -> fqtree B L2 (k st2 go) Post.

Lemma QPOST_new_group_region P idle BL st X L LS a len :
  INVL X st L BL LS -> QPOST P idle BL st -> QPOST P idle BL (fst (new_region RKGroup a len st)).
Proof.
  intros INV (S & Q & A). pose proof (nm_fresh _ _ _ _ _ INV) as FR.
  set (st2 := fst (new_region RKGroup a len st)).
  assert (MRx : forall x, MR st2 x = MR st x) by (intros; reflexivity).
  assert (GEO : forall x, (exists b, hosts st b x) -> geom (MR st2 x) = geom (MR st x)) by (intros; reflexivity).
  assert (RG : s_regions st2 = <[s_next_rid st := mkRegion RKGroup a len]> (s_regions st)) by reflexivity.
  assert (AP : apages st2 = apages st).
  { rewrite !apages_msum, RG, (msum_insert _ _ _ _ FR). unfold apF at 1. cbn [fst snd is_metakind_b r_kind]. rewrite Z.add_0_l.
    apply msum_ext. intros q rq Hq. unfold apF, frontier. cbn. reflexivity. }
  split; [| split].
  - apply (SG_frame st st2 BL eq_refl eq_refl GEO); [| exact S]. intros s x i Hs. exact (proj1 (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV)))))) _ _ _ Hs)).
  - destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; try exact Q1; rewrite ?RG, ?AP; change (ncarved st2) with (ncarved st); change (s_ctx st2) with (s_ctx st); auto.
    + intros q rq Hq K. destruct (N.eq_dec q (s_next_rid st)) as [->|NE]; [rewrite lookup_insert_eq in Hq; inversion Hq; subst; cbn in K; discriminate|].
      rewrite lookup_insert_ne in Hq by congruence. exact (Q3 q rq Hq K).
    + intros q rq Hq K. destruct (N.eq_dec q (s_next_rid st)) as [->|NE]; [rewrite lookup_insert_eq in Hq; inversion Hq; subst; cbn in K; discriminate|].
      rewrite lookup_insert_ne in Hq by congruence. exact (Q4 q rq Hq K).
    + intros q1 q2 r1 r2 H1 H2 K1 K2 NE.
      destruct (N.eq_dec q1 (s_next_rid st)) as [->|NE1]; [rewrite lookup_insert_eq in H1; inversion H1; subst; cbn in K1; discriminate|].
      destruct (N.eq_dec q2 (s_next_rid st)) as [->|NE2]; [rewrite lookup_insert_eq in H2; inversion H2; subst; cbn in K2; discriminate|].
      rewrite lookup_insert_ne in H1 by congruence. rewrite lookup_insert_ne in H2 by congruence. exact (Q5 _ _ _ _ H1 H2 K1 K2 NE).
  - apply (AQ_frame st st2 BL P eq_refl GEO); [change (ncarved st2) with (ncarved st); exact (aq_carved _ _ _ A)| exact A].
Qed.


Section MMAP_BRANCHQ.
Variables (T : Type) (idle : list aptr) (st0 st1 : mstate) (L0 L1 : mled) (BL : list blk) (LS1 : lhead -> list aptr) (P : Z -> Z) (B : Z).
Variables (m : aptr) (sc req cnt needed : Z) (k : mstate -> optr -> M T) (bail : M T) (Post : mled -> T -> Prop).
Hypothesis INV1 : INVL (X_as (m :: idle)) st1 L1 BL LS1.
Hypothesis NIm : ~ In m idle.
Hypothesis TF1 : TF0 st1.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis Hreq : 0 <= req.
Hypothesis Hfit : req + IB <= UNIT * size_class sc.
Hypothesis HA1 : forall sc', active st1 sc' = active st0 sc'.
Hypothesis HA0 : active st0 sc = None.
Hypothesis HL1 : ld_live L1 = ld_live L0.
Hypothesis HG1 : GP st0 st1.
Hypothesis GRP : grp_ok sc cnt needed = true.
Hypothesis RED : (cnt = 1 /\ needed = round_up_pg (req + IB + UNIT) /\ 28 <= sc) \/ (UNIT * size_class sc * cnt + UNIT <= needed).
Hypothesis QP1 : QPOST P (m :: idle) BL st1.
Hypothesis STD : cnt = cmax sc -> needed = std_len sc /\ std_nested sc = false.
Hypothesis NSTD : cnt <> cmax sc -> gcnt st1 sc < 128.
Hypothesis NUB : needed <= UNIT * size_class sc * cnt + 4111.
Hypothesis GLE1 : forall c, gcnt st1 c = gcnt st0 c.
Hypothesis BF1 : BLF st0 st1 BL.
Hypothesis HBP : PHI P + R63 BL <= B + 3 * PGSZ.
Hypothesis HK : AGK T P B Post idle sc req st0 L0 BL k.
Let st1' := step_seq (account_bounce sc st1).
Let MC := fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c.
Let AI := let ai := (4096 - UNIT) / (UNIT * size_class sc) - 1 in let ai := if cnt - 1 <? ai then cnt - 1 else ai in if ai <? 0 then 0 else ai.

Lemma QP1' : QPOST P (m :: idle) BL st1'.
Proof. apply (QPOST_qsame P (m :: idle) BL st1 st1' _ L1 LS1 INV1); [| exact QP1]. eapply qsame_trans; [apply qsame_account_bounce| apply qsame_step_seq]. Qed.

Lemma mmap_final a :
  let st1f := step_seq (account_bounce sc st1) in
  mmap_answer_ok (s_atop st1f) (live_ranges st1f) needed a = true -> is_err a = false ->
  let st2 := fst (new_region RKGroup a needed st1f) in let rid := s_next_rid st1f in
  let stf := agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI in
  let mr' := agG sc (rid, 0) cnt AI (m_set_maplen (Z.shiftr needed 12) meta0) in
  INVL (mkX idle [] None None (Some m)) stf (KInv.set_groups ((a, needed) :: ld_groups L1) L1) BL LS1
  /\ TF0 stf /\ MR stf m = mr' /\ s_groups stf !! (rid, 0) = Some (mkGhdr (Some m) AI)
  /\ (forall sc0, active stf sc0 = active st0 sc0) /\ QPOST P idle BL stf
  /\ s_regions stf = s_regions st2 /\ s_secret st2 = s_secret st1 /\ (forall c, gcnt stf c = (if sc =? c then cnt else 0) + gcnt st1 c)
  /\ BLF st0 stf BL.
Proof.
  cbn zeta. intros Ha ER.
  destruct (st1'_facts idle st1 L1 BL LS1 m sc INV1 TF1) as (INV1' & SH1 & TK1 & ACT1 & TF1' & RG1 & SS1'). fold st1' in INV1', SH1, TK1, ACT1, TF1', RG1, SS1' |- *.
  pose proof (grp_ok_sound sc cnt needed GRP) as G. cbn zeta in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  set (st2 := fst (new_region RKGroup a needed st1')). set (rid := s_next_rid st1').
  pose proof (INVL_new_group_region (X_as (m :: idle)) st1' L1 BL LS1 a needed INV1' eq_refl Ha ER ltac:(unfold LEN_MAX; lia)) as INV2.
  fold rid st2 in INV2. cbn [xorph X_as x_idle x_zomb x_pend x_fresh] in INV2.
  assert (Hr : s_regions st2 !! rid = Some (mkRegion RKGroup a needed)) by (unfold st2; rewrite ng_lookup; fold rid; rewrite N.eqb_refl; reflexivity).
  assert (NS : s_shadow st2 !! rid = None) by (unfold st2, rid; change (s_shadow (fst (new_region RKGroup a needed st1'))) with (s_shadow st1'); exact (shadow_next_rid_none _ _ _ _ _ INV1')).
  assert (ACT2 : forall sc', active st2 sc' = active st0 sc') by (intros sc'; unfold st2; change (active (fst (new_region RKGroup a needed st1')) sc') with (active st1' sc'); rewrite ACT1; apply HA1).
  assert (EMP : LS1 (LActive sc) = []) by (apply (LS_empty_of _ _ _ _ _ _ INV2); rewrite ACT2; exact HA0).
  assert (TF2' : TF0 st2) by (apply (TF0_ctrl st1'); [reflexivity| reflexivity| exact TF1']).
  pose proof (clamp_ai (UNIT * size_class sc) cnt ltac:(lia)) as HAI. cbn zeta in HAI. fold AI in HAI.
  assert (HAI0 : sc = 0 -> AI = cnt - 1).
  { intros Hsc0. unfold AI. rewrite Hsc0. change (UNIT * size_class 0) with 16. change ((4096 - UNIT) / 16 - 1) with 254.
    replace (cnt - 1 <? 254) with true by (symmetry; apply Z.ltb_lt; lia). replace (cnt - 1 <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  destruct (ag_top_ok idle st2 (KInv.set_groups ((a, needed) :: ld_groups L1) L1) BL LS1 m rid (mkRegion RKGroup a needed) sc cnt needed AI
              INV2 Hr eq_refl eq_refl NS GRP Hsc HAI HAI0 EMP TF2' NIm) as (INV' & TF' & MR' & GR' & ACT' & HD' & TK').
  change (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) with (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) in *.
  split; [exact INV'|]. split; [exact TF'|]. split; [exact MR'|]. split; [exact GR'|]. split; [intros sc0; rewrite ACT'; apply ACT2|].
  enough (QG : QPOST P idle BL (agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI)
              /\ (forall c, gcnt (agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI) c = (if sc =? c then cnt else 0) + gcnt st1 c)
              /\ BLF st0 (agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI) BL).
  { destruct QG as (QG1 & QG2 & QG3). split; [exact QG1|]. split; [rewrite agt_regions; reflexivity|]. split; [exact SS1'|]. split; [exact QG2| exact QG3]. }
  pose proof (top_facts rid sc cnt needed AI GRP Hsc) as TFX. cbn zeta in TFX.
  destruct TFX as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & Emr).
  destruct (QPOST_new_group_region P (m :: idle) BL st1' _ L1 LS1 a needed INV1' QP1') as (SG2 & Q2 & A2). fold st2 in SG2, Q2, A2.
  pose proof INV2 as (IR2 & IA2 & IM2 & IL2 & IG2 & IS2 & ISH2).
  assert (FR : s_regions st1' !! rid = None) by (unfold rid; exact (nm_fresh _ _ _ _ _ INV1')).
  assert (HpN : s_groups st2 !! (rid, 0) = None).
  { destruct (s_groups st2 !! (rid, 0)) as [h|] eqn:E; [| reflexivity]. exfalso.
    change (s_groups st2) with (s_groups st1') in E. destruct (ig_region _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV1'))))) _ _ E) as (r & Hr' & _). cbn in Hr'. rewrite FR in Hr'. discriminate. }
  assert (HsN : s_slots st2 !! (rid, 0) = None).
  { destruct (s_slots st2 !! (rid, 0)) as [[x i]|] eqn:E; [| reflexivity]. exfalso.
    change (s_slots st2) with (s_slots st1') in E. destruct (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV1')))))) _ _ _ E) as ([b [aix Hb]] & _ & Es).
    destruct (ig_region _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV1'))))) _ _ Hb) as (r & Hr' & _).
    pose proof (hosts_mem _ _ _ (proj1 (proj2 (proj2 INV1'))) _ _ (ex_intro _ aix Hb)) as MM.
    unfold slot_start', gbase in Es. rewrite MM in Es. cbn in Es. assert (E1 : fst b = rid) by (inversion Es; reflexivity). rewrite E1, FR in Hr'. discriminate. }
  assert (NEEDED : Z.shiftr needed 12 * 4096 = needed) by (rewrite F10; apply round_up_pg_id; exact G2).
  assert (STRIDE : get_stride (agG sc (rid, 0) cnt AI (m_set_maplen (Z.shiftr needed 12) meta0)) = if (cnt - 1 =? 0) then Z.shiftr needed 12 * 4096 - UNIT else UNIT * size_class sc).
  { rewrite Emr. unfold get_stride. cbn -[Z.shiftr Z.mul Z.sub Z.eqb size_class]. replace (Z.shiftr needed 12 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite andb_true_r. reflexivity. }
  pose proof (tab_basic_ok sc Hsc) as (_ & CM & _).
  set (stA := upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) in *.
  assert (LKm : forall x, x <> m -> s_metas stA !! x = s_metas st2 !! x) by (intros x NE; unfold stA; rewrite s_metas_upd_meta, lookup_insert_ne by congruence; reflexivity).
  assert (LKc : c_avail_meta_count (s_ctx stA) = c_avail_meta_count (s_ctx st2) /\ c_avail_meta_areas (s_ctx stA) = c_avail_meta_areas (s_ctx st2)
                /\ c_meta_alloc_shift (s_ctx stA) = c_meta_alloc_shift (s_ctx st2)) by (repeat split; reflexivity).
  assert (HmA : s_metas stA !! m <> None) by (unfold stA; rewrite s_metas_upd_meta, lookup_insert_eq; discriminate).
  assert (HmI : s_metas st2 !! m = Some meta0) by exact (proj1 (im_idle _ _ _ IM2 m ltac:(left; reflexivity))).
  assert (ROOM : gcnt st2 sc <= CAP P sc) by (apply (creation_room _ st2 _ BL LS1 P INV2 SG2 A2 sc Hsc eq_refl); rewrite ACT2; exact HA0).
  assert (NEWG : m_sizeclass (MR (agt stA sc m (rid, 0) cnt AI) m) = sc /\ m_last_idx (MR (agt stA sc m (rid, 0) cnt AI) m) = cnt - 1) by (rewrite MR', Emr; split; reflexivity).
  assert (QGm : m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) <> 0 -> m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) * 4096 <= cnt * S_ sc + 4111 /\ s_slots st2 !! (rid, 0) = None).
  { rewrite MR', Emr. cbn [m_maplen]. intros _. split; [| exact HsN]. unfold S_. rewrite NEEDED. lia. }
  assert (QGn : m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) = 0 -> exists g i, s_slots st2 !! (rid, 0) = Some (g, i) /\ m_sizeclass (MR st2 g) <= 23
                /\ (stdg (agt stA sc m (rid, 0) cnt AI) m = true -> m_sizeclass (MR st2 g) = bighost sc)).
  { rewrite MR', Emr. cbn [m_maplen]. intros Z0. exfalso. lia. }
  assert (SDc : stdg (agt stA sc m (rid, 0) cnt AI) m = true -> cnt = cmax sc).
  { unfold stdg, cls, cnt_of. rewrite MR', Emr. cbn -[Z.eqb Z.shiftr Z.mul Z.sub Z.add get_stride cmax S_ size_class agG m_set_maplen meta0].
    intros SD. apply andb_prop in SD as [SD1 _]. apply Z.eqb_eq in SD1. cbn in SD1. clear -SD1. lia. }
  assert (QGs : stdg (agt stA sc m (rid, 0) cnt AI) m = true -> (m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) = 0 <-> std_nested sc = true)
                /\ (m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) <> 0 -> m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) * 4096 = std_len sc)).
  { intros SD. destruct (STD (SDc SD)) as [EN SNF]. rewrite MR', Emr. cbn [m_maplen].
    split; [rewrite SNF; split; [intros; exfalso; lia| discriminate]| intros _; rewrite NEEDED; exact EN]. }
  assert (MS1 : s_metas st1' = s_metas st1 /\ s_groups st1' = s_groups st1).
  { unfold st1', step_seq, account_bounce. destruct (sc_in_seq_range sc); [destruct (negb _ && _); [destruct (_ <? 100)|]|]; destruct (c_seq _ =? 255); split; reflexivity. }
  assert (MS12 : s_metas st2 = s_metas st1 /\ s_groups st2 = s_groups st1) by exact MS1.
  assert (G12c : forall c, gcnt st2 c = gcnt st1 c).
  { intros c. destruct MS12 as [MS GS]. apply gcnt_frame; [exact GS|]. intros x _. unfold MR, get_meta_rec. rewrite MS. reflexivity. }
  pose proof (G12c sc) as G12.
  assert (QGsm : stdg (agt stA sc m (rid, 0) cnt AI) m = false -> gcnt st2 sc < 128).
  { intros SD. rewrite G12. apply NSTD. intros EC.
    unfold stdg, cls, cnt_of in SD. rewrite MR', Emr in SD. cbn -[Z.eqb Z.shiftr Z.mul Z.sub Z.add get_stride cmax S_ size_class agG m_set_maplen meta0] in SD.
    rewrite <- Emr, STRIDE in SD. replace (cnt - 1 =? 0) with false in SD by (symmetry; apply Z.eqb_neq; clear -EC CM; lia).
    replace (cnt - 1 + 1 =? cmax sc) with true in SD by (symmetry; apply Z.eqb_eq; clear -EC; lia). unfold S_ in SD. rewrite Z.eqb_refl in SD. discriminate. }
  destruct (agt_quant (xorph (X_as (m :: idle)) (Some rid)) (mkX idle [] None None (Some m)) st2 stA _ _ BL LS1 LS1 P sc m (rid, 0) cnt AI
              INV2 INV' eq_refl eq_refl LKm LKc HmA HmI HpN SG2 (QM_X (X_as (m :: idle)) (xorph (X_as (m :: idle)) (Some rid)) st2 0 eq_refl Q2) ltac:(intros x Hx; cbn in Hx |- *; destruct Hx as [Hx|Hx]; [left; symmetry; exact Hx| right; exact Hx]) A2 Hsc ROOM ltac:(lia) NEWG QGm QGn QGs QGsm)
    as (Qa & Qb & Qc).
  split; [split; [exact Qa|]; split; [exact (QM_X (mkX idle [] None None (Some m)) (X_as idle) _ 0 eq_refl Qb)| exact Qc]|].
  split.
  { intros c. rewrite (aq_gcnt (xorph (X_as (m :: idle)) (Some rid)) st2 stA _ BL LS1 sc m (rid, 0) cnt AI INV2 eq_refl LKm HmI HpN NEWG c).
    rewrite <- (G12c c). reflexivity. }
  eapply BLF_trans; [exact BF1|].
  assert (B12 : BLF st1 st2 BL).
  { intros kk _. unfold slotcls, cls, MR, get_meta_rec. rewrite (proj1 MS12). replace (s_slots st2) with (s_slots st1); [reflexivity|].
    unfold st2. change (s_slots (fst (new_region RKGroup a needed st1'))) with (s_slots st1').
    unfold st1', step_seq, account_bounce. destruct (sc_in_seq_range sc); [destruct (negb _ && _); [destruct (_ <? 100)|]|]; destruct (c_seq _ =? 255); reflexivity. }
  eapply BLF_trans; [exact B12|].
  apply (BLF_old _ st2 _ _ BL LS1 INV2).
  exact (aq_slotcls_old (xorph (X_as (m :: idle)) (Some rid)) (mkX idle [] None None (Some m)) st2 stA _ _ BL LS1 LS1 sc m (rid, 0) cnt AI
           INV2 INV' eq_refl LKm HmI HpN NEWG QGm QGn QGs QGsm).
Qed.

Theorem ag_mmap_fq :
  fqtree B L1 (SVis (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) (fun r =>
    if negb (mmap_answer_ok (s_atop st1') (live_ranges st1') needed r) then bad_answer bail
    else if is_err r then free_meta m st1' (fun st2 => k st2 None) bail
    else let '(st2, rid) := new_region RKGroup r needed st1' in
         ag_tail full_lay (upd_ctx MC (upd_meta m (m_set_maplen (Z.shiftr needed 12)) st2)) sc m (rid, 0) cnt AI k)) Post.
Proof.
  destruct (st1'_facts idle st1 L1 BL LS1 m sc INV1 TF1) as (INV1' & SH1 & TK1 & ACT1 & TF1' & RG1 & SS1'). fold st1' in INV1', SH1, TK1, ACT1, TF1', RG1, SS1'.
  pose proof (grp_ok_sound sc cnt needed GRP) as G. cbn zeta in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  pose proof QP1' as QP. destruct (QPOST_SINV P (m :: idle) BL st1' (X_as (m :: idle)) eq_refl QP) as [SI1' A1'].
  assert (MS1 : s_metas st1' = s_metas st1 /\ s_groups st1' = s_groups st1).
  { unfold st1', step_seq, account_bounce. destruct (sc_in_seq_range sc); [destruct (negb _ && _); [destruct (_ <? 100)|]|]; destruct (c_seq _ =? 255); split; reflexivity. }
  assert (HQB : QB L1 (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) B).
  { intros _. split.
    - rewrite (mmap_len_of_aligned needed) by lia. unfold RMAX. lia.
    - pose proof (aq_pq _ _ _ A1') as [PQ1 PQ2].
      pose proof (ledger_count (X_as (m :: idle)) st1' L1 BL LS1 P INV1' SI1' A1' eq_refl ltac:(lia)) as LC.
      unfold NMAX. unfold zlen in LC. lia. }
  apply fqtree_vis; [reflexivity| reflexivity| | exact HQB| | |].
  - cbn. left. split; [exact (brk_quiet_of _ _ _ (proj1 INV1'))|]. split; [reflexivity|]. split; [reflexivity|].
    split; [right; reflexivity|]. unfold LEN_MAX. lia.
  -
    intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [negb] in Ha.
    change (event_post L1 (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) a)
      with (if Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0 then if is_err a then L1 else if PROT_RW =? PROT_NONE then KInv.set_metas ((a, needed, 0) :: ld_metas L1) L1 else KInv.set_groups ((a, needed) :: ld_groups L1) L1 else set_brkph BPLive (set_brkreg (Some (0, 2 * PGSZ)) L1)).
    change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_RW =? PROT_NONE) with false. cbn iota.
    rewrite (mmap_answer_ok_eq _ _ _ (proj1 INV1')) in Ha.
    destruct (is_err a) eqn:ER.
    + exact (state_bytes_B (X_as (m :: idle)) st1' L1 BL LS1 P B INV1' eq_refl eq_refl SI1' A1' HBP).
    + destruct (mmap_final a Ha ER) as (INVf & _ & _ & _ & _ & QPf & _ & _ & _).
      destruct (QPOST_SINV P idle BL _ (mkX idle [] None None (Some m)) eq_refl QPf) as [SIf Af].
      exact (state_bytes_B _ _ _ BL LS1 P B INVf eq_refl eq_refl SIf Af HBP).
  - intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [negb] in Ha |- *.
    change (event_post L1 (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) a)
      with (if Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0 then if is_err a then L1 else if PROT_RW =? PROT_NONE then KInv.set_metas ((a, needed, 0) :: ld_metas L1) L1 else KInv.set_groups ((a, needed) :: ld_groups L1) L1 else set_brkph BPLive (set_brkreg (Some (0, 2 * PGSZ)) L1)).
    change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_RW =? PROT_NONE) with false. cbn iota.
    rewrite (mmap_answer_ok_eq _ _ _ (proj1 INV1')) in Ha. rewrite Ha. cbn [negb].
    destruct (is_err a) eqn:ER.
    +
      rewrite free_meta_eq.
      destruct (free_idle_ok idle m st1' L1 BL LS1 INV1' NIm) as (INV2 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
      eapply HK.
      * split; [intros sc' _; rewrite F7, ACT1; apply HA1|]. split; [exact HL1|].
        split.
        { eapply GP_trans; [exact HG1| apply GP_eq; [rewrite F5, RG1; reflexivity|]].
          unfold fm_st. destruct (queue_frame LFree m (put_meta m meta0 st1')) as (_ & _ & _ & _ & _ & _ & _ & Q8 & _). rewrite Q8. cbn. exact SS1'. }
        split; [exact INV2|]. exact (TF0_ctrl st1' _ F1 F2 TF1').
      * exact (free_idle_q idle m st1' L1 BL LS1 P INV1' NIm QP).
      * intros c Hc. rewrite <- GLE1. apply Z.eq_le_incl. apply gcnt_frame; [rewrite F3; exact (proj2 MS1)|].
        intros x _. transitivity (geom (MR st1' x)); [| unfold MR, get_meta_rec; rewrite (proj1 MS1); reflexivity].
        apply geom_data. unfold fm_st. rewrite (fi_put idle m st1' L1 BL LS1 INV1'). apply queue_data.
      * eapply BLF_trans; [exact BF1|]. eapply BLF_trans; [| exact (BLF_free_idle idle m st1' L1 BL LS1 INV1')].
        apply BLF_qsame. eapply qsame_trans; [apply qsame_account_bounce| apply qsame_step_seq].
    +
      destruct (new_region RKGroup a needed st1') as [st2 rid] eqn:EN.
      assert (Erid : rid = s_next_rid st1') by (unfold new_region in EN; inversion EN; reflexivity).
      assert (Est2 : st2 = fst (new_region RKGroup a needed st1')) by (rewrite EN; reflexivity).
      destruct (mmap_final a Ha ER) as (INV' & TF' & MR' & GR' & ACT' & QPf & RGf & SSf & GCf & BFf). rewrite <- Est2, <- Erid in *.
      rewrite ag_tail_eq.
      change (upd_ctx MC (upd_meta m (m_set_maplen (Z.shiftr needed 12)) st2)) with (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)).
      pose proof (top_facts rid sc cnt needed AI GRP Hsc) as TFX. cbn zeta in TFX.
      destruct TFX as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & Emr).
      rewrite Emr in MR', F4, F5, F7, F8, F9. rewrite <- MR' in F4, F5, F7, F8, F9.
      eapply HK; [| exact QPf| intros c Hc; rewrite GCf, <- GLE1; destruct (Z.eqb_spec sc c); lia| exact BFf].
      split; [intros sc' _; apply ACT'|]. split; [cbn; exact HL1|].
      split.
      { eapply GP_trans; [exact HG1|]. split.
        - intros q rq Hq Kq. rewrite RGf, Est2. apply (ng_keep _ _ _ _ _ _ _ INV1'). rewrite RG1. exact Hq.
        - transitivity (s_secret st2); [rewrite agt_secret; reflexivity|]. rewrite SSf. reflexivity. }
      exists (rid, 0), AI, (cnt - 1), (Z.shiftr needed 12).
      pose proof (clamp_ai (UNIT * size_class sc) cnt ltac:(lia)) as HAI. cbn zeta in HAI. fold AI in HAI.
      split; [exact GR'|]. split; [exact MR'|]. split; [exact HAI|]. split; [lia|].
      assert (STR : get_stride (MR (agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI) m)
                    = if (cnt - 1 =? 0) && negb (Z.shiftr needed 12 =? 0) then Z.shiftr needed 12 * 4096 - UNIT else UNIT * size_class sc).
      { rewrite MR'. unfold get_stride. cbn. reflexivity. }
      assert (NZ : (Z.shiftr needed 12 =? 0) = false) by (apply Z.eqb_neq; lia).
      rewrite NZ in STR. cbn [negb] in STR. rewrite andb_true_r in STR.
      assert (E12 : Z.shiftr needed 12 * 4096 = needed) by (rewrite F10; apply round_up_pg_id; exact G2).
      split; [| split; [| split; [| split; [exact INV'| apply TF0_TF2; exact TF']]]].
      * destruct RED as [(C1 & Nd & S28)|NR].
        -- rewrite STR. replace (cnt - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). rewrite E12, Nd.
           pose proof (proj1 (round_up_pg_spec (req + IB + UNIT))). unfold UNIT, IB in *. lia.
        -- rewrite STR. destruct (Z.eqb_spec (cnt - 1) 0) as [C1|C1]; [| lia]. rewrite E12. assert (C1' : cnt = 1) by lia. rewrite C1', Z.mul_1_r in NR. unfold UNIT, IB in *. lia.
      * intros S28. destruct RED as [(C1 & Nd & S28')|NR]; [lia|].
        rewrite STR in F5 |- *. destruct (Z.eqb_spec (cnt - 1) 0) as [C1|]; [| reflexivity].
        destruct F5 as [F5|]; [| lia]. rewrite E12 in F5 |- *. assert (cnt = 1) by lia. subst cnt. lia.
      * intros UNDER. rewrite STR in UNDER. destruct RED as [(C1 & Nd & S28)|NR].
        -- clear - HAI C1. lia.
        -- exfalso. destruct (Z.eqb_spec (cnt - 1) 0) as [C1|]; [| lia]. rewrite E12 in UNDER. assert (cnt = 1) by lia. subst cnt. lia.
  - intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn iota in Ha.
    rewrite (mmap_answer_ok_eq _ _ _ (proj1 INV1')) in Ha. rewrite Ha. exact I.
Qed.
End MMAP_BRANCHQ.


Definition REC_OKQ (T : Type) (rec : mstate -> Z -> Z -> (mstate -> Z -> M T) -> M T -> M T) (sc : Z) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop) : Prop :=
  forall j idle st L BL LS req (k : mstate -> Z -> M T) bail,
  sc < j < 48 ->
  INVL (X_as idle) st L BL LS -> TF0 st -> NoDup idle -> 0 <= req -> req + IB <= UNIT * size_class j ->
  QPOST P idle BL st -> zlen idle <= rank j -> PHI P + R63 BL <= B + 3 * PGSZ ->
  (forall st1 idx L1 LS1, SLOT_POST idle j req st L BL st1 idx L1 LS1 -> QPOST P idle BL st1 ->
     (forall c, 0 <= c < j -> gcnt st1 c <= gcnt st c) -> BLF st st1 BL -> fqtree B L1 (k st1 idx) Post) ->
  fqtree B L (rec st j req k bail) Post.

Section NEST_BRANCHQ.
Variables (T : Type) (rec : mstate -> Z -> Z -> (mstate -> Z -> M T) -> M T -> M T).
Variables (idle : list aptr) (st0 st1 : mstate) (L0 L1 : mled) (BL : list blk) (LS1 : lhead -> list aptr) (P : Z -> Z) (B : Z).
Variables (m : aptr) (sc req cnt : Z) (k : mstate -> optr -> M T) (bail : M T) (Post : mled -> T -> Prop).
Hypothesis REC : REC_OKQ T rec sc P B Post.
Hypothesis INV1 : INVL (X_as (m :: idle)) st1 L1 BL LS1.
Hypothesis NIm : ~ In m idle.
Hypothesis ND : NoDup idle.
Hypothesis TF1 : TF0 st1.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis Hreq : 0 <= req.
Hypothesis Hfit : req + IB <= UNIT * size_class sc.
Hypothesis HA1 : forall sc', active st1 sc' = active st0 sc'.
Hypothesis HA0 : active st0 sc = None.
Hypothesis HL1 : ld_live L1 = ld_live L0.
Hypothesis HG1 : GP st0 st1.
Hypothesis NEST : nest_ok sc cnt = true.
Hypothesis QP1 : QPOST P (m :: idle) BL st1.
Hypothesis NSTD : cnt <> cmax sc -> gcnt st1 sc < 128.
Hypothesis GLE1 : forall c, gcnt st1 c = gcnt st0 c.
Hypothesis BF1 : BLF st0 st1 BL.
Hypothesis RK : zlen idle + 1 <= rank (size_to_class (UNIT + cnt * (UNIT * size_class sc) - IB)).
Hypothesis HBP : PHI P + R63 BL <= B + 3 * PGSZ.
Hypothesis HK : AGK T P B Post idle sc req st0 L0 BL k.
Let size := UNIT * size_class sc.
Let j := size_to_class (UNIT + cnt * size - IB).

Theorem ag_nest_fq :
  fqtree B L1 (rec st1 j (UNIT + cnt * size - IB) (fun st2 idx =>
     if idx <? 0 then free_meta m st2 (fun st3 => k st3 None) bail
     else match active st2 j with
          | None => SVis (EUndef UBadPtr) (fun _ => bail)
          | Some g => ag_tail full_lay (upd_meta m (m_set_maplen 0) (nest_layout st2 g idx j size cnt)) sc m (slot_of st2 g idx) cnt (cnt - 1) k
          end) bail) Post.
Proof.
  pose proof (nest_ok_sound sc cnt NEST) as N0. cbn zeta in N0. fold size in N0. fold j in N0. destruct N0 as (N1 & N2 & N3 & N4 & N5 & N6).
  apply (REC j (m :: idle) st1 L1 BL LS1 (UNIT + cnt * size - IB) _ bail ltac:(lia) INV1 TF1).
  - apply NoDup_cons_2; [intros Hin; apply NIm; apply (proj1 (list_elem_of_In _ _)); exact Hin| exact ND].
  - exact N5.
  - lia.
  - exact QP1.
  - rewrite zlen_cons. fold size in RK. fold j in RK. lia.
  - exact HBP.
  - intros st2 idx L2 LS2 (ACT & LIVE & GP2 & RES) QP2 GLE2 BF2.
    destruct RES as [(-> & INV2 & TF2')|(g & bg & aig & Hidx & HAj & Hg & SCg & FIT & STR & INV2 & TF2')].
    +
      change (-1 <? 0) with true. cbn iota. rewrite free_meta_eq.
      destruct (free_idle_ok idle m st2 L2 BL LS2 INV2 NIm) as (INV3 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
      eapply HK.
      * split; [intros sc' Hs; rewrite F7, ACT by lia; apply HA1|]. split; [rewrite LIVE; exact HL1|].
        split.
        { eapply GP_trans; [exact HG1| eapply GP_trans; [exact GP2| apply GP_eq; [exact F5|]]].
          unfold fm_st. destruct (queue_frame LFree m (put_meta m meta0 st2)) as (_ & _ & _ & _ & _ & _ & _ & Q8 & _). rewrite Q8. reflexivity. }
        split; [exact INV3|]. exact (TF0_ctrl st2 _ F1 F2 TF2').
      * exact (free_idle_q idle m st2 L2 BL LS2 P INV2 NIm QP2).
      * intros c Hc. rewrite <- GLE1. etransitivity; [| apply (GLE2 c); lia]. apply Z.eq_le_incl. apply gcnt_frame; [exact F3|].
        intros x _. apply geom_data. unfold fm_st. rewrite (fi_put idle m st2 L2 BL LS2 INV2). apply queue_data.
      * eapply BLF_trans; [exact BF1|]. eapply BLF_trans; [exact BF2| exact (BLF_free_idle idle m st2 L2 BL LS2 INV2)].
    + replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia). rewrite HAj.
      assert (Hgh : hosts st2 bg g) by (exists aig; exact Hg).
      assert (Ep : slot_of st2 g idx = (fst bg, sstart (MR st2 g) idx)).
      { unfold slot_of. fold (MR st2 g). exact (slot_start'_eq _ _ _ (proj1 (proj2 (proj2 INV2))) _ _ idx Hgh). }
      rewrite Ep. rewrite ag_tail_eq.
      specialize (STR ltac:(lia)).
      assert (EMP : LS2 (LActive sc) = []) by (apply (LS_empty_of _ _ _ _ _ _ INV2); rewrite ACT by lia; rewrite HA1; exact HA0).
      destruct (ag_nested_ok idle st2 L2 BL LS2 m g bg aig idx sc cnt INV2 Hg Hidx SCg STR NEST Hsc EMP TF2' NIm)
        as (INV' & TF' & MR' & GR' & ACT' & HD' & TK').
      pose proof (nst_facts st2 g bg idx sc cnt NEST Hsc) as NF. cbn zeta in NF.
      destruct NF as (_ & _ & _ & _ & _ & _ & _ & Emr & Es).
      fold size in MR', GR', ACT', INV', TF', Emr, Es |- *. fold j in MR', GR', ACT', INV', TF' |- *.
      rewrite Emr in MR'. rewrite Emr in Es.
      set (p := (fst bg, sstart (MR st2 g) idx)) in *.
      set (stA := upd_meta m (m_set_maplen 0) (nest_layout st2 g idx j size cnt)) in *.
      pose proof (strip_nest_layout st2 g idx j size cnt) as SN.
      assert (LKg : s_groups stA = s_groups st2) by (unfold stA; rewrite s_groups_upd_meta || cbn; transitivity (s_groups (strip (nest_layout st2 g idx j size cnt))); [reflexivity|]; rewrite SN; reflexivity).
      assert (LKr : s_regions stA = s_regions st2) by (unfold stA; transitivity (s_regions (strip (nest_layout st2 g idx j size cnt))); [reflexivity|]; rewrite SN; reflexivity).
      assert (MSn : s_metas (nest_layout st2 g idx j size cnt) = s_metas st2) by (transitivity (s_metas (strip (nest_layout st2 g idx j size cnt))); [reflexivity|]; rewrite SN; reflexivity).
      assert (CXn : s_ctx (nest_layout st2 g idx j size cnt) = s_ctx st2) by (transitivity (s_ctx (strip (nest_layout st2 g idx j size cnt))); [reflexivity|]; rewrite SN; reflexivity).
      assert (LKm : forall x, x <> m -> s_metas stA !! x = s_metas st2 !! x) by (intros x NE; unfold stA; rewrite s_metas_upd_meta, lookup_insert_ne by congruence; exact (f_equal (fun t => t !! x) MSn) || (rewrite MSn; reflexivity)).
      assert (LKc : c_avail_meta_count (s_ctx stA) = c_avail_meta_count (s_ctx st2) /\ c_avail_meta_areas (s_ctx stA) = c_avail_meta_areas (s_ctx st2)
                    /\ c_meta_alloc_shift (s_ctx stA) = c_meta_alloc_shift (s_ctx st2)) by (unfold stA; rewrite s_ctx_upd_meta || cbn -[nest_layout]; rewrite CXn; repeat split; reflexivity).
      assert (HmA : s_metas stA !! m <> None) by (unfold stA; rewrite s_metas_upd_meta, lookup_insert_eq; discriminate).
      pose proof INV2 as (IR2 & IA2 & IM2 & IL2 & IG2 & IS2 & ISH2).
      assert (HmI : s_metas st2 !! m = Some meta0) by exact (proj1 (im_idle _ _ _ IM2 m ltac:(left; reflexivity))).
      assert (Ep' : p = slot_start' (MR st2 g) idx) by (unfold p; symmetry; exact (slot_start'_eq _ _ _ IM2 _ _ idx Hgh)).
      assert (HpN : s_groups st2 !! p = None).
      { pose proof (is_part _ _ _ IS2 bg g aig idx Hg Hidx) as P5. cbn zeta in P5. rewrite <- Ep' in P5.
        destruct P5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NDE).
        destruct (s_groups st2 !! p) as [h|] eqn:E; [| reflexivity]. exfalso. apply NDE. split; [rewrite E; discriminate| reflexivity]. }
      assert (HsP : s_slots st2 !! p = Some (g, idx)) by (rewrite Ep'; exact (is_total _ _ _ IS2 bg g idx Hgh Hidx)).
      destruct QP2 as (SG2 & Q2 & A2).
      assert (ROOM : gcnt st2 sc <= CAP P sc) by (apply (creation_room _ st2 _ BL LS2 P INV2 SG2 A2 sc Hsc eq_refl); rewrite ACT by lia; rewrite HA1; exact HA0).
      assert (NEWG : m_sizeclass (MR (agt stA sc m p cnt (cnt - 1)) m) = sc /\ m_last_idx (MR (agt stA sc m p cnt (cnt - 1)) m) = cnt - 1) by (rewrite MR'; split; reflexivity).
      assert (SDc : stdg (agt stA sc m p cnt (cnt - 1)) m = (cnt =? cmax sc)).
      { unfold stdg, cls, cnt_of. rewrite MR'. cbn -[Z.eqb Z.mul Z.sub Z.add get_stride cmax S_ size_class]. rewrite Es. unfold size, S_. rewrite Z.eqb_refl, andb_true_r.
        replace (cnt - 1 + 1) with cnt by lia. reflexivity. }
      assert (BH : cnt = cmax sc -> std_nested sc = true /\ bighost sc = j).
      { intros EC. assert (SN2 : std_nested sc = true).
        { unfold std_nested, std_span, S_. apply Z.leb_le. rewrite <- EC. fold size.
          unfold UNIT, IB, PGSZ in N6 |- *. clear -N6. lia. }
        split; [exact SN2|]. unfold bighost. rewrite SN2. unfold std_span, S_, j. rewrite <- EC. fold size. f_equal. unfold UNIT. lia. }
      assert (QGm : m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) <> 0 -> m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) * 4096 <= cnt * S_ sc + 4111 /\ s_slots st2 !! p = None).
      { rewrite MR'. cbn [m_maplen]. intros Z0. exfalso. exact (Z0 eq_refl). }
      assert (QGn : m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) = 0 -> exists g0 i0, s_slots st2 !! p = Some (g0, i0) /\ m_sizeclass (MR st2 g0) <= 23
                    /\ (stdg (agt stA sc m p cnt (cnt - 1)) m = true -> m_sizeclass (MR st2 g0) = bighost sc)).
      { intros _. exists g, idx. split; [exact HsP|]. rewrite SCg. split; [lia|]. rewrite SDc. intros EC. apply Z.eqb_eq in EC. destruct (BH EC) as [_ E]. symmetry. exact E. }
      assert (QGs : stdg (agt stA sc m p cnt (cnt - 1)) m = true -> (m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) = 0 <-> std_nested sc = true)
                    /\ (m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) <> 0 -> m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) * 4096 = std_len sc)).
      { rewrite SDc. intros EC. apply Z.eqb_eq in EC. destruct (BH EC) as [SN2 _]. rewrite MR'. cbn [m_maplen]. rewrite SN2. split; [split; intros; reflexivity| intros Z0; exfalso; exact (Z0 eq_refl)]. }
      assert (QGsm : stdg (agt stA sc m p cnt (cnt - 1)) m = false -> gcnt st2 sc < 128).
      { rewrite SDc. intros EC. apply Z.eqb_neq in EC. pose proof (GLE2 sc ltac:(lia)). pose proof (NSTD EC). lia. }
      destruct (agt_quant (xpend (X_as (m :: idle)) (Some p)) (mkX idle [] None None (Some m)) st2 stA _ _ BL LS2 LS2 P sc m p cnt (cnt - 1)
                  INV2 INV' LKg LKr LKm LKc HmA HmI HpN SG2 (QM_X (X_as (m :: idle)) (xpend (X_as (m :: idle)) (Some p)) st2 0 eq_refl Q2)
                  ltac:(intros x Hx; cbn in Hx |- *; destruct Hx as [Hx|Hx]; [left; symmetry; exact Hx| right; exact Hx]) A2 Hsc ROOM ltac:(lia) NEWG QGm QGn QGs QGsm)
        as (Qa & Qb & Qc).
      eapply HK.
      * split; [intros sc' Hs; rewrite ACT', ACT by lia; apply HA1|]. split; [rewrite LIVE; exact HL1|].
        split.
        { eapply GP_trans; [exact HG1| eapply GP_trans; [exact GP2| apply GP_eq]].
          - rewrite agt_regions. exact LKr.
          - rewrite agt_secret. change (s_secret (nest_layout st2 g idx j size cnt) = s_secret st2).
            rewrite <- (s_secret_strip (nest_layout st2 g idx j size cnt)), SN. reflexivity. }
        exists p, (cnt - 1), (cnt - 1), 0.
        rewrite Z.sub_diag. split; [exact GR'|]. split; [exact MR'|]. split; [lia|]. split; [lia|].
        rewrite MR', Es. split; [unfold size; lia|]. split; [intros _; reflexivity|]. split; [unfold size; intros; lia|].
        split; [exact INV'| exact TF'].
      * split; [exact Qa|]. split; [exact (QM_X (mkX idle [] None None (Some m)) (X_as idle) _ 0 eq_refl Qb)| exact Qc].
      * intros c Hc. rewrite (aq_gcnt (xpend (X_as (m :: idle)) (Some p)) st2 stA _ BL LS2 sc m p cnt (cnt - 1) INV2 LKg LKm HmI HpN NEWG c).
        replace (sc =? c) with false by (symmetry; apply Z.eqb_neq; lia). rewrite <- GLE1. pose proof (GLE2 c ltac:(lia)). lia.
      * eapply BLF_trans; [exact BF1|]. eapply BLF_trans; [exact BF2|].
        apply (BLF_old _ st2 _ _ BL LS2 INV2).
        exact (aq_slotcls_old (xpend (X_as (m :: idle)) (Some p)) (mkX idle [] None None (Some m)) st2 stA _ _ BL LS2 LS2 sc m p cnt (cnt - 1)
                 INV2 INV' LKg LKm HmI HpN NEWG QGm QGn QGs QGsm).
Qed.
End NEST_BRANCHQ.


Lemma ag_cnt1_ge128 sc u0 : 0 <= sc < 48 -> 128 <= u0 -> ag_cnt1 sc u0 = cmax sc.
Proof.
  intros Hsc Hu. unfold ag_cnt1. rewrite (cnt0_of_ge128 sc u0 Hsc Hu). pose proof (tab_basic_ok sc Hsc) as (_ & CM & _).
  replace (cmax sc =? 1) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Lemma ag_cnt1_nstd sc u0 : 0 <= sc < 48 -> ag_cnt1 sc u0 <> cmax sc -> u0 < 128.
Proof. intros Hsc H. destruct (Z.lt_ge_cases u0 128) as [L|G]; [exact L|]. exfalso. apply H. apply ag_cnt1_ge128; assumption. Qed.

Definition cnt0_range_f (sc : Z) : bool := forallb (fun c => (1 <=? c) && (c <=? 32)) (cnt0_list sc).
Lemma cnt0_range_all : forallb cnt0_range_f classes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cnt0_range sc c : 0 <= sc < 48 -> In c (cnt0_list sc) -> 1 <= c <= 32.
Proof.
  intros Hsc Hc. pose proof (forallb_classes _ cnt0_range_all sc Hsc) as T. unfold cnt0_range_f in T. rewrite forallb_forall in T.
  specialize (T c Hc). apply andb_prop in T as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. lia.
Qed.
Lemma ag_cnt1_range sc u0 : 0 <= sc < 48 -> 1 <= ag_cnt1 sc u0 <= 32.
Proof.
  intros Hsc. unfold ag_cnt1. pose proof (cnt0_range sc _ Hsc (cnt0_in sc u0)) as R.
  destruct (_ && _) eqn:E; [apply andb_prop in E as [E _]; apply Z.eqb_eq in E; lia| exact R].
Qed.

Lemma ag_cnt_facts sc req u0 u1 ns c3 n3 :
  0 <= sc < 48 -> 0 <= req -> req + IB <= UNIT * size_class sc -> u0 <= u1 ->
  PGSZ / 2 < UNIT * size_class sc * ag_cnt1 sc u0 + UNIT ->
  ag_cn3 sc req (ag_cnt2 sc (ag_cnt1 sc u0) u1 ns) u1 ns = (c3, n3) ->
  (c3 = cmax sc -> n3 = std_len sc /\ std_nested sc = false) /\ (c3 <> cmax sc -> u0 < 128) /\ n3 <= UNIT * size_class sc * c3 + 4111.
Proof.
  intros Hsc Hreq Hfit HU HB E. pose proof (tab_basic_ok sc Hsc) as (S16 & CM & _).
  set (c1 := ag_cnt1 sc u0) in *.
  assert (C2 : ag_cnt2 sc c1 u1 ns = c1 \/ (ag_cnt2 sc c1 u1 ns <= 5 /\ u1 < 4 * c1)).
  { unfold ag_cnt2. destruct (Z.ltb_spec u1 (4 * c1)); cbn [andb]; [| left; reflexivity]. destruct ns; cbn; [left; reflexivity|].
    destruct (adj_small sc (UNIT * size_class sc) c1) as [E1|LE]; [left; exact E1| right; split; [exact LE| assumption]]. }
  set (c2 := ag_cnt2 sc c1 u1 ns) in *.
  assert (C1R : c1 = cmax sc \/ u0 < 128) by (destruct (Z.eq_dec c1 (cmax sc)); [left; assumption| right; apply (ag_cnt1_nstd sc u0 Hsc); assumption]).
  assert (C1B : 1 <= c1 <= 32) by (unfold c1; apply ag_cnt1_range; exact Hsc).
  unfold ag_cn3 in E. cbn zeta in E.
  assert (RU : forall x, x <= round_up_pg x <= x + 4095) by (intros x; pose proof (round_up_pg_spec x); lia).
  destruct (negb ns && (c2 <=? 7)) eqn:E7.
  - destruct ((round_up_pg (req + IB + UNIT) <? UNIT * size_class sc + UNIT) || ((4 * PGSZ <=? round_up_pg (req + IB + UNIT)) && (u1 <? 2 * c2))).
    + inversion E; subst c3 n3. split; [intros E1; exfalso; lia|]. split.
      * intros _. apply andb_prop in E7 as [_ E7]. apply Z.leb_le in E7. destruct C2 as [E2|[LE LT]]; [| lia]. destruct C1R as [E1|L]; [| exact L]. exfalso. unfold c2 in E7. lia.
      * pose proof (RU (req + IB + UNIT)). unfold IB, UNIT in *. lia.
    + inversion E; subst c3 n3. apply andb_prop in E7 as [_ E7]. apply Z.leb_le in E7. split; [intros E1; exfalso; lia|]. split.
      * intros _. destruct C2 as [E2|[LE LT]]; [| lia]. destruct C1R as [E1|L]; [| exact L]. exfalso. unfold c2 in E7. lia.
      * pose proof (RU (UNIT * size_class sc * c2 + UNIT)). unfold UNIT in *. lia.
  - inversion E; subst c3 n3. split; [| split].
    + intros E2. assert (E1 : c1 = cmax sc) by (destruct C2 as [E0|[LE LT]]; lia).
      split; [unfold std_len, std_span, S_; rewrite E2; f_equal; lia|].
      unfold std_nested, std_span, S_. apply Z.leb_gt. rewrite <- E1. unfold c1 in HB |- *. lia.
    + intros NE. destruct C2 as [E0|[LE LT]]; [destruct C1R as [E1|L]; [exfalso; apply NE; lia| exact L]| lia].
    + pose proof (RU (UNIT * size_class sc * c2 + UNIT)). unfold UNIT in *. lia.
Qed.

Lemma gcnt_nonneg X st L BL LS c : INVL X st L BL LS -> 0 <= gcnt st c.
Proof.
  intros INV. rewrite gcnt_gmetas. apply zsum_map_nonneg. intros [m b] Hin. cbn. destruct (gfacts X st L BL LS INV m b Hin) as ([? ?] & _).
  destruct (_ =? _); lia.
Qed.


Section AGQ.
Variables (T : Type) (rec : mstate -> Z -> Z -> (mstate -> Z -> M T) -> M T -> M T) (sc : Z) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop).
Hypothesis REC : REC_OKQ T rec sc P B Post.

Theorem alloc_group_fq idle st L BL LS req (k : mstate -> optr -> M T) bail :
  INVL (X_as idle) st L BL LS -> TF0 st -> NoDup idle -> 0 <= sc < 48 -> 0 <= req -> req + IB <= UNIT * size_class sc ->
  active st sc = None -> QPOST P idle BL st -> zlen idle <= rank sc -> PHI P + R63 BL <= B + 3 * PGSZ ->
  AGK T P B Post idle sc req st L BL k ->
  fqtree B L (alloc_group T full_lay rec st sc req k bail) Post.
Proof.
  intros INV TF ND Hsc Hreq Hfit HA QP RK HBP HK. pose proof QP as (SGst & Qst & Ast). unfold alloc_group.
  destruct (QPOST_SINV P idle BL st (X_as idle) eq_refl QP) as [SIst _].
  pose proof (rank_range sc) as RR.
  pose proof (QPOST_SINV P idle BL st (X_as idle) eq_refl QP) as [SIst0 _].
  pose proof (ledger_count (X_as idle) st L BL LS P INV SIst0 Ast eq_refl ltac:(pose proof (aq_pq _ _ _ Ast) as [PQ1 _]; lia)) as LC0.
  pose proof (aq_pq _ _ _ Ast) as [_ PQ2].
  eapply (alloc_meta_fq T BL P B Post _ bail (X_as idle) st L LS INV SGst Ast); [ | | lia| | | exact INV| apply amf_refl| apply lf_refl| | reflexivity| reflexivity].
  -
    intros HFH. pose proof (ncarved_le_groups (X_as idle) st L BL LS INV 0 Qst HFH eq_refl) as NC.
    pose proof (ngroups_le (X_as idle) st L BL LS P INV SGst Ast) as NG0. cbn [x_idle X_as] in NC. unfold NCAP. lia.
  -
    exact (group_bytes_B (X_as idle) st L BL LS P B INV eq_refl eq_refl SIst Ast HBP).
  -
    intros st1 L1 LS1 INV1 AF LF SI1 A1 GC1 GEO1. cbn beta iota. eapply HK.
    + split; [intros sc' _; apply (amf_active _ _ AF)|]. split; [exact (lf_live _ _ LF)|]. split; [exact (GP_amf _ _ AF)|]. split; [exact INV1|].
      exact (TF0_ctrl st st1 (amf_shadow _ _ AF) (amf_tick _ _ AF) TF).
    + exact (SINV_QPOST P idle BL st1 (X_as idle) eq_refl SI1 A1).
    + intros c Hc. rewrite GC1. lia.
    + exact (BLF_geo _ st st1 L BL LS INV (amf_slots _ _ AF) GEO1).
  -
    intros st1 L1 LS1 m INV1 NIm AF LF SI1 A1 NC1 GC1 GEO1. cbn beta iota zeta.
    pose proof (BLF_geo _ st st1 L BL LS INV (amf_slots _ _ AF) GEO1) as BF1. cbn [xidle X_as x_idle x_zomb x_pend x_orph x_fresh] in INV1, NIm, SI1. change (mkX (m :: idle) [] None None None) with (X_as (m :: idle)) in INV1, SI1.
    change (if sc <? 9 then small_cnt_pick sc (usage st1 sc) else halve_big 8 (halve_even 8 (med_cnt (Z.land sc 3)) (usage st1 sc)) (UNIT * size_class sc))
      with (cnt0_of sc (usage st1 sc)).
    change (if (cnt0_of sc (usage st1 sc) =? 1) && (UNIT * size_class sc * cnt0_of sc (usage st1 sc) + UNIT <=? PGSZ / 2) then 2 else cnt0_of sc (usage st1 sc))
      with (ag_cnt1 sc (usage st1 sc)).
    change (lh_nest full_lay) with nest_layout.
    assert (HA1 : forall sc', active st1 sc' = active st sc') by (intros; apply (amf_active _ _ AF)).
    assert (TF1 : TF0 st1) by exact (TF0_ctrl st st1 (amf_shadow _ _ AF) (amf_tick _ _ AF) TF).
    pose proof (SINV_QPOST P (m :: idle) BL st1 (X_as (m :: idle)) eq_refl SI1 A1) as QP1.
    assert (U0 : usage st1 sc = gcnt st1 sc) by exact (ia_usage _ (proj1 (proj2 INV1)) sc Hsc).
    pose proof (ag_arith sc req (usage st1 sc)) as AR.
    set (c1 := ag_cnt1 sc (usage st1 sc)) in *.
    destruct (Z.ltb_spec (PGSZ / 2) (UNIT * size_class sc * c1 + UNIT)) as [HB|HB].
    +
      set (ns := is_bouncing sc st1).
      set (st1' := step_seq (account_bounce sc st1)).
      set (u1 := if Z.even sc && (sc <? 32) then usage st1 sc + usage st1' (sc + 1) else usage st1 sc).
      change (if (u1 <? 4 * c1) && negb ns
              then if (Z.land sc 3 =? 1) && (8 * PGSZ <? UNIT * size_class sc * c1) then 2
                   else if (Z.land sc 3 =? 2) && (4 * PGSZ <? UNIT * size_class sc * c1) then 3
                   else if (Z.land sc 3 =? 0) && (8 * PGSZ <? UNIT * size_class sc * c1) then 3
                   else if (Z.land sc 3 =? 0) && (2 * PGSZ <? UNIT * size_class sc * c1) then 5
                   else c1
              else c1) with (ag_cnt2 sc c1 u1 ns).
      set (c2 := ag_cnt2 sc c1 u1 ns).
      specialize (AR u1 ns).
      assert (HU : usage st1 sc <= u1).
      { unfold u1. destruct (Z.even sc && (sc <? 32)) eqn:E; [| lia].
        apply andb_prop in E as [_ E]. apply Z.ltb_lt in E.
        destruct (st1'_facts idle st1 L1 BL LS1 m sc INV1 TF1) as (INV1' & _). fold st1' in INV1'.
        rewrite (ia_usage _ (proj1 (proj2 INV1')) (sc + 1) ltac:(lia)). pose proof (gcnt_nonneg _ _ _ _ _ (sc + 1) INV1'). lia. }
      assert (GO : forall c3 n3, ag_cn3 sc req c2 u1 ns = (c3, n3) ->
        fqtree B L1 (SVis (EMmap 0 n3 PROT_RW (MAP_PRIVATE + MAP_ANON)) (fun r =>
          if negb (mmap_answer_ok (s_atop st1') (live_ranges st1') n3 r) then bad_answer bail
          else if is_err r then free_meta m st1' (fun st2 => k st2 None) bail
          else let '(st2, rid) := new_region RKGroup r n3 st1' in
               ag_tail full_lay (upd_ctx (fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c) (upd_meta m (m_set_maplen (Z.shiftr n3 12)) st2)) sc m (rid, 0) c3
                 (let ai := (4096 - UNIT) / (UNIT * size_class sc) - 1 in let ai := if c3 - 1 <? ai then c3 - 1 else ai in if ai <? 0 then 0 else ai) k)) Post).
      { intros c3 n3 E3. destruct (proj1 (AR c3 n3 Hsc Hreq Hfit) HB E3) as [GRP RED].
        destruct (ag_cnt_facts sc req (usage st1 sc) u1 ns c3 n3 Hsc Hreq Hfit HU HB E3) as (STD & NSTD & NUB).
        apply (ag_mmap_fq T idle st st1 L L1 BL LS1 P B m sc req c3 n3 k bail Post INV1 NIm TF1 Hsc Hfit HA1 HA (lf_live _ _ LF) (GP_amf _ _ AF) GRP RED QP1 STD); [| exact NUB| exact GC1| exact BF1| exact HBP| exact HK].
        intros NE. rewrite <- U0. exact (NSTD NE). }
      unfold ag_cn3 in GO. cbn zeta in GO.
      destruct (negb ns && (c2 <=? 7)).
      * destruct ((round_up_pg (req + IB + UNIT) <? UNIT * size_class sc + UNIT) || ((4 * PGSZ <=? round_up_pg (req + IB + UNIT)) && (u1 <? 2 * c2))).
        -- cbn beta iota. exact (GO _ _ eq_refl).
        -- cbn beta iota. exact (GO _ _ eq_refl).
      * cbn beta iota. exact (GO _ _ eq_refl).
    +
      pose proof (proj2 (AR 0 false 0 0 Hsc Hreq Hfit) HB) as NEST.
      apply (ag_nest_fq T rec idle st st1 L L1 BL LS1 P B m sc req c1 k bail Post REC INV1 NIm ND TF1 Hsc Hfit HA1 HA (lf_live _ _ LF) (GP_amf _ _ AF) NEST QP1); [| exact GC1| exact BF1| | exact HBP| exact HK].
      * intros NE. rewrite <- U0. apply (ag_cnt1_nstd sc); [exact Hsc| exact NE].
      * pose proof (nest_host sc (usage st1 sc) Hsc) as NH. cbn zeta in NH.
        change (bump (UNIT * size_class sc) (cnt0_of sc (usage st1 sc))) with c1 in NH.
        specialize (NH HB).
        pose proof (nest_ok_sound sc c1 NEST) as N0. cbn zeta in N0. destruct N0 as (_ & N2 & _).
        pose proof (rank_host sc (size_to_class (UNIT + c1 * (UNIT * size_class sc) - IB)) ltac:(lia) NH). lia.
  - split; [exact Qst|]. split; [reflexivity|]. split; [reflexivity|]. intros x _. reflexivity.
Qed.
End AGQ.


Section SLOTQ.
Variables (T : Type) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop).

Theorem alloc_slot_fq (f : nat) : forall sc idle st L BL LS req (k : mstate -> Z -> M T) bail,
  49 - sc <= Z.of_nat f ->
  INVL (X_as idle) st L BL LS -> TF0 st -> NoDup idle -> 0 <= sc < 48 -> 0 <= req -> req + IB <= UNIT * size_class sc ->
  QPOST P idle BL st -> zlen idle <= rank sc -> PHI P + R63 BL <= B + 3 * PGSZ ->
  (forall st1 idx L1 LS1, SLOT_POST idle sc req st L BL st1 idx L1 LS1 -> QPOST P idle BL st1 ->
     (forall c, 0 <= c < sc -> gcnt st1 c <= gcnt st c) -> BLF st st1 BL -> fqtree B L1 (k st1 idx) Post) ->
  fqtree B L (alloc_slot full_lay f st sc req k bail) Post.
Proof.
  induction f as [|f IH]; intros sc idle st L BL LS req k bail Hf INV TF ND Hsc Hreq Hfit QP RK HBP HK.
  { exfalso. cbn in Hf. lia. }
  change (alloc_slot full_lay (S f) st sc req k bail) with
    (try_avail sc st (fun st1 first =>
       if negb (first =? 0) then k st1 (ctz32 first)
       else alloc_group T full_lay (alloc_slot full_lay f) st1 sc req (fun st2 go =>
              match go with
              | None => k st2 (-1)
              | Some g => let st3 := upd_meta g (fun r => m_set_avail (m_avail r - 1) r) st2 in
                          queue (LActive sc) g st3 (fun st4 => k st4 0) bail
              end) bail) bail).
  destruct (try_avail_okQ T (X_as idle) L BL sc
              (fun st1 first =>
                 if negb (first =? 0) then k st1 (ctz32 first)
                 else alloc_group T full_lay (alloc_slot full_lay f) st1 sc req (fun st2 go =>
                        match go with
                        | None => k st2 (-1)
                        | Some g => let st3 := upd_meta g (fun r => m_set_avail (m_avail r - 1) r) st2 in
                                    queue (LActive sc) g st3 (fun st4 => k st4 0) bail
                        end) bail) bail eq_refl eq_refl Hsc st LS INV) as (st1 & first & LS1 & E & [TAF RES] & FF).
  rewrite E. cbn beta.
  assert (ACT1 : forall sc', sc' < sc -> active st1 sc' = active st sc').
  { intros sc' Hs. change (active st1 sc') with (get_head st1 (LActive sc')). rewrite (taf_heads _ _ _ TAF) by (intros EQ; inversion EQ; lia). reflexivity. }
  assert (TF1 : TF0 st1) by exact (TF0_ctrl st st1 (taf_shadow _ _ _ TAF) (taf_tick _ _ _ TAF) TF).
  pose proof QP as (SGst & Qst & Ast). destruct (QPOST_SINV P idle BL st (X_as idle) eq_refl QP) as [SIst _].
  assert (XFER : forall X1, x_idle X1 = idle -> INVL X1 st1 L BL LS1 -> QPOST P idle BL st1 /\ (forall c, 0 <= c < 48 -> gcnt st1 c <= gcnt st c) /\ BLF st st1 BL).
  { intros X1 HX INV1.
    destruct (SINVx_xfer (X_as idle) X1 st st1 L L BL LS LS1 P None INV INV1 ltac:(rewrite HX; reflexivity) FF Ast (SINV_SINVx _ _ _ SIst) ltac:(intros; discriminate)) as (SI1 & A1 & GC & _).
    split; [exact (SINV_QPOST P idle BL st1 X1 HX SI1 A1)|]. split; [exact GC| exact (BLF_ffr X1 st st1 L BL LS1 INV1 FF)]. }
  destruct RES as [(-> & HA & INV1)|(g & bg & ai & idx & NZ & POS & Eidx & HA & Hg & Hidx & SC & STR & INV1)].
  -
    change (negb (0 =? 0)) with false. cbn iota.
    destruct (XFER (X_as idle) eq_refl INV1) as (QP1 & GC1 & BF1).
    assert (RECQ : REC_OKQ T (alloc_slot full_lay f) sc P B Post).
    { intros j idle' st' L' BL' LS' req' k' bail' Hj INV' TF' ND' Hreq' Hfit' QP' RK' HBP' HK'.
      apply (IH j idle' st' L' BL' LS' req' k' bail'); try assumption; lia. }
    apply (alloc_group_fq T (alloc_slot full_lay f) sc P B Post RECQ idle st1 L BL LS1 req _ bail INV1 TF1 ND Hsc Hreq Hfit HA QP1 RK HBP).
    intros st2 go L2 LS2 (ACT2 & LIVE2 & GP2 & RES2) QP2 GLE2 BF2. destruct go as [g|].
    + destruct RES2 as (b & ai & last & ml & Hb & Em & Hai & Hl & FIT & STR & UND & INV2 & TF2').
      cbn zeta.
      destruct (slot_finish_ok T idle st2 L2 BL LS2 g b ai last sc ml (fun st4 => k st4 0) bail INV2 Hb Em Hai Hl Hsc
                  ltac:(rewrite ACT2 by lia; exact HA) UND TF2')
        as (LS4 & EQ & INV4 & TF4 & HA4 & ACT4 & G4 & TK4 & SH4 & L4 & SC4 & STR4 & SS4 & RG4 & SE4).
      rewrite EQ.
      set (st3 := upd_meta g (fun r => m_set_avail (m_avail r - 1) r) st2) in *.
      set (st4 := queue_st (LActive sc) g st3) in *.
      assert (F24 : FFR st2 st4).
      { apply (FFR_trans st2 st3 st4).
        - unfold st3. apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV2))))) _ _ _ Hb))| intros r; destruct r; reflexivity| intros r Hr; destruct r; exact Hr].
        - unfold st4. apply FFR_queue_st.
          + unfold st3. rewrite s_metas_upd_meta, lookup_insert_eq. discriminate.
          + unfold st3, MR. rewrite get_meta_rec_upd_same. fold (MR st2 g). rewrite Em. cbn. discriminate.
          + intros a Ha. exfalso. unfold st3 in Ha. rewrite get_head_upd_meta in Ha. cbn in Ha. rewrite ACT2 in Ha by lia. rewrite HA in Ha. discriminate.
          + intros a z Ha. exfalso. unfold st3 in Ha. rewrite get_head_upd_meta in Ha. cbn in Ha. rewrite ACT2 in Ha by lia. rewrite HA in Ha. discriminate. }
      destruct QP2 as (SG2 & Q2 & A2). destruct (QPOST_SINV P idle BL st2 (mkX idle [] None None (Some g)) eq_refl (conj SG2 (conj Q2 A2))) as [SI2 _].
      destruct (SINVx_xfer (mkX idle [] None None (Some g)) _ st2 st4 L2 L2 BL LS2 LS4 P None INV2 INV4 eq_refl F24 A2 (SINV_SINVx _ _ _ SI2) ltac:(intros; discriminate)) as (SI4 & A4 & GC4 & _).
      eapply HK.
      * split; [intros sc' Hs; rewrite ACT4, ACT2 by lia; apply ACT1; exact Hs|]. split; [exact LIVE2|].
        split; [eapply GP_trans; [exact (GP_taf _ _ _ TAF)| eapply GP_trans; [exact GP2| apply GP_eq; [exact RG4| exact SE4]]]|].
        right. exists g, b, ai. rewrite L4, SC4, STR4, G4, SS4.
        split; [lia|]. split; [exact HA4|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact FIT|]. split; [exact STR|].
        split; [exact INV4| exact TF4].
      * exact (SINV_QPOST P idle BL st4 (xpend (X_as idle) (Some (fst b, sstart (MR st2 g) 0))) eq_refl SI4 A4).
      * intros c Hc. pose proof (GC4 c ltac:(lia)). pose proof (GLE2 c Hc). pose proof (GC1 c ltac:(lia)). lia.
      * eapply BLF_trans; [exact BF1|]. eapply BLF_trans; [exact BF2|]. exact (BLF_ffr _ st2 st4 L2 BL LS4 INV4 F24).
    + destruct RES2 as [INV2 TF2']. eapply HK.
      * split; [intros sc' Hs; rewrite ACT2 by lia; apply ACT1; exact Hs|]. split; [exact LIVE2|].
        split; [eapply GP_trans; [exact (GP_taf _ _ _ TAF)| exact GP2]|].
        left. split; [reflexivity|]. split; [exact INV2| exact TF2'].
      * exact QP2.
      * intros c Hc. pose proof (GLE2 c Hc). pose proof (GC1 c ltac:(lia)). lia.
      * eapply BLF_trans; [exact BF1| exact BF2].
  -
    replace (negb (first =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact NZ).
    cbn iota. rewrite Eidx.
    destruct (XFER (xpend (X_as idle) (Some (fst bg, sstart (MR st1 g) idx))) eq_refl INV1) as (QP1 & GC1 & BF1).
    eapply HK.
    + split; [exact ACT1|]. split; [reflexivity|]. split; [exact (GP_taf _ _ _ TAF)|]. right.
      pose proof (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV1))))) _ _ _ Hg) as GO.
      pose proof (g_stride _ _ _ _ _ _ GO ltac:(rewrite SC; lia)) as (GS & _ & _). rewrite SC in GS.
      exists g, bg, ai. split; [exact Hidx|]. split; [exact HA|]. split; [exact Hg|]. split; [exact SC|].
      split; [lia|]. split; [intros Hs28; destruct GS; lia|]. split; [exact INV1|]. apply TF0_TF2. exact TF1.
    + exact QP1.
    + intros c Hc. apply GC1. lia.
    + exact BF1.
Qed.
End SLOTQ.
End LB_WSlot.

Module LB_Raw.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import MI_Inv_general.MI_Inv.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe STree MallocAnd3More.Malloc MallocCtrl
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog KInv
    KStepAnd2More.KStep
  RSimAnd8More.KLink KEv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocAnd3More.MI_Arith.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.

Import MallocngStepsAndInvariant_AllocMeta_general.MI_TF2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_TF2.
Import MI_WFree2And2More.MI_WFree2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WGroup.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WSlot.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WMalloc.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WEnframe2.
Import MI_Cnt_general.MI_Cnt.
Import MI_CntAnd2More.MI_Cnt.
Import MallocngStepsAndInvariant_AllocMeta_general.MI_Sim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_Sim.
Import MallocngStepsAndInvariant_AllocMeta_general.MI_Contracts
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_Contracts.
Import MI_CntAnd2More.LB_Tables_data.LB_Tables.
Import CRSimAnd7More.LB_Inv_data.LB_Inv.
Import RSimAnd8More.LB_Logic LB_KernelAndEKPlace.LB_Kernel LB_WNtfAnd7More.LB_KCount LB_WNtfAnd7More.LB_Embed
  MallocAnd3More.LB_Tables
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
  RSimProgAnd5More.LB_Sum LB_Bound LB_WNtfAnd7More.LB_Tree LB_StmtA LB_WFreeAndLB_AG.LB_WFree
  LB_WSlotAnd7More.LB_WSlot.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Definition bs (k : blk) : cptr * Z := (bslot k, bsize k).
Definition xs (xb : bptr * Z) : cptr * Z := (fst (fst xb), snd xb).

Definition LRX (X : list (bptr * Z)) (c : Z) : Z := zcount (fun xb => negb (MMAP_THRESHOLD <=? snd xb) && (size_to_class (snd xb) =? c)) X.
Definition n63X (X : list (bptr * Z)) : Z := zcount (fun xb => MMAP_THRESHOLD <=? snd xb) X.
Definition R63X (X : list (bptr * Z)) : Z := zsum (map (fun xb => if MMAP_THRESHOLD <=? snd xb then round_up_pg (snd xb + IB + UNIT) else 0) X).
Definition ROOMX (X : list (bptr * Z)) (P : Z -> Z) (n : Z) : Prop :=
  (n < MMAP_THRESHOLD -> LRX X (size_to_class n) + 1 <= P (size_to_class n))
  /\ (MMAP_THRESHOLD <= n -> n63X X + 1 <= P 63).

Lemma zcount_map {A B} (f : A -> B) (p : B -> bool) l : zcount p (map f l) = zcount (fun x => p (f x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [map]. rewrite !zcount_cons, IH. reflexivity. Qed.

Lemma LRX_eq X BL c : Permutation (map xs X) (map bs BL) -> LRX X c = LR BL c.
Proof.
  intros HP. unfold LRX, LR, isbig.
  transitivity (zcount (fun q : cptr * Z => negb (MMAP_THRESHOLD <=? snd q) && (size_to_class (snd q) =? c)) (map xs X)); [rewrite zcount_map; reflexivity|].
  rewrite (zcount_perm _ _ _ HP), zcount_map. reflexivity.
Qed.
Lemma n63X_eq X BL : Permutation (map xs X) (map bs BL) -> n63X X = n63 BL.
Proof.
  intros HP. unfold n63X, n63, isbig.
  transitivity (zcount (fun q : cptr * Z => MMAP_THRESHOLD <=? snd q) (map xs X)); [rewrite zcount_map; reflexivity|].
  rewrite (zcount_perm _ _ _ HP), zcount_map. reflexivity.
Qed.
Lemma R63X_eq X BL : Permutation (map xs X) (map bs BL) -> R63X X = R63 BL.
Proof.
  intros HP. unfold R63X, R63, isbig.
  transitivity (zsum (map (fun q : cptr * Z => if MMAP_THRESHOLD <=? snd q then round_up_pg (snd q + IB + UNIT) else 0) (map xs X))); [rewrite map_map; reflexivity|].
  rewrite (zsum_map_perm _ _ _ HP), map_map. reflexivity.
Qed.
Lemma ROOMX_eq X BL P n : Permutation (map xs X) (map bs BL) -> ROOMX X P n -> ROOM BL P n.
Proof. intros HP [R1 R2]. split; [rewrite <- (LRX_eq X BL _ HP); exact R1| rewrite <- (n63X_eq X BL HP); exact R2]. Qed.

Lemma R63X_cons p n X : R63X ((p, n) :: X) = bigb n + R63X X.
Proof. unfold R63X, bigb. cbn [map snd]. rewrite zsum_cons. reflexivity. Qed.
Lemma bigb_nonneg n : 0 <= bigb n.
Proof. unfold bigb. destruct (Z.leb_spec MMAP_THRESHOLD n); [| lia]. pose proof (round_up_pg_spec (n + IB + UNIT)). unfold MMAP_THRESHOLD, IB, UNIT in *. lia. Qed.


Definition LBUDGET : Z := 2^31 - 2^26.

Definition QI (X : list (bptr * Z)) (P : Z -> Z) : assn PState := fun s mo =>
  (exists st L BL LS, strip st = ps_m s /\ INVL x0 st L BL LS /\ SINV x0 st BL /\ AQ st BL P
      /\ KL L (ps_brk s) mo /\ LI L mo /\ LN L mo /\ Permutation (map xs X) (map bs BL))
  /\ PHI P + R63X X <= LBUDGET.

Lemma QI_GB st L BL LS P X : INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P ->
  Permutation (map xs X) (map bs BL) -> PHI P + R63X X <= LBUDGET -> gm L + BB L <= LBUDGET.
Proof.
  intros INV SI HAQ HP HB. rewrite (R63X_eq _ _ HP) in HB.
  exact (state_bytes_B x0 st L BL LS P LBUDGET INV eq_refl eq_refl SI HAQ ltac:(unfold PGSZ; lia)).
Qed.

Lemma QI_live X P s mo : QI X P s mo -> live mo <= LBUDGET.
Proof.
  intros [(st & L & BL & LS & _ & INV & SI & HAQ & HK & HL & HN & HP) HB].
  pose proof (live_bound x0 st L BL LS P INV SI HAQ (ps_brk s) mo eq_refl HK HL) as LB.
  unfold ORPH in LB. cbn [x_orph x0] in LB. rewrite <- (R63X_eq X BL HP) in LB. unfold live, PGSZ in *. lia.
Qed.

Lemma QI_perm X Y P s mo : Permutation X Y -> QI X P s mo -> QI Y P s mo.
Proof.
  intros HXY [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB]. split.
  - exists st, L, BL, LS. repeat (split; [assumption|]). etransitivity; [| exact HP]. apply Permutation_map. apply Permutation_sym. exact HXY.
  - rewrite <- (zsum_map_perm _ _ _ HXY) || idtac. unfold R63X in *. rewrite (zsum_map_perm _ _ _ (Permutation_sym HXY)). exact HB.
Qed.

Lemma QI_fds X P s mo mo' : QI X P s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> QI X P s mo'.
Proof.
  intros [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB] Hvm Hmi Hh. split; [| exact HB].
  exists st, L, BL, LS. repeat (split; [assumption|]). split; [| split; [| split; [| exact HP]]].
  - destruct HK; constructor; try (rewrite Hvm); auto.
  - unfold LI in *. rewrite Hvm. exact HL.
  - apply (LN_frame L L mo); try (rewrite Hvm); auto.
Qed.

Lemma QI_minv X P s mo : QI X P s mo -> minv mo /\ m_halted mo = None.
Proof. intros [(st & L & BL & LS & _ & _ & _ & _ & HK & _) _]. split; [exact (kl_minv _ _ _ HK)| exact (kl_halt _ _ _ HK)]. Qed.

Lemma QI_other X P s s' mo : QI X P s mo -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> QI X P s' mo.
Proof.
  intros [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB] Hm Hb. split; [| exact HB].
  exists st, L, BL, LS. rewrite Hm, Hb. repeat (split; [assumption|]). exact HP.
Qed.
Lemma QI_set_so X P s mo v : QI X P s mo -> QI X P (set_so_ps v s) mo.
Proof. intros H. eapply QI_other; [exact H| reflexivity| reflexivity]. Qed.

Lemma CAP_mono P P' c : (forall c, P c <= P' c) -> CAP P c <= CAP P' c.
Proof.
  intros HP. unfold CAP, HOSTSTD.
  assert (zsum (map (fun c' => if bighost c' =? c then (CAP0 P c' + 32) / cmax c' else 0) guests)
          <= zsum (map (fun c' => if bighost c' =? c then (CAP0 P' c' + 32) / cmax c' else 0) guests)); [| assert (C0 : CAP0 P c <= CAP0 P' c) by (unfold CAP0; specialize (HP c); lia); lia].
  apply zsum_map_le. intros c' Hc'. destruct (bighost c' =? c); [| lia].
  assert (G : 0 <= c' < 48) by (unfold guests in Hc'; cbn in Hc'; lia).
  pose proof (tab_basic_ok c' G) as (_ & CM & _). apply Z.div_le_mono; [lia|]. assert (C0 : CAP0 P c' <= CAP0 P' c') by (unfold CAP0; specialize (HP c'); lia). lia.
Qed.
Lemma NCAP_mono P P' : (forall c, P c <= P' c) -> NCAP P <= NCAP P'.
Proof.
  intros HP. unfold NCAP, NG.
  assert (zsum (map (fun c => (CAP P c + 32) / cmax c + 160) classes) <= zsum (map (fun c => (CAP P' c + 32) / cmax c + 160) classes)); [| specialize (HP 63); lia].
  apply zsum_map_le. intros c Hc. apply In_classes in Hc. pose proof (tab_basic_ok c Hc) as (_ & CM & _).
  pose proof (CAP_mono P P' c HP). apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
Qed.


Lemma SINV_ctrl X st st1 BL : ctrl_eq st st1 -> SINV X st BL -> SINV X st1 BL.
Proof.
  intros CE S.
  assert (MR1 : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; exact (ce_metas _ _ CE)).
  assert (NC : ncarved st1 = ncarved st) by (unfold ncarved; rewrite (ce_metas _ _ CE); reflexivity).
  assert (AP : apages st1 = apages st).
  { unfold apages, regions_l, frontier. rewrite (ce_regions _ _ CE), (ce_ctx _ _ CE). reflexivity. }
  assert (SCL : forall s, slotcls st1 s = slotcls st s) by (intros s; unfold slotcls, cls; rewrite (ce_slots _ _ CE); destruct (s_slots st !! s) as [[? ?]|]; [rewrite MR1|]; reflexivity).
  assert (STD : forall x, stdg st1 x = stdg st x) by (intros x; unfold stdg, cls; rewrite !MR1; reflexivity).
  destruct S as [qb_cls qb_mis qg_map qg_std qg_small qg_63 qg_host qm_leak qm_pages qm_brk qm_len qm_dist qm_shift].
  constructor; rewrite ?(ce_slots _ _ CE), ?(ce_groups _ _ CE), ?(ce_metas _ _ CE), ?(ce_regions _ _ CE), ?(ce_ctx _ _ CE), ?NC, ?AP; auto.
  - intros k Hk. destruct (qb_cls k Hk) as (m0 & i0 & H0 & H1 & H2). exists m0, i0. rewrite !MR1. auto.
  - intros c'. etransitivity; [| apply (qb_mis c')]. apply Z.eq_le_incl. unfold MIS. apply zcount_ext. intros k _. rewrite SCL. reflexivity.
  - intros b m' ai Hg. rewrite !MR1. intros A1 A2. exact (qg_map _ _ _ Hg A1 A2).
  - intros b m' ai Hg. rewrite STD, !MR1. intros SG. destruct (qg_std _ _ _ Hg SG) as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [| exact Q3].
    intros Z0. destruct (Q2 Z0) as (p' & i' & Hs' & E'). exists p', i'. rewrite (MR1 p'). auto.
  - intros c' Hc'. replace (nsc st1 c') with (nsc st c'); [apply qg_small; exact Hc'|].
    unfold nsc, gmetas, groups_l, cls. rewrite (ce_groups _ _ CE). apply zsum_map_ext. intros mb _. rewrite STD, MR1. reflexivity.
  - intros b m' ai Hg. rewrite !MR1. intros C63. exact (qg_63 _ _ _ Hg C63).
  - intros b m' ai p' i' Hg. rewrite !MR1. intros Z0 Hs'. exact (qg_host _ _ _ _ _ Hg Z0 Hs').
Qed.

Lemma bl_remove_perm k BL : In k BL -> List.NoDup (map bslot BL) ->
  Permutation (map bs BL) (bs k :: map bs (bl_remove (bslot k) BL)).
Proof.
  induction BL as [|k' BL IH]; intros Hin ND; [destruct Hin|]. cbn [map bl_remove].
  inversion ND as [|x l NI ND']; subst.
  destruct (aptr_eqb_spec (bslot k') (bslot k)) as [E|NE].
  - destruct Hin as [->|Hin]; [apply Permutation_refl|].
    exfalso. apply NI. rewrite E. apply in_map_iff. exists k. auto.
  - destruct Hin as [->|Hin]; [congruence|]. cbn [map]. etransitivity; [apply perm_skip; apply IH; assumption| apply perm_swap].
Qed.

Lemma INVL_nodup_slots X st L BL LS : INVL X st L BL LS -> List.NoDup (map bslot BL).
Proof. intros INV. apply NoDup_ListNoDup. exact (is_nodup _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))))). Qed.

Definition GT : PState -> Model -> Prop := fun _ _ => True.
Lemma frame_ok_GT : frame_ok GT.
Proof. intros s s' mo mo' _ _ _ _. exact I. Qed.

Section RAWQ.
Hypothesis MQ : malloc_core_fq_stmt.


Lemma free_simQ st L BL LS P c off n (o : unit) ans o' st' :
  INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P -> In ((c, off), n) BL ->
  follow (prun pans0 pupd0 o (free st (Some (aadd c (UNIT * off))))) ans = Some (o', st') ->
  SINV x0 st' (bl_remove c BL) /\ AQ st' (bl_remove c BL) P.
Proof.
  intros INV SI HAQ Hk Hf.
  pose proof (free_fq st L BL LS P c off n (PHI P + R63 BL) INV SI HAQ Hk ltac:(unfold PGSZ; lia)) as FQ.
  pose proof (ftree_prun pans0 pupd0 pans0_range _ L _ o (@fqtree_ftree _ _ _ _ _ FQ)) as PT.
  destruct (ptree_follow_lafter _ L _ ans PT Hf) as [_ (LS' & _ & S' & A')]. split; assumption.
Qed.

Theorem raw_free_L X P p n :
  mspecL LBUDGET (QI ((p, n) :: X) P) (raw_free p) (fun _ => QI X P).
Proof.
  unfold raw_free.
  eapply mspecL_bind; [apply mspecL_get|]. intros s0.
  apply mspecL_pointwise. intros s1 mo1 [-> [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB]].
  assert (Hin : In (fst p, n) (map bs BL)) by (eapply Permutation_in; [exact HP| left; reflexivity]).
  apply in_map_iff in Hin as ([[c off] n'] & Ebs & Hk). unfold bs in Ebs. cbn in Ebs.
  assert (Ec : c = fst p) by congruence. assert (En : n' = n) by congruence. subst n'.
  rewrite R63X_cons in HB. pose proof (bigb_nonneg n) as BBn.
  pose proof (R63X_eq _ _ HP) as R63E. rewrite R63X_cons in R63E.
  assert (QT : qtree LBUDGET L (cfree (ps_m s1) (Some (fst p))) (fun _ _ => True)).
  { rewrite <- E, <- Ec.
    eapply (qtree_of_full pans0 pupd0 pans0_range (RR := FREL)).
    - exact (free_fq st L BL LS P c off n LBUDGET INV SI HAQ Hk ltac:(unfold PGSZ; lia)).
    - exact (free_control pans0 pupd0 st (aadd c (UNIT * off)) c tt (INVL_hdr_ok pans0 pupd0 st L BL LS c off n INV Hk)).
    - intros; exact I. }
  eapply mspecL_bind.
  { replace (s_atop (ps_m s1)) with (ld_atop L) by (rewrite <- E, s_atop_strip; exact (proj1 (proj2 (ir_resv _ _ _ (proj1 INV))))).
    eapply mspecL_pre; [apply (membedL LBUDGET (cfree (ps_m s1) (Some (fst p))) (fun _ _ => True) GT L s1 frame_ok_GT QT ltac:(unfold LBUDGET; lia))|].
    intros s mo [-> ->]. split; [reflexivity|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN|].
    split; [| exact I]. exact (QI_GB st L BL LS P ((p, n) :: X) INV SI HAQ HP ltac:(rewrite R63X_cons; lia)). }
  intros stc'. cbn beta iota.
  apply mspecL_pointwise. intros s2 mo2 (L' & CP & _ & HK' & HL' & HN' & _ & _ & Hm & Hfa & Hso).
  apply mspecL_upd'. intros s mo [-> ->].
  destruct (cpath_follow _ _ _ _ CP) as (ans & Hf & HL2).
  rewrite <- E, <- Ec in Hf, HL2.
  pose proof (strel_follow (free_control pans0 pupd0 st (aadd c (UNIT * off)) c tt (INVL_hdr_ok pans0 pupd0 st L BL LS c off n INV Hk)) ans) as SF.
  rewrite Hf in SF.
  destruct (follow (prun pans0 pupd0 tt (free st (Some (aadd c (UNIT * off))))) ans) as [[o' st']|] eqn:FF; [| destruct SF].
  unfold FREL in SF. cbn in SF.
  destruct (free_sim pans0 pupd0 pans0_range st L BL LS c off n tt ans o' st' INV Hk FF) as (_ & _ & LIVE' & LS' & INV').
  destruct (free_simQ st L BL LS P c off n tt ans o' st' INV SI HAQ Hk FF) as [SI' HAQ'].
  rewrite HL2 in INV'.
  split; [| lia].
  exists st', L', (bl_remove c BL), LS'. cbn [ps_m ps_brk set_m].
  split; [exact SF|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
  split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'|].
  pose proof (bl_remove_perm ((c, off), n) BL Hk (INVL_nodup_slots _ _ _ _ _ INV)) as BP. cbn [bs bslot bsize fst snd] in BP.
  apply (Permutation_cons_inv (l:=map xs X) (a:=bs ((c, off), n))). etransitivity; [| exact BP]. etransitivity; [| exact HP]. cbn [map xs fst snd]. unfold bs. cbn [bslot bsize fst snd]. rewrite Ec. apply Permutation_refl.
Qed.


Definition mallocK (n : Z) (x : mstate * option (aptr * Z)) : M (mstate * optr) :=
  let '(st1, r) := x in
  match r with
  | None => ret (st1, @None aptr)
  | Some (g, idx) => enframe_full st1 g idx n (c_mmap_counter (ctx st1)) (fun st2 p => ret (havoc p n st2, Some p))
  end.

Lemma malloc_unfold st n : malloc st n = sbind (malloc_core full_lay (set_tick (N.succ (s_tick st)) st) n) (mallocK n).
Proof. reflexivity. Qed.

Lemma ctrl_eq_set_tick st t : ctrl_eq st (set_tick t st).
Proof. constructor; reflexivity. Qed.

Lemma malloc_fbnd8 st L BL LS P n B :
  INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P -> 0 <= n -> n <= NREQ -> ROOM BL P n ->
  PHI P + R63 BL + bigb n <= B + 3 * PGSZ -> fbnd8 B L (malloc st n).
Proof.
  intros INV SI HAQ Hn HNR HR HB. rewrite malloc_unfold.
  set (st0 := set_tick (N.succ (s_tick st)) st).
  assert (INV0 : INVL x0 st0 L BL LS) by (apply INVL_set_tick; [cbn; lia| exact INV]).
  assert (TF0' : TF0 st0) by (apply TF0_tick_new; [exact (TKS_of _ _ _ _ _ INV)| cbn; lia]).
  assert (SI0 : SINV x0 st0 BL) by (apply (SINV_ctrl x0 st st0); [apply ctrl_eq_set_tick| exact SI]).
  assert (HAQ0 : AQ st0 BL P) by (apply (AQ_ctrl st st0); [apply ctrl_eq_set_tick| exact HAQ]).
  eapply fbnd8_bind; [exact (MQ st0 L BL LS P n B INV0 TF0' SI0 HAQ0 Hn HNR HR HB)|].
  intros L1 [st1 [[g idx]|]] _; cbn [mallocK].
  - apply fbnd8_enframe_full. intros st' p. exact I.
  - exact I.
Qed.

Lemma malloc_simQ st L BL LS P n B (o : unit) ans o' st' r :
  INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P -> 0 <= n -> n <= NREQ -> ROOM BL P n ->
  PHI P + R63 BL + bigb n <= B + 3 * PGSZ ->
  follow (prun pans0 pupd0 o (malloc st n)) ans = Some (o', (st', r)) ->
  let t := cmalloc (strip st) n in
  let L' := lafter L t ans in
  exists rc, follow t ans = Some (strip st', rc) /\
    match r, rc with
    | None, None => (exists LS', INVL x0 st' L' BL LS') /\ SINV x0 st' BL /\ AQ st' BL P
    | Some pf, Some c => exists off LS', pf = aadd c (UNIT * off)
                         /\ INVL x0 st' L' (((c, off), n) :: BL) LS' /\ SINV x0 st' (((c, off), n) :: BL) /\ AQ st' (((c, off), n) :: BL) P
    | _, _ => False
    end.
Proof.
  intros INV SI HAQ Hn HNR HR HB Hf. cbn zeta.
  set (st0 := set_tick (N.succ (s_tick st)) st).
  assert (INV0 : INVL x0 st0 L BL LS) by (apply INVL_set_tick; [cbn; lia| exact INV]).
  assert (TF0' : TF0 st0) by (apply TF0_tick_new; [exact (TKS_of _ _ _ _ _ INV)| cbn; lia]).
  assert (SI0 : SINV x0 st0 BL) by (apply (SINV_ctrl x0 st st0); [apply ctrl_eq_set_tick| exact SI]).
  assert (HAQ0 : AQ st0 BL P) by (apply (AQ_ctrl st st0); [apply ctrl_eq_set_tick| exact HAQ]).
  assert (E1 : steq (prun pans0 pupd0 o (malloc st n)) (sbind (prun pans0 pupd0 o (malloc_core full_lay st0 n)) (fun x => prun pans0 pupd0 (fst x) (mallocK n (snd x))))).
  { unfold malloc, prun. apply eruns_sbind. }
  rewrite (steq_follow ans E1) in Hf. rewrite follow_sbind in Hf.
  destruct (followk (prun pans0 pupd0 o (malloc_core full_lay st0 n)) ans) as [[[o1 [st1 rg]] rest]|] eqn:FK; [| discriminate].
  pose proof (ftree_prun pans0 pupd0 pans0_range (malloc_core full_lay st0 n) L _ o (malloc_core_ft st0 L BL LS n INV0 TF0' Hn)) as PTC.
  pose proof (ptree_followk _ L _ ans PTC FK) as CP. cbn [snd fst] in CP.
  pose proof (ftree_prun pans0 pupd0 pans0_range (malloc_core full_lay st0 n) L _ o (@fqtree_ftree _ _ _ _ _ (MQ st0 L BL LS P n B INV0 TF0' SI0 HAQ0 Hn HNR HR HB))) as PTQ.
  pose proof (ptree_followk _ L _ ans PTQ FK) as CQ. unfold CORE_POSTQ in CQ. cbn [snd fst] in CQ.
  set (L1 := lafter L (prun pans0 pupd0 o (malloc_core full_lay st0 n)) ans) in *.
  destruct CP as (LIVE1 & GP1 & CP).
  pose proof (malloc_core_ctrl pans0 pupd0 n o st0 (strip st) ltac:(unfold st0; rewrite strip_set_tick; reflexivity)) as RELC.
  destruct (strel_followk RELC ans FK) as ([cst1 rg'] & FK2 & [CR1 CR2]). cbn in CR1, CR2. subst rg'.
  assert (FT : follow (cmalloc (strip st) n) ans
               = Some (strip cst1, match rg with Some (g, idx) => Some (slot_of cst1 g idx) | None => None end)).
  { unfold cmalloc. rewrite follow_sbind, FK2. reflexivity. }
  assert (LT : lafter L (cmalloc (strip st) n) ans = L1).
  { unfold cmalloc. rewrite (lafter_sbind _ _ L ans FK2). cbn [lafter]. unfold L1. symmetry. apply (strel_lafter RELC). }
  rewrite LT.
  assert (SS1 : strip cst1 = strip st1) by (rewrite <- CR1; apply strip_strip).
  destruct rg as [[g idx]|].
  - destruct CP as (LS1 & bg & Hg & Hidx & INV1 & FIT & TF1 & RES32).
    set (c0 := (fst bg, sstart (MR st1 g) idx)) in *.
    specialize (CQ bg). fold c0 in CQ.
    assert (Ec0 : slot_of cst1 g idx = c0).
    { rewrite <- CR1, slot_of_strip. unfold slot_of. exact (slot_start'_eq _ _ _ (proj1 (proj2 (proj2 INV1))) _ _ idx Hg). }
    rewrite Ec0 in FT.
    pose proof (enframe_ft (xpend x0 (Some c0)) st1 L1 BL LS1 g bg idx n INV1 Hg Hidx eq_refl Hn FIT TF1 RES32 (c_mmap_counter (ctx st1))
      (fun _ res => exists off, snd res = Some (aadd c0 (UNIT * off))
                      /\ INVL x0 (fst res) L1 (((c0, off), n) :: BL) LS1 /\ strip (fst res) = strip st1 /\ ctrl_eq st1 (fst res))) as EF.
    cbn [fst snd] in EF.
    specialize (EF ltac:(intros off st2 Ho Hf2 INV2 CE TK; exists off; split; [reflexivity|]; split; [exact INV2|];
                         split; [destruct CE as [C1 C2 C3 C4 C5 C6 C7 C8 C9 C10]; unfold strip; rewrite C1, C2, C3, C4, C5, C6, C7, C8, C9, C10; reflexivity| exact CE])).
    pose proof (ftree_prun pans0 pupd0 pans0_range _ L1 _ o1 EF) as PTE.
    cbn [mallocK fst snd] in Hf.
    destruct (ptree_follow_lafter _ L1 _ rest PTE Hf) as [_ (off & Er & INV2 & SS2 & CE2)]. cbn [fst snd] in Er, INV2, SS2, CE2. subst r.
    exists (Some c0). split; [rewrite FT, SS1, SS2; reflexivity|].
    exists off, LS1. split; [reflexivity|]. split; [exact INV2|].
    destruct (CQ off Hg) as [S1 A1].
    split; [exact (SINV_ctrl x0 st1 st' _ CE2 S1)| exact (AQ_ctrl st1 st' _ P CE2 A1)].
  - destruct CP as (LS1 & INV1). cbn [mallocK fst snd] in Hf. rewrite prun_ret in Hf. cbn [follow] in Hf. inversion Hf. subst o' st' r.
    exists None. split; [rewrite FT, SS1; reflexivity|].
    split; [exists LS1; exact INV1|]. exact CQ.
Qed.

Theorem raw_malloc_L X P n : 0 <= n ->
  mspecL LBUDGET (fun s mo => QI X P s mo /\ ROOMX X P n /\ n <= NREQ /\ PHI P + R63X X + bigb n <= LBUDGET) (raw_malloc n)
         (fun r s mo => match r with
                        | Some p => QI ((p, n) :: X) P s mo /\ n < 2 ^ 63
                        | None => QI X P s mo
                        end).
Proof.
  intros Hn. unfold raw_malloc.
  eapply mspecL_bind; [apply mspecL_get|]. intros s0.
  apply mspecL_pointwise. intros s1 mo1 [-> ([(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB0] & HRX & HNR & HB)].
  pose proof (R63X_eq _ _ HP) as R63E. pose proof (ROOMX_eq X BL P n HP HRX) as HR.
  assert (HBB : PHI P + R63 BL + bigb n <= LBUDGET + 3 * PGSZ) by (unfold PGSZ; lia).
  assert (QT : qtree LBUDGET L (cmalloc (ps_m s1) n) (fun _ _ => True)).
  { rewrite <- E.
    eapply (qtree_of_full8 pans0 pupd0 pans0_range (RR := MREL)).
    - exact (malloc_INVL st L BL LS n INV Hn).
    - exact (malloc_fbnd8 st L BL LS P n LBUDGET INV SI HAQ Hn HNR HR HBB).
    - exact (malloc_control pans0 pupd0 pans0_range st n tt).
    - intros; exact I. }
  eapply mspecL_bind.
  { replace (s_atop (ps_m s1)) with (ld_atop L) by (rewrite <- E, s_atop_strip; exact (proj1 (proj2 (ir_resv _ _ _ (proj1 INV))))).
    eapply mspecL_pre; [apply (membedL LBUDGET (cmalloc (ps_m s1) n) (fun _ _ => True) GT L s1 frame_ok_GT QT ltac:(unfold LBUDGET; lia))|].
    intros s mo [-> ->]. split; [reflexivity|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN|].
    split; [| exact I]. exact (QI_GB st L BL LS P X INV SI HAQ HP HB0). }
  intros [stc' rc]. cbn beta iota.
  apply mspecL_pointwise. intros s2 mo2 (L' & CP & _ & HK' & HL' & HN' & _ & _ & Hm & Hfa & Hso).
  eapply mspecL_seq with (R := fun s mo => s = set_m stc' s2 /\ mo = mo2).
  { apply mspecL_upd'. intros s mo [-> ->]. auto. }
  intros _. apply mspecL_ret. intros s mo [-> ->].
  destruct (cpath_follow _ _ _ _ CP) as (ans & Hf & HL2). rewrite <- E in Hf, HL2.
  pose proof (strel_follow (malloc_control pans0 pupd0 pans0_range st n tt) ans) as SF. rewrite Hf in SF.
  destruct (follow (prun pans0 pupd0 tt (malloc st n)) ans) as [[o' [st' rf]]|] eqn:FF; [| destruct SF].
  destruct (malloc_simQ st L BL LS P n LBUDGET tt ans o' st' rf INV SI HAQ Hn HNR HR HBB FF) as (rc2 & Hf2 & RES).
  rewrite Hf in Hf2. assert (Est : stc' = strip st') by congruence. assert (Erc : rc = rc2) by congruence. subst rc2.
  rewrite HL2 in RES.
  destruct rf as [pf|]; destruct rc as [c|]; try (exfalso; exact RES).
  - destruct RES as (off & LS' & Epf & INV' & SI' & HAQ'). split.
    + split; [| rewrite R63X_cons; lia].
      exists st', L', (((c, off), n) :: BL), LS'. cbn [ps_m ps_brk set_m].
      split; [symmetry; exact Est|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
      split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'|].
      cbn [map xs bs fst snd]. unfold bs at 1. cbn [bslot bsize fst snd]. apply perm_skip. exact HP.
    + destruct (size_overflows n) eqn:Eov.
      * exfalso. rewrite (cmalloc_overflow _ _ Eov) in CP. inversion CP.
      * unfold size_overflows in Eov. apply Z.leb_gt in Eov. lia.
  - destruct RES as (INV' & SI' & HAQ'). split; [| lia].
    destruct INV' as [LS' INV'].
    exists st', L', BL, LS'. cbn [ps_m ps_brk set_m].
    split; [symmetry; exact Est|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
    split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'| exact HP].
Qed.
End RAWQ.
End LB_Raw.

Module LB_PCaps.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import Prelim MallocAnd3More.Malloc
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_CntAnd2More.MI_Cnt
  MallocAnd3More.LB_Tables
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
  RSimProgAnd5More.LB_Sum LB_StmtA LB_Raw.
Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Definition W : Z := 2^24 + 1.
Definition AMBC : Z := 8.

Definition RBIG : Z := 3 * (2^26 + 8192) + 5 * W + (24 * 2^24 + 8192).
End LB_PCaps.

Module LB_Hist.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe MallocAnd3More.Malloc KStepAnd2More.KStep
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_CntAnd2More.MI_Cnt
  KStepAnd2More.PState OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog
  MallocAnd3More.LB_Tables
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
  RSimProgAnd5More.LB_Sum RSimAnd8More.LB_Logic LB_StmtA LB_Raw LB_PCaps.
Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).


Lemma LRX_cons p n X c : LRX ((p, n) :: X) c = (if negb (MMAP_THRESHOLD <=? n) && (size_to_class n =? c) then 1 else 0) + LRX X c.
Proof. unfold LRX. rewrite zcount_cons. reflexivity. Qed.
Lemma n63X_cons p n X : n63X ((p, n) :: X) = (if MMAP_THRESHOLD <=? n then 1 else 0) + n63X X.
Proof. unfold n63X. rewrite zcount_cons. reflexivity. Qed.

Definition AMBZ (Z0 : list (bptr * Z)) : Prop := (length Z0 <= 3)%nat /\ Forall (fun b => 0 <= snd b <= 2^26 + 64) Z0.

Lemma amb_counts : forall Z0, AMBZ Z0 -> (forall c, LRX Z0 c <= 3) /\ n63X Z0 <= 3 /\ R63X Z0 <= 3 * (2^26 + 8192).
Proof.
  intros Z0 [Hl HF]. 
  assert (G : forall Z1, Forall (fun b => 0 <= snd b <= 2^26 + 64) Z1 -> (forall c, LRX Z1 c <= Z.of_nat (length Z1)) /\ n63X Z1 <= Z.of_nat (length Z1) /\ R63X Z1 <= Z.of_nat (length Z1) * (2^26 + 8192)).
  { induction Z1 as [|[p n] Z1 IH]; intros HF1.
    - unfold LRX, n63X, R63X, zcount, zlen. cbn. splits; intros; lia.
    - apply Forall_cons_iff in HF1 as [Hn HF1]. cbn [snd] in Hn. destruct (IH HF1) as (A1 & A2 & A3). cbn [length]. rewrite Nat2Z.inj_succ.
      splits.
      + intros c. rewrite LRX_cons. specialize (A1 c). destruct (_ && _); lia.
      + rewrite n63X_cons. destruct (_ <=? _); lia.
      + rewrite R63X_cons. assert (bigb n <= 2^26 + 8192); [|lia]. unfold bigb. destruct (_ <=? _); [|lia].
        rewrite round_up_pg_eq. unfold page_round_up_Z, page_size, IB, UNIT.
        pose proof (Z.div_mod (n + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (n + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). nia. }
  destruct (G Z0 HF) as (A1 & A2 & A3). splits; [intros c; specialize (A1 c); lia| lia| nia].
Qed.

Lemma AMBZ_cons p n Z0 : AMBZ Z0 -> (length Z0 <= 2)%nat -> 0 <= n <= 2^26 + 64 -> AMBZ ((p, n) :: Z0).
Proof. intros [Hl HF] Hl2 Hn. split; [cbn; lia| constructor; [exact Hn| exact HF]]. Qed.
Lemma AMBZ_nil : AMBZ []. Proof. split; [cbn; lia| constructor]. Qed.
End LB_Hist.

Module LB_Proph.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import MI_Inv_general.MI_Inv.
Import MI_CntAnd2More.LB_Tables_data.LB_Tables.
Import Prelim MallocAnd3More.Malloc
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_CntAnd2More.MI_Cnt
  MallocAnd3More.LB_Tables
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
  RSimProgAnd5More.LB_Sum LB_Bound LB_StmtA LB_Raw LB_PCaps LB_Hist.
Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition validc (c : Z) : bool := ((0 <=? c) && (c <? 48)) || (c =? 63).

Lemma validc_cls n : 0 <= n < MMAP_THRESHOLD -> validc (size_to_class n) = true.
Proof. intros Hn. pose proof (proj1 (size_to_class_ok n Hn)). unfold validc. apply orb_true_intro. left. apply andb_true_intro. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. Qed.
Lemma validc_63 : validc 63 = true. Proof. reflexivity. Qed.


Lemma PHI_mono P P' : (forall c, P c <= P' c) -> PHI P <= PHI P'.
Proof.
  intros HP. unfold PHI.
  assert (A : zsum (map (fun c => if std_nested c then 0 else std_len c * ((CAP P c + 32) / cmax c)) classes)
              <= zsum (map (fun c => if std_nested c then 0 else std_len c * ((CAP P' c + 32) / cmax c)) classes)).
  { apply zsum_map_le. intros c Hc. apply In_classes in Hc. pose proof (tab_basic_ok c Hc) as (SS & CM & SL & _).
    destruct (std_nested c); [lia|]. apply Z.mul_le_mono_nonneg_l; [unfold std_span, UNIT in SL; nia|].
    apply Z.div_le_mono; [lia|]. pose proof (CAP_mono P P' c HP). lia. }
  pose proof (NCAP_mono P P' HP) as B.
  assert (C : 5 * NCAP P / 101 <= 5 * NCAP P' / 101) by (apply Z.div_le_mono; lia).
  unfold PGSZ. lia.
Qed.

Definition Pamb (c : Z) : Z := if validc c then AMBC else 0.

Definition Penv : Z -> Z := Pamb.
Lemma Pamb_le_Penv c : Pamb c <= Penv c.
Proof. unfold Penv. lia. Qed.

Lemma Pamb_amb c : validc c = true -> AMBC <= Pamb c.
Proof. intros H. unfold Pamb. rewrite H. lia. Qed.

Lemma Pamb_nonneg c : 0 <= Pamb c.
Proof. unfold Pamb, AMBC. destruct (validc c); lia. Qed.

Lemma Pamb_ok : PQOK Pamb.
Proof. vm_compute. split; discriminate. Qed.
End LB_Proph.
