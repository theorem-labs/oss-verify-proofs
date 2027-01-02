(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WFree.v, SHA-256
   c7f629e3c7157f1833473850c61b7a1f15c452220931fd773e1eb02d9f262f36 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_AG.v, SHA-256
   099633aba4ecfaa3a4dfcdb005c5817421ff70a76cae42d6d9901dc4748c312d; 2 files joined in one, each a module with its old
   name; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_AGAndLB_WFree.v, SHA-256
   7363ccce2296a49b052fc13688e337d2ae25ef95605938d31c7fb742edb33198; 2 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WFreeAndLB_AG.v, SHA-256
   dbfc59eec8865667d1f01794b6c881c9edfe1c24d279780e804511e156af1c2e; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them LB_WFreeAndLB_AG.<module>: LB_WFree,
   LB_AG. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation Vectors.FinFun.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.State LinuxProcessSem.Specs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general LB_WFree_general
  MI_Cnt_general
  MallocngStepsAndInvariant_AllocMeta_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  MallocCtrl KInv MI_Tree MI_Inv MI_KitAnd2More MallocngInvariant_ListsAndTreesAndMExt MallocngInvariant_MGeom
  MI_WFree2And2More MallocngStepsAndInvariant_Free MI_Pres4 MallocngSteps MI_WNtf2 MI_CntAnd2More
  MallocngStepsAndInvariant_AllocMeta CRSimAnd7More KStepAnd2More RSimAnd8More KEv LB_Inv RSimProgAnd5More
  LB_KernelAndEKPlace LB_WNtfAnd7More LB_Bound LB_QM_data.

Module LB_WFree.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc MallocCtrl KInv MI_Tree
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
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_Free.MI_Read.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres1.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres2.
Import MI_WFree2And2More.MI_Pres3 MI_Pres4.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_Free.MI_WFree.
Import MI_WFree2And2More.MI_WFree2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngSteps.MI_WKill.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngSteps.MI_WNtf.
Import MI_WNtf2 MI_CntAnd2More.MI_Cnt.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_Sim.
Import CRSimAnd7More.LB_Inv_data.LB_Inv.
Import KStepAnd2More.KStep RSimAnd8More.KLink KEv MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  LB_KernelAndEKPlace.LB_Kernel LB_WNtfAnd7More.LB_Embed LB_Bound LB_WNtfAnd7More.LB_WNtf LB_WNtfAnd7More.LB_XferF
  LB_WNtfAnd7More.LB_Tree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import LB_WFree_general.LB_WFree.

Lemma SINV_drop_orph X st L BL LS P rid r : INVL X st L BL LS -> s_regions st !! rid = Some r -> r_kind r = RKGroup ->
  SINV X st BL -> AQ st BL P -> SINV X (drop_region rid st) BL /\ AQ (drop_region rid st) BL P.
Proof.
  intros INV Hr K SI HAQ.
  assert (RG : forall q rq, s_regions (drop_region rid st) !! q = Some rq <-> s_regions st !! q = Some rq /\ q <> rid).
  { intros q rq. unfold drop_region. cbn. rewrite lookup_delete_Some. split; intros [A1 A2]; split; auto. }
  assert (NC : ncarved (drop_region rid st) = ncarved st) by reflexivity.
  assert (AP : apages (drop_region rid st) = apages st).
  { unfold apages, regions_l. change (zsum (map ?f (map_to_list (s_regions (drop_region rid st))))) with (msum f (s_regions (drop_region rid st))).
    change (zsum (map ?f (map_to_list (s_regions st)))) with (msum f (s_regions st)).
    unfold drop_region. cbn. rewrite (msum_delete _ (s_regions st) rid r Hr). unfold is_metakind_b at 2. rewrite K. cbn.
    unfold msum. apply zsum_map_ext. intros [q rq] Hq. cbn. unfold frontier. cbn. reflexivity. }
  split.
  - destruct SI. constructor; cbn -[drop_region]; rewrite ?NC, ?AP; auto.
    + intros q rq Hq Kq. apply RG in Hq as [Hq _]. eauto.
    + intros q rq Hq Kq. apply RG in Hq as [Hq _]. eauto.
    + intros q1 q2 r1 r2 H1 H2 K1 K2 NE. apply RG in H1 as [H1 _]. apply RG in H2 as [H2 _]. eauto.
  - destruct HAQ. constructor; cbn -[drop_region]; rewrite ?NC; auto.
Qed.

Lemma SINV_X X X' st BL : x_idle X' = x_idle X -> SINV X st BL -> SINV X' st BL.
Proof. intros E S. destruct S. constructor; auto. rewrite E. auto. Qed.

Lemma AQ_sub st BL P c0 : AQ st BL P -> AQ st (bl_remove c0 BL) P.
Proof.
  intros A. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  - intros c Hc. pose proof (LR_sub BL c c0). specialize (A1 c Hc). lia.
  - pose proof (n63_sub BL c0). lia.
Qed.

Lemma AQ_ctrl st st1 BL P : ctrl_eq st st1 -> AQ st BL P -> AQ st1 BL P.
Proof.
  intros CE A. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  - intros c Hc. unfold gcnt, MR, get_meta_rec. rewrite (ce_groups _ _ CE), (ce_metas _ _ CE). apply A2. exact Hc.
  - unfold ncarved. rewrite (ce_metas _ _ CE). exact A4.
Qed.

Record SINVx (X : extras) (st : mstate) (BL : list blk) (ex : option aptr) : Prop := mkSINVx {
  sx_cls : forall k, In k BL -> exists m i, s_slots st !! bslot k = Some (m, i)
      /\ (m_sizeclass (MR st m) < 48 -> bsize k < MMAP_THRESHOLD
            /\ (size_to_class (bsize k) = m_sizeclass (MR st m) \/ size_to_class (bsize k) = m_sizeclass (MR st m) - 1))
      /\ (m_sizeclass (MR st m) = 63 -> MMAP_THRESHOLD <= bsize k /\ m_maplen (MR st m) * 4096 = round_up_pg (bsize k + IB + UNIT));
  sx_mis : forall c, MIS st BL c <= 13;
  sx_map : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) < 48 -> m_maplen (MR st m) <> 0 ->
      m_maplen (MR st m) * 4096 <= cnt_of (MR st m) * S_ (m_sizeclass (MR st m)) + 4111;
  sx_std : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> stdg st m = true ->
      (m_maplen (MR st m) = 0 <-> std_nested (m_sizeclass (MR st m)) = true)
      /\ (m_maplen (MR st m) = 0 -> exists p i, s_slots st !! b = Some (p, i) /\ m_sizeclass (MR st p) = bighost (m_sizeclass (MR st m)))
      /\ (m_maplen (MR st m) <> 0 -> m_maplen (MR st m) * 4096 = std_len (m_sizeclass (MR st m)));
  sx_small : forall c, 0 <= c < 48 -> nsc st c < 160;
  sx_63 : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) = 63 -> Some m <> ex ->
      In (slot_start' (MR st m) 0) (map bslot BL);
  sx_host : forall b m ai p i, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_maplen (MR st m) = 0 ->
      s_slots st !! b = Some (p, i) -> m_sizeclass (MR st p) <= 23;
  sx_leak : forall m mr, s_metas st !! m = Some mr -> m_mem mr = None -> m_next mr <> None \/ In m (x_idle X);
  sx_pages : 101 * apages st <= ncarved st + c_avail_meta_count (s_ctx st);
  sx_brk : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKBrk -> 101 * (r_len r / PGSZ - 2) <= ncarved st;
  sx_len : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKMeta ->
      exists j, 1 <= j <= c_meta_alloc_shift (s_ctx st) /\ r_len r = 2 ^ j * PGSZ;
  sx_dist : forall rid1 rid2 r1 r2, s_regions st !! rid1 = Some r1 -> s_regions st !! rid2 = Some r2 ->
      r_kind r1 = RKMeta -> r_kind r2 = RKMeta -> rid1 <> rid2 -> r_len r1 <> r_len r2;
  sx_shift : 1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= 2 * ncarved st + 101
}.

Lemma SINVx_xfer X1 X2 st1 st2 L1 L2 BL LS1 LS2 P ex :
  INVL X1 st1 L1 BL LS1 -> INVL X2 st2 L2 BL LS2 -> x_idle X2 = x_idle X1 -> FFR st1 st2 -> AQ st1 BL P -> SINVx X1 st1 BL ex ->
  (forall b m ai, ex = Some m -> s_groups st2 !! b = Some (mkGhdr (Some m) ai) -> False) ->
  SINV X2 st2 BL /\ AQ st2 BL P /\ (forall c, 0 <= c < 48 -> gcnt st2 c <= gcnt st1 c) /\ ncarved st2 = ncarved st1.
Proof.
  intros I1 I2 ID F A S EX. destruct S.
  eapply (SINV_xfer X1 X2 st1 st2 L1 L2 BL LS1 LS2 P ex); eauto.
Qed.

Lemma SINVx_prefix X X' st st1 L BL LS c m i ex :
  INVL X st L BL LS -> ctrl_eq st st1 -> x_idle X' = x_idle X -> s_slots st !! c = Some (m, i) ->
  (m_sizeclass (MR st m) = 63 -> ex = Some m) ->
  SINV X st BL -> SINVx X' st1 (bl_remove c BL) ex.
Proof.
  intros INV CE ID Hs HEX S.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  assert (MR1 : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; exact (ce_metas _ _ CE)).
  assert (NC : ncarved st1 = ncarved st) by (unfold ncarved; rewrite (ce_metas _ _ CE); reflexivity).
  assert (AP : apages st1 = apages st).
  { unfold apages, regions_l, frontier. rewrite (ce_regions _ _ CE), (ce_ctx _ _ CE). reflexivity. }
  assert (SCL : forall s, slotcls st1 s = slotcls st s) by (intros s; unfold slotcls, cls; rewrite (ce_slots _ _ CE); destruct (s_slots st !! s) as [[? ?]|]; [rewrite MR1|]; reflexivity).
  assert (STD : forall x, stdg st1 x = stdg st x) by (intros x; unfold stdg, cls; rewrite !MR1; reflexivity).
  destruct S as [qb_cls qb_mis qg_map qg_std qg_small qg_63 qg_host qm_leak qm_pages qm_brk qm_len qm_dist qm_shift].
  constructor;
    rewrite ?(ce_slots _ _ CE), ?(ce_groups _ _ CE), ?(ce_metas _ _ CE), ?(ce_regions _ _ CE), ?(ce_ctx _ _ CE),
      ?NC, ?AP, ?ID; auto.
  - intros k Hk. destruct (qb_cls k (In_bl_remove _ c _ Hk)) as (m0 & i0 & H0 & H1 & H2). exists m0, i0. rewrite !MR1. auto.
  - intros c'. etransitivity; [| apply (qb_mis c')]. etransitivity; [| apply (MIS_sub st BL c' c)]. apply Z.eq_le_incl. unfold MIS. apply zcount_ext. intros k _. rewrite SCL. reflexivity.
  - intros b m' ai Hg. rewrite !MR1. intros A1 A2. exact (qg_map _ _ _ Hg A1 A2).
  - intros b m' ai Hg. rewrite STD, !MR1. intros SG. destruct (qg_std _ _ _ Hg SG) as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [| exact Q3].
    intros Z0. destruct (Q2 Z0) as (p' & i' & Hs' & E'). exists p', i'. rewrite (MR1 p'). auto.
  - intros c' Hc'. replace (nsc st1 c') with (nsc st c'); [apply qg_small; exact Hc'|].
    unfold nsc, gmetas, groups_l, cls. rewrite (ce_groups _ _ CE). apply zsum_map_ext. intros mb _. rewrite STD, MR1. reflexivity.
  - intros b m' ai Hg C63 NE. rewrite !MR1 in C63 |- *. rewrite bl_remove_map'. apply in_ap_remove; [exact (qg_63 _ _ _ Hg C63)|].
    intros E. pose proof (is_total _ _ _ IS b m' 0 (ex_intro _ ai Hg) ltac:(pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hg)); lia)) as T.
    rewrite E, Hs in T. assert (m' = m) by congruence. subst m'. apply NE. symmetry. apply HEX. exact C63.
  - intros b m' ai p' i' Hg. rewrite !MR1. intros Z0 Hs'. exact (qg_host _ _ _ _ _ Hg Z0 Hs').
Qed.

Lemma SINV_SINVx X st BL : SINV X st BL -> SINVx X st BL None.
Proof. intros S. destruct S. constructor; auto. intros b m ai Hg H63 _. eauto. Qed.

Section FREEQ.
Variables (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z) (c : cptr) (off n : Z) (B : Z).
Hypothesis INV : INVL x0 st L BL LS.
Hypothesis SI : SINV x0 st BL.
Hypothesis HAQ : AQ st BL P.
Hypothesis Hk : In ((c, off), n) BL.
Hypothesis HB : PHI P + R63 BL <= B + 3 * PGSZ.

Theorem free_fq :
  fqtree B L (free st (Some (aadd c (UNIT * off))))
        (fun L' st' => exists LS', INVL x0 st' L' (bl_remove c BL) LS' /\ SINV x0 st' (bl_remove c BL) /\ AQ st' (bl_remove c BL) P).
Proof.
  pose proof (free_INVL_closed st L BL LS c off n INV Hk) as FT.
  destruct (free_prefix st L BL LS c off n INV Hk) as (m & bm & i & FH & CE1 & STR1 & Hs & INV1 & Hm1 & Hi & Ec & NA & NF & SC & AGREE).
  cbn zeta in FH, INV1, Hm1, Hi, Ec, NA, NF, SC, AGREE.
  set (p := aadd c (UNIT * off)) in *. set (st1 := wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st)) in *.
  unfold free in FT |- *. rewrite FH in FT |- *. cbn [sbind] in FT |- *.
  assert (LB0 : gm L + BB L <= B).
  { pose proof (regions_bound x0 st L BL LS P INV SI HAQ eq_refl) as R1. pose proof (ledger_bound x0 st L BL LS INV) as R2.
    unfold ORPH in R1. cbn [x_orph x0] in R1. lia. }
  assert (MR1 : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; exact (ce_metas _ _ CE1)).
  assert (HAQ1 : AQ st1 (bl_remove c BL) P) by (apply (AQ_ctrl st st1); [exact CE1| apply AQ_sub; exact HAQ]).
  pose proof INV1 as (IR1 & IA1 & IM1 & IL1 & IG1 & IS1 & ISH1).
  destruct Hm1 as [ai Hg1].
  pose proof (ig_ok _ _ _ IG1 _ _ _ Hg1) as GO1.
  assert (GPOS : forall g, In g (ld_groups L) -> 0 <= snd g).
  { intros g Hg. apply (Permutation_in _ (ir_groups _ _ _ IR1)) in Hg. apply in_map_iff in Hg as ([rid r] & <- & Hin). cbn.
    apply filter_In in Hin as [Hin _]. apply mtl_in in Hin. pose proof (ir_shape _ _ _ IR1 _ _ Hin) as (_ & _ & L0 & _). lia. }
  pose proof (g_masks _ _ _ _ _ _ GO1) as (M1 & M2 & M3 & M4 & M5 & M6). pose proof (g_ai _ _ _ _ _ _ GO1) as AI.
  assert (C63 : m_sizeclass (MR st1 m) = 63 ->
            m_freed (MR st1 m) = 0 /\ m_avail (MR st1 m) = 0 /\ m_last_idx (MR st1 m) = 0 /\ i = 0 /\ okay_to_free st1 m = true).
  { intros H63. pose proof (g_sc _ _ _ _ _ _ GO1) as [[R48 _]|(_ & LI0 & ML & NL)]; [lia|].
    assert (Hi0 : i = 0) by lia. unfold tbit in NA, NF. rewrite Hi0 in NA, NF.
    assert (FZ : m_freed (MR st1 m) = 0) by (apply mask_le0_zero; [exact M2| intros j Hj Hb; pose proof (M4 j Hj Hb); lia| exact NF]).
    assert (AZ : m_avail (MR st1 m) = 0) by (apply mask_le0_zero; [exact M1| intros j Hj Hb; pose proof (M3 j Hj Hb); lia| exact NA]).
    split; [exact FZ|]. split; [exact AZ|]. split; [exact LI0|]. split; [exact Hi0|].
    unfold okay_to_free. change (get_meta_rec st1 m) with (MR st1 m). rewrite (g_freeable _ _ _ _ _ _ GO1), H63. reflexivity. }
  unfold free_tail in FT |- *. change (get_meta_rec st1 m) with (MR st1 m) in FT |- *.
  apply ftree_guard_inv in FT as [GC FT]. apply fqtree_guard; [exact GC|].
  destruct (negb ((m_freed (MR st1 m) =? 0) || (Z.lor (m_freed (MR st1 m)) (m_avail (MR st1 m)) + bit i =? mask_upto (m_last_idx (MR st1 m))))) eqn:BR.
  -
    cbn [fqtree ftree ret] in FT |- *. destruct FT as [LS' INV']. exists LS'. split; [exact INV'|].
    assert (N63 : m_sizeclass (MR st1 m) <> 63).
    { intros H63. destruct (C63 H63) as (FZ & _). apply Bool.negb_true_iff in BR. apply Bool.orb_false_iff in BR as [BR1 _]. apply Z.eqb_neq in BR1. exact (BR1 FZ). }
    assert (F : FFR st1 (upd_meta m (m_set_freed (m_freed (MR st1 m) + bit i)) st1)).
    { apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ GO1)| intros r; destruct r; reflexivity| intros r Hr; destruct r; exact Hr]. }
    destruct (SINVx_xfer (xpend x0 (Some c)) x0 st1 _ L L (bl_remove c BL) LS LS' P None INV1 INV' eq_refl F HAQ1
               (SINVx_prefix x0 (xpend x0 (Some c)) st st1 L BL LS c m i None INV CE1 eq_refl Hs ltac:(intros H63; exfalso; apply N63; rewrite MR1; exact H63) SI)
               ltac:(intros; discriminate)) as (S' & A' & _).
    split; [exact S'| exact A'].
  -
    set (K := fun (st2 : mstate) (mi : mapinfo) => match mi with
          | Some (base, len) => if negb (len =? 0) then SVis (EMunmap (conc st2 base) len) (fun ru : Z => if munmap_answer_ok ru then ret (drop_region (fst base) st2) else bad_answer (ret st1)) else ret st2
          | None => ret st2 end) in FT |- *.
    destruct (ntf_allQ mstate FUEL dec_hdr dec_hdr (dec_hdr_ok mstate) (dec_hdr_ok mstate) (xpend x0 (Some c)) st1 L (bl_remove c BL) LS m bm i K (ret st1)
                INV1 (ex_intro _ ai Hg1) Hi ltac:(cbn; rewrite Ec; reflexivity) eq_refl eq_refl ltac:(unfold FUEL; lia) ltac:(unfold FUEL; lia))
      as (st' & mi & LS' & EQ & _ & [RG SEC] & [F CASE] & POST).
    rewrite EQ in FT |- *.
    set (ex := if m_sizeclass (MR st1 m) =? 63 then Some m else None).
    assert (SX1 : SINVx (xpend x0 (Some c)) st1 (bl_remove c BL) ex).
    { apply (SINVx_prefix x0 (xpend x0 (Some c)) st st1 L BL LS c m i ex INV CE1 eq_refl Hs); [| exact SI].
      intros H63. unfold ex. rewrite MR1, H63. reflexivity. }
    assert (EXG : forall st2, FFR st1 st2 -> (forall X2 L2 LS2, INVL X2 st2 L2 (bl_remove c BL) LS2 ->
              (s_groups st2 !! bm = None \/ ((Z.lor (m_freed (MR st1 m)) (m_avail (MR st1 m)) + bit i =? mask_upto (m_last_idx (MR st1 m))) && okay_to_free st1 m) = false) ->
              forall b m0 ai0, ex = Some m0 -> s_groups st2 !! b = Some (mkGhdr (Some m0) ai0) -> False)).
    { intros st2 F2 X2 L2 LS2 INV2 CASE2 b m0 ai0 Hex Hb. unfold ex in Hex.
      destruct (Z.eqb_spec (m_sizeclass (MR st1 m)) 63) as [H63|]; [| discriminate]. assert (m0 = m) by congruence. subst m0.
      destruct (C63 H63) as (FZ & AZ & LI0 & Hi0 & OK).
      destruct CASE2 as [GONE|CF].
      - pose proof (im_hdr _ _ _ (proj1 (proj2 (proj2 INV2))) _ _ Hb) as (m' & Em & MEM & _). cbn in Em. assert (m' = m) by congruence. subst m'.
        destruct (ffr_meta _ _ F2 m) as [G|[Z2 _]]; [| rewrite MEM in Z2; discriminate].
        pose proof (im_hdr _ _ _ IM1 _ _ Hg1) as (m'' & Em'' & MEM1 & _). cbn in Em''. assert (m'' = m) by congruence. subst m''.
        unfold geom in G. rewrite MEM, MEM1 in G. assert (b = bm) by congruence. subst b. rewrite GONE in Hb. discriminate.
      - rewrite FZ, AZ, LI0, Hi0, OK in CF. cbn in CF. discriminate. }
    destruct mi as [[base len]|].
    + destruct POST as (r & Hb0 & Hr & Kr & Elen & Lpos & INV'). cbn [K] in FT |- *.
      replace (negb (len =? 0)) with true in FT |- * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
      cbn [ftree] in FT. destruct FT as [PRE FK].
      apply fqtree_vis; [reflexivity| reflexivity| exact PRE| exact I| |  |].
      * intros z Hz. etransitivity; [apply lbytes_event_post_munmap; exact GPOS| exact LB0].
      * intros a Ha. specialize (FK a). rewrite Ha in FK. cbn [answer_ok] in Ha. rewrite Ha in FK |- *.
        cbn [fqtree ftree ret] in FK |- *. destruct FK as [LS'' INV'']. exists LS''. split; [exact INV''|].
        destruct (SINVx_xfer (xpend x0 (Some c)) _ st1 st' L L (bl_remove c BL) LS LS' P ex INV1 INV' eq_refl F HAQ1 SX1
                   (EXG st' F _ L LS' INV' ltac:(destruct CASE as [G|[? _]]; [left; exact G| discriminate]))) as (S' & A' & _).
        destruct (SINV_drop_orph _ st' L (bl_remove c BL) LS' P (fst base) r INV' Hr Kr S' A') as [S'' A''].
        split; [| exact A'']. exact (SINV_X _ x0 _ _ eq_refl S'') || exact (SINV_X (xorph (xpend (xpend x0 (Some c)) None) (Some (fst base))) x0 _ _ eq_refl S'').
      * intros a Ha. specialize (FK a). rewrite Ha in FK. cbn [answer_ok] in Ha. rewrite Ha. exact I.
    + cbn [K fqtree ftree ret] in FT |- *. destruct FT as [LS'' INV'']. exists LS''. split; [exact INV''|].
      destruct (SINVx_xfer (xpend x0 (Some c)) _ st1 st' L L (bl_remove c BL) LS LS' P ex INV1 POST eq_refl F HAQ1 SX1
                 (EXG st' F _ L LS' POST ltac:(destruct CASE as [G|(_ & _ & G)]; [left; exact G| right; exact G]))) as (S' & A' & _).
      split; [exact S'| exact A'].
Qed.
End FREEQ.
End LB_WFree.

Module LB_AG.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun.
Import stdpp.gmap.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc KInv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocAnd3More.MI_Arith.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.
Import MI_Cnt_general.MI_Cnt.
Import MI_WFree2And2More.MI_Pres3 MI_Pres4 MI_WFree2And2More.MI_WFree2 MI_CntAnd2More.MI_Cnt.

Import MallocngStepsAndInvariant_AllocMeta_general.MI_WCreate2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WCreate2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WSlot.
Import LB_QM_data.LB_QM.
Import MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  LB_Bound LB_WNtfAnd7More.LB_WNtf LB_WNtfAnd7More.LB_XferF LB_WNtfAnd7More.LB_QM LB_WNtfAnd7More.LB_Cnt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Definition cnt_tab_f (sc : Z) : bool :=
  (if sc <? 9 then (small_cnt sc 0 <=? 32) && (1 <=? small_cnt sc 0) else true) && (med_cnt (Z.land sc 3) <=? 32) && (1 <=? med_cnt (Z.land sc 3)).
Lemma cnt_tab_ok sc : 0 <= sc < 48 -> (sc < 9 -> 1 <= small_cnt sc 0 <= 32) /\ 1 <= med_cnt (Z.land sc 3) <= 32.
Proof.
  intros Hsc. assert (H : forallb cnt_tab_f classes = true) by (vm_compute; reflexivity).
  pose proof (forallb_classes _ H sc Hsc) as T. unfold cnt_tab_f in T.
  apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2]. apply Z.leb_le in T2. apply Z.leb_le in T3.
  split; [| lia]. intros H9. replace (sc <? 9) with true in T1 by (symmetry; apply Z.ltb_lt; lia).
  apply andb_prop in T1 as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. lia.
Qed.

Lemma cnt0_of_ge128 sc u : 0 <= sc < 48 -> 128 <= u -> cnt0_of sc u = cmax sc.
Proof.
  intros Hsc Hu. destruct (cnt_tab_ok sc Hsc) as [S0 M0]. unfold cnt0_of, cmax, S_.
  destruct (Z.ltb_spec sc 9) as [L9|G9].
  - unfold small_cnt_pick. replace (u <? 4 * small_cnt sc 0) with false by (symmetry; apply Z.ltb_ge; specialize (S0 L9); lia). reflexivity.
  - f_equal. cbn [halve_even]. replace (u <? 4 * med_cnt (Z.land sc 3)) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r. reflexivity.
Qed.

Definition nest_host_f (sc : Z) : bool :=
  let size := UNIT * size_class sc in
  forallb (fun cnt0 => let cnt1 := bump size cnt0 in
     (PGSZ / 2 <? size * cnt1 + UNIT)
     || (let j := size_to_class (UNIT + cnt1 * size - IB) in (j =? 15) || (j =? 19) || (j =? 23))) (cnt0_list sc).
Lemma nest_host_all : forallb nest_host_f classes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nest_host sc u : 0 <= sc < 48 ->
  let size := UNIT * size_class sc in let cnt1 := bump size (cnt0_of sc u) in
  size * cnt1 + UNIT <= PGSZ / 2 ->
  let j := size_to_class (UNIT + cnt1 * size - IB) in j = 15 \/ j = 19 \/ j = 23.
Proof.
  intros Hsc. cbn zeta. intros HB. pose proof (forallb_classes _ nest_host_all sc Hsc) as T. unfold nest_host_f in T.
  rewrite forallb_forall in T. specialize (T _ (cnt0_in sc u)). cbn zeta in T.
  apply orb_prop in T as [T|T]; [apply Z.ltb_lt in T; lia|].
  apply orb_prop in T as [T|T]; [apply orb_prop in T as [T|T]|]; apply Z.eqb_eq in T; auto.
Qed.

Definition rank (c : Z) : Z := if c <? 15 then 0 else if c <? 19 then 1 else if c <? 23 then 2 else 3.
Lemma rank_host c j : 0 <= c < j -> (j = 15 \/ j = 19 \/ j = 23) -> rank c + 1 <= rank j <= 3.
Proof. intros Hc Hj. unfold rank. destruct Hj as [->|[->| ->]]; destruct (Z.ltb_spec c 15); destruct (Z.ltb_spec c 19); destruct (Z.ltb_spec c 23); cbn; lia. Qed.
Lemma rank_range c : 0 <= rank c <= 3.
Proof. unfold rank. destruct (c <? 15); [lia|]. destruct (c <? 19); [lia|]. destruct (c <? 23); lia. Qed.


Section AGTQ.
Variables (X X' : extras) (stI st : mstate) (L L' : mled) (BL : list blk) (LS LS' : lhead -> list aptr) (P : Z -> Z).
Variables (sc : Z) (m p : aptr) (cnt ai : Z).
Let st' := agt st sc m p cnt ai.
Hypothesis INV : INVL X stI L BL LS.
Hypothesis INV' : INVL X' st' L' BL LS'.
Hypothesis LKg : s_groups st = s_groups stI.
Hypothesis LKs : s_slots st = s_slots stI.
Hypothesis LKr : s_regions st = s_regions stI.
Hypothesis LKm : forall x, x <> m -> s_metas st !! x = s_metas stI !! x.
Hypothesis LKc : c_avail_meta_count (s_ctx st) = c_avail_meta_count (s_ctx stI) /\ c_avail_meta_areas (s_ctx st) = c_avail_meta_areas (s_ctx stI)
  /\ c_meta_alloc_shift (s_ctx st) = c_meta_alloc_shift (s_ctx stI).
Hypothesis Hm : s_metas st !! m <> None.
Hypothesis HmI : s_metas stI !! m = Some meta0.
Hypothesis Hp : s_groups stI !! p = None.
Hypothesis SGst : SG stI BL.
Hypothesis Q : QM X stI 0.
Hypothesis XI : forall x, In x (x_idle X) -> x = m \/ In x (x_idle X').
Hypothesis HAQ : AQ stI BL P.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis ROOM : gcnt stI sc <= CAP P sc.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis NEWG : m_sizeclass (MR st' m) = sc /\ m_last_idx (MR st' m) = cnt - 1.
Hypothesis QG_map : m_maplen (MR st' m) <> 0 -> m_maplen (MR st' m) * 4096 <= cnt * S_ sc + 4111 /\ s_slots stI !! p = None.
Hypothesis QG_nest : m_maplen (MR st' m) = 0 -> exists g i, s_slots stI !! p = Some (g, i) /\ m_sizeclass (MR stI g) <= 23
   /\ (stdg st' m = true -> m_sizeclass (MR stI g) = bighost sc).
Hypothesis QG_std : stdg st' m = true -> (m_maplen (MR st' m) = 0 <-> std_nested sc = true) /\ (m_maplen (MR st' m) <> 0 -> m_maplen (MR st' m) * 4096 = std_len sc).
Hypothesis QG_small : stdg st' m = false -> gcnt stI sc < 128.

Local Abbreviation MR_st := (LB_WFree_general.LB_AG.MR_st stI st m LKm).
Let IM := proj1 (proj2 (proj2 INV)).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).
Let IM' := proj1 (proj2 (proj2 INV')).
Let IG' := proj1 (proj2 (proj2 (proj2 (proj2 INV')))).
Let IS' := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV'))))).

Lemma aq_old x : (exists b, hosts stI b x) -> x <> m /\ MR st' x = MR stI x.
Proof.
  intros [b [aix Hb]]. assert (NE : x <> m).
  { intros ->. pose proof (hosts_mem _ _ _ IM _ _ (ex_intro _ aix Hb)) as MM. rewrite (MR_of_lookup stI m meta0 HmI) in MM. cbn in MM. discriminate. }
  split; [exact NE|]. unfold st'. rewrite agt_MR_other by exact NE. apply MR_st. exact NE.
Qed.

Lemma aq_groups : s_groups st' = <[p := mkGhdr (Some m) (Z.land ai 31)]> (s_groups stI).
Proof. unfold st'. rewrite agt_groups, LKg. reflexivity. Qed.

Lemma aq_hosts_old b x : hosts stI b x -> hosts st' b x.
Proof.
  intros [aix Hb]. exists aix. rewrite aq_groups. rewrite lookup_insert_ne; [exact Hb|]. intros ->. rewrite Hp in Hb. discriminate.
Qed.

Lemma aq_slots_old s v : s_slots stI !! s = Some v -> s_slots st' !! s = Some v.
Proof.
  intros Hs. destruct v as [x i]. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & Hi & Es).
  destruct (aq_old x (ex_intro _ b Hb)) as [NE MRx].
  pose proof (is_total _ _ _ IS' b x i (aq_hosts_old b x Hb) ltac:(rewrite MRx; exact Hi)) as T. rewrite MRx, <- Es in T. exact T.
Qed.

Lemma aq_gmetas : Permutation (gmetas st') ((m, p) :: gmetas stI).
Proof.
  unfold gmetas, groups_l. rewrite aq_groups.
  etransitivity; [apply Permutation_flat_map; apply mtl_insert; exact Hp|]. cbn. apply Permutation_refl.
Qed.

Lemma aq_stdg_old x : (exists b, hosts stI b x) -> stdg st' x = stdg stI x.
Proof. intros Hx. destruct (aq_old x Hx) as [_ E]. unfold stdg, cls. rewrite E. reflexivity. Qed.

Lemma aq_slotcls_old s : s_slots stI !! s <> None -> slotcls st' s = slotcls stI s.
Proof.
  intros Hs. destruct (s_slots stI !! s) as [[x i]|] eqn:E; [| congruence]. unfold slotcls. rewrite (aq_slots_old _ _ E), E.
  destruct (is_valid _ _ _ IS _ _ _ E) as ([b Hb] & _). destruct (aq_old x (ex_intro _ b Hb)) as [_ MRx]. unfold cls. rewrite MRx. reflexivity.
Qed.

Local Abbreviation gmetas_hosts := (LB_WFree_general.LB_AG.gmetas_hosts stI).
Lemma aq_sum (F F' : aptr * aptr -> Z) :
  (forall x b, In (x, b) (gmetas stI) -> F' (x, b) = F (x, b)) ->
  zsum (map F' (gmetas st')) = F' (m, p) + zsum (map F (gmetas stI)).
Proof.
  intros HF. rewrite (zsum_map_perm _ _ _ aq_gmetas). cbn [map]. rewrite zsum_cons. f_equal. apply zsum_map_ext. intros [x b] Hin. apply HF. exact Hin.
Qed.

Lemma aq_gcnt c : gcnt st' c = (if sc =? c then cnt else 0) + gcnt stI c.
Proof.
  rewrite !gcnt_gmetas. rewrite (aq_sum (fun mb => if m_sizeclass (MR stI (fst mb)) =? c then cnt_of (MR stI (fst mb)) else 0)).
  - cbn [fst]. destruct NEWG as [E1 E2]. unfold cnt_of. rewrite E1, E2. destruct (sc =? c); lia.
  - intros x b Hin. cbn [fst]. destruct (aq_old x (gmetas_hosts x b Hin)) as [_ E]. rewrite E. reflexivity.
Qed.

Lemma aq_nsc c : nsc st' c = (if (sc =? c) && negb (stdg st' m) then cnt else 0) + nsc stI c.
Proof.
  unfold nsc. rewrite (aq_sum (fun mb => if (cls stI (fst mb) =? c) && negb (stdg stI (fst mb)) then cnt_of (MR stI (fst mb)) else 0)).
  - cbn [fst]. destruct NEWG as [E1 E2]. unfold cls, cnt_of. rewrite E1, E2. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
  - intros x b Hin. cbn [fst]. pose proof (gmetas_hosts x b Hin) as Hx. rewrite (aq_stdg_old x Hx). destruct (aq_old x Hx) as [_ E]. unfold cls. rewrite E. reflexivity.
Qed.

Lemma aq_ncarved : ncarved st' = ncarved stI.
Proof.
  transitivity (ncarved st).
  - destruct (s_metas st !! m) as [r|] eqn:E; [| congruence]. unfold ncarved, st'. rewrite agt_metas. unfold zlen.
    rewrite (Permutation_length (mtl_insert_old (s_metas st) m _ r E)), (Permutation_length (mtl_delete (s_metas st) m r E)). reflexivity.
  - apply ncarved_dom. intros x. destruct (aptr_eq_dec x m) as [->|NE]; [rewrite HmI; split; [congruence| intros _; exact Hm]|]. rewrite (LKm x NE). tauto.
Qed.

Lemma aq_MIS c : MIS st' BL c = MIS stI BL c.
Proof.
  unfold MIS. apply zcount_ext. intros k Hk. destruct (is_blocks _ _ _ IS k Hk) as (x & i & Hs & _). rewrite (aq_slotcls_old (bslot k)); [reflexivity| rewrite Hs; discriminate].
Qed.

Theorem agt_quant : SG st' BL /\ QM X' st' 0 /\ AQ st' BL P.
Proof.
  destruct NEWG as [E1 E2].
  assert (GRP' : forall b x aix, s_groups st' !! b = Some (mkGhdr (Some x) aix) -> (x = m /\ b = p) \/ (x <> m /\ s_groups stI !! b = Some (mkGhdr (Some x) aix) /\ MR st' x = MR stI x)).
  { intros b x aix Hb. rewrite aq_groups in Hb. destruct (aptr_eq_dec b p) as [->|NE].
    - rewrite lookup_insert_eq in Hb. inversion Hb. left. auto.
    - rewrite lookup_insert_ne in Hb by congruence. right. destruct (aq_old x (ex_intro _ b (ex_intro _ aix Hb))) as [NEx MRx]. auto. }
  split; [| split].
  - destruct SGst as [S1 S2 S3 S4 S5 S6 S7]. constructor.
    + intros k Hk. destruct (S1 k Hk) as (x & i & Hs & C1 & C2). exists x, i. split; [exact (aq_slots_old _ _ Hs)|].
      destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & _). destruct (aq_old x (ex_intro _ b Hb)) as [_ MRx]. rewrite MRx. auto.
    + intros c. rewrite aq_MIS. apply S2.
    + intros b x aix Hb Hc Hml. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)].
      * rewrite E1, E2 in *. unfold cnt_of. rewrite E2. replace (cnt - 1 + 1) with cnt by lia. exact (proj1 (QG_map Hml)).
      * rewrite MRx in *. exact (S3 _ _ _ Hb0 Hc Hml).
    + intros b x aix Hb SD. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)].
      * rewrite E1. destruct (QG_std SD) as [Q1 Q3]. split; [exact Q1|]. split; [| exact Q3].
        intros Z0. destruct (QG_nest Z0) as (g & i & Hs & _ & BH). exists g, i. split; [exact (aq_slots_old _ _ Hs)|].
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (aq_old g (ex_intro _ bg Hbg)) as [_ MRg]. rewrite MRg. exact (BH SD).
      * rewrite (aq_stdg_old x (ex_intro _ b (ex_intro _ aix Hb0))) in SD. rewrite MRx. destruct (S4 _ _ _ Hb0 SD) as (Q1 & Q2 & Q3).
        split; [exact Q1|]. split; [| exact Q3]. intros Z0. destruct (Q2 Z0) as (g & i & Hs & Eg). exists g, i. split; [exact (aq_slots_old _ _ Hs)|].
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (aq_old g (ex_intro _ bg Hbg)) as [_ MRg]. rewrite MRg. exact Eg.
    + intros c Hc. rewrite aq_nsc. specialize (S5 c Hc). destruct (Z.eqb_spec sc c) as [<-|NE]; cbn [andb]; [| lia].
      destruct (stdg st' m) eqn:SD; cbn [negb]; [lia|]. pose proof (QG_small eq_refl). pose proof (nsc_le_gcnt X stI L BL LS INV sc). lia.
    + intros b x aix Hb H63. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)]; [rewrite E1 in H63; lia|]. rewrite MRx in *. exact (S6 _ _ _ Hb0 H63).
    + intros b x aix g i Hb Z0 Hs'. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)].
      * destruct (QG_nest Z0) as (g0 & i0 & Hs & C23 & _). rewrite (aq_slots_old _ _ Hs) in Hs'. assert (g0 = g) by congruence. subst g0.
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (aq_old g (ex_intro _ bg Hbg)) as [_ MRg]. rewrite MRg. exact C23.
      * rewrite MRx in Z0. destruct (g_nest _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb0) Z0) as (g0 & i0 & Hs & _).
        rewrite (aq_slots_old _ _ Hs) in Hs'. assert (g0 = g /\ i0 = i) as [-> ->] by (split; congruence).
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (aq_old g (ex_intro _ bg Hbg)) as [_ MRg]. rewrite MRg. exact (S7 _ _ _ _ _ Hb0 Z0 Hs).
  - destruct LKc as (C1 & C2 & C3).
    assert (RG' : s_regions st' = s_regions stI) by (unfold st'; rewrite agt_regions; exact LKr).
    assert (AP' : apages st' = apages stI) by (apply apages_ext; [exact RG'| unfold st'; rewrite agt_ctx; cbn; exact C2]).
    assert (CK' : c_avail_meta_count (s_ctx st') = c_avail_meta_count (s_ctx stI)) by (unfold st'; rewrite agt_ctx; cbn; exact C1).
    assert (SH' : c_meta_alloc_shift (s_ctx st') = c_meta_alloc_shift (s_ctx stI)) by (unfold st'; rewrite agt_ctx; cbn; exact C3).
    destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; rewrite ?RG', ?aq_ncarved, ?AP', ?CK', ?SH'; auto.
    intros x mr Hx Z0. unfold st' in Hx. rewrite agt_metas in Hx. destruct (aptr_eq_dec x m) as [->|NE].
    + rewrite lookup_insert_eq in Hx. inversion Hx. subst mr. exfalso. revert Z0.
      destruct (MR st m). cbn. discriminate.
    + rewrite lookup_insert_ne in Hx by congruence. rewrite (LKm x NE) in Hx.
      destruct (Q1 x mr Hx Z0) as [N0|I0]; [left; exact N0|]. destruct (XI x I0) as [->|I1]; [congruence| right; exact I1].
  - destruct HAQ as [A1 A2 A3 A4 A5]. constructor; auto.
    + intros c Hc. rewrite aq_gcnt. specialize (A2 c Hc). destruct (Z.eqb_spec sc c) as [<-|NE]; lia.
    + rewrite aq_ncarved. exact A4.
Qed.
End AGTQ.
End LB_AG.
