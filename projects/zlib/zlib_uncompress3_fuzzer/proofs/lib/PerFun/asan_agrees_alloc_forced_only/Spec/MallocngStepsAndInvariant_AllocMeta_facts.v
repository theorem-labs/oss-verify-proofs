(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 16 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 12 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 36 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 39 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 38 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the proof of fold_all gives the computed value to the kernel once, by a VM cast at
   Qed, instead of computing it twice. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and Lia,
   so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 10 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 18 section lemmas; the Require of
   MI_WCreate removed, as another of its Requires already loads it (the Import of MI_WCreate kept). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 4 section lemmas; the Require of
   MI_WCreate removed, as another of its Requires already loads it (the Import of MI_WCreate kept). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas; the Require of
   MI_WEnframe removed, as another of its Requires already loads it (the Import of MI_WEnframe kept). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas; the Requires of
   MI_WEnframe and MI_WEnframe2 removed, as other Requires of this file already load them (the Imports of MI_WEnframe
   and MI_WEnframe2 kept). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 17 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WGroup.v,
   sha256 ceb27f159494b5ea61f9375c2791f0466e184d8b16545d7531934719de707a27;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_TF2.v,
   sha256 fb4eec8814b5f766b13ca690c9f75207566e1265d2a2ebc6c5d4fdff615bece3;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Ledger.v,
   sha256 5dee4fc3fe69789f48e896441b93fb7aee79ed103e9ec8c2ec1fdd6acbea7eed;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WAMeta.v,
   sha256 2870174242111dcbabfa648eec642ad5b70d5361bbb8d89e2ba4aa9da06b63bc;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WAMeta2.v,
   sha256 904dcca6879feddececc490ba9e2aff20c6d27f80cce5348651835ca9419fc28;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WCreate.v,
   sha256 794358ebe37732ebec657d66b98f9108968b92cd9f2fc30ed75c5bf291a8fe39;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WCreate2.v,
   sha256 4fc9aaba5454efb05f7a4967d1bf1a83ed5c2759e5fd0dd194a54cd3489917b3;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WEnframe.v,
   sha256 a224be510fbcb8faa322c33f4ce145acb1978c23f527e883e586aa0c3433c9c6;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WEnframe2.v,
   sha256 faf75043ba7fb0ffd17b555501cca3f5ef5fafec3ded05c6202a4a3ab9c09761;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WTry.v,
   sha256 4318b0e630a3ad665cbcb8007e901f2e07d78a954d1c7fd06f680528ba11c530;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WTry2.v,
   sha256 e6a4eaa368bc15e67ce05532d7530661b1ca3b53283a3ead26e51e6045f326b2;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WSlot.v,
   sha256 930e6cfc8fef7f7d1042adfe811655a5c518b89106814e4a30d1cf19f5b6e320;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WSlot2.v,
   sha256 9694625b4f36c72ddd9e759c4490efed22c41c6ed1830adddccc2eb389c524d3;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WSlot3.v,
   sha256 86b5e20cfb54b37b90b5d0d53113c626cfc990eae9b76395538ac1ffcbbbb0bd;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WMalloc.v,
   sha256 b38ada56ba0f5c585e7d4a24c1688659e814e64840010029caa52206984c3206;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Sim.v,
   sha256 e8e1f0970db21461d8b4eea39e06e8b73b895bad5b168a83a94656ec330222ef;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Contracts.v,
   sha256 359900e8a852a9a714039372bd85f9f9cc4e20de98b5f56688fec9673a6a02cb. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MallocngStepsAndInvariant_AllocMeta.v,
   SHA-256 f1770c84ca732b00384acf2a9fb9155bc3bcbc66837ce4aef32fc777221fe291; items without data of
   asan_agrees_alloc_forced_only/Spec/MallocngStepsAndInvariant_AllocMeta.v; a definition that named SLOT_POST is stated
   for every such statement; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MallocngStepsAndInvariant_AllocMeta_facts.v,
   SHA-256 dc0c3b5972762a22f72119831a9c4ee5c468ade7d97b70c853f21ed7a8c7e044; with the module paths of this target. *)
(* 9 modules: statements about the program's image that state no address, word or byte of it, from
   MallocngStepsAndInvariant_AllocMeta (MI_WGroup, MI_Ledger, MI_WAMeta, MI_WCreate, MI_WCreate2, MI_WEnframe2,
   MI_WTry2, MI_WSlot, MI_WSlot2). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  KInv MI_Tree MI_Inv MI_KitAnd2More MallocngInvariant_ListsAndTreesAndMExt MallocngInvariant_MGeom MI_Pres4
  MI_WFree2And2More MallocngSteps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general
  MallocngStepsAndInvariant_AllocMeta_general.

Module MI_WGroup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning KInv
  MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit MallocngInvariant_ListsAndTreesAndMExt.MI_List
    MallocngInvariant_MGeom.MI_Geom.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section NL.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (g bg : aptr) (aig idx j size cnt : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hg : s_groups st !! bg = Some (mkGhdr (Some g) aig).
Local Abbreviation g_hosts := (MallocngStepsAndInvariant_AllocMeta_general.MI_WGroup.g_hosts st g bg aig Hg).
Hypothesis Hidx : 0 <= idx <= m_last_idx (MR st g).
Let p : aptr := (fst bg, sstart (MR st g) idx).
Hypothesis SZ0 : 16 <= size.
Lemma bg_gbase : gbase (MR st g) = bg. Proof using X st L BL LS g bg aig INV Hg. ltac2:(PinC.pin_clear [@X; @st; @L;
  @BL; @LS; @g; @bg; @aig; @INV; @Hg]). apply (hosts_gbase _ _ _ (proj1 (proj2 (proj2 INV))) _ _ g_hosts). Qed.
Lemma p_mod16 : snd p mod 16 = 0.
Proof using X st L BL LS g bg aig idx size INV Hg Hidx SZ0. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @g; @bg; @aig;
  @idx; @size; @INV; @Hg; @Hidx; @SZ0; @p]).
  unfold p. cbn. unfold sstart. rewrite bg_gbase.
  pose proof (g_align _ _ _ _ _ _ (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV))))) _ _ _ Hg)) as [_ A].
  pose proof (stride_ge _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV))))) _ _ g_hosts) as [_ SM].
  pose proof (Z.div_mod (snd bg) 16 ltac:(lia)) as D1. pose proof (Z.div_mod (get_stride (MR st g)) 16 ltac:(lia)) as D2.
  unfold UNIT in *. rewrite A in D1. rewrite SM in D2.
  replace (snd bg + 16 + get_stride (MR st g) * idx) with ((snd bg / 16 + 1 + get_stride (MR st g) / 16 * idx) * 16) by nia.
  apply Z_mod_mult.
Qed.
End NL.
End MI_WGroup.

Module MI_Ledger.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning KInv
  MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section NEW_GROUP_REGION.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (r len : Z).
Hypothesis INV : INVL X st L BL LS.
Let rid := s_next_rid st.
Let st' := fst (new_region RKGroup r len st).
Local Abbreviation ng_lookup := (ltac:(let T := type of
  (MallocngStepsAndInvariant_AllocMeta_general.MI_Ledger.ng_lookup st r len) in let T := eval fold rid st' in T in
  exact (MallocngStepsAndInvariant_AllocMeta_general.MI_Ledger.ng_lookup st r len : T))).
Lemma ng_fresh : s_regions st !! rid = None.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @rid]).
  destruct (s_regions st !! rid) as [r0|] eqn:E; [| reflexivity]. exfalso.
  pose proof (ir_ids _ _ _ (proj1 INV) _ _ E) as H. unfold rid in H. lia.
Qed.
Lemma ng_keep q rq : s_regions st !! q = Some rq -> s_regions st' !! q = Some rq.
Proof using X st L BL LS r len INV. intros H.
  rewrite ng_lookup. destruct (N.eqb_spec q rid) as [->|]; [rewrite ng_fresh in H; discriminate| exact H]. Qed.
End NEW_GROUP_REGION.
End MI_Ledger.

Module MI_WAMeta.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning KInv
  MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit MallocngInvariant_ListsAndTreesAndMExt.MI_List
    MI_WFree2And2More.MI_WFree2
  MallocngStepsAndInvariant_AllocMeta_general.MI_Ledger.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Import MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta.
Section CARVE.
Variables (X : extras) (s : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (p : aptr).
Hypothesis INV : INVL X s L BL LS.
Hypothesis NA : s_areas s !! p = None.
Lemma tail_not_p tl : c_meta_area_tail (ctx s) = Some tl -> tl <> p.
Proof using X s L BL LS p INV NA. ltac2:(PinC.pin_clear [@X; @s; @L; @BL; @LS; @p; @INV; @NA]). intros Ht ->. apply
  (ia_tail _ (proj1 (proj2 INV)) p Ht). exact NA. Qed.
End CARVE.
Section META_ADV.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (rid : N) (off : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hcur : c_avail_meta_areas (s_ctx st) = Some (rid, off).
Local Abbreviation ma_frontier := (MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta.ma_frontier st rid off Hcur).
Hypothesis Hcnt : 0 < c_avail_meta_area_count (s_ctx st).
Let p : aptr := (rid, off).
Let a : Z := conc st p.
Lemma ma_region : exists r, s_regions st !! rid = Some r /\ r_kind r = RKMeta /\ PGSZ <= off /\ off mod PGSZ = 0
  /\ off + c_avail_meta_area_count (s_ctx st) * PGSZ = r_len r /\ r_len r mod PGSZ = 0 /\ 0 < r_base r
  /\ r_base r + r_len r <= s_atop st.
Proof using X st L BL LS rid off INV Hcur Hcnt. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @rid; @off; @INV; @Hcur;
  @Hcnt; @r]).
  destruct (ir_cursor _ _ _ (proj1 INV)) as (C1 & C2 & C3). destruct (C3 _ _ Hcur) as (r & Hr & K & P1 & P2 & P3 & P4).
  pose proof (ir_shape _ _ _ (proj1 INV) _ _ Hr) as (S1 & S2 & S3 & S4 & S5 & S6). destruct (S6 K) as [S7 S8].
  exists r. repeat split; auto.
  pose proof (round_up_ge (r_len r)). lia.
Qed.
Lemma ma_event_pre : event_pre L (EMprotect a PGSZ PROT_RW).
Proof using X st L BL LS rid off INV Hcur Hcnt. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @rid; @off; @INV; @Hcur;
  @Hcnt; @r; @a; @p]).
  destruct ma_region as (r & Hr & K & P1 & P2 & P3 & P4 & P5 & P6).
  cbn. split; [exact (brk_quiet_of _ _ _ (proj1 INV))|]. split; [reflexivity|]. split; [reflexivity|].
  exists (r_base r), (r_len r), (frontier st rid r / PGSZ - 1).
  split.
  - pose proof (ir_metas _ _ _ (proj1 INV)) as P. eapply Permutation_in; [apply Permutation_sym; exact P|].
    apply in_map_iff. exists (rid, r). split; [reflexivity|]. apply filter_In. split; [apply In_map_to_list_regions; exact Hr| cbn; rewrite K; reflexivity].
  - rewrite ma_frontier, N.eqb_refl. unfold a, conc, get_region, p. cbn [fst snd]. rewrite Hr.
    unfold PGSZ in *. pose proof (round_up_ge (r_len r)).
    pose proof (Z.div_mod off 4096 ltac:(lia)) as DM. rewrite P2 in DM. set (q := off / 4096) in *. clearbody q. nia.
Qed.
End META_ADV.
Section NEW_META.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (r : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hcnt : c_avail_meta_area_count (s_ctx st) = 0.
Let n : Z := Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)).
Let len : Z := n * PGSZ.
Let rid := s_next_rid st.
Let st1 := fst (new_region RKMeta r len st).
Let st2 := upd_ctx (fun c => set_meta_alloc_shift (c_meta_alloc_shift c + 1)
                              (set_avail_meta_area_count (n - 1) (set_avail_meta_areas (Some (rid, PGSZ)) c))) st1.
Local Abbreviation nm_lookup := (ltac:(let T := type of
  (MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta.nm_lookup st r) in let T := eval fold n len rid st1 st2 in T
  in exact (MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta.nm_lookup st r : T))).
Lemma nm_n : n = 2 ^ (c_meta_alloc_shift (s_ctx st) + 1) /\ 2 <= n.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @n]).
  pose proof (proj1 (ir_shift _ _ _ (proj1 INV))) as S0. unfold n. rewrite Z.shiftl_mul_pow2 by exact S0.
  rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. split; [lia|].
  pose proof (Z.pow_pos_nonneg 2 (c_meta_alloc_shift (s_ctx st))). lia.
Qed.
Lemma nm_len : 0 < len < LEN_MAX.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @len; @n]).
  destruct nm_n as [En N2]. unfold len. split; [unfold PGSZ; lia|].
  destruct (ir_shift _ _ _ (proj1 INV)) as [S0 [S1|(q & rq & Hq & K & E)]].
  - unfold n. rewrite S1. change (Z.shiftl 2 0 * PGSZ) with 8192. unfold LEN_MAX. lia.
  - pose proof (ir_shape _ _ _ (proj1 INV) _ _ Hq) as (A1 & _ & _ & _ & A5 & _). pose proof (round_up_ge (r_len rq)).
    pose proof (proj2 (proj2 (ir_resv _ _ _ (proj1 INV)))) as AT.
    rewrite En. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. rewrite E in *. unfold atop_hi, LEN_MAX, PGSZ in *. nia.
Qed.
Lemma nm_fresh : s_regions st !! rid = None.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @rid]).
  destruct (s_regions st !! rid) as [r0|] eqn:E; [| reflexivity]. exfalso.
  pose proof (ir_ids _ _ _ (proj1 INV) _ _ E) as H. unfold rid in H. lia.
Qed.
Lemma nm_keep q rq : s_regions st !! q = Some rq -> s_regions st2 !! q = Some rq.
Proof using X st L BL LS r INV. intros H. rewrite
  nm_lookup. destruct (N.eqb_spec q rid) as [->|]; [rewrite nm_fresh in H; discriminate| exact H]. Qed.
Lemma nm_frontier_old q rq : s_regions st !! q = Some rq -> frontier st q rq = r_len rq.
Proof using X st L BL LS INV Hcnt. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @Hcnt]). intros Hq. exact
  (frontier_full X st L q rq (proj1 INV) Hcnt Hq). Qed.
Lemma nm_event_pre : event_pre L (EMmap 0 len PROT_NONE MAPF).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]). left. split; [exact (brk_quiet_of _
  _ _ (proj1 INV))|]. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity| exact nm_len]. Qed.
End NEW_META.
Section BRK_GROW.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (rid : N) (off : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hbrk : c_brk (s_ctx st) = BrkLive rid off.
Hypothesis Hcnt : c_avail_meta_area_count (s_ctx st) = 0.
Let old : Z := conc st (rid, off).
Lemma bg_region : exists r, s_regions st !! rid = Some r /\ r_kind r = RKBrk /\ r_len r = off /\ ld_brk L = BPLive
  /\ ld_brkreg L = Some (r_base r, off) /\ 0 < r_base r /\ r_base r mod PGSZ = 0 /\ off mod PGSZ = 0 /\ 2 * PGSZ <= off
  /\ old = r_base r + off.
Proof using X st L BL LS rid off INV Hbrk. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @rid; @off; @INV; @Hbrk; @r;
  @old]).
  pose proof (ir_brk _ _ _ (proj1 INV)) as B. rewrite Hbrk in B. destruct B as [BP (r & Hr & K & E)].
  pose proof (ir_shape _ _ _ (proj1 INV) _ _ Hr) as (S1 & S2 & S3 & S4 & S5 & S6). destruct (S6 ltac:(left; exact K)) as [S7 S8].
  exists r. split; [exact Hr|]. split; [exact K|]. split; [exact E|]. split; [exact BP|].
  split; [rewrite <- E; apply (proj2 (ir_brkreg _ _ _ (proj1 INV) (r_base r) (r_len r))); exists rid, r; auto|].
  split; [exact S1|]. split; [exact S2|]. split; [rewrite <- E; exact S7|]. split; [rewrite <- E; exact S8|].
  unfold old, conc, get_region. rewrite Hr. reflexivity.
Qed.
Lemma bg_frontier_old q rq : s_regions st !! q = Some rq -> frontier st q rq = r_len rq.
Proof using X st L BL LS INV Hcnt. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @Hcnt]). intros Hq. exact
  (frontier_full X st L q rq (proj1 INV) Hcnt Hq). Qed.
Lemma bg_event_pre : event_pre L (EBrk (old + PGSZ)).
Proof using X st L BL LS rid off INV Hbrk. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @rid; @off; @INV; @Hbrk; @r]).
  destruct bg_region as (r & Hr & K & E & BP & BR & B0 & BM & OM & O2 & Eold).
  right. right. exists (r_base r), off. split; [exact BP|]. split; [exact BR|]. lia.
Qed.
End BRK_GROW.
Section BRK_FIRST.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (cur : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hbrk : c_brk (s_ctx st) = BrkUntried.
Hypothesis Hcnt : c_avail_meta_area_count (s_ctx st) = 0.
Let base : Z := round_up_pg cur.
Let rid := s_next_rid st.
Let st1 := fst (new_region RKBrk base (2 * PGSZ) st).
Let st2 := upd_ctx (fun c => set_avail_meta_area_count 1 (set_avail_meta_areas (Some (rid, PGSZ)) (set_brk (BrkLive rid (2 * PGSZ)) c))) st1.
Let st3 := adv st2 (rid, PGSZ).
Local Abbreviation bf_lookup := (ltac:(let T := type of
  (MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta.bf_lookup st cur) in let T := eval fold base rid st1 st2 st3
  in T in exact (MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta.bf_lookup st cur : T))).
Lemma bf_fresh : s_regions st !! rid = None.
Proof using X st L BL LS cur INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @cur; @INV; @rid]).
  destruct (s_regions st !! rid) as [r0|] eqn:E; [| reflexivity]. exfalso.
  pose proof (ir_ids _ _ _ (proj1 INV) _ _ E) as H. unfold rid in H. lia.
Qed.
Lemma bf_nobrk q rq : s_regions st !! q = Some rq -> r_kind rq <> RKBrk.
Proof using X st L BL LS INV Hbrk. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @Hbrk]). pose proof (ir_brk _ _ _
  (proj1 INV)) as B. rewrite Hbrk in B. destruct B as [_ NB]. apply NB. Qed.
Lemma bf_keep q rq : s_regions st !! q = Some rq -> s_regions st3 !! q = Some rq.
Proof using X st L BL LS cur INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @cur; @INV; @rid]). intros H. rewrite
  bf_lookup. destruct (N.eqb_spec q rid) as [->|]; [rewrite bf_fresh in H; discriminate| exact H]. Qed.
Lemma bf_frontier_old q rq : s_regions st !! q = Some rq -> frontier st q rq = r_len rq.
Proof using X st L BL LS INV Hcnt. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @Hcnt]). intros Hq. exact
  (frontier_full X st L q rq (proj1 INV) Hcnt Hq). Qed.
End BRK_FIRST.
End MI_WAMeta.

Module MI_WCreate.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc KInv MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit
  MallocngInvariant_ListsAndTreesAndMExt.MI_List MallocngInvariant_MGeom.MI_Geom MI_Pres4 MallocngSteps.MI_WKill.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Section CREATE.
Variables (X X' : extras) (st st' : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m p : aptr) (ai : Z) (mr' : meta).
Hypothesis INV : INVL X st L BL LS.
Hypothesis IDLE : In m (x_idle X).
Let sc' := m_sizeclass mr'.
Let last' := m_last_idx mr'.
Let cnt := last' + 1.
Let stride' := get_stride mr'.
Hypothesis SITE :
  (m_maplen mr' <> 0 /\ snd p = 0 /\ x_orph X = Some (fst p) /\ x_orph X' = None /\ x_pend X = None
     /\ exists r, s_regions st !! (fst p) = Some r /\ r_kind r = RKGroup /\ m_maplen mr' * 4096 = round_up_pg (r_len r)
        /\ snd p + UNIT + stride' * cnt <= m_maplen mr' * 4096)
  \/ (m_maplen mr' = 0 /\ x_pend X = Some p /\ x_pend X' = None /\ x_orph X' = x_orph X /\ x_orph X = None
     /\ exists pm ip bpm, s_slots st !! p = Some (pm, ip) /\ hosts st bpm pm /\ fst bpm = fst p /\ 0 <= ip <= m_last_idx (MR st pm)
        /\ p = (fst bpm, sstart (MR st pm) ip)
        /\ snd p + UNIT + stride' * cnt <= sstart (MR st pm) ip + get_stride (MR st pm)
        /\ sc' < m_sizeclass (MR st pm) < 48 /\ get_stride (MR st pm) = UNIT * size_class (m_sizeclass (MR st pm))
        /\ (exists v3, known st (fst p, snd p - 3) v3 /\ Z.land v3 31 = ip /\ 0 <= v3 < 256)
        /\ known st (fst p, snd p - 2) (byte_of ((snd p - snd bpm - UNIT) / UNIT) 0)
        /\ known st (fst p, snd p - 1) (byte_of ((snd p - snd bpm - UNIT) / UNIT) 1)
        /\ 0 <= (snd p - snd bpm - UNIT) / UNIT < 2^16).
Hypothesis E_metas : s_metas st' = <[m := mr']> (s_metas st).
Local Abbreviation C_MR_other := (MallocngStepsAndInvariant_AllocMeta_general.MI_WCreate.C_MR_other st st' m mr'
  E_metas).
Local Abbreviation C_MR_m := (MallocngStepsAndInvariant_AllocMeta_general.MI_WCreate.C_MR_m st st' m mr' E_metas).
Hypothesis E_groups : s_groups st' = <[p := mkGhdr (Some m) ai]> (s_groups st).
Local Abbreviation C_hosts := (MallocngStepsAndInvariant_AllocMeta_general.MI_WCreate.C_hosts st st' m p ai E_groups).
Let IR := proj1 INV.
Let IM := proj1 (proj2 (proj2 INV)).
Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).
Lemma m_meta0 : s_metas st !! m = Some meta0. Proof using X st L BL LS m INV IDLE. ltac2:(PinC.pin_clear [@X; @st; @L;
  @BL; @LS; @m; @INV; @IDLE; @IM; @SITE; @E_ctx; @E_slots; @X_part; @X_pend'; @R_masks; @R_stride; @R_sc; @E_usage;
  @E_usage_keys; @SH_hdr0; @SH_ghdr; @X_idle; @NOPART]). exact (proj1 (im_idle _ _ _ IM m IDLE)). Qed.
Lemma m_unlisted h : ~ In m (LS h). Proof using X st L BL LS m INV IDLE. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS;
  @m; @INV; @IDLE; @IM; @SITE; @E_ctx; @E_slots; @X_part; @X_pend'; @R_masks; @R_stride; @R_sc; @E_usage; @E_usage_keys;
  @SH_hdr0; @SH_ghdr; @X_idle; @NOPART]). intros H. apply (proj2 (im_idle _ _ _ IM m IDLE)). exists h. exact H. Qed.
Lemma MRm : MR st m = meta0. Proof using X st L BL LS m INV IDLE. unfold MR, get_meta_rec. rewrite m_meta0. reflexivity.
  Qed.
Lemma m_not_live : ~ live_group st m. Proof using X st L BL LS m INV IDLE. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS;
  @m; @INV; @IDLE; @SITE; @E_ctx; @E_slots; @X_part; @X_pend'; @R_masks; @R_stride; @R_sc; @E_usage; @E_usage_keys;
  @SH_hdr0; @SH_ghdr; @X_idle; @NOPART]). exact (idle_not_live _ _ _ _ _ INV m IDLE). Qed.
Lemma C_keys x : s_metas st' !! x <> None <-> s_metas st !! x <> None.

    Proof using X X' st st' L BL LS m p mr' INV IDLE SITE E_metas.
 rewrite E_metas. destruct (aptr_eq_dec x m)
  as [->|NE]; [rewrite lookup_insert_eq, m_meta0; split; discriminate| rewrite lookup_insert_ne by congruence; tauto].
  Qed.
Lemma p_free : s_groups st !! p = None.
Proof using X X' st L BL LS p mr' INV SITE. ltac2:(PinC.pin_clear [@X; @X'; @st; @L; @BL; @LS; @p; @mr'; @INV; @SITE;
  @IR; @IS; @IM; @E_ctx; @E_slots; @X_part; @X_pend'; @R_masks; @R_stride; @R_sc; @E_usage; @E_usage_keys; @SH_hdr0;
  @SH_ghdr; @X_idle; @NOPART]).
  destruct SITE as [(Hml & P0 & HO & _ & _ & r & Hr & Hk & _)|(Hml & HP & _ & _ & _ & pm & ip & bpm & Hs & Hpm & Hf & Hip & Ep & _)].
  - destruct (ir_orph _ _ _ IR _ HO) as (r' & _ & _ & NG). apply NG. reflexivity.
  - destruct Hpm as [aipm Hpm]. pose proof (is_part _ _ _ IS _ _ _ ip Hpm Hip) as P. cbn zeta in P.
    rewrite (slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ aipm Hpm)), <- Ep, HP in P. unfold one5 in P.
    destruct (s_groups st !! p) eqn:E; [| reflexivity]. exfalso. destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & nDE). apply nDE. split; [congruence| reflexivity].
Qed.
Lemma C_hosts_old b x : hosts st b x -> hosts st' b x.
Proof using X X' st st' L BL LS m p ai mr' INV SITE E_groups. intros H. apply C_hosts. destruct (aptr_eq_dec b p) as
  [->|NE];
  [| right; auto]. destruct H as [a H]. rewrite p_free in H. discriminate. Qed.
Lemma C_hosts_old_ne b x : hosts st b x -> x <> m.
Proof using X st L BL LS m INV IDLE. intros H ->. exact (m_not_live (ex_intro _ b H)). Qed.
Lemma C_MR_hosted b x : hosts st b x -> MR st' x = MR st x.
Proof using X st st' L BL LS m mr' INV IDLE E_metas. intros H. apply C_MR_other. exact (C_hosts_old_ne b x H). Qed.
Lemma gcnt_C sc0 : gcnt st' sc0 = (if sc' =? sc0 then cnt else 0) + gcnt st sc0.
Proof using X X' st st' L BL LS m p ai mr' INV IDLE SITE E_metas E_groups. ltac2:(PinC.pin_clear [@X; @X'; @st; @st';
  @L; @BL; @LS; @m; @p; @ai; @mr'; @INV; @IDLE; @SITE; @E_metas; @E_groups; @sc'; @cnt; @IM; @E_ctx; @E_slots; @X_part;
  @X_pend'; @R_masks; @R_stride; @R_sc; @E_usage; @E_usage_keys; @SH_hdr0; @SH_ghdr; @X_idle; @NOPART]).
  rewrite !gcnt_unfold, E_groups.
  rewrite (zsum_perm _ _ (Permutation_map (gterm st' sc0) (map_to_list_insert (s_groups st) p (mkGhdr (Some m) ai) p_free))). cbn.
  unfold gterm at 1. cbn. rewrite C_MR_m. fold sc' cnt. f_equal.
  f_equal. apply map_ext_in. intros [b hb] Hin. apply In_map_to_list_regions in Hin || (apply (proj2 (list_elem_of_In _ _)) in Hin; apply elem_of_map_to_list in Hin).
  unfold gterm. cbn. destruct (g_meta hb) as [x|] eqn:Ex; [| reflexivity].
  rewrite (C_MR_other x); [reflexivity|]. intros ->.
  destruct (im_hdr _ _ _ IM _ _ Hin) as (x' & Ex' & Hmem & _). rewrite Ex in Ex'. inversion Ex'. subst x'. rewrite MRm in Hmem. discriminate.
Qed.
End CREATE.
End MI_WCreate.

Module MI_WCreate2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc KInv MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit
    MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Section AG_TOP.
Variables (idle0 : list aptr) (st2 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m : aptr) (rid : N) (sc cnt needed ai : Z).
Let X := mkX (m :: idle0) [] None (Some rid) None.
Hypothesis INV : INVL X st2 L BL LS.
Let ml := Z.shiftr needed 12.
Let MC := fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c.
Let st3 := upd_ctx MC st2.
Let st4 := upd_meta m (m_set_maplen ml) st3.
Let IM := proj1 (proj2 (proj2 INV)).
Lemma top_MRm : MR st2 m = meta0.
Proof using idle0 st2 L BL LS m rid INV. ltac2:(PinC.pin_clear [@idle0; @st2; @L; @BL; @LS; @m; @rid; @INV; @IM]).
  unfold MR, get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))). reflexivity. Qed.
Lemma top_MR4 : MR st4 m = m_set_maplen ml meta0.
Proof using idle0 st2 L BL LS m rid needed INV. ltac2:(PinC.pin_clear [@idle0; @st2; @L; @BL; @LS; @m; @rid; @needed;
  @INV; @st4]). unfold st4, MR. rewrite get_meta_rec_upd_same. f_equal. exact top_MRm. Qed.
End AG_TOP.
Section AG_NESTED.
Variables (idle0 : list aptr) (st1 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m g bg : aptr) (aig idx sc cnt : Z).
Let p : aptr := (fst bg, sstart (MR st1 g) idx).
Let X := mkX (m :: idle0) [] (Some p) None None.
Hypothesis INV : INVL X st1 L BL LS.
Let IM := proj1 (proj2 (proj2 INV)).
Lemma nst_MRm : MR st1 m = meta0.
Proof using idle0 st1 L BL LS m g bg idx INV. ltac2:(PinC.pin_clear [@idle0; @st1; @L; @BL; @LS; @m; @g; @bg; @idx;
  @INV; @IM]). unfold MR, get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM m ltac:(left; reflexivity))). reflexivity. Qed.
End AG_NESTED.
Section CREATE63.
Variables (st3 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (g : aptr) (rid : N).
Let X := mkX [g] [] None (Some rid) None.
Let p : aptr := (rid, 0).
Hypothesis INV : INVL X st3 L BL LS.
Let IR := proj1 INV.
Let IM := proj1 (proj2 (proj2 INV)).
Lemma c63_MRg : MR st3 g = meta0.
Proof using st3 L BL LS g rid INV. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @INV; @IM]). unfold MR,
  get_meta_rec. rewrite (proj1 (im_idle _ _ _ IM g ltac:(left; reflexivity))). reflexivity. Qed.
Lemma c63_nogroup : s_groups st3 !! p = None.
Proof using st3 L BL LS g rid INV. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @INV; @IR]). destruct (ir_orph _
  _ _ IR rid eq_refl) as (r0 & _ & _ & NG). apply NG. reflexivity. Qed.
End CREATE63.
End MI_WCreate2.

Module MI_WEnframe2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc KInv MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit MallocngInvariant_MGeom.MI_Geom
  MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Section ENFRAME.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (g bg : aptr).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hg : hosts st bg g.
Let IM := proj1 (proj2 (proj2 INV)).
Lemma ef_gbase : gbase (MR st g) = bg. Proof. exact (hosts_gbase _ _ _ IM _ _ Hg). Qed.
End ENFRAME.
End MI_WEnframe2.

Module MI_WTry2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc KInv MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit
  MallocngInvariant_ListsAndTreesAndMExt.MI_List MI_Pres4.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Section HEADFACTS.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (sc : Z) (m : aptr).
Hypothesis INV : INVL X st L BL LS.
Hypothesis HA : active st sc = Some m.
Lemma hd_list : exists rest, LS (LActive sc) = m :: rest.
Proof using X st L BL LS sc m INV HA. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @sc; @m; @INV; @HA]).
  pose proof (il_head _ _ (proj1 (proj2 (proj2 (proj2 INV)))) (LActive sc)) as H. change (get_head st (LActive sc)) with (active st sc) in H. rewrite HA in H.
  destruct (LS (LActive sc)) as [|a rest]; cbn in H; [discriminate|]. inversion H. exists rest. reflexivity.
Qed.
Lemma hd_in : In m (LS (LActive sc)).
Proof using X st L BL LS sc m INV HA. destruct
  hd_list as [rest ->]. left. reflexivity. Qed.
Lemma hd_facts : 0 <= sc < 48 /\ m_sizeclass (MR st m) = sc /\ exists b ai, s_groups st !! b = Some (mkGhdr (Some m) ai).
Proof using X st L BL LS sc m INV HA. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @sc; @m; @INV; @HA]).
  destruct (il_active _ _ (proj1 (proj2 (proj2 (proj2 INV)))) sc m hd_in) as (A & [b [ai Hb]] & C). split; [exact A|]. split; [exact C|]. exists b, ai. exact Hb.
Qed.
Lemma hd_head : head_of (LS (LActive sc)) = Some m.
Proof using X st L BL LS sc m INV HA. destruct
  hd_list as [rest ->]. reflexivity. Qed.
Lemma hd_next : exists mn, m_next (MR st m) = Some mn /\ In mn (LS (LActive sc)).
Proof using X st L BL LS sc m INV HA. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @sc; @m; @INV; @HA]).
  destruct (lists_next_in st LS (old_lists _ _ _ _ _ INV) (LActive sc) m hd_in) as (y & Hy & E & _). exists y. auto.
Qed.
End HEADFACTS.
End MI_WTry2.

Module MI_WSlot.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc KInv MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit
    MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngStepsAndInvariant_AllocMeta_general.MI_WCreate2.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel MallocngStepsAndInvariant_AllocMeta_general.MI_WSlot.
Section FREE_IDLE.
Variables (idle : list aptr) (m : aptr) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Hypothesis INV : INVL (X_as (m :: idle)) st L BL LS.
Let IM := proj1 (proj2 (proj2 INV)).
Lemma fi_metas : s_metas st !! m = Some meta0.
Proof using idle m st L BL LS INV. ltac2:(PinC.pin_clear [@idle; @m; @st; @L; @BL; @LS; @INV; @IM]). exact (proj1
  (im_idle _ _ _ IM m ltac:(left; reflexivity))). Qed.
Lemma fi_put : put_meta m meta0 st = st.
Proof using idle m st L BL LS INV. unfold put_meta. apply
  set_metas_id. apply insert_id. exact fi_metas. Qed.
End FREE_IDLE.
Section FINISH.
Variables (idle : list aptr) (st2 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (m b : aptr) (ai last sc ml : Z).
Let X2 := mkX idle [] None None (Some m).
Hypothesis INV : INVL X2 st2 L BL LS.
Hypothesis HA : active st2 sc = None.
Let LS4 := fupd LS (LActive sc) (LS (LActive sc) ++ [m]).
Lemma fin_empty : LS (LActive sc) = [].
Proof using idle st2 L BL LS m sc INV HA. ltac2:(PinC.pin_clear [@idle; @st2; @L; @BL; @LS; @m; @sc; @INV; @HA]).
  pose proof (il_head _ _ (proj1 (proj2 (proj2 (proj2 INV)))) (LActive sc)) as HH. cbn in HH. rewrite HA in HH.
  destruct (LS (LActive sc)); [reflexivity| discriminate].
Qed.
Lemma fin_LS4 : LS4 (LActive sc) = [m].
Proof using idle st2 L BL LS m sc INV HA.
  unfold LS4. rewrite fupd_eq, fin_empty. reflexivity. Qed.
End FINISH.
End MI_WSlot.

Module MI_WSlot2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  asan_agrees_alloc_forced_only.Spec.STree MallocAnd3More.Malloc KInv MI_Tree MI_Inv_general.MI_Inv MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocngStepsAndInvariant_AllocMeta_general.MI_TF2 MallocngStepsAndInvariant_AllocMeta_general.MI_WSlot.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition REC_OK (SP : list aptr -> Z -> Z -> mstate -> mled -> list blk -> mstate -> Z -> mled -> (lhead -> list aptr)
  -> Prop)
    (T : Type) (rec : mstate -> Z -> Z -> (mstate -> Z -> M T) -> M T -> M T)
    (sc : Z) (Post : mled -> T -> Prop) : Prop :=
  forall j idle st L BL LS req (k : mstate -> Z -> M T) bail,
  sc < j < 48 ->
  INVL (X_as idle) st L BL LS -> TF0 st -> NoDup idle -> 0 <= req -> req + IB <= UNIT * size_class j ->
  (forall st1 idx L1 LS1, SP idle j req st L BL st1 idx L1 LS1 -> ftree L1 (k st1 idx) Post) ->
  ftree L (rec st j req k bail) Post.
End MI_WSlot2.
