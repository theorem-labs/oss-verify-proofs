(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Cnt.v, SHA-256
   e2877f5c779e3065492f10501e8391c24a96610be0a9f6c082341474969db185; the items that hold data of
   asan_agrees_alloc_forced_only/Spec/LB_Cnt.v; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Cnt_data.v, SHA-256
   646fabd7365e0c47f5440d3f9cb63cb03fd0c3eb1c2351f68d929d0fe660176d; with the module paths of this target. *)
(* 2 modules: data of the program that stood in LB_WNtfAnd7More.LB_Cnt (LB_Cnt, LB_Cnt_2). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation Vectors.FinFun.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More
  KInv
  MI_Inv MI_KitAnd2More MallocngInvariant_ListsAndTreesAndMExt LB_Inv RSimProgAnd5More LB_Bound MI_CntAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.

Module LB_Cnt.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun stdpp.gmap MallocAnd3More.Malloc KInv MI_Inv_general.MI_Inv MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocngInvariant_ListsAndTreesAndMExt.MI_List MallocAnd3More.LB_Tables LB_Inv RSimProgAnd5More.LB_Sum LB_Bound.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section SLOTS.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Hypothesis INV : INVL X st L BL LS.
Let IG : inv_G X st LS := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Lemma nstd_le_gcnt c : 0 <= c < 48 -> nstd st c * cmax c <= gcnt st c.
Proof.
  intros Hc. unfold nstd. rewrite zcount_eq_zsum, gcnt_gmetas.
  transitivity (zsum (map (fun mb => if (cls st (fst mb) =? c) && stdg st (fst mb) then cmax c else 0) (gmetas st))).
  - induction (gmetas st) as [|mb l IH]; [cbn; lia|]. cbn [map]. rewrite !zsum_cons. destruct (_ && _); lia.
  - apply zsum_map_le. intros [m b] Hin. cbn. unfold cls, stdg, cls.
    apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)).
    destruct (Z.eqb_spec (m_sizeclass (MR st m)) c) as [E|NE]; cbn; [| lia]. subst c.
    destruct (Z.eqb_spec (cnt_of (MR st m)) (cmax (m_sizeclass (MR st m)))) as [E2|NE2]; cbn; [| unfold cnt_of in *; lia].
    destruct (get_stride (MR st m) =? S_ (m_sizeclass (MR st m))); unfold cnt_of in *; lia.
Qed.
End SLOTS.
Section CAPS.
Variables (P : Z -> Z).
Lemma HOSTSTD_guest c' : 0 <= c' <= 6 -> HOSTSTD P c' = 0.
Proof.
  intros Hc. unfold HOSTSTD. transitivity (zsum (map (fun _ : Z => 0) guests)); [| rewrite zsum_map_const; lia].
  apply zsum_map_ext. intros g Hg. assert (G : 0 <= g <= 6) by (unfold guests in Hg; cbn in Hg; lia).
  destruct (tab_host_small g G) as (_ & BH & _). destruct (Z.eqb_spec (bighost g) c'); [lia| reflexivity].
Qed.
End CAPS.
End LB_Cnt.

Module LB_Cnt_2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun stdpp.gmap MallocAnd3More.Malloc KInv MI_Inv_general.MI_Inv MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocngInvariant_ListsAndTreesAndMExt.MI_List MI_CntAnd2More.LB_Tables_data.LB_Tables MallocAnd3More.LB_Tables
    LB_Inv.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import LB_Cnt.
Section CAPS.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z).
Local Abbreviation HOSTSTD_guest := (LB_Cnt.HOSTSTD_guest P).
Hypothesis INV : INVL X st L BL LS.
Hypothesis HAQ : AQ st BL P.
Lemma nstd_cap c' : 0 <= c' <= 6 -> nstd st c' <= (CAP0 P c' + 32) / cmax c'.
Proof.
  intros Hc. pose proof (nstd_le_gcnt X st L BL LS INV c' ltac:(lia)) as N1. pose proof (aq_slots _ _ _ HAQ c' ltac:(lia)) as A2.
  unfold CAP in A2. rewrite (HOSTSTD_guest c' Hc) in A2. pose proof (tab_basic_ok c' ltac:(lia)) as (_ & CM & _).
  apply Z.div_le_lower_bound; lia.
Qed.
End CAPS.
End LB_Cnt_2.
