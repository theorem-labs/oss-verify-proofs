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
   asan_agrees_alloc_forced_only/Spec/MallocngStepsAndInvariant_AllocMeta.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/MallocngStepsAndInvariant_AllocMeta_general.v, SHA-256
   f438de5cfe08c707e4aa988ed7c20c585c535ee97b0dccddc1f7b2fcdacfef4a; with the module paths of this target. *)
(* 15 modules: definitions, lemmas and tactics that hold no data of the program, from
   MallocngStepsAndInvariant_AllocMeta (MI_WGroup, MI_TF2, MI_Ledger, MI_WAMeta, MI_WAMeta2, MI_WCreate, MI_WCreate2,
   MI_WEnframe, MI_WEnframe2, MI_WTry, MI_WTry2, MI_WSlot, MI_WSlot2, MI_Sim, MI_Contracts). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  KInv MI_Tree MI_KitAnd2More MallocngInvariant_ListsAndTreesAndMExt MI_Pres4 MI_WFree2And2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Cnt_general MI_Inv_general.

Module MI_WGroup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MI_Inv_general.MI_Inv MI_KitAnd2More.MI_Kit MI_WFree2And2More.MI_WFree2.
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
Definition TF (st : mstate) : Prop :=
  forall rid sh o v t, s_shadow st !! rid = Some sh -> r_cells sh !! o = Some (v, t) -> t = s_tick st -> 12 <= o mod 16.
Definition TKS (st : mstate) (T : N) : Prop :=
  forall rid sh, s_shadow st !! rid = Some sh ->
      (forall o w t, r_cells sh !! o = Some (w, t) -> 0 <= w < 256 /\ (t <= T)%N)
      /\ (forall u hl ch, r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= T)%N)
      /\ (forall pg t, r_havp sh !! pg = Some t -> (t <= T)%N).
Definition DOMS (st0 st : mstate) : Prop :=
  forall rid sh, s_shadow st !! rid = Some sh -> exists r, s_regions st0 !! rid = Some r /\ r_kind r = RKGroup.
Lemma get_shadow_cells_some st rid o c : r_cells (get_shadow st rid) !! o = Some c -> exists sh, s_shadow st !! rid = Some sh /\ r_cells sh !! o = Some c.
Proof.
  unfold get_shadow. destruct (s_shadow st !! rid) as [sh|] eqn:E; cbn; [intros H; exists sh; auto|]. rewrite lookup_empty. discriminate.
Qed.
Lemma TF_wr8 st q v : TF st -> 12 <= snd q mod 16 -> TF (wr8 q v st).
Proof.
  intros H Hq rid sh o w t. rewrite (wr8_shadow_lookup st q v rid). destruct (N.eqb_spec rid (fst q)) as [->|NE]; [| apply H].
  intros E. inversion E. subst sh. cbn. destruct (Z.eq_dec o (snd q)) as [->|NEo].
  - rewrite lookup_insert_eq. intros _ _. exact Hq.
  - rewrite lookup_insert_ne by congruence. intros Ho Et. destruct (get_shadow_cells_some _ _ _ _ Ho) as (sh0 & Hs0 & Ho0). exact (H _ _ _ _ _ Hs0 Ho0 Et).
Qed.
Lemma DOMS_wr8 st0 st q v : DOMS st0 st -> (exists r, s_regions st0 !! fst q = Some r /\ r_kind r = RKGroup) -> DOMS st0 (wr8 q v st).
Proof. intros D Hq. unfold DOMS. apply (wr8_dom st q v (fun rid => exists r, s_regions st0 !! rid = Some r /\ r_kind r = RKGroup) D Hq). Qed.
Fixpoint wrs (l : list (aptr * Z)) (st : mstate) : mstate :=
  match l with [] => st | (q, v) :: l' => wrs l' (wr8 q v st) end.
Lemma wrs_DOMS l st0 st : DOMS st0 st -> (forall q, In q (map fst l) -> exists r, s_regions st0 !! fst q = Some r /\ r_kind r = RKGroup) -> DOMS st0 (wrs l st).
Proof using . ltac2:(PinC.pin_clear [@st; @q]).
  revert st. induction l as [|[q v] l IH]; intros st D H; cbn; [exact D|].
  apply IH; [apply DOMS_wr8; [exact D| apply H; left; reflexivity]| intros q' Hq'; apply H; right; exact Hq'].
Qed.
Lemma wrs_TF l st : TF st -> (forall q, In q (map fst l) -> 12 <= snd q mod 16) -> TF (wrs l st).
Proof using . ltac2:(PinC.pin_clear [@st; @q]).
  revert st. induction l as [|[q v] l IH]; intros st H Hl; cbn; [exact H|].
  apply IH; [apply TF_wr8; [exact H| apply Hl; left; reflexivity]| intros q' Hq'; apply Hl; right; exact Hq'].
Qed.
Fixpoint zlist (p : aptr) (size : Z) (i : Z) (n : nat) : list (aptr * Z) :=
  match n with O => [] | S n' => (aadd p (UNIT + i * size - 4), 0) :: zlist p size (i + 1) n' end.
Lemma in_zlist p size q : forall n i, In q (map fst (zlist p size i n)) <-> exists k, i <= k < i + Z.of_nat n /\ q = aadd p (UNIT + k * size - 4).
Proof.
  induction n as [|n IH]; intros i; cbn.
  - split; [tauto| intros (k & Hk & _); lia].
  - rewrite IH. split.
    + intros [<-|(k & Hk & ->)]; [exists i; split; [lia| reflexivity]| exists k; split; [lia| reflexivity]].
    + intros (k & Hk & ->). destruct (Z.eq_dec k i) as [->|NE]; [left; reflexivity| right; exists k; split; [lia| reflexivity]].
Qed.
Lemma zlist_split p size i n k : i <= k < i + Z.of_nat n ->
  exists l1 l2, zlist p size i n = l1 ++ (aadd p (UNIT + k * size - 4), 0) :: l2
    /\ (forall q, In q (map fst l2) -> exists k', k < k' < i + Z.of_nat n /\ q = aadd p (UNIT + k' * size - 4)).
Proof.
  revert i. induction n as [|n IH]; intros i Hk; [cbn in Hk; lia|].
  cbn. destruct (Z.eq_dec k i) as [->|NE].
  - exists [], (zlist p size (i + 1) n). split; [reflexivity|]. intros q Hq. apply in_zlist in Hq as (k' & Hk' & ->). exists k'. split; [lia| reflexivity].
  - destruct (IH (i + 1) ltac:(lia)) as (l1 & l2 & E & H). exists ((aadd p (UNIT + i * size - 4), 0) :: l1), l2.
    rewrite E. split; [reflexivity|]. intros q Hq. destruct (H q Hq) as (k' & Hk' & ->). exists k'. split; [lia| reflexivity].
Qed.
Section NL.
Variables (st : mstate).
Variables (g bg : aptr) (aig idx j size cnt : Z).
Hypothesis Hg : s_groups st !! bg = Some (mkGhdr (Some g) aig).
Lemma g_hosts : hosts st bg g. Proof using st g bg aig Hg. exists aig.
  exact Hg. Qed.
Lemma res16 a d : a mod 16 = 0 -> (a + d) mod 16 = d mod 16.
Proof using st g bg idx size. ltac2:(PinC.pin_clear [@st; @g; @bg; @idx; @size]). intros H. rewrite Z.add_mod, H,
  Z.add_0_l, Z.mod_mod by lia. reflexivity. Qed.
End NL.
End MI_WGroup.

Module MI_TF2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning MI_KitAnd2More.MI_Kit MI_WGroup.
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
Definition TW (st : mstate) (P : aptr -> Prop) : Prop :=
  forall rid sh o v t, s_shadow st !! rid = Some sh -> r_cells sh !! o = Some (v, t) -> t = s_tick st -> P (rid, o).
Definition TF0 (st : mstate) : Prop :=
  forall rid sh o v t, s_shadow st !! rid = Some sh -> r_cells sh !! o = Some (v, t) -> (t < s_tick st)%N.
Lemma TF0_TW st P : TF0 st -> TW st P.
Proof. intros H rid sh o v t Hs Hc Ht. exfalso. pose proof (H rid sh o v t Hs Hc). lia. Qed.
Lemma TW_mono st (P P' : aptr -> Prop) : (forall q, P q -> P' q) -> TW st P -> TW st P'.
Proof. intros HP H rid sh o v t Hs Hc Ht. apply HP. eapply H; eassumption. Qed.
Lemma TW_ctrl st st' P : s_shadow st' = s_shadow st -> s_tick st' = s_tick st -> TW st P -> TW st' P.
Proof. intros E1 E2 H rid sh o v t Hs Hc Ht. rewrite E1 in Hs. rewrite E2 in Ht. eapply H; eassumption. Qed.
Lemma TF0_ctrl st st' : s_shadow st' = s_shadow st -> s_tick st' = s_tick st -> TF0 st -> TF0 st'.
Proof. intros E1 E2 H rid sh o v t Hs Hc. rewrite E1 in Hs. rewrite E2. eapply H; eassumption. Qed.
Lemma TF0_tick_new st t : TKS st (s_tick st) -> (s_tick st < t)%N -> TF0 (set_tick t st).
Proof.
  intros TK Ht rid sh o v tk Hs Hc. cbn in Hs |- *. destruct (TK rid sh Hs) as (C & _ & _). destruct (C o v tk Hc) as [_ Hle]. lia.
Qed.
End MI_TF2.

Module MI_Ledger.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning KInv
  MI_Inv_general.MI_Inv MI_KitAnd2More.MI_Kit MI_WFree2And2More.MI_WFree2.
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
Lemma In_map_to_list_regions st rid r : In (rid, r) (map_to_list (s_regions st)) <-> s_regions st !! rid = Some r.
Proof.
  split.
  - intros H. apply elem_of_map_to_list. apply list_elem_of_In. exact H.
  - intros H. apply (proj1 (list_elem_of_In _ _)). apply elem_of_map_to_list. exact H.
Qed.
Lemma forallb_ext {A} (f : A -> bool) l1 l2 : (forall x, In x l1 <-> In x l2) -> forallb f l1 = forallb f l2.
Proof using .
  intros H. destruct (forallb f l1) eqn:E1; destruct (forallb f l2) eqn:E2; try reflexivity.
  - rewrite forallb_forall in E1. assert (E2' : forallb f l2 = true) by (apply forallb_forall; intros x Hx; apply E1; apply H; exact Hx). congruence.
  - rewrite forallb_forall in E2. assert (E1' : forallb f l1 = true) by (apply forallb_forall; intros x Hx; apply E2; apply H; exact Hx). congruence.
Qed.
Lemma mmap_ok_facts atop live len r :
  mmap_answer_ok atop live len r = true -> is_err r = false ->
  0 < r /\ r mod PGSZ = 0 /\ r + round_up_pg len <= atop /\ ranges_free live r (round_up_pg len) = true.
Proof.
  unfold mmap_answer_ok, is_errno_form, is_err. intros H E.
  apply Bool.orb_true_iff in H. destruct H as [H|H].
  - apply Bool.andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.ltb_ge in E. unfold TWO64 in *. lia.
  - apply Bool.andb_true_iff in H as [H H4]. apply Bool.andb_true_iff in H as [H H3]. apply Bool.andb_true_iff in H as [H1 H2].
    apply Z.ltb_lt in H1. apply Z.eqb_eq in H2. apply Z.leb_le in H3. auto.
Qed.
Lemma regions_insert_perm (st : mstate) rid r (F : N * region -> bool) :
  s_regions st !! rid = None ->
  Permutation (List.filter F (map_to_list (<[rid := r]> (s_regions st)))) (List.filter F ((rid, r) :: map_to_list (s_regions st))).
Proof. intros H. apply perm_filter. apply map_to_list_insert. exact H. Qed.
Section RANGES.
Variables (X : extras) (st : mstate) (L : mled).
Hypothesis IR : inv_R X st L.
Lemma lranges_iff x : In x (lranges L) <-> In x (live_ranges st).
Proof using X st L IR. ltac2:(PinC.pin_clear [@X; @st; @L; @IR; @rid; @r]).
  unfold lranges, live_ranges. rewrite (proj1 (ir_resv _ _ _ IR)). rewrite !in_app_iff. split.
  - intros [H|[H|[H|H]]]; [left; exact H| right| right| right].
    + apply in_map_iff in H as ([b l] & <- & Hg). cbn.
      pose proof (Permutation_in _ (ir_groups _ _ _ IR) Hg) as Hin. apply in_map_iff in Hin as ([rid r] & E & Hf). cbn in E. inversion E. subst.
      apply filter_In in Hf as [Hf Hk]. cbn in Hk. apply in_map_iff. exists (rid, r). split; [| exact Hf].
      cbn. unfold region_live_range. destruct (r_kind r); try discriminate; reflexivity.
    + apply in_map_iff in H as ([[b l] kk] & <- & Hm). cbn.
      pose proof (Permutation_in _ (ir_metas _ _ _ IR) Hm) as Hin. apply in_map_iff in Hin as ([rid r] & E & Hf). cbn in E. inversion E. subst.
      apply filter_In in Hf as [Hf Hk]. cbn in Hk. apply in_map_iff. exists (rid, r). split; [| exact Hf].
      cbn. unfold region_live_range. destruct (r_kind r); try discriminate; reflexivity.
    + destruct (ld_brkreg L) as [[b l]|] eqn:EB; [| destruct H]. destruct H as [<-|[]].
      destruct (proj1 (ir_brkreg _ _ _ IR b l) EB) as (rid & r & Hr & Hk & <- & <-).
      apply in_map_iff. exists (rid, r). split; [| apply In_map_to_list_regions; exact Hr].
      cbn. unfold region_live_range. rewrite Hk. reflexivity.
  - intros [H|H]; [left; exact H| right].
    apply in_map_iff in H as ([rid r] & <- & Hin). cbn. apply In_map_to_list_regions in Hin.
    unfold region_live_range. destruct (r_kind r) eqn:Hk.
    + right. right. rewrite (proj2 (ir_brkreg _ _ _ IR (r_base r) (r_len r))); [left; reflexivity| exists rid, r; auto].
    + right. left.
      assert (Hf : In (rid, r) (List.filter (fun kr : N * region => match r_kind (snd kr) with RKMeta => true | _ => false end) (map_to_list (s_regions st)))).
      { apply filter_In. split; [apply In_map_to_list_regions; exact Hin| cbn; rewrite Hk; reflexivity]. }
      pose proof (in_map (fun kr : N * region => (r_base (snd kr), r_len (snd kr), frontier st (fst kr) (snd kr) / PGSZ - 1)) _ _ Hf) as Hm.
      pose proof (Permutation_in _ (Permutation_sym (ir_metas _ _ _ IR)) Hm) as Hm'.
      apply in_map_iff. eexists. split; [| exact Hm']. reflexivity.
    + left.
      assert (Hf : In (rid, r) (List.filter (fun kr : N * region => match r_kind (snd kr) with RKGroup => true | _ => false end) (map_to_list (s_regions st)))).
      { apply filter_In. split; [apply In_map_to_list_regions; exact Hin| cbn; rewrite Hk; reflexivity]. }
      pose proof (in_map (fun kr : N * region => (r_base (snd kr), r_len (snd kr))) _ _ Hf) as Hm.
      pose proof (Permutation_in _ (Permutation_sym (ir_groups _ _ _ IR)) Hm) as Hm'.
      apply in_map_iff. eexists. split; [| exact Hm']. reflexivity.
Qed.
Lemma ranges_free_eq a n : ranges_free (lranges L) a n = ranges_free (live_ranges st) a n.
Proof using X st L IR. unfold ranges_free. apply forallb_ext. apply
  lranges_iff. Qed.
Lemma brk_pages_ok_eq lo len : lbrk_pages_ok L lo len = brk_pages_ok st lo len.
Proof using X st L IR. ltac2:(PinC.pin_clear [@X; @st; @L; @IR]). unfold lbrk_pages_ok, brk_pages_ok. rewrite
  ranges_free_eq, (proj1 (proj2 (ir_resv _ _ _ IR))). reflexivity. Qed.
Lemma ranges_free_regions a n rid r : ranges_free (live_ranges st) a n = true -> s_regions st !! rid = Some r ->
  let '(b, l) := region_live_range r in a + n <= b \/ b + l <= a.
Proof using st. ltac2:(PinC.pin_clear [@st; @r; @rid]).
  intros H Hr. unfold ranges_free in H. rewrite forallb_forall in H.
  specialize (H (region_live_range r)). destruct (region_live_range r) as [b l] eqn:E.
  assert (Hin : In (b, l) (live_ranges st)).
  { unfold live_ranges. apply in_app_iff. right. apply in_map_iff. exists (rid, r). rewrite <- E. split; [reflexivity| apply In_map_to_list_regions; exact Hr]. }
  specialize (H Hin). cbn in H. unfold iv_disjoint in H. apply Bool.orb_true_iff in H. destruct H as [H|H]; [apply Z.leb_le in H| apply Z.leb_le in H]; lia.
Qed.
End RANGES.
Section NEW_GROUP_REGION.
Variables (st : mstate) (r len : Z).
Let rid := s_next_rid st.
Let st' := fst (new_region RKGroup r len st).
Lemma ng_lookup q : s_regions st' !! q = if (q =? rid)%N then Some (mkRegion RKGroup r len) else s_regions st !! q.
Proof using st r len. unfold st'. apply lookup_new_region. Qed.
Lemma ng_some q rq : s_regions st' !! q = Some rq -> (q = rid /\ rq = mkRegion RKGroup r len) \/ (q <> rid /\ s_regions st !! q = Some rq).
Proof using st r len. rewrite ng_lookup. destruct (N.eqb_spec q rid) as
  [->|NE]; [intros H; inversion H; auto| auto]. Qed.
Lemma ng_frontier q rq : frontier st' q rq = frontier st q rq. Proof using st r len. ltac2:(PinC.pin_clear [@st; @r;
  @len]). reflexivity. Qed.
End NEW_GROUP_REGION.
End MI_Ledger.

Module MI_WAMeta.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning KInv
  MI_Inv_general.MI_Inv MI_KitAnd2More.MI_Kit MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_WFree2And2More.MI_WFree2.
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
Record AM_frame (st st1 : mstate) : Prop := mkAMF {
  amf_groups : s_groups st1 = s_groups st;
  amf_slots : s_slots st1 = s_slots st;
  amf_shadow : s_shadow st1 = s_shadow st;
  amf_tick : s_tick st1 = s_tick st;
  amf_active : forall sc, active st1 sc = active st sc;
  amf_usage : forall sc, usage st1 sc = usage st sc;
  amf_bounces : c_bounces (s_ctx st1) = c_bounces (s_ctx st);
  amf_seq : c_seq (s_ctx st1) = c_seq (s_ctx st);
  amf_mc : c_mmap_counter (s_ctx st1) = c_mmap_counter (s_ctx st);
  amf_regions : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKGroup -> s_regions st1 !! rid = Some r;
  amf_next_rid : (s_next_rid st <= s_next_rid st1)%N;
  amf_ssec : s_secret st1 = s_secret st
}.
Lemma amf_refl st : AM_frame st st.
Proof. constructor; auto; first [reflexivity| lia]. Qed.
Lemma amf_trans a b c : AM_frame a b -> AM_frame b c -> AM_frame a c.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11] [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11]; constructor; try congruence.
  - intros rid r H K. apply B10; [| exact K]. apply A10; assumption.
  - clear -A11 B11. eapply N.le_trans; eassumption.
Qed.
Record L_frame (L L1 : mled) : Prop := mkLF {
  lf_groups : ld_groups L1 = ld_groups L;
  lf_live : ld_live L1 = ld_live L;
  lf_resv : ld_resv L1 = ld_resv L;
  lf_atop : ld_atop L1 = ld_atop L
}.
Lemma lf_refl L : L_frame L L. Proof. constructor; reflexivity. Qed.
Lemma inv_SH_view' st st' BL :
  s_shadow st' = s_shadow st -> s_tick st' = s_tick st ->
  (forall rid r, s_regions st !! rid = Some r -> r_kind r = RKGroup -> s_regions st' !! rid = Some r) ->
  s_groups st' = s_groups st -> s_slots st' = s_slots st -> s_metas st' = s_metas st ->
  inv_SH st BL -> inv_SH st' BL.
Proof.
  intros SH TK HR HG HS HM I.
  pose proof (inv_SH_view st (set_regions (s_regions st) st') BL SH TK eq_refl HG HS) as V.
  assert (ME : forall x, MR (set_regions (s_regions st) st') x = MR st x) by (intros; apply MR_ext; exact HM).
  specialize (V ltac:(intros; rewrite ME; reflexivity) ltac:(intros; rewrite ME; reflexivity) ltac:(intros; rewrite ME; reflexivity) ltac:(intros; rewrite ME; reflexivity) I).
  destruct V as [D1 D2 D3 D4 D5 D6]; constructor; try assumption.
  intros rid sh H. destruct (D1 rid sh H) as (r & Hr & K). exists r. split; [apply HR; assumption| exact K].
Qed.
Lemma mslot_succ a k : aadd (mslot a k) META_SIZE = mslot a (k + 1).
Proof. unfold mslot, aadd, META_SIZE. cbn. f_equal. lia. Qed.
Definition adv (st : mstate) (p : aptr) : mstate :=
  upd_ctx (fun c => set_avail_meta_areas (Some (aadd p 4096)) (set_avail_meta_area_count (c_avail_meta_area_count c - 1) c)) st.
Definition carve_rest (s : mstate) (p : aptr) : mstate :=
  let st2 := match c_meta_area_tail (ctx s) with
             | Some tl => set_areas (<[tl := match (s_areas s) !! tl with
                                              | Some a => mkArea (a_check a) (Some p) (a_nslots a)
                                              | None => mkArea 0 (Some p) 0 end]> (s_areas s)) s
             | None => upd_ctx (set_meta_area_head (Some p)) s
             end in
  let st3 := upd_ctx (set_meta_area_tail (Some p)) st2 in
  let old := default (mkArea 0 None 0) ((s_areas st3) !! p) in
  let st4 := set_areas (<[p := mkArea (c_secret (ctx st3)) (a_next old) NSLOTS]> (s_areas st3)) st3 in
  upd_ctx (fun c => set_avail_meta (Some (aadd p AREA_HDR)) (set_avail_meta_count NSLOTS c)) st4.
Lemma am_carve_eq {T} st p (k : mstate -> optr -> M T) bail : am_carve st p k bail = am_take (carve_rest (adv st p) p) k bail.
Proof. reflexivity. Qed.
Section CARVE.
Variables (s : mstate) (p : aptr).
Definition cr_areas : gmap aptr area :=
  match c_meta_area_tail (ctx s) with
  | Some tl => <[p := mkArea (c_secret (ctx s)) None NSLOTS]>
                 (<[tl := match (s_areas s) !! tl with Some a => mkArea (a_check a) (Some p) (a_nslots a) | None => mkArea 0 (Some p) 0 end]> (s_areas s))
  | None => <[p := mkArea (c_secret (ctx s)) None NSLOTS]> (s_areas s)
  end.
Definition cr_head : optr := match c_meta_area_tail (ctx s) with Some _ => c_meta_area_head (ctx s) | None => Some p end.
Lemma cr_areas_lookup a : cr_areas !! a =
  if aptr_eqb a p then Some (mkArea (c_secret (ctx s)) None NSLOTS)
  else match c_meta_area_tail (ctx s) with
       | Some tl => if aptr_eqb a tl then Some (match (s_areas s) !! tl with Some ar => mkArea (a_check ar) (Some p) (a_nslots ar) | None => mkArea 0 (Some p) 0 end)
                    else s_areas s !! a
       | None => s_areas s !! a
       end.
Proof using s p. ltac2:(PinC.pin_clear [@s; @p; @a]).
  unfold cr_areas. destruct (c_meta_area_tail (ctx s)) as [tl|] eqn:ET.
  - destruct (aptr_eqb_spec a p) as [->|NE]; [rewrite lookup_insert_eq; reflexivity|]. rewrite lookup_insert_ne by congruence.
    destruct (aptr_eqb_spec a tl) as [->|NE2]; [rewrite lookup_insert_eq; reflexivity|]. rewrite lookup_insert_ne by congruence. reflexivity.
  - destruct (aptr_eqb_spec a p) as [->|NE]; [rewrite lookup_insert_eq; reflexivity|]. rewrite lookup_insert_ne by congruence. reflexivity.
Qed.
Lemma mslot0 : aadd p AREA_HDR = mslot p (NSLOTS - NSLOTS).
Proof using p. ltac2:(PinC.pin_clear [@p]). unfold mslot, aadd. f_equal. Qed.
End CARVE.
Lemma frontier_full X st L rid r :
  inv_R X st L -> c_avail_meta_area_count (s_ctx st) = 0 -> s_regions st !! rid = Some r -> frontier st rid r = r_len r.
Proof.
  intros IR Hc Hr. unfold frontier. destruct (c_avail_meta_areas (s_ctx st)) as [[q off]|] eqn:E; [| reflexivity].
  destruct (N.eqb_spec q rid) as [->|NE]; [| reflexivity].
  destruct (ir_cursor _ _ _ IR) as (_ & _ & C3). destruct (C3 _ _ E) as (r' & Hr' & _ & _ & _ & Eq & _).
  rewrite Hr in Hr'. inversion Hr'. subst r'. rewrite Hc in Eq. lia.
Qed.
Section META_ADV.
Variables (st : mstate) (rid : N) (off : Z).
Hypothesis Hcur : c_avail_meta_areas (s_ctx st) = Some (rid, off).
Let p : aptr := (rid, off).
Let st' := adv st p.
Lemma ma_frontier q rq : frontier st q rq = if (rid =? q)%N then off else r_len rq.
Proof using st rid off Hcur. unfold frontier. rewrite Hcur.
  reflexivity. Qed.
Lemma ma_frontier' q rq : frontier st' q rq = if (rid =? q)%N then off + 4096 else r_len rq.
Proof using st rid off. ltac2:(PinC.pin_clear [@st; @rid; @off; @st']). unfold frontier, st', adv. cbn. reflexivity.
  Qed.
End META_ADV.
Lemma round_up_pg_mod x : round_up_pg x mod PGSZ = 0.
Proof.
  unfold round_up_pg, PGSZ. change (4096 - 1) with (Z.ones 12). rewrite Z.land_ones by lia. change (2 ^ 12) with 4096.
  pose proof (Z.div_mod (-x) 4096 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (-x) 4096 ltac:(lia)) as B.
  replace (x + (- x) mod 4096) with ((- ((- x) / 4096)) * 4096) by lia. apply Z_mod_mult.
Qed.
Lemma round_up_pg_id x : x mod PGSZ = 0 -> round_up_pg x = x.
Proof.
  intros H. unfold round_up_pg. unfold PGSZ in *. change (4096 - 1) with (Z.ones 12). rewrite Z.land_ones by lia. change (2 ^ 12) with 4096.
  pose proof (Z.div_mod x 4096 ltac:(lia)) as D. rewrite H in D.
  replace (- x) with ((- (x / 4096)) * 4096) by lia. rewrite Z_mod_mult. lia.
Qed.
Lemma brk_pages_ok_facts st lo len :
  brk_pages_ok st lo len = true -> 0 < lo /\ lo + len <= s_atop st /\ ranges_free (live_ranges st) lo len = true.
Proof.
  unfold brk_pages_ok. intros H. apply Bool.andb_true_iff in H as [H H3]. apply Bool.andb_true_iff in H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.leb_le in H2. auto.
Qed.
Lemma regions_update_perm (st : mstate) rid r r' (F : N * region -> bool) :
  s_regions st !! rid = Some r -> F (rid, r) = false -> F (rid, r') = false ->
  Permutation (List.filter F (map_to_list (s_regions st))) (List.filter F (map_to_list (<[rid := r']> (s_regions st)))).
Proof.
  intros H F1 F2.
  eapply Permutation_trans; [apply perm_filter; apply Permutation_sym; apply (map_to_list_delete _ _ _ H)|].
  eapply Permutation_trans; [| apply perm_filter; apply (map_to_list_delete _ rid r'); rewrite lookup_insert_eq; reflexivity].
  cbn. rewrite F1, F2. rewrite delete_insert_eq. apply Permutation_refl.
Qed.
Section NEW_META.
Variables (st : mstate) (r : Z).
Let n : Z := Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)).
Let len : Z := n * PGSZ.
Let rid := s_next_rid st.
Let st1 := fst (new_region RKMeta r len st).
Let st2 := upd_ctx (fun c => set_meta_alloc_shift (c_meta_alloc_shift c + 1)
                              (set_avail_meta_area_count (n - 1) (set_avail_meta_areas (Some (rid, PGSZ)) c))) st1.
Lemma nm_lookup q : s_regions st2 !! q = if (q =? rid)%N then Some (mkRegion RKMeta r len) else s_regions st !! q.
Proof using st r. unfold st2, st1. cbn -[new_region]. apply
  lookup_new_region. Qed.
Lemma nm_some q rq : s_regions st2 !! q = Some rq -> (q = rid /\ rq = mkRegion RKMeta r len) \/ (q <> rid /\ s_regions st !! q = Some rq).
Proof using st r. rewrite nm_lookup. destruct (N.eqb_spec q rid) as [->|NE];
  [intros H; inversion H; auto| auto]. Qed.
Lemma nm_frontier q rq : frontier st2 q rq = if (rid =? q)%N then PGSZ else r_len rq.
Proof using st r. ltac2:(PinC.pin_clear [@st; @r]). reflexivity. Qed.
End NEW_META.
Section BRK_GROW.
Variables (st : mstate) (rid : N) (off : Z).
Let st1 := upd_region rid (fun rg => mkRegion (r_kind rg) (r_base rg) (off + PGSZ)) st.
Let st2 := upd_ctx (fun c => set_avail_meta_area_count 1 (set_avail_meta_areas (Some (rid, off)) (set_brk (BrkLive rid (off + PGSZ)) c))) st1.
Let st3 := adv st2 (rid, off).
Lemma bg_lookup q : s_regions st3 !! q = if (q =? rid)%N then option_map (fun rg => mkRegion (r_kind rg) (r_base rg) (off + PGSZ)) (s_regions st !! rid) else s_regions st !! q.
Proof using st rid off. ltac2:(PinC.pin_clear [@st; @rid; @off; @st3; @st2; @st1]). unfold st3, adv, st2, st1. cbn
  -[upd_region]. apply lookup_upd_region. Qed.
Lemma bg_frontier q rq : frontier st3 q rq = if (rid =? q)%N then off + 4096 else r_len rq.
Proof using st rid off. ltac2:(PinC.pin_clear [@st; @rid; @off; @st3]). unfold frontier, st3, adv. cbn. reflexivity.
  Qed.
End BRK_GROW.
Section BRK_FIRST.
Variables (st : mstate) (cur : Z).
Let base : Z := round_up_pg cur.
Let rid := s_next_rid st.
Let st1 := fst (new_region RKBrk base (2 * PGSZ) st).
Let st2 := upd_ctx (fun c => set_avail_meta_area_count 1 (set_avail_meta_areas (Some (rid, PGSZ)) (set_brk (BrkLive rid (2 * PGSZ)) c))) st1.
Let st3 := adv st2 (rid, PGSZ).
Lemma bf_lookup q : s_regions st3 !! q = if (q =? rid)%N then Some (mkRegion RKBrk base (2 * PGSZ)) else s_regions st !! q.
Proof using st cur. ltac2:(PinC.pin_clear [@st; @cur; @st3; @st2; @st1]). unfold st3, adv, st2, st1. cbn -[new_region
  Z.mul]. apply lookup_new_region. Qed.
Lemma bf_some q rq : s_regions st3 !! q = Some rq -> (q = rid /\ rq = mkRegion RKBrk base (2 * PGSZ)) \/ (q <> rid /\ s_regions st !! q = Some rq).
Proof using st cur. ltac2:(PinC.pin_clear [@st; @cur; @rid]). rewrite bf_lookup. destruct (N.eqb_spec q rid) as [->|NE];
  [intros H; inversion H; auto| auto]. Qed.
Lemma bf_frontier q rq : frontier st3 q rq = if (rid =? q)%N then PGSZ + 4096 else r_len rq.
Proof using st cur. ltac2:(PinC.pin_clear [@st; @cur]). reflexivity. Qed.
End BRK_FIRST.
End MI_WAMeta.

Module MI_WAMeta2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc KInv.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Definition am_init (st : mstate) : mstate :=
  if c_init_done (ctx st) =? 0 then upd_ctx (fun c => set_init_done 1 (set_secret (s_secret st) c)) st else st.
Lemma lbrk_pages_ok_ext L1 L2 lo len :
  ld_resv L1 = ld_resv L2 -> ld_groups L1 = ld_groups L2 -> ld_metas L1 = ld_metas L2 -> ld_brkreg L1 = ld_brkreg L2 ->
  ld_atop L1 = ld_atop L2 ->
  lbrk_pages_ok L1 lo len = lbrk_pages_ok L2 lo len.
Proof using . intros E1 E2 E3 E4 E5. unfold lbrk_pages_ok, lranges. rewrite E1, E2, E3, E4,
  E5. reflexivity. Qed.
End MI_WAMeta2.

Module MI_WCreate.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MI_Inv_general.MI_Inv MI_KitAnd2More.MI_Kit.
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
Lemma res_excl a o : a mod 16 = 0 -> 12 <= o mod 16 -> ~ (a <= o < a + 12).
Proof.
  intros Ha Ho [H1 H2]. pose proof (Z.div_mod a 16 ltac:(lia)) as Da. pose proof (Z.div_mod o 16 ltac:(lia)) as Do.
  pose proof (Z.mod_pos_bound o 16 ltac:(lia)) as Bo. rewrite Ha in Da.
  set (qa := a / 16) in *. set (qo := o / 16) in *. set (r := o mod 16) in *. clearbody qa qo r. lia.
Qed.
Lemma one5_iff_create (A B E : Prop) (C D : Prop) : one5 A B False False E -> ~ C -> ~ D -> one5 A B C D E.
Proof. unfold one5. tauto. Qed.
Section CREATE.
Variables (st st' : mstate).
Variables (m p : aptr) (ai : Z) (mr' : meta).
Hypothesis R_mem : m_mem mr' = Some p.
Hypothesis E_metas : s_metas st' = <[m := mr']> (s_metas st).
Hypothesis E_groups : s_groups st' = <[p := mkGhdr (Some m) ai]> (s_groups st).
Hypothesis E_ctx :
  c_secret (s_ctx st') = c_secret (s_ctx st) /\ c_init_done (s_ctx st') = c_init_done (s_ctx st)
  /\ c_free_meta_head (s_ctx st') = c_free_meta_head (s_ctx st) /\ c_avail_meta (s_ctx st') = c_avail_meta (s_ctx st)
  /\ c_avail_meta_count (s_ctx st') = c_avail_meta_count (s_ctx st) /\ c_avail_meta_area_count (s_ctx st') = c_avail_meta_area_count (s_ctx st)
  /\ c_meta_alloc_shift (s_ctx st') = c_meta_alloc_shift (s_ctx st) /\ c_meta_area_head (s_ctx st') = c_meta_area_head (s_ctx st)
  /\ c_meta_area_tail (s_ctx st') = c_meta_area_tail (s_ctx st) /\ c_avail_meta_areas (s_ctx st') = c_avail_meta_areas (s_ctx st)
  /\ c_active (s_ctx st') = c_active (s_ctx st) /\ c_unmap_seq (s_ctx st') = c_unmap_seq (s_ctx st)
  /\ c_bounces (s_ctx st') = c_bounces (s_ctx st) /\ c_seq (s_ctx st') = c_seq (s_ctx st) /\ c_brk (s_ctx st') = c_brk (s_ctx st).
Lemma C_MR x : MR st' x = if aptr_eqb x m then mr' else MR st x.
Proof using st st' m mr' E_metas. unfold
  MR, get_meta_rec. rewrite E_metas. destruct (aptr_eqb_spec x m) as [->|NE]; [rewrite lookup_insert_eq| rewrite
  lookup_insert_ne by congruence]; reflexivity. Qed.
Lemma C_MR_other x : x <> m -> MR st' x = MR st x. Proof using st st' m mr' E_metas. intros NE. rewrite C_MR,
  aptr_eqb_neq by exact NE. reflexivity. Qed.
Lemma C_MR_m : MR st' m = mr'. Proof using st st' m mr' E_metas. rewrite C_MR, aptr_eqb_refl. reflexivity. Qed.
Lemma C_groups b : s_groups st' !! b = if aptr_eqb b p then Some (mkGhdr (Some m) ai) else s_groups st !! b.
Proof using st st' m p ai E_groups.
  rewrite E_groups. destruct (aptr_eqb_spec b p) as [->|NE]; [rewrite lookup_insert_eq| rewrite lookup_insert_ne by
  congruence]; reflexivity. Qed.
Lemma C_hosts b x : hosts st' b x <-> (b = p /\ x = m) \/ (b <> p /\ hosts st b x).
Proof using st st' m p ai E_groups.
  unfold hosts. rewrite C_groups. destruct (aptr_eqb_spec b p) as [->|NE].
  - split; [intros [a H]; inversion H; auto| intros [[_ ->]|[NE _]]; [exists ai; reflexivity| congruence]].
  - split; [intros H; right; auto| intros [[E _]|[_ H]]; [congruence| exact H]].
Qed.
Lemma gbase' : gbase mr' = p. Proof using p mr' R_mem. unfold
  gbase. rewrite R_mem. reflexivity. Qed.
Lemma C_get_head h : get_head st' h = get_head st h.
Proof using st st' E_ctx.
  destruct E_ctx as (_ & _ & F3 & _ & _ & _ & _ & _ & _ & _ & F11 & _). destruct h; cbn; unfold active, ctx; rewrite ?F11, ?F3; reflexivity.
Qed.
Lemma C_frontier rid r : frontier st' rid r = frontier st rid r.
Proof using st st' E_ctx. destruct E_ctx as (_ & _ & _ & _ &
  _ & _ & _ & _ & _ & F10 & _). unfold frontier. rewrite F10. reflexivity. Qed.
End CREATE.
End MI_WCreate.

Module MI_WCreate2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning MI_Inv_general.MI_Inv MI_KitAnd2More.MI_Kit
    MI_Cnt_general.MI_Cnt.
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
Lemma land31_id x : 0 <= x <= 31 -> Z.land x 31 = x.
Proof. intros. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land63_id x : 0 <= x <= 63 -> Z.land x 63 = x.
Proof. intros. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land52_id x : 0 <= x < 2 ^ 52 -> Z.land x (2 ^ 52 - 1) = x.
Proof. intros. change (2 ^ 52 - 1) with (Z.ones 52). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma one5_A (A B E : Prop) : A -> ~ B -> ~ E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.
Lemma one5_B (A B E : Prop) : ~ A -> B -> ~ E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.
Lemma one5_E (A B E : Prop) : ~ A -> ~ B -> E -> one5 A B False False E.
Proof. intros. unfold one5. tauto. Qed.
Definition agG (sc : Z) (p : aptr) (cnt ai : Z) (r : meta) : meta :=
  m_set_sizeclass sc (m_set_freeable 1 (m_set_last_idx (cnt - 1)
    (m_set_mem (Some p) (m_set_freed (mask_upto (cnt - 1) - mask_upto ai) (m_set_avail (mask_upto ai) r))))).
Definition agt (st : mstate) (sc : Z) (m p : aptr) (cnt ai : Z) : mstate :=
  let st0 := hdr_havoc p st in
  let st1 := set_usage sc (usage st0 sc + cnt) st0 in
  let st2 := upd_meta m (agG sc p cnt ai) st1 in
  let st3 := put_group p (Some m) ai st2 in
  add_slots m p (get_stride (get_meta_rec st3 m)) cnt st3.
Lemma set_metas_id st v : v = s_metas st -> MallocAnd3More.Malloc.set_metas v st = st.
Proof. destruct st; cbn; intros ->; reflexivity. Qed.
Definition hdr3_f (i : Z) : bool := (Z.land (Z.lor (Z.land i 31) 192) 255 =? i + 192) && (Z.land (i + 192) 31 =? i).
Lemma hdr3_all : forallb hdr3_f (zrange 0 32) = true. Proof. vm_compute. reflexivity. Qed.
Lemma hdr3_facts i : 0 <= i <= 31 -> Z.land (Z.lor (Z.land i 31) 192) 255 = i + 192 /\ Z.land (i + 192) 31 = i.
Proof.
  intros Hi. pose proof (forallb_zrange hdr3_f 0 32 i hdr3_all ltac:(lia) ltac:(lia)) as H. unfold hdr3_f in H.
  apply andb_true_iff in H as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. auto.
Qed.
Section AGT.
Variables (st : mstate) (sc : Z) (m p : aptr) (cnt ai : Z).
Let st' := agt st sc m p cnt ai.
Let mr' := agG sc p cnt ai (MR st m).
Lemma agt_rec3 :
  get_meta_rec (put_group p (Some m) ai (upd_meta m (agG sc p cnt ai) (set_usage sc (usage (hdr_havoc p st) sc + cnt) (hdr_havoc p st)))) m = mr'.
Proof using st sc m p cnt ai. ltac2:(PinC.pin_clear [@st; @sc; @m; @p; @cnt; @ai]). unfold get_meta_rec. cbn -[agG
  get_meta_rec]. rewrite lookup_insert_eq. reflexivity. Qed.
Lemma agt_slots s : 0 <= cnt -> 0 < get_stride mr' ->
  s_slots st' !! s =
  if (fst s =? fst p)%N && (0 <=? snd s - snd p - UNIT) && ((snd s - snd p - UNIT) mod get_stride mr' =? 0) && ((snd s - snd p - UNIT) / get_stride mr' <? cnt)
  then Some (m, (snd s - snd p - UNIT) / get_stride mr') else s_slots st !! s.
Proof using st sc m p cnt ai. ltac2:(PinC.pin_clear [@st; @sc; @m; @p; @cnt; @ai; @st']). intros Hc Hs. unfold st', agt.
  cbn zeta. rewrite agt_rec3. rewrite lookup_add_slots by assumption. reflexivity. Qed.
End AGT.
Lemma round_up_pg_div x : 0 < x -> (x + 4095) / 4096 * 4096 = round_up_pg x.
Proof.
  intros Hx. destruct (round_up_pg_spec x) as [A B].
  pose proof (Z.div_mod (x + 4095) 4096 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (x + 4095) 4096 ltac:(lia)) as M1.
  pose proof (Z.div_mod (round_up_pg x) 4096 ltac:(lia)) as D2. rewrite B in D2. nia.
Qed.
Definition F63 (rid : N) (ml : Z) (mr : meta) : meta :=
  m_set_freed 0 (m_set_avail 0 (m_set_maplen ml (m_set_sizeclass 63 (m_set_freeable 1 (m_set_last_idx 0 (m_set_mem (Some (rid, 0)) mr)))))).
Section AG_NESTED.
Variables (st1 : mstate).
Variables (m g bg : aptr) (aig idx sc cnt : Z).
Hypothesis Hg : s_groups st1 !! bg = Some (mkGhdr (Some g) aig).
Lemma nst_hosts : hosts st1 bg g. Proof using st1 g bg aig Hg. exists
  aig. exact Hg. Qed.
End AG_NESTED.
Section CREATE63.
Variables (rid : N) (needed : Z).
Let p : aptr := (rid, 0).
Hypothesis Hn : 0 < needed < 2 ^ 63.
Let ml := (needed + 4095) / 4096.
Let mr' := mkMeta None None (Some p) 0 0 0 1 63 ml.
Lemma c63_ml : 1 <= ml < 2 ^ 52 /\ ml * 4096 = round_up_pg needed.
Proof using needed Hn. ltac2:(PinC.pin_clear [@needed; @Hn; @ml]).
  unfold ml. split; [| apply round_up_pg_div; lia].
  split; [apply Z.div_le_lower_bound; lia| apply Z.div_lt_upper_bound; lia].
Qed.
Lemma c63_F : F63 rid ml meta0 = mr'.
Proof using rid needed Hn. ltac2:(PinC.pin_clear [@rid; @needed; @Hn; @mr']).
  pose proof c63_ml as [M _]. unfold F63, mr'. lazy beta iota delta [agG m_set_sizeclass m_set_freeable m_set_last_idx m_set_mem m_set_freed m_set_avail m_set_maplen m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen meta0].
  rewrite land52_id by lia. reflexivity.
Qed.
End CREATE63.
End MI_WCreate2.

Module MI_WEnframe.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning MI_KitAnd2More.MI_Kit MI_Cnt_general.MI_Cnt.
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
Definition fold_f (s : Z) : bool := forallb (fun off => negb (s <? off) || ((0 <=? fold_off off s) && (fold_off off s <=? s))) (zrange 0 256).
Lemma fold_all : forallb fold_f (zrange 0 256) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma fold_off_le off slack : 0 <= off < 256 -> 0 <= slack -> 0 <= fold_off off slack <= slack.
Proof.
  intros Ho Hs. destruct (Z.ltb_spec slack off) as [LT|GE].
  - pose proof (forallb_zrange fold_f 0 256 slack fold_all ltac:(lia) ltac:(lia)) as H. unfold fold_f in H.
    pose proof (forallb_zrange _ 0 256 off H ltac:(lia) ltac:(lia)) as H2. cbn beta in H2.
    replace (slack <? off) with true in H2 by (symmetry; apply Z.ltb_lt; exact LT). cbn in H2.
    apply andb_true_iff in H2 as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. lia.
  - unfold fold_off. replace (slack <? off) with false by (symmetry; apply Z.ltb_ge; exact GE). lia.
Qed.
Fixpoint lastw (l : list (aptr * Z)) (r : aptr) (acc : option Z) : option Z :=
  match l with
  | [] => acc
  | (a, v) :: l' => lastw l' r (if aptr_eqb a r then Some v else acc)
  end.
Lemma lastw_acc l r v : lastw l r (Some v) = match lastw l r None with Some w => Some w | None => Some v end.
Proof.
  revert v. induction l as [|[a w] l IH]; intros v; cbn; [reflexivity|].
  destruct (aptr_eqb a r); [| apply IH]. rewrite !(IH w). destruct (lastw l r None); reflexivity.
Qed.
Lemma land255_range a : 0 <= Z.land a 255 < 256.
Proof.
  split; [apply Z.land_nonneg; right; lia|].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.
End MI_WEnframe.

Module MI_WEnframe2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc MI_KitAnd2More.MI_Kit.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac aeq_with st g bg idx c pp ee :=
  match goal with
  | |- context [aptr_eqb ?a ?b] =>
      first [ rewrite (aptr_eqb_neq a b) by (unfold pp, ee, aadd, c; cbn [fst snd]; intros E; apply (f_equal snd) in E; cbn [snd] in E; unfold IB, UNIT in *; lia)
            | rewrite (proj2 (aptr_eqb_eq a b)) by (unfold pp, ee, aadd, c; cbn [fst snd]; unfold IB, UNIT in *; f_equal; lia) ]
  end.
End MI_WEnframe2.

Module MI_WTry.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MI_Inv_general.MI_Inv MI_KitAnd2More.MI_Kit MallocngInvariant_ListsAndTreesAndMExt.MI_List.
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
Lemma one5_A_to_E (A B C D E A' E' : Prop) : A -> ~ A' -> E' -> one5 A B C D E -> one5 A' B C D E'.
Proof. unfold one5. tauto. Qed.
Section TAFIN.
Variables (st : mstate) (LS : lhead -> list aptr) (m bm : aptr).
Hypothesis HEAD : head_of (LS (LActive (m_sizeclass (MR st m)))) = Some m.
Lemma tafin_listed : In m (LS (LActive (m_sizeclass (MR st m)))).
Proof using st LS m HEAD. destruct (LS (LActive (m_sizeclass (MR st m))));
  cbn in HEAD; [discriminate|]. inversion HEAD. left. reflexivity. Qed.
End TAFIN.
Lemma span_loop_ge f : forall cnt span size, cnt <= span_loop f cnt span size.
Proof. induction f as [|f IH]; intros; cbn; [lia|]. destruct (_ <? _); [| lia]. pose proof (IH (cnt + 1) (span + size) size). lia. Qed.
Section SETAI.
Variables (st : mstate) (LS : lhead -> list aptr) (m b : aptr) (ai ai' : Z).
Hypothesis Hm : s_groups st !! b = Some (mkGhdr (Some m) ai).
Hypothesis Hai' : ai <= ai' <= m_last_idx (MR st m).
Hypothesis AV : forall i, 0 <= i -> tbit (m_avail (MR st m)) i = true -> i <= ai'.
Hypothesis LISTED : ai' < m_last_idx (MR st m) -> In m (LS (LActive (m_sizeclass (MR st m)))).
Let st' := MallocAnd3More.Malloc.set_groups (<[b := mkGhdr (Some m) ai']> (s_groups st)) st.
Lemma sa_lookup bb : s_groups st' !! bb = if aptr_eqb bb b then Some (mkGhdr (Some m) ai') else s_groups st !! bb.
Proof using st m b ai'.
  unfold st'. cbn. destruct (aptr_eqb_spec bb b) as [->|NE]; [rewrite lookup_insert_eq| rewrite lookup_insert_ne by congruence]; reflexivity.
Qed.
Lemma sa_hosts bb x : hosts st' bb x <-> hosts st bb x.
Proof using st LS m b ai ai' Hm Hai' AV LISTED.
  unfold hosts. rewrite sa_lookup. destruct (aptr_eqb_spec bb b) as [->|NE]; [| tauto].
  split; intros [a H]; [rewrite Hm; inversion H; subst; eexists; reflexivity| rewrite Hm in H; inversion H; subst; eexists; reflexivity].
Qed.
Lemma sa_live x : live_group st' x <-> live_group st x.
Proof using st LS m b ai ai' Hm Hai' AV LISTED. unfold live_group. split; intros [bb H]; exists bb; apply sa_hosts;
  exact H. Qed.
End SETAI.
End MI_WTry.

Module MI_WTry2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
    MI_KitAnd2More.MI_Kit MallocAnd3More.MI_Arith
  MallocngInvariant_ListsAndTreesAndMExt.MI_List MI_Pres4.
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
Record TA_frame (st st1 : mstate) (sc : Z) : Prop := mkTAF {
  taf_regions : s_regions st1 = s_regions st;
  taf_shadow : s_shadow st1 = s_shadow st;
  taf_tick : s_tick st1 = s_tick st;
  taf_slots : s_slots st1 = s_slots st;
  taf_areas : s_areas st1 = s_areas st;
  taf_next_rid : s_next_rid st1 = s_next_rid st;
  taf_heads : forall h, h <> LActive sc -> get_head st1 h = get_head st h;
  taf_usage : forall sc', usage st1 sc' = usage st sc';
  taf_mc : c_mmap_counter (s_ctx st1) = c_mmap_counter (s_ctx st);
  taf_ssec : s_secret st1 = s_secret st;
  taf_secret : c_secret (s_ctx st1) = c_secret (s_ctx st) /\ c_init_done (s_ctx st1) = c_init_done (s_ctx st)
}.
Lemma taf_refl st sc : TA_frame st st sc. Proof. constructor; auto. Qed.
Lemma taf_trans a b c sc : TA_frame a b sc -> TA_frame b c sc -> TA_frame a c sc.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A12 [A10 A11]] [B1 B2 B3 B4 B5 B6 B7 B8 B9 B12 [B10 B11]]; constructor; try congruence.
  all: try (intros h Hh; rewrite (B7 h Hh); apply A7; exact Hh).
  all: try (intros sc'; rewrite (B8 sc'); apply A8).
  all: split; congruence.
Qed.
Lemma taf_upd_meta st m f sc : TA_frame st (upd_meta m f st) sc.
Proof. constructor; auto; try (intros h _; destruct h; reflexivity). Qed.
Lemma taf_set_active st sc v : TA_frame st (set_active sc v st) sc.
Proof.
  constructor; auto; try (intros h Hh; change (set_active sc v st) with (set_head (LActive sc) v st); apply get_head_set_head_other; exact Hh).
Qed.
Lemma taf_decay st sc sc0 : TA_frame st (decay_bounces sc0 st) sc.
Proof. unfold decay_bounces. destruct (sc_in_seq_range _ && _); [| apply taf_refl]. constructor; auto; try (intros h _; destruct h; reflexivity). Qed.
Lemma taf_dequeue st sc m : TA_frame st (dequeue (LActive sc) m st) sc.
Proof.
  destruct (dequeue_frame (LActive sc) m st) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & FC). destruct FC.
  constructor; auto.
  all: try (intros h Hh; rewrite dequeue_head; destruct (decide (h = LActive sc)); [congruence| reflexivity]).
  all: try (intros sc'; unfold usage, ctx; rewrite cb_usage; reflexivity).
  all: try (split; assumption).
Qed.
Lemma land_mask_upto_all f n : 0 <= f -> 0 <= n -> (forall i, 0 <= i -> Z.testbit f i = true -> i <= n) -> Z.land f (mask_upto n) = f.
Proof.
  intros Hf Hn H. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, testbit_mask_upto by lia.
  destruct (Z.testbit f i) eqn:E; [| reflexivity]. cbn. apply Z.leb_le. exact (H i Hi E).
Qed.
Lemma land_mask_upto_zero_above f n : 0 <= f -> 0 <= n -> Z.land f (mask_upto n) = 0 ->
  forall i, 0 <= i -> Z.testbit f i = true -> n < i.
Proof.
  intros Hf Hn H i Hi Hb. destruct (Z.lt_ge_cases n i) as [|LE]; [assumption|]. exfalso.
  assert (T : Z.testbit (Z.land f (mask_upto n)) i = true) by (rewrite Z.land_spec, testbit_mask_upto, Hb by lia; cbn; apply Z.leb_le; lia).
  rewrite H, Z.bits_0 in T. discriminate.
Qed.
End MI_WTry2.

Module MI_WSlot.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning MI_Inv_general.MI_Inv MI_KitAnd2More.MI_Kit
    MallocAnd3More.MI_Arith
  MallocngInvariant_ListsAndTreesAndMExt.MI_List MI_WAMeta MI_WTry2.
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
Definition X_as (idle : list aptr) : extras := mkX idle [] None None None.
Definition GP (st st' : mstate) : Prop :=
  (forall rid r, s_regions st !! rid = Some r -> r_kind r = RKGroup -> s_regions st' !! rid = Some r)
  /\ s_secret st' = s_secret st.
Lemma GP_refl st : GP st st. Proof. split; [intros rid r H _; exact H| reflexivity]. Qed.
Lemma GP_trans a b c : GP a b -> GP b c -> GP a c.
Proof. intros [H1 S1] [H2 S2]. split; [intros rid r H K; exact (H2 rid r (H1 rid r H K) K)| congruence]. Qed.
Lemma GP_eq st st' : s_regions st' = s_regions st -> s_secret st' = s_secret st -> GP st st'.
Proof. intros E S. split; [intros rid r H _; rewrite E; exact H| exact S]. Qed.
Lemma GP_amf st st' : AM_frame st st' -> GP st st'.
Proof. intros AF. split; [exact (amf_regions _ _ AF)| exact (amf_ssec _ _ AF)]. Qed.
Lemma GP_taf st st' sc : TA_frame st st' sc -> GP st st'.
Proof. intros TF. apply GP_eq; [exact (taf_regions _ _ _ TF)| exact (taf_ssec _ _ _ TF)]. Qed.
Definition geo_of (r : meta) : (optr * Z * Z * Z)%type := (m_mem r, m_last_idx r, m_maplen r, m_sizeclass r).
Lemma mask_upto_pred a : 0 <= a -> mask_upto a - 1 = Z.ldiff (mask_upto a) 1.
Proof using . ltac2:(PinC.pin_clear []).
  intros Ha. apply Z.sub_nocarry_ldiff. apply Z.bits_inj'. intros i Hi. rewrite Z.ldiff_spec, Z.bits_0, testbit_mask_upto by lia.
  destruct (Z.eq_dec i 0) as [->|NZ].
  - cbn. replace (0 <=? a) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  - replace (Z.testbit 1 i) with false; [reflexivity|]. symmetry. change 1 with (2 ^ 0). rewrite Z.pow2_bits_eqb by lia. apply Z.eqb_neq. lia.
Qed.
Section FINISH.
Variables (T : Type) (st2 : mstate).
Variables (m b : aptr) (ai last sc ml : Z) (k : mstate -> M T) (bail : M T).
Hypothesis Hb : s_groups st2 !! b = Some (mkGhdr (Some m) ai).
Hypothesis Em : MR st2 m = mkMeta None None (Some b) (mask_upto ai) (mask_upto last - mask_upto ai) last 1 sc ml.
Hypothesis Hai : 0 <= ai <= last.
Hypothesis HA : active st2 sc = None.
Let st3 := upd_meta m (fun r => m_set_avail (m_avail r - 1) r) st2.
Let st4 := queue_st (LActive sc) m st3.
Lemma fin_hosts : hosts st2 b m. Proof using st2 m b ai Hb. exists ai.
  exact Hb. Qed.
Lemma testbit_avail' i : 0 <= i -> Z.testbit (mask_upto ai - 1) i = ((1 <=? i) && (i <=? ai)).
Proof using ai last Hai.
  intros Hi. rewrite mask_upto_pred by lia. rewrite Z.ldiff_spec, testbit_mask_upto by lia.
  change 1 with (2 ^ 0) at 1. rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.leb_spec i ai); destruct (Z.leb_spec 1 i); destruct (Z.eqb_spec 0 i); cbn; try reflexivity; lia.
Qed.
Lemma st3_eq : st3 = upd_meta m (fun r => m_set_avail (mask_upto ai - 1) (m_set_freed (mask_upto last - mask_upto ai) r)) st2.
Proof using st2 m b ai last sc ml Em.
  unfold st3, upd_meta. f_equal. fold (MR st2 m). rewrite Em. reflexivity.
Qed.
Lemma fin_MR3 : MR st3 m = mkMeta None None (Some b) (mask_upto ai - 1) (mask_upto last - mask_upto ai) last 1 sc ml.
Proof using st2 m b ai last sc ml Em. unfold
  st3, MR. rewrite get_meta_rec_upd_same. fold (MR st2 m). rewrite Em. reflexivity. Qed.
Lemma fin_MR3_other x : x <> m -> MR st3 x = MR st2 x.
Proof using st2 m. intros NE. unfold st3, MR. apply get_meta_rec_upd_other.
  exact NE. Qed.
Lemma fin_queue_eq : queue (LActive sc) m st3 k bail = k st4.
Proof using T st2 m b ai last sc ml k bail Em. apply queue_eq; fold (MR st3 m); rewrite fin_MR3; reflexivity. Qed.
Lemma fin_head3 : get_head st3 (LActive sc) = None.
Proof using st2 m sc HA. unfold st3. rewrite get_head_upd_meta. cbn.
  exact HA. Qed.
Lemma fin_MR4 : geo_of (MR st4 m) = geo_of (MR st3 m) /\ m_avail (MR st4 m) = m_avail (MR st3 m) /\ m_freed (MR st4 m) = m_freed (MR st3 m).
Proof using st2 m sc.
  pose proof (queue_data (LActive sc) m st3 m) as D. apply data_of_eq in D. destruct D as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  unfold geo_of. fold st4 in D1, D2, D3, D4, D5, D6, D7. rewrite D1, D4, D7, D6, D2, D3. auto.
Qed.
Lemma fin_geo x : geo_of (MR st4 x) = geo_of (MR st2 x).
Proof using st2 m b ai last sc ml Em.
  pose proof (queue_data (LActive sc) m st3 x) as D. apply data_of_eq in D. destruct D as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  fold st4 in D1, D2, D3, D4, D5, D6, D7. unfold geo_of. rewrite D1, D4, D6, D7.
  destruct (aptr_eq_dec x m) as [->|NE].
  - rewrite fin_MR3, Em. reflexivity.
  - rewrite (fin_MR3_other x NE). reflexivity.
Qed.
End FINISH.
End MI_WSlot.

Module MI_WSlot2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition ag_cn3 (sc req cnt2 u1 : Z) (nosmall : bool) : Z * Z :=
  let size := UNIT * size_class sc in
  let needed := round_up_pg (size * cnt2 + UNIT) in
  if negb nosmall && (cnt2 <=? 7) then
    let req' := round_up_pg (req + IB + UNIT) in
    if (req' <? size + UNIT) || ((4 * PGSZ <=? req') && (u1 <? 2 * cnt2)) then (1, req') else (cnt2, needed)
  else (cnt2, needed).
Lemma account_bounce_fields sc0 st : let st' := account_bounce sc0 st in
  s_shadow st' = s_shadow st /\ s_tick st' = s_tick st /\ (forall sc, active st' sc = active st sc) /\ s_regions st' = s_regions st
  /\ s_next_rid st' = s_next_rid st /\ s_metas st' = s_metas st /\ s_groups st' = s_groups st /\ (forall sc, usage st' sc = usage st sc).
Proof.
  unfold account_bounce. destruct (sc_in_seq_range sc0); [| cbn; repeat split; reflexivity].
  destruct (negb (unmap_seq st (sc0 - 7) =? 0) && (c_seq (ctx st) - unmap_seq st (sc0 - 7) <? 10)); [| cbn; repeat split; reflexivity].
  destruct (bounces st (sc0 - 7) + 1 <? 100); cbn; repeat split; reflexivity.
Qed.
End MI_WSlot2.

Module MI_Sim.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  STree MallocAnd3More.Malloc KInv MI_Tree MI_KitAnd2More.MI_Kit.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Set Implicit Arguments.
Import ZArithSel.
Fixpoint lafter {R} (L : mled) (t : M R) (ans : list Z) {struct t} : mled :=
  match t, ans with
  | SRet _, _ => L
  | SVis (EUndef _) _, _ => L
  | SVis e k, a :: ans' => lafter (event_post L e a) (k a) ans'
  | SVis _ _, [] => L
  end.
Fixpoint followk {R} (t : M R) (ans : list Z) {struct t} : option (R * list Z) :=
  match t, ans with
  | SRet r, _ => Some (r, ans)
  | SVis (EUndef _) _, _ => None
  | SVis _ k, a :: ans' => followk (k a) ans'
  | SVis _ _, [] => None
  end.
Lemma ptree_follow_lafter {R} : forall (t : M R) L Post ans r,
  ptree L t Post -> follow t ans = Some r -> cpath L t (lafter L t ans) r /\ Post (lafter L t ans) r.
Proof.
  induction t as [r0|e k IH]; intros L Post ans r H Hf; cbn [ptree follow lafter] in *.
  - inversion Hf; subst. split; [constructor| exact H].
  - destruct e; try (destruct H; fail); try contradiction.
    all: destruct H as [He Hk]; destruct ans as [|a ans']; [discriminate|];
      specialize (Hk a); case_ans;
      [ destruct (IH a _ _ _ _ Hk Hf) as [Hp HP]; split; [econstructor; eauto| exact HP]
      | destruct (rejects_inv _ Hk) as (w & k' & E); rewrite E in Hf; cbn in Hf; discriminate ].
Qed.
Lemma followk_follow {R} : forall (t : M R) ans x rest, followk t ans = Some (x, rest) -> follow t ans = Some x.
Proof.
  induction t as [r0|e k IH]; intros ans x rest H; cbn [followk follow] in *.
  - inversion H. reflexivity.
  - destruct e; try discriminate; destruct ans as [|a ans']; try discriminate; eapply IH; exact H.
Qed.
Lemma follow_sbind {R S} : forall (t : M R) (k : R -> M S) ans,
  follow (sbind t k) ans = match followk t ans with Some (x, rest) => follow (k x) rest | None => None end.
Proof.
  induction t as [r0|e k0 IH]; intros k ans; cbn [sbind followk follow]; [reflexivity|].
  destruct e; destruct ans as [|a ans']; cbn [follow]; try reflexivity; apply IH.
Qed.
Lemma lafter_sbind {R S} : forall (t : M R) (k : R -> M S) L ans x rest,
  followk t ans = Some (x, rest) -> lafter L (sbind t k) ans = lafter (lafter L t ans) (k x) rest.
Proof.
  induction t as [r0|e k0 IH]; intros k L ans x rest H; cbn [sbind followk lafter] in *.
  - inversion H. reflexivity.
  - destruct e; try discriminate; destruct ans as [|a ans']; try discriminate; cbn [lafter]; apply IH; exact H.
Qed.
Lemma strel_followk {R1 R2} (RR : R1 -> R2 -> Prop) (t1 : M R1) (t2 : M R2) :
  strel RR t1 t2 -> forall ans x1 rest, followk t1 ans = Some (x1, rest) ->
  exists x2, followk t2 ans = Some (x2, rest) /\ RR x1 x2.
Proof.
  induction 1 as [r1 r2 Hr|e k1 k2 Hk IH]; intros ans x1 rest H; cbn [followk] in *.
  - inversion H. subst. eauto.
  - destruct e; try discriminate; destruct ans as [|a ans']; try discriminate; eapply IH; exact H.
Qed.
Lemma strel_lafter {R1 R2} (RR : R1 -> R2 -> Prop) (t1 : M R1) (t2 : M R2) :
  strel RR t1 t2 -> forall L ans, lafter L t1 ans = lafter L t2 ans.
Proof.
  induction 1 as [r1 r2 Hr|e k1 k2 Hk IH]; intros L ans; cbn [lafter]; [reflexivity|].
  destruct e; destruct ans; try reflexivity; apply IH.
Qed.
Lemma strel_follow_some {R1 R2} (RR : R1 -> R2 -> Prop) (t1 : M R1) (t2 : M R2) ans r1 :
  strel RR t1 t2 -> follow t1 ans = Some r1 -> exists r2, follow t2 ans = Some r2 /\ RR r1 r2.
Proof.
  intros H Hf. pose proof (strel_follow H ans) as F. rewrite Hf in F.
  destruct (follow t2 ans) as [r2|]; [exists r2; auto| destruct F].
Qed.
Lemma steq_follow {R} (t1 t2 : M R) ans : steq t1 t2 -> follow t1 ans = follow t2 ans.
Proof.
  intros H. apply strel_eq_steq in H. pose proof (strel_follow H ans) as F.
  destruct (follow t1 ans), (follow t2 ans); cbn in F; try reflexivity; [congruence| destruct F| destruct F].
Qed.
Lemma ptree_followk {R} (t : M R) L Post ans x rest :
  ptree L t Post -> followk t ans = Some (x, rest) -> Post (lafter L t ans) x.
Proof. intros HP Hf. exact (proj2 (ptree_follow_lafter t L Post ans HP (followk_follow _ _ Hf))). Qed.
Lemma event_post_live L e z : ld_live (event_post L e z) = ld_live L.
Proof.
  destruct e as [rq|a len prot flags|a len|a len prot|p c h|w]; cbn; try reflexivity.
  - destruct (rq =? 0); [reflexivity|]. destruct (z =? rq); [| reflexivity]. destruct (ld_brk L); try reflexivity; destruct (ld_brkreg L) as [[b l]|]; reflexivity.
  - destruct (Z.land flags MAP_FIXED =? 0); [| reflexivity]. destruct (is_err z); [reflexivity|]. destruct (prot =? PROT_NONE); reflexivity.
  - destruct ((z =? 0) || (z =? TWO64 - ENOSYS)); reflexivity.
Qed.
Unset Implicit Arguments.
Section SIM.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Local Notation PRUN := (prun pans pupd).
Lemma prun_ret {R} o (x : R) : PRUN o (SRet x) = SRet (o, x).
Proof using O pans pupd. ltac2:(PinC.pin_clear [@O; @pans; @pupd]). reflexivity. Qed.
End SIM.
End MI_Sim.

Module MI_Contracts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia stdpp.gmap
  MallocAnd3More.Malloc ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning KInv MI_Inv_general.MI_Inv
    MI_KitAnd2More.MI_Kit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma bl_remove_map c BL : map bslot (bl_remove c BL) = ap_remove c (map bslot BL).
Proof.
  induction BL as [|k BL IH]; cbn; [reflexivity|]. destruct (aptr_eqb_spec (bslot k) c) as [E|NE]; [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.
Lemma In_bslot c BL : In c (map bslot BL) -> exists off n, In ((c, off), n) BL.
Proof.
  intros H. apply in_map_iff in H as ([[c' off] n] & E & Hin). cbn in E. subst c'. exists off, n. exact Hin.
Qed.
Definition pans0 (_ : unit) (_ : aptr) (_ _ : Z) : Z := 0.
Definition pupd0 (o : unit) (_ : ev) (_ : Z) : unit := o.
Lemma pans0_range : forall o p c h, 0 <= pans0 o p c h < 256.
Proof. intros. unfold pans0. lia. Qed.
End MI_Contracts.
