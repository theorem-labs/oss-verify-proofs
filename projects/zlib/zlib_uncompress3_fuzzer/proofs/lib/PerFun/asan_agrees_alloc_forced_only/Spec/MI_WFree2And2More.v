(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Ext2.v, SHA-256
   2649c84da2673ce228c467ddbad9151aa5ca189a11eccfcb945514238dd111b7 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WFree2.v, SHA-256
   ede4251b5e51482b25a9eaf34df86957a7b76408110515d2a4f05cd7949a4abc and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Pres3.v, SHA-256
   8a83dd67416f7c4d7cce746338c9bccb7276c78d5d32f45dd1eb35937887c892; 3 files joined in one, each a module with its old
   name; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: one lemma that nothing uses left out; loads and names of other files brought up to
   date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_WFree2And2More.v, SHA-256
   dcc49a35dc2a8b3aada4d1b02b727a499db7c643fdf2e105fe272798dafd85a2; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them MI_WFree2And2More.<module>: MI_Ext2,
   MI_WFree2, MI_Pres3. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  MallocCtrl KInv MI_Inv MI_KitAnd2More MallocngInvariant_ListsAndTreesAndMExt MI_Tree MallocngInvariant_MGeom
  MallocngStepsAndInvariant_Free MallocngStepsAndInvariant_Free_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module MI_Ext2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import STree MallocAnd3More.Malloc MallocCtrl KInv MI_Inv_general.MI_Inv MI_Inv MI_KitAnd2More.MI_Kit
  MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section EXT2.
Variables (X : extras) (st st' : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).

Lemma inv_M_ext : s_metas st' = s_metas st -> s_groups st' = s_groups st -> inv_M X st LS -> inv_M X st' LS.
Proof using X st st' LS. ltac2:(PinC.pin_clear [@X; @st; @st'; @LS]).
  intros HM HG I. pose proof (MR_ext st st' HM) as ME. pose proof (hosts_ext st st' HG) as HE.
  destruct I as [M1 M2 M3 M4 M5]; constructor.
  - intros m Hm. rewrite !ME in *. apply M1. exact Hm.
  - intros m b Hm. rewrite ME in Hm. destruct (M2 m b Hm) as [H|H]; [left; apply HE; exact H| right; exact H].
  - intros b h Hb. rewrite HG in Hb. destruct (M3 b h Hb) as (m & H1 & H2 & H3). exists m. rewrite !ME. auto.
  - intros m Hm. rewrite HM. apply M4. exact Hm.
  - intros z Hz. destruct (M5 z Hz) as (H1 & H2 & H3 & b & H4 & H5). rewrite !ME, HG. repeat split; auto. exists b. auto.
Qed.

Lemma inv_L_ext : s_metas st' = s_metas st -> s_groups st' = s_groups st -> (forall h, get_head st' h = get_head st h) ->
  inv_L st LS -> inv_L st' LS.
Proof using st st' LS. ltac2:(PinC.pin_clear [@st; @st'; @LS]).
  intros HM HG HE I. pose proof (MR_ext st st' HM) as ME.
  destruct I as [L1 L2 L3 L4 L5 L6 L7 L9]; constructor.
  - intros h. rewrite HE. apply L1.
  - intros h. apply (dll_ext_metas st st' HM). apply L2.
  - exact L3.
  - exact L4.
  - intros m. rewrite !ME. apply L5.
  - intros m Hm. rewrite !ME. apply L6. exact Hm.
  - intros sc m Hm. destruct (L7 sc m Hm) as (H1 & H2 & H3). rewrite (live_group_ext st st' HG), ME. auto.
  - exact L9.
Qed.

Lemma group_ok_ext m b ai : s_metas st' = s_metas st -> s_slots st' = s_slots st ->
  (forall rid r, s_regions st !! rid = Some r -> r_kind r = RKGroup -> fst b = rid -> s_regions st' !! rid = Some r) ->
  group_ok X st LS m b ai -> group_ok X st' LS m b ai.
Proof using X st st' LS. ltac2:(PinC.pin_clear [@X; @st; @st'; @LS]).
  intros HM HS HR I. pose proof (MR_ext st st' HM) as ME.
  destruct I as [G1 G2 G3 G4 G5 G6 G7 G8 G9 G9b G10 G11 G12 G13 G14]; constructor; rewrite ?ME, ?HM, ?HS; try assumption.
  - intros Hml. destruct (G13 Hml) as (H0 & r & Hr & Hk & E1 & E2). split; [exact H0|]. exists r. split; [| auto]. apply HR; auto.
  - intros H. destruct (G14 H) as (p & i & ? & ? & ? & ? & ?). exists p, i. rewrite !ME. auto 10.
Qed.

Lemma inv_S_ext : s_metas st' = s_metas st -> s_groups st' = s_groups st -> s_slots st' = s_slots st ->
  inv_S X st BL -> inv_S X st' BL.
Proof using X st st' BL. ltac2:(PinC.pin_clear [@X; @st; @st'; @BL]).
  intros HM HG HS I. pose proof (MR_ext st st' HM) as ME. pose proof (hosts_ext st st' HG) as HE.
  destruct I as [S1 S2 S3 S4 S5 S6]; constructor.
  - intros s m i H. rewrite HS in H. destruct (S1 s m i H) as (? & ? & ?). rewrite (live_group_ext st st' HG), !ME. auto.
  - intros b m i Hb Hi. rewrite HS, ME. apply (S2 b); [apply HE; exact Hb| rewrite <- ME; exact Hi].
  - intros b m ai i Hb Hi. rewrite HG in Hb. rewrite !ME, HG. apply (S3 b m ai i); [exact Hb| rewrite <- ME; exact Hi].
  - intros c Hc. rewrite HS. apply S4. exact Hc.
  - exact S5.
  - intros k Hk. destruct (S6 k Hk) as (m & i & ? & ?). exists m, i. rewrite HS, ME. auto.
Qed.
End EXT2.
End MI_Ext2.

Module MI_WFree2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import STree MallocAnd3More.Malloc MallocCtrl KInv MI_Tree MI_Inv_general.MI_Inv
  MI_Inv MI_KitAnd2More.MI_Kit MallocAnd3More.MI_Arith MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Ext2 MI_KitAnd2More.MI_Shadow
  MallocngStepsAndInvariant_Free.MI_Read MallocngInvariant_MGeom.MI_Pres1 MallocngInvariant_MGeom.MI_Pres2
  MallocngStepsAndInvariant_Free_data.MI_WFree MallocngStepsAndInvariant_Free.MI_WFree.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma add_bit_lor f i : 0 <= f -> 0 <= i -> Z.testbit f i = false -> f + 2 ^ i = Z.lor f (2 ^ i).
Proof.
  intros Hf Hi Hb. rewrite <- Z.lxor_lor.
  - apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros j Hj.
    rewrite Z.land_spec, Z.bits_0. destruct (Z.eq_dec j i) as [->|NE].
    + rewrite Hb. reflexivity.
    + rewrite Z.pow2_bits_false by lia. apply Bool.andb_false_r.
  - apply Z.bits_inj'. intros j Hj. rewrite Z.land_spec, Z.bits_0. destruct (Z.eq_dec j i) as [->|NE].
    + rewrite Hb. reflexivity.
    + rewrite Z.pow2_bits_false by lia. apply Bool.andb_false_r.
Qed.

Lemma testbit_add_bit f i j : 0 <= f -> 0 <= i -> 0 <= j -> Z.testbit f i = false ->
  Z.testbit (f + 2 ^ i) j = Z.testbit f j || (i =? j).
Proof.
  intros Hf Hi Hj Hb. rewrite (add_bit_lor f i Hf Hi Hb). rewrite Z.lor_spec. f_equal.
  destruct (Z.eqb_spec i j) as [<-|NE]; [apply Z.pow2_bits_true; lia| apply Z.pow2_bits_false; lia].
Qed.

Lemma bit_eq i : bit i = 2 ^ i. Proof. reflexivity. Qed.


Section WR.
Variables (st : mstate) (q : aptr) (v : Z).
Let st' := wr8 q v st.

Lemma wr8_shadow_lookup rid :
  s_shadow st' !! rid = if (rid =? fst q)%N then Some (mkShadow (<[snd q := (Z.land v 255, s_tick st)]> (r_cells (get_shadow st (fst q)))) (r_hav (get_shadow st (fst q))) (r_havp (get_shadow st (fst q)))) else s_shadow st !! rid.
Proof using st q v. ltac2:(PinC.pin_clear [@st; @q; @v; @st'; @rid]).
  unfold st', wr8, upd_shadow. cbn. destruct (N.eqb_spec rid (fst q)) as [->|NE]; [rewrite lookup_insert_eq| rewrite lookup_insert_ne by congruence]; reflexivity.
Qed.

Lemma wr8_dom (P : N -> Prop) :
  (forall rid sh, s_shadow st !! rid = Some sh -> P rid) -> P (fst q) ->
  forall rid sh, s_shadow st' !! rid = Some sh -> P rid.
Proof using st q v. ltac2:(PinC.pin_clear [@st; @q; @v; @rid]).
  intros H Hq rid sh. rewrite wr8_shadow_lookup. destruct (N.eqb_spec rid (fst q)) as [->|NE]; [auto|]. apply H.
Qed.

Lemma wr8_tks (T : N) :
  (s_tick st <= T)%N ->
  (forall rid sh, s_shadow st !! rid = Some sh ->
      (forall o w t, r_cells sh !! o = Some (w, t) -> 0 <= w < 256 /\ (t <= T)%N)
      /\ (forall u hl ch, r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= T)%N)
      /\ (forall pg t, r_havp sh !! pg = Some t -> (t <= T)%N)) ->
  forall rid sh, s_shadow st' !! rid = Some sh ->
      (forall o w t, r_cells sh !! o = Some (w, t) -> 0 <= w < 256 /\ (t <= T)%N)
      /\ (forall u hl ch, r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= T)%N)
      /\ (forall pg t, r_havp sh !! pg = Some t -> (t <= T)%N).
Proof using st q v. ltac2:(PinC.pin_clear [@st; @q; @v; @rid; @X]).
  intros HT H rid sh. rewrite wr8_shadow_lookup. destruct (N.eqb_spec rid (fst q)) as [->|NE]; [| apply H].
  intros E. inversion E. subst sh. cbn.
  assert (G : forall o w t, r_cells (get_shadow st (fst q)) !! o = Some (w, t) -> 0 <= w < 256 /\ (t <= T)%N).
  { intros o w t Ho. unfold get_shadow in Ho. destruct (s_shadow st !! fst q) as [sh0|] eqn:E0; cbn in Ho.
    - exact (proj1 (H _ _ E0) o w t Ho).
    - rewrite lookup_empty in Ho. discriminate. }
  assert (G2 : forall u hl ch, r_hav (get_shadow st (fst q)) !! u = Some hl -> In ch hl -> (snd ch <= T)%N).
  { intros u hl ch Hu Hin. unfold get_shadow in Hu. destruct (s_shadow st !! fst q) as [sh0|] eqn:E0; cbn in Hu.
    - exact (proj1 (proj2 (H _ _ E0)) u hl ch Hu Hin).
    - rewrite lookup_empty in Hu. discriminate. }
  assert (G3 : forall pg t, r_havp (get_shadow st (fst q)) !! pg = Some t -> (t <= T)%N).
  { intros pg t Hp. unfold get_shadow in Hp. destruct (s_shadow st !! fst q) as [sh0|] eqn:E0; cbn in Hp.
    - exact (proj2 (proj2 (H _ _ E0)) pg t Hp).
    - rewrite lookup_empty in Hp. discriminate. }
  split; [| split; [exact G2| exact G3]].
  intros o w t. destruct (Z.eq_dec o (snd q)) as [->|NEo].
  - rewrite lookup_insert_eq. intros X. inversion X. subst. split; [| exact HT].
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
  - rewrite lookup_insert_ne by congruence. apply G.
Qed.
End WR.


Definition xpend (X : extras) (p : option aptr) : extras := mkX (x_idle X) (x_zomb X) p (x_orph X) (x_fresh X).
Definition xorph (X : extras) (o : option N) : extras := mkX (x_idle X) (x_zomb X) (x_pend X) o (x_fresh X).


Definition NTF_SPEC : Prop :=
  forall (T : Type) (f : nat) X st L BL LS g bg i (k : mstate -> mapinfo -> M T) (bail : M T),
  INVL X st L BL LS -> hosts st bg g -> 0 <= i <= m_last_idx (MR st g) ->
  x_pend X = Some (fst bg, sstart (MR st g) i) -> x_fresh X = None -> x_orph X = None ->
  (1 <= f)%nat -> 49 - m_sizeclass (MR st g) <= Z.of_nat f ->
  exists st' mi LS',
    nontrivial_free dec_hdr f st g i k bail = k st' mi /\
    match mi with
    | None => INVL (xpend X None) st' L BL LS'
    | Some (base, len) =>
        exists r, snd base = 0 /\ s_regions st' !! (fst base) = Some r /\ r_kind r = RKGroup
          /\ len = round_up_pg (r_len r) /\ 0 < len
          /\ INVL (xorph (xpend X None) (Some (fst base))) st' L BL LS'
    end.


Lemma g_remove_perm lG : forall rest b l,
  Permutation lG ((b, l) :: rest) -> (forall y, In y rest -> fst y <> b) -> Permutation (g_remove b lG) rest.
Proof.
  induction lG as [|y lG IH]; intros rest b l P Hr.
  - apply Permutation_nil_cons in P. destruct P.
  - cbn. assert (Hy : In y ((b, l) :: rest)) by (eapply Permutation_in; [exact P| left; reflexivity]).
    destruct (Z.eqb_spec (fst y) b) as [E|NE].
    + destruct Hy as [<-|Hy]; [| exfalso; exact (Hr _ Hy E)].
      apply Permutation_cons_inv with (a := (b, l)). exact P.
    + destruct Hy as [<-|Hy]; [cbn in NE; congruence|].
      destruct (in_split _ _ Hy) as (r1 & r2 & ->).
      assert (P' : Permutation lG ((b, l) :: r1 ++ r2)).
      { apply Permutation_cons_inv with (a := y). eapply Permutation_trans; [exact P|].
        change ((b, l) :: r1 ++ y :: r2) with (((b, l) :: r1) ++ y :: r2). change (y :: (b, l) :: r1 ++ r2) with (y :: ((b, l) :: r1) ++ r2).
        apply Permutation_sym. apply Permutation_middle. }
      eapply Permutation_trans; [| apply Permutation_middle]. apply perm_skip. apply (IH _ _ l P').
      intros z Hz. apply Hr. apply in_app_iff in Hz. apply in_app_iff. cbn. tauto.
Qed.

Lemma round_up_ge x : x <= round_up_pg x.
Proof. unfold round_up_pg. pose proof (proj2 (Z.land_nonneg (-x) (PGSZ - 1)) ltac:(right; unfold PGSZ; lia)). lia. Qed.

Lemma perm_filter {A} (f : A -> bool) l l' : Permutation l l' -> Permutation (List.filter f l) (List.filter f l').
Proof.
  induction 1; cbn.
  - constructor.
  - destruct (f x); [apply perm_skip|]; assumption.
  - destruct (f x), (f y); try apply perm_swap; try apply perm_skip; apply Permutation_refl.
  - eapply Permutation_trans; eauto.
Qed.

Lemma regions_delete_perm (st : mstate) rid r (F : N * region -> bool) :
  s_regions st !! rid = Some r ->
  Permutation (List.filter F (map_to_list (s_regions st))) (List.filter F ((rid, r) :: map_to_list (delete rid (s_regions st)))).
Proof. intros H. apply perm_filter. apply Permutation_sym. apply map_to_list_delete. exact H. Qed.

Lemma inv_S_X X X' st BL : x_pend X' = x_pend X -> inv_S X st BL -> inv_S X' st BL.
Proof. intros E I. destruct I; constructor; rewrite ?E; assumption. Qed.

Section DROP.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (rid : N) (r : region).
Hypothesis INV : INVL X st L BL LS.
Hypothesis HO : x_orph X = Some rid.
Hypothesis Hr : s_regions st !! rid = Some r.
Let st' := drop_region rid st.
Let L' := KInv.set_groups (g_remove (r_base r) (ld_groups L)) L.
Let X' := xorph X None.

Lemma drop_lookup q : s_regions st' !! q = if (q =? rid)%N then None else s_regions st !! q.
Proof using st rid. ltac2:(PinC.pin_clear [@st; @rid]). apply lookup_drop_region. Qed.
Lemma drop_keep q rq : s_regions st !! q = Some rq -> q <> rid -> s_regions st' !! q = Some rq.
Proof using st rid. ltac2:(PinC.pin_clear [@st; @rid; @q]). intros H NE. rewrite drop_lookup. destruct (N.eqb_spec q
  rid); [congruence| exact H]. Qed.
Lemma drop_some q rq : s_regions st' !! q = Some rq -> s_regions st !! q = Some rq /\ q <> rid.
Proof using st rid. ltac2:(PinC.pin_clear [@st; @rid; @q]). rewrite drop_lookup. destruct (N.eqb_spec q rid);
  [discriminate| auto]. Qed.

Theorem INVL_drop_orph : INVL X' st' L' BL LS.
Proof using X st L BL LS rid r INV HO Hr. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @rid; @r; @INV; @HO; @Hr; @q;
  @st'; @X'; @v]).
  destruct INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof (ir_orph _ _ _ IR rid HO) as (r0 & Hr0 & Hk & NOG). rewrite Hr in Hr0. symmetry in Hr0. inversion Hr0. subst r0. clear Hr0.
  assert (KEEP : forall q rq, s_regions st !! q = Some rq -> r_kind rq <> RKGroup \/ q <> rid -> s_regions st' !! q = Some rq).
  { intros q rq Hq [K|NE]; apply drop_keep; auto. intros ->. rewrite Hr in Hq. inversion Hq. subst. congruence. }
  assert (FR : forall q rq, frontier st' q rq = frontier st q rq) by (intros; reflexivity).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - destruct IR as
      [ir_ids ir_shape ir_disj ir_resv ir_groups ir_metas ir_metalen ir_brkfront ir_shift ir_brkreg ir_brk1 ir_brk
       ir_cursor ir_orph];
    constructor; cbn -[drop_region g_remove frontier region_live_range round_up_pg Z.mul Z.pow Z.add].
    + intros q rq Hq. apply drop_some in Hq as [Hq _]. exact (ir_ids q rq Hq).
    + intros q rq Hq. apply drop_some in Hq as [Hq _]. exact (ir_shape q rq Hq).
    + intros q1 q2 r1 r2 H1 H2 NE. apply drop_some in H1 as [H1 _]. apply drop_some in H2 as [H2 _]. exact (ir_disj q1 q2 r1 r2 H1 H2 NE).
    + exact ir_resv.
    +
      apply g_remove_perm with (l := r_len r).
      * eapply Permutation_trans; [exact ir_groups|].
        eapply Permutation_trans; [apply Permutation_map; apply (regions_delete_perm st rid r _ Hr)|].
        cbn. rewrite Hk. cbn. apply perm_skip. unfold st', drop_region. cbn. apply Permutation_refl.
      * intros y Hy. apply in_map_iff in Hy as ([q rq] & <- & Hq). apply filter_In in Hq as [Hq Hkq]. cbn in Hkq |- *.
        apply elem_of_list_In in Hq || apply list_elem_of_In in Hq. apply elem_of_map_to_list in Hq.
        unfold st', drop_region in Hq. cbn in Hq. apply lookup_delete_Some in Hq as [NE Hq].
        destruct (r_kind rq) eqn:Ek; try discriminate.
        intros E. pose proof (ir_disj q rid rq r Hq Hr ltac:(congruence)) as D. unfold region_live_range in D. rewrite Ek, Hk in D.
        pose proof (ir_shape _ _ Hq) as (S1 & _ & S3 & _). pose proof (ir_shape _ _ Hr) as (T1 & _ & T3 & _).
        pose proof (round_up_ge (r_len rq)). pose proof (round_up_ge (r_len r)). lia.
    + eapply Permutation_trans; [exact ir_metas|].
      eapply Permutation_trans; [apply Permutation_map; apply (regions_delete_perm st rid r _ Hr)|].
      cbn. rewrite Hk. cbn. unfold st', drop_region. cbn. apply Permutation_refl.
    + intros q rq Hq K. apply drop_some in Hq as [Hq _]. rewrite FR. exact (ir_metalen q rq Hq K).
    + intros q rq Hq K. apply drop_some in Hq as [Hq _]. rewrite FR. exact (ir_brkfront q rq Hq K).
    + destruct ir_shift as [S1 [S2|(q & rq & Hq & K & E)]]; split; [exact S1| left; exact S2| exact S1|].
      right. exists q, rq. split; [apply KEEP; [exact Hq| left; congruence]| auto].
    + intros b l. rewrite ir_brkreg. split; intros (q & rq & Hq & K & E1 & E2); exists q, rq.
      * split; [apply KEEP; [exact Hq| left; congruence]| auto].
      * apply drop_some in Hq as [Hq _]. auto.
    + intros q1 q2 r1 r2 H1 H2. apply drop_some in H1 as [H1 _]. apply drop_some in H2 as [H2 _]. exact (ir_brk1 q1 q2 r1 r2 H1 H2).
    + revert ir_brk. change (c_brk (s_ctx st')) with (c_brk (s_ctx st)). destruct (c_brk (s_ctx st)) as [| |brid boff]; intros IBK.
      * destruct IBK as [B NB]. split; [exact B|]. intros q rq Hq. apply drop_some in Hq as [Hq _]. exact (NB q rq Hq).
      * exact IBK.
      * destruct IBK as [B (rq & Hq & K & E)]. split; [exact B|]. exists rq. split; [apply KEEP; [exact Hq| left; congruence]| auto].
    + destruct ir_cursor as (C1 & C2 & C3). split; [exact C1|]. split; [exact C2|].
      intros q off E. destruct (C3 q off E) as (rq & Hq & K & B). exists rq. split; [apply KEEP; [exact Hq| left; destruct K; congruence]| auto].
    + intros q Hq. cbn in Hq. discriminate.
  - destruct IA; constructor; try assumption.
    + intros a ar Ha. destruct (ia_areas a ar Ha) as ((rq & Hq & K & M & P & F) & rest). split; [| exact rest].
      exists rq. rewrite FR. split; [apply KEEP; [exact Hq| left; destruct K; congruence]| auto].
    + intros q Hq. destruct (ia_availptr q Hq) as (rq & Hrq & K). exists rq. split; [apply KEEP; [exact Hrq| left; destruct K; congruence]| exact K].
  - apply (inv_M_ext X' st st'); [reflexivity| reflexivity|]. apply (inv_M_X X); [reflexivity| reflexivity| exact IM].
  - apply (inv_L_ext st st'); [reflexivity| reflexivity| intros h; destruct h; reflexivity| exact IL].
  - destruct IG as [G1 G2 G3 G4 G5]. constructor.
    + intros m b ai Hb. apply (group_ok_ext X' st st'); [reflexivity| reflexivity| |].
      * intros q rq Hq K E. apply KEEP; [exact Hq|]. right. intros ->. specialize (NOG b E). rewrite NOG in Hb. discriminate.
      * apply (group_ok_X X); [reflexivity|]. eapply G1. exact Hb.
    + exact G2.
    + exact G3.
    + intros q rq Hq K _. apply drop_some in Hq as [Hq NE]. apply (G4 q rq Hq K). rewrite HO. congruence.
    + intros b h Hb. destruct (G5 b h Hb) as (rq & Hq & K). exists rq. split; [| exact K]. apply KEEP; [exact Hq|]. right. intros E. specialize (NOG b E). rewrite NOG in Hb. discriminate.
  - apply (inv_S_ext X' st st' BL); [reflexivity| reflexivity| reflexivity|]. apply (inv_S_X X); [reflexivity| exact IS].
  - assert (GS : forall q, q <> rid -> get_shadow st' q = get_shadow st q).
    { intros q NE. unfold get_shadow, st', drop_region. cbn. rewrite lookup_delete_ne by congruence. reflexivity. }
    assert (KN : forall q o v, q <> rid -> known st (q, o) v -> known st' (q, o) v).
    { intros q o v NE K. unfold known, SHd in *. cbn [fst snd] in *. rewrite GS by exact NE. exact K. }
    assert (UN : forall q o, q <> rid -> unknown st (q, o) -> unknown st' (q, o)).
    { intros q o NE K. unfold unknown, SHd in *. cbn [fst snd] in *. rewrite GS by exact NE. exact K. }
    assert (HNE : forall b m, hosts st b m -> fst b <> rid).
    { intros b m [ai Hb] E. specialize (NOG b E). rewrite NOG in Hb. discriminate. }
    destruct ISH as [D1 D2 D3 D4 D5 D6]; constructor.
    + intros q sh Hq. unfold st', drop_region in Hq. cbn in Hq. apply lookup_delete_Some in Hq as [NE Hq].
      destruct (D1 q sh Hq) as (rq & Hrq & K). exists rq. split; [apply drop_keep; auto| exact K].
    + intros q sh Hq. unfold st', drop_region in Hq. cbn in Hq. apply lookup_delete_Some in Hq as [NE Hq]. eapply D2. exact Hq.
    + intros b m i Hb Hi. apply KN; [exact (HNE b m Hb)|]. apply (D3 b m i Hb Hi).
    + intros b m o Hb Ho. apply UN; [exact (HNE b m Hb)|]. apply (D4 b m o Hb Ho).
    + intros b m p i Hb Hml Hs. destruct (D5 b m p i Hb Hml Hs) as ((v3 & K3 & E3 & R3) & K2 & K1 & Q).
      pose proof (HNE b m Hb) as NE.
      split; [exists v3; split; [apply KN; [exact NE| exact K3]| auto]|]. split; [apply KN; [exact NE| exact K2]|]. split; [apply KN; [exact NE| exact K1]| exact Q].
    + intros k m i Hkk Hs. destruct (D6 k m i Hkk Hs) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      assert (NE : fst (bslot k) <> rid).
      { destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & _ & Ek). rewrite Ek. rewrite (slot_start'_eq _ _ _ IM _ _ _ Hb). exact (HNE b m Hb). }
      split; [apply KN; [exact NE| exact A1]|]. split; [apply KN; [exact NE| exact A2]|]. split; [apply KN; [exact NE| exact A3]|]. split; [apply KN; [exact NE| exact A4]|].
      split; [exact A5|]. split.
      * intros Hres. destruct (A6 Hres) as (B1 & B2 & B3 & B4 & B5 & B6). repeat split; try (apply KN; [exact NE| assumption]). exact B6.
      * split; [intros Hres; apply KN; [exact NE| apply A7; exact Hres]|]. intros a Ha. apply UN; [exact NE| apply A8; exact Ha].
Qed.
End DROP.


Lemma In_perm_map {A B} (f : A -> B) l l' x : Permutation l (map f l') -> In x l' -> In (f x) l.
Proof. intros P Hx. eapply Permutation_in; [apply Permutation_sym; exact P|]. apply in_map. exact Hx. Qed.

Lemma group_region_in_ledger X st L rid r :
  inv_R X st L -> s_regions st !! rid = Some r -> r_kind r = RKGroup -> In (r_base r, r_len r) (ld_groups L).
Proof.
  intros IR Hr Hk. pose proof (ir_groups _ _ _ IR) as P.
  apply (In_perm_map (fun kr : N * region => (r_base (snd kr), r_len (snd kr))) _ _ (rid, r) P).
  apply filter_In. split; [| rewrite Hk; reflexivity]. apply list_elem_of_In. apply elem_of_map_to_list. exact Hr.
Qed.

Lemma brk_quiet_of X st L : inv_R X st L -> brk_quiet L.
Proof.
  intros IR. pose proof (ir_brk _ _ _ IR) as B. unfold brk_quiet.
  destruct (c_brk (s_ctx st)); [destruct B as [-> _]| rewrite B| destruct B as [-> _]]; exact I.
Qed.

Section FREE.
Hypothesis NTF : NTF_SPEC.

Theorem free_INVL st L BL LS c off n :
  INVL x0 st L BL LS -> In ((c, off), n) BL ->
  ftree L (free st (Some (aadd c (UNIT * off))))
        (fun L' st' => exists LS', INVL x0 st' L' (bl_remove c BL) LS').
Proof using NTF. ltac2:(PinC.pin_clear [@NTF; @INV; @st; @L; @BL; @LS; @q; @rid; @r; @Hr; @st']).
  intros INV Hk.
  destruct (block_facts x0 st L BL LS INV c off n Hk) as (m & bm & i & ai & a & ar & ka & BF).
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  unfold free. rewrite (free_hdr_eq st c off n m bm i ai a ar ka BF). cbn [sbind].
  set (p := aadd c (UNIT * off)).
  set (st1 := wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st)).
  assert (CE1 : ctrl_eq st st1) by (eapply ctrl_eq_trans; [apply ctrl_eq_wr8| apply ctrl_eq_wr16]).
  assert (TK1 : s_tick st1 = s_tick st) by reflexivity.
  pose proof (bf_slot _ _ _ _ _ _ _ _ _ _ _ BF) as Hs. pose proof (bf_c _ _ _ _ _ _ _ _ _ _ _ BF) as Ec.
  pose proof (bf_fit _ _ _ _ _ _ _ _ _ _ _ BF) as FIT. pose proof (bf_off _ _ _ _ _ _ _ _ _ _ _ BF) as OFF. pose proof (bf_n _ _ _ _ _ _ _ _ _ _ _ BF) as N0.
  pose proof (bf_stride _ _ _ _ _ _ _ _ _ _ _ BF) as [SG _].
  assert (INV1 : INVL (xpend x0 (Some c)) st1 L (bl_remove c BL) LS).
  { change c with (bslot ((c, off), n)) at 1 2.
    apply (INVL_remove_block x0 st st1 L BL LS ((c, off), n) INV Hk eq_refl CE1 TK1).
    - intros m' i' Hs' q Hq. cbn [bslot fst snd] in Hs', Hq. rewrite Hs in Hs'. inversion Hs'. subst m' i'.
      subst st1. unfold wr16. rewrite !cell_read_wr8_other; [reflexivity| | |];
        intros ->; apply Hq; unfold inT; subst p; rewrite Ec; cbn [fst snd aadd]; rewrite sstart_succ; unfold UNIT, IB in *; lia.
    - subst st1. unfold wr16. set (P := fun rid : N => exists r, s_regions st !! rid = Some r /\ r_kind r = RKGroup).
      change (forall rid sh, s_shadow (wr8 (aadd (aadd p (-2)) 1) (Z.shiftr 0 8) (wr8 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st))) !! rid = Some sh -> P rid).
      assert (HP : P (fst bm)) by (destruct (ig_region _ _ _ IG _ _ (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF)) as (r & Hr & Hkr); exists r; auto).
      assert (Efst : forall d1 d2, fst (aadd (aadd p d1) d2) = fst bm) by (intros; subst p; rewrite Ec; reflexivity).
      assert (Efst1 : forall d1, fst (aadd p d1) = fst bm) by (intros; subst p; rewrite Ec; reflexivity).
      apply (wr8_dom _ _ _ P); [apply (wr8_dom _ _ _ P); [apply (wr8_dom _ _ _ P); [exact (ish_dom _ _ ISH)|]|]|]; rewrite ?Efst, ?Efst1; exact HP.
    - subst st1. unfold wr16. apply wr8_tks; [cbn; lia|]. apply wr8_tks; [cbn; lia|]. apply wr8_tks; [cbn; lia|]. exact (ish_ticks _ _ ISH). }
  unfold free_tail.
  assert (MR1' : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; reflexivity).
  assert (MR1 : forall x, get_meta_rec st1 x = get_meta_rec st x) by exact MR1'.
  rewrite !MR1.
  pose proof (bf_notA _ _ _ _ _ _ _ _ _ _ _ BF) as NA. pose proof (bf_notF _ _ _ _ _ _ _ _ _ _ _ BF) as NF. unfold tbit in NA, NF.
  pose proof (bf_i _ _ _ _ _ _ _ _ _ _ _ BF) as Hi.
  rewrite (guard_true 60) by (unfold testbit; rewrite Z.lor_spec; fold (MR st m); rewrite NA, NF; reflexivity).
  fold (MR st m).
  destruct (negb ((m_freed (MR st m) =? 0) || (Z.lor (m_freed (MR st m)) (m_avail (MR st m)) + bit i =? mask_upto (m_last_idx (MR st m))))) eqn:BR.
  -
    cbn [ftree ret]. exists LS.
    pose proof (ig_ok _ _ _ IG _ _ _ (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF)) as GO.
    pose proof (g_masks _ _ _ _ _ _ GO) as (M1 & M2 & M3 & M4 & M5 & M6).
    assert (Efun : upd_meta m (m_set_freed (m_freed (MR st m) + bit i)) st1
                  = upd_meta m (fun r => m_set_avail (m_avail (MR st m)) (m_set_freed (m_freed (MR st m) + bit i) r)) st1).
    { unfold upd_meta. f_equal. all: rewrite <- (MR1 m); fold (MR st1 m); destruct (MR st1 m); reflexivity. }
    rewrite Efun.
    assert (Hfr : m_freed (MR st m) <> 0).
    { intros E. rewrite E in BR. cbn in BR. discriminate. }
    apply (INVL_mask_change (xpend x0 (Some c)) st1 L (bl_remove c BL) LS m bm ai (m_avail (MR st m)) (m_freed (MR st m) + bit i) None INV1).
    + exact (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF).
    + rewrite !MR1'. rewrite bit_eq. unfold tbit.
      split; [exact M1|]. split; [pose proof (Z.pow_nonneg 2 i); lia|]. split; [exact M3|]. split; [| split].
      * intros j Hj. rewrite testbit_add_bit by (auto; lia). rewrite Bool.orb_true_iff. intros [H|H]; [apply M4; auto| apply Z.eqb_eq in H; lia].
      * intros j Hj Ha. rewrite testbit_add_bit by (auto; lia). rewrite Bool.orb_true_iff. intros [H|H]; [exact (M5 j Hj Ha H)| apply Z.eqb_eq in H; subst j; rewrite NA in Ha; discriminate].
      * pose proof (bf_ai _ _ _ _ _ _ _ _ _ _ _ BF) as AI. intros j Hj. rewrite testbit_add_bit by (auto; lia). unfold tbit in M6. rewrite (M6 j Hj). reflexivity.
    +
      intros j Hj. rewrite !MR1'. cbn zeta.
      destruct INV1 as (_ & _ & _ & _ & _ & IS1 & _).
      pose proof (is_part _ _ _ IS1 bm m ai j (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF) ltac:(rewrite MR1'; exact Hj)) as P1.
      rewrite !MR1' in P1. cbn zeta in P1. cbn [x_pend xpend] in P1.
      unfold tbit in *. rewrite bit_eq. rewrite testbit_add_bit by (auto; lia).
      rewrite (slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ ai (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF))) in P1 |- *.
      assert (N5 : ~ (@None aptr = Some (fst bm, sstart (MR st m) j))) by discriminate.
      destruct (Z.eqb_spec i j) as [<-|NE].
      * rewrite <- Ec in P1 |- *. rewrite NF, Bool.orb_false_l || rewrite Bool.orb_true_r.
        unfold one5 in P1 |- *. rewrite NF in P1.
        clear - P1. revert P1.
        generalize (Z.testbit (m_avail (MR st m)) i = true) as A.
        generalize (In c (map bslot (bl_remove c BL))) as U. generalize (s_groups st1 !! c <> None) as Hh.
        generalize (@eq (option aptr) (Some c) (Some c)) as P5 || idtac.
        intros. assert (FF : ~ (false = true)) by discriminate. assert (N5 : forall x : aptr, ~ (@None aptr = Some x)) by discriminate.
        pose proof (N5 c). pose proof (@eq_refl (option aptr) (Some c)). tauto.
      * rewrite Bool.orb_false_r.
        assert (NS : ~ (Some c = Some (fst bm, sstart (MR st m) j))).
        { intros E. apply NE. assert (E2 : slot_start' (MR st m) i = slot_start' (MR st m) j).
          { rewrite !(slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ ai (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF))). rewrite <- Ec. congruence. }
          exact (proj2 (slot_key_inj _ _ _ IS _ _ _ _ _ _ (ex_intro _ ai (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF)) (ex_intro _ ai (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF)) Hi Hj E2)). }
        unfold one5 in P1 |- *.
        clear - P1 NS N5. revert P1 NS N5.
        generalize (Z.testbit (m_avail (MR st m)) j = true) as A. generalize (Z.testbit (m_freed (MR st m)) j = true) as F.
        generalize (In (fst bm, sstart (MR st m) j) (map bslot (bl_remove c BL))) as U. generalize (s_groups st1 !! (fst bm, sstart (MR st m) j) <> None) as Hh.
        intros. tauto.
    + right. split.
      * intros s Hs'. cbn in Hs'. inversion Hs'. subst s. exists i. rewrite !MR1'. split; [exact Hi|]. rewrite (slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ ai (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF))). exact Ec.
      * intros s Hs'. discriminate.
    + intros _ sc Hin Hnh. split; [| pose proof (Z.pow_nonneg 2 i); rewrite bit_eq; lia]. exact (proj1 (g_rest _ _ _ _ _ _ GO ltac:(discriminate) sc Hin Hnh)).
    + intros _ Hsc NI. exfalso. apply Hfr. rewrite MR1' in Hsc. exact (proj2 (g_unlisted _ _ _ _ _ _ GO ltac:(discriminate) Hsc NI)).
    + intros _ Hsc Hst. exfalso. apply Hfr. rewrite MR1' in Hsc, Hst. exact (proj2 (g_under _ _ _ _ _ _ GO ltac:(discriminate) Hsc Hst)).
  -
    pose proof (bf_hosts _ _ _ _ _ _ _ _ _ _ _ BF) as Hb.
    assert (Hsc0 : 0 <= m_sizeclass (MR st m)).
    { pose proof (g_sc _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)) as [[? _]|(E63 & _)]; lia. }
    destruct (NTF mstate FUEL (xpend x0 (Some c)) st1 L (bl_remove c BL) LS m bm i
                (fun st2 mi => match mi with
                               | Some (base, len) => if negb (len =? 0)
                                   then SVis (EMunmap (conc st2 base) len) (fun ru => if munmap_answer_ok ru then ret (drop_region (fst base) st2) else bad_answer (ret st1))
                                   else ret st2
                               | None => ret st2 end) (ret st1) INV1)
      as (st' & mi & LS' & EQ & POST).
    + apply (hosts_ext st st1); [reflexivity|]. exists ai. exact Hb.
    + rewrite MR1'. exact Hi.
    + cbn [x_pend xpend]. rewrite MR1', Ec. reflexivity.
    + reflexivity.
    + reflexivity.
    + unfold FUEL. lia.
    + rewrite MR1'. unfold FUEL. lia.
    + rewrite EQ. destruct mi as [[base len]|].
      * destruct POST as (r & Hb0 & Hr & Hkr & Hlen & Hpos & INV').
        destruct (Z.eqb_spec len 0) as [|NZ]; [lia|]. cbn [negb].
        pose proof INV' as (IR' & _).
        cbn [ftree]. split.
        -- split; [exact (brk_quiet_of _ _ _ IR')|]. exists (r_len r). split; [| right; exact Hlen].
           rewrite (conc_eq st' base r Hr), Hb0, Z.add_0_r. exact (group_region_in_ledger _ _ _ _ _ IR' Hr Hkr).
        -- intros z. cbn [answer_ok]. destruct (munmap_answer_ok z); [| exact I].
           cbn [ftree ret]. exists LS'. rewrite (conc_eq st' base r Hr), Hb0, Z.add_0_r.
           apply (INVL_drop_orph (xorph (xpend (xpend x0 (Some c)) None) (Some (fst base))) st' L (bl_remove c BL) LS' (fst base) r INV' eq_refl Hr).
      * cbn [ftree ret]. exists LS'. exact POST.
Qed.
End FREE.
End MI_WFree2.

Module MI_Pres3.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import STree MallocAnd3More.Malloc MallocCtrl KInv MI_Tree MI_Inv_general.MI_Inv
  MI_Inv MI_KitAnd2More.MI_Kit MallocAnd3More.MI_Arith MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Ext2 MI_KitAnd2More.MI_Shadow
  MallocngInvariant_MGeom.MI_Pres1 MallocngInvariant_MGeom.MI_Pres2.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Record ctx_scalars_eq (c c' : mctx) : Prop := mkCS {
  cs_secret : c_secret c' = c_secret c;
  cs_init : c_init_done c' = c_init_done c;
  cs_fmh : c_free_meta_head c' = c_free_meta_head c;
  cs_am : c_avail_meta c' = c_avail_meta c;
  cs_amc : c_avail_meta_count c' = c_avail_meta_count c;
  cs_amac : c_avail_meta_area_count c' = c_avail_meta_area_count c;
  cs_shift : c_meta_alloc_shift c' = c_meta_alloc_shift c;
  cs_mah : c_meta_area_head c' = c_meta_area_head c;
  cs_mat : c_meta_area_tail c' = c_meta_area_tail c;
  cs_amas : c_avail_meta_areas c' = c_avail_meta_areas c;
  cs_active : c_active c' = c_active c;
  cs_usage : c_usage c' = c_usage c;
  cs_brk : c_brk c' = c_brk c;
  cs_mc : 0 <= c_mmap_counter c' < 2^32;
  cs_seq : 0 <= c_seq c' < 256;
  cs_bounces : forall i v, c_bounces c' !! i = Some v -> 0 <= i < 32 /\ 0 <= v < 256;
  cs_unmap : forall i v, c_unmap_seq c' !! i = Some v -> 0 <= i < 32 /\ 0 <= v < 256
}.

Section CTX.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (f : mctx -> mctx).
Hypothesis INV : INVL X st L BL LS.
Hypothesis CS : ctx_scalars_eq (s_ctx st) (f (s_ctx st)).
Let st' := upd_ctx f st.

Theorem INVL_ctx_scalars : INVL X st' L BL LS.
Proof using X st L BL LS f INV CS. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @f; @INV; @CS; @st']).
  destruct INV as (IR & IA & IM & IL & IG & IS & ISH). destruct CS as [cs_secret cs_init cs_fmh cs_am cs_amc cs_amac cs_shift cs_mah cs_mat cs_amas cs_active cs_usage cs_brk cs_mc cs_seq cs_bounces cs_unmap].
  assert (FR : forall rid r, frontier st' rid r = frontier st rid r) by (intros; unfold frontier, st'; cbn; rewrite cs_amas; reflexivity).
  assert (HE : forall h, get_head st' h = get_head st h) by (intros [sc|]; unfold st'; cbn; unfold active, ctx; cbn; rewrite ?cs_active, ?cs_fmh; reflexivity).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - destruct IR as
      [ir_ids ir_shape ir_disj ir_resv ir_groups ir_metas ir_metalen ir_brkfront ir_shift ir_brkreg ir_brk1 ir_brk
       ir_cursor ir_orph];
    constructor; unfold st'; cbn; rewrite ?cs_shift, ?cs_brk, ?cs_amac, ?cs_amas; try assumption.
    + eapply Permutation_trans; [exact ir_metas|]. erewrite map_ext; [apply Permutation_refl|]. intros [rid r]; cbn. rewrite FR. reflexivity.
    + intros rid r H1 H2. rewrite FR. exact (ir_metalen rid r H1 H2).
    + intros rid r H1 H2. rewrite FR. exact (ir_brkfront rid r H1 H2).
  - destruct IA; constructor; unfold st'; cbn; rewrite ?cs_secret, ?cs_init, ?cs_fmh, ?cs_am, ?cs_amc, ?cs_amac, ?cs_mah, ?cs_mat, ?cs_amas, ?cs_active, ?cs_usage; try assumption.
    + split; [exact cs_mc|]. split; [exact cs_seq|]. split; [exact cs_bounces| exact cs_unmap].
    + intros a ar Ha. destruct (ia_areas a ar Ha) as ((r & ? & ? & ? & ? & ?) & ? & ? & ?). split; [| auto]. exists r. rewrite FR. auto.
    + intros sc Hsc. unfold usage, ctx. cbn. rewrite cs_usage. exact (ia_usage sc Hsc).
  - apply (inv_M_ext X st st'); [reflexivity| reflexivity| exact IM].
  - apply (inv_L_ext st st'); [reflexivity| reflexivity| exact HE| exact IL].
  - destruct IG as [G1 G2 G3 G4 G5]; constructor; try assumption.
    intros m b ai Hb. apply (group_ok_ext X st st'); [reflexivity| reflexivity| auto|]. eapply G1. exact Hb.
  - apply (inv_S_ext X st st' BL); [reflexivity| reflexivity| reflexivity| exact IS].
  - apply (inv_SH_view st st'); try reflexivity. exact ISH.
Qed.
End CTX.

Lemma ia_ctx_facts st : inv_A st ->
  0 <= c_mmap_counter (s_ctx st) < 2^32 /\ 0 <= c_seq (s_ctx st) < 256
  /\ (forall i v, c_bounces (s_ctx st) !! i = Some v -> 0 <= i < 32 /\ 0 <= v < 256)
  /\ (forall i v, c_unmap_seq (s_ctx st) !! i = Some v -> 0 <= i < 32 /\ 0 <= v < 256).
Proof. intros IA. exact (ia_ctx _ IA). Qed.

Lemma INVL_step_seq X st L BL LS : INVL X st L BL LS -> INVL X (step_seq st) L BL LS.
Proof.
  intros INV. pose proof (ia_ctx_facts st (proj1 (proj2 INV))) as (C1 & C2 & C3 & C4).
  unfold step_seq. destruct (Z.eqb_spec (c_seq (ctx st)) 255) as [E|NE]; apply INVL_ctx_scalars; auto; constructor; cbn; auto; try lia.
  - intros i v H. rewrite lookup_empty in H. discriminate.
  - unfold ctx in NE. lia.
Qed.

Lemma INVL_record_seq X st L BL LS sc : INVL X st L BL LS -> INVL X (record_seq sc st) L BL LS.
Proof.
  intros INV. pose proof (ia_ctx_facts st (proj1 (proj2 INV))) as (C1 & C2 & C3 & C4).
  unfold record_seq. destruct (sc_in_seq_range sc) eqn:E; [| exact INV].
  apply INVL_ctx_scalars; auto; constructor; cbn; auto.
  unfold sc_in_seq_range in E. apply Bool.andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  intros i v. destruct (Z.eq_dec i (sc - 7)) as [->|NEi].
  - rewrite lookup_insert_eq. intros H. inversion H. subst. lia.
  - rewrite lookup_insert_ne by congruence. apply C4.
Qed.

Lemma INVL_set_bounce X st L BL LS i v : INVL X st L BL LS -> 0 <= i < 32 -> 0 <= v < 256 -> INVL X (set_bounce i v st) L BL LS.
Proof.
  intros INV Hi Hv. pose proof (ia_ctx_facts st (proj1 (proj2 INV))) as (C1 & C2 & C3 & C4).
  unfold set_bounce. apply INVL_ctx_scalars; auto; constructor; cbn; auto.
  intros j w. destruct (Z.eq_dec j i) as [->|NE].
  - rewrite lookup_insert_eq. intros H. inversion H. subst. lia.
  - rewrite lookup_insert_ne by congruence. apply C3.
Qed.

Lemma bounces_range st i : inv_A st -> 0 <= bounces st i < 256.
Proof.
  intros IA. pose proof (ia_ctx_facts st IA) as (_ & _ & C3 & _). unfold bounces, ctx.
  destruct (c_bounces (s_ctx st) !! i) as [v|] eqn:E; cbn; [| lia]. exact (proj2 (C3 _ _ E)).
Qed.

Lemma INVL_account_bounce X st L BL LS sc : INVL X st L BL LS -> INVL X (account_bounce sc st) L BL LS.
Proof.
  intros INV. unfold account_bounce. destruct (sc_in_seq_range sc) eqn:E; [| exact INV].
  unfold sc_in_seq_range in E. apply Bool.andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  destruct (negb _ && _); [| exact INV].
  pose proof (bounces_range st (sc - 7) (proj1 (proj2 INV))).
  destruct (Z.ltb_spec (bounces st (sc - 7) + 1) 100); apply INVL_set_bounce; auto; lia.
Qed.

Lemma INVL_decay_bounces X st L BL LS sc : INVL X st L BL LS -> INVL X (decay_bounces sc st) L BL LS.
Proof.
  intros INV. unfold decay_bounces. destruct (sc_in_seq_range sc && _) eqn:E; [| exact INV].
  apply Bool.andb_true_iff in E as [E1 E2]. unfold sc_in_seq_range in E1. apply Bool.andb_true_iff in E1 as [E0 E1]. apply Z.leb_le in E0. apply Z.ltb_lt in E1.
  apply Bool.negb_true_iff in E2. apply Z.eqb_neq in E2.
  pose proof (bounces_range st (sc - 7) (proj1 (proj2 INV))).
  apply INVL_set_bounce; auto; lia.
Qed.

Lemma INVL_mmap_counter X st L BL LS : INVL X st L BL LS ->
  INVL X (upd_ctx (fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c) st) L BL LS.
Proof.
  intros INV. pose proof (ia_ctx_facts st (proj1 (proj2 INV))) as (C1 & C2 & C3 & C4).
  apply INVL_ctx_scalars; auto; constructor; cbn; auto. unfold u32. apply Z.mod_pos_bound. lia.
Qed.



Definition rem (g : aptr) (l : list aptr) : list aptr := remove (fun x y => aptr_eq_dec x y) g l.
Definition xzomb (X : extras) (l : list aptr) : extras := mkX (x_idle X) l (x_pend X) (x_orph X) (x_fresh X).
Definition xidle (X : extras) (l : list aptr) : extras := mkX l (x_zomb X) (x_pend X) (x_orph X) (x_fresh X).

Lemma in_rem x g l : In x (rem g l) <-> In x l /\ x <> g.
Proof. unfold rem. split; [apply in_remove|]. intros [H NE]. apply in_in_remove; auto. Qed.

Lemma present_of_mem st m b : m_mem (MR st m) = Some b -> s_metas st !! m <> None.
Proof. unfold MR, get_meta_rec. destruct (s_metas st !! m); cbn; [discriminate| discriminate]. Qed.
Lemma present_of_next st m x : m_next (MR st m) = Some x -> s_metas st !! m <> None.
Proof. unfold MR, get_meta_rec. destruct (s_metas st !! m); cbn; [discriminate| discriminate]. Qed.

Lemma gcnt_ext_groups st st' :
  s_groups st' = s_groups st ->
  (forall b h m, s_groups st !! b = Some h -> g_meta h = Some m ->
     m_sizeclass (MR st' m) = m_sizeclass (MR st m) /\ cnt_of (MR st' m) = cnt_of (MR st m)) ->
  forall sc, gcnt st' sc = gcnt st sc.
Proof.
  intros HG HM sc. unfold gcnt. rewrite HG. f_equal. apply map_ext_in. intros [b h] Hin. cbn.
  destruct (g_meta h) as [m|] eqn:Eh; [| reflexivity].
  apply list_elem_of_In in Hin. apply elem_of_map_to_list in Hin.
  destruct (HM b h m Hin Eh) as [E1 E2]. rewrite E1, E2. reflexivity.
Qed.

Section UNZOMBIE.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (g : aptr).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hz : In g (x_zomb X).
Let X' := xzomb X (rem g (x_zomb X)).
Let st' := put_meta g meta0 st.

Lemma uz_R x : MR st' x = if aptr_eqb x g then meta0 else MR st x.
Proof using st g. ltac2:(PinC.pin_clear [@st; @g; @st']). unfold st', MR. apply get_meta_rec_put. Qed.
Lemma uz_R_other x : x <> g -> MR st' x = MR st x.
Proof using st g. ltac2:(PinC.pin_clear [@st; @g]). intros NE. rewrite uz_R, aptr_eqb_neq by exact NE. reflexivity. Qed.

Theorem INVL_unzombie : INVL X' st' L BL LS.
Proof using X st L BL LS g INV Hz. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @g; @INV; @Hz; @st']).
  destruct INV as (IR & IA & IM & IL & IG & IS & ISH).
  destruct (im_zomb _ _ _ IM g Hz) as (NIg & Ng & Pg & bg & Mg & NGg).
  assert (NLg : forall b, ~ hosts st b g).
  { intros b [ai Hb]. destruct (im_hdr _ _ _ IM _ _ Hb) as (m & Em & Hm & _). cbn in Em. inversion Em. subst m. rewrite Mg in Hm. inversion Hm. subst. rewrite Hb in NGg. discriminate. }
  assert (RG : forall b m, hosts st b m -> MR st' m = MR st m).
  { intros b m Hm. apply uz_R_other. intros ->. exact (NLg b Hm). }
  assert (KEYS : forall x, s_metas st' !! x <> None <-> s_metas st !! x <> None).
  { intros x. unfold st'. rewrite lookup_metas_put. destruct (aptr_eqb_spec x g) as [->|NE]; [| tauto].
    split; [intros _; exact (present_of_mem st g bg Mg)| intros _; discriminate]. }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - apply (inv_R_X X); [reflexivity|]. destruct IR; constructor; try assumption.
  - destruct IA; constructor; try assumption.
    + intros m mr Hm. assert (K : s_metas st' !! m <> None) by congruence. apply KEYS in K.
      destruct (s_metas st !! m) as [mr0|] eqn:E; [| congruence]. exact (ia_metas m mr0 E).
    + destruct ia_avail as [A1 A2]. split; [exact A1|]. intros Hc. destruct (A2 Hc) as (a & T & E & Hk). exists a. split; [exact T|]. split; [exact E|].
      intros k Hk2. destruct (s_metas st' !! mslot a k) eqn:E2; [| reflexivity]. exfalso.
      assert (K : s_metas st' !! mslot a k <> None) by congruence. apply KEYS in K. apply K. apply Hk. exact Hk2.
    + intros sc Hsc. change (usage st' sc) with (usage st sc). rewrite (ia_usage sc Hsc). symmetry. apply gcnt_ext_groups; [reflexivity|].
      intros b h m Hb Eh. destruct (im_hdr _ _ _ IM _ _ Hb) as (m' & Em & Hm & _). rewrite Eh in Em. inversion Em. subst m'.
      rewrite (RG b m); [auto|]. destruct h as [gm gai]. cbn in Eh. subst gm. exists gai. exact Hb.
  - destruct IM as [M1 M2 M3 M4 M5]; constructor.
    + intros m Hm. rewrite uz_R in Hm |- *. destruct (aptr_eqb m g); [reflexivity|]. apply M1. exact Hm.
    + intros m b Hm. rewrite uz_R in Hm. destruct (aptr_eqb_spec m g) as [->|NE]; [cbn in Hm; discriminate|].
      destruct (M2 m b Hm) as [H|H]; [left; exact H| right]. cbn. apply in_rem. auto.
    + intros b h Hb. destruct (M3 b h Hb) as (m & Em & Hm & Hai). exists m.
      assert (NE : m <> g) by (intros ->; apply (NLg b); destruct h as [gm gai]; cbn in Em; subst gm; exists gai; exact Hb).
      rewrite (uz_R_other m NE). auto.
    + intros m Hm. cbn in Hm. destruct (M4 m Hm) as [E NI]. split; [| exact NI].
      unfold st'. rewrite lookup_metas_put. destruct (aptr_eqb_spec m g) as [->|NE]; [reflexivity| exact E].
    + intros z Hz'. cbn in Hz'. apply in_rem in Hz' as [Hz' NE]. destruct (M5 z Hz') as (A1 & A2 & A3 & b & A4 & A5).
      rewrite (uz_R_other z NE). repeat split; auto. exists b. auto.
  - destruct IL as [L1 L2 L3 L4 L5 L6 L7 L9]; constructor; try assumption.
    + intros h. pose proof (L2 h) as D. destruct (LS h) as [|a l] eqn:E; [exact I|]. cbn [dll] in D |- *.
      eapply linked_ext; [| | exact D]; intros x Hx; rewrite uz_R_other; try reflexivity; intros ->; apply NIg; exists h; rewrite E.
      * apply In_removelast in Hx. apply in_app_iff in Hx. cbn in Hx |- *. tauto.
      * apply In_tl in Hx. apply in_app_iff in Hx. cbn in Hx |- *. tauto.
    + intros m. destruct (aptr_eqb_spec m g) as [->|NE].
      * rewrite uz_R, aptr_eqb_refl. cbn. split; [| reflexivity]. split; [intros H; exfalso; exact (NIg H)| intros H; exfalso; apply H; reflexivity].
      * rewrite (uz_R_other m NE). apply L5.
    + intros m Hm. destruct (aptr_eqb_spec m g) as [->|NE]; [exfalso; apply NIg; exists LFree; exact Hm|]. rewrite (uz_R_other m NE). apply L6. exact Hm.
    + intros sc m Hm. destruct (L7 sc m Hm) as (A1 & A2 & A3).
      destruct (aptr_eqb_spec m g) as [->|NE]; [exfalso; apply NIg; exists (LActive sc); exact Hm|]. rewrite (uz_R_other m NE). auto.
  - destruct IG as [G1 G2 G3 G4 G5]; constructor; try assumption.
    + intros m b ai Hb. pose proof (G1 m b ai Hb) as GO.
      assert (NE : m <> g) by (intros ->; exact (NLg b (ex_intro _ ai Hb))).
      destruct GO; constructor; rewrite ?(uz_R_other m NE); try assumption.
      * apply KEYS. exact g_present.
      * intros Hml. destruct (g_nest Hml) as (p & i & Hs & Hf & He & Hsc & Hst).
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bp Hp] & _ & _).
        assert (NEp : p <> g) by (intros ->; exact (NLg bp Hp)).
        exists p, i. rewrite (uz_R_other p NEp). auto 10.
    + intros m1 m2 b1 b2 ai1 ai2 H1 H2.
      rewrite (uz_R_other m1) by (intros ->; exact (NLg b1 (ex_intro _ ai1 H1))).
      rewrite (uz_R_other m2) by (intros ->; exact (NLg b2 (ex_intro _ ai2 H2))). eapply G3; eassumption.
    + intros rid r Hr Hk Ho. destruct (G4 rid r Hr Hk Ho) as (m & Hm & Hml). exists m. rewrite (RG _ _ Hm). auto.
  - destruct IS as [S1 S2 S3 S4 S5 S6]; constructor; try assumption.
    + intros s m i Hs. destruct (S1 s m i Hs) as ([b Hb] & Hi & E). rewrite (RG _ _ Hb). split; [exists b; exact Hb| auto].
    + intros b m i Hb Hi. rewrite (RG _ _ Hb) in Hi |- *. apply (S2 b); auto.
    + intros b m ai i Hb Hi. rewrite (RG b m (ex_intro _ ai Hb)) in Hi |- *. apply (S3 b m ai i Hb Hi).
    + intros k Hk. destruct (S6 k Hk) as (m & i & Hs & rest). exists m, i. split; [exact Hs|].
      destruct (S1 _ _ _ Hs) as ([b Hb] & _). rewrite (RG _ _ Hb). exact rest.
  - destruct ISH as [D1 D2 D3 D4 D5 D6]; constructor; try assumption.
    + intros b m i Hb Hi. rewrite (RG _ _ Hb) in Hi |- *. apply (D3 b m i Hb Hi).
    + intros b m p i Hb Hml Hs. rewrite (RG _ _ Hb) in Hml.
      destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bp Hp] & _ & _). rewrite (RG _ _ Hp). apply (D5 b m p i Hb Hml Hs).
    + intros k m i Hk Hs. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & _ & _). rewrite (RG _ _ Hb). apply (D6 k m i Hk Hs).
Qed.
End UNZOMBIE.
End MI_Pres3.
