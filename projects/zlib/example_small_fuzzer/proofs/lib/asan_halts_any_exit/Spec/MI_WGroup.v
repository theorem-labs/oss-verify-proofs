(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/Spec/MI_WGroup.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 277 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_Bits MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4
  MI_WFree MI_WFree2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MI_WGroup () := "C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4aptrI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init9Datatypes3sndI47Corelib7Numbers7BinNums1N00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4UNITC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:get_strideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv2MRK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv7g_alignC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv5ig_okC47Corelib4Init5Logic5proj1I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv5inv_G00I47Corelib4Init5Logic3and00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv5inv_S00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv6inv_SH00C47Corelib4Init5Logic5proj2I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv5inv_L00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv5inv_M00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv5inv_A00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv5inv_R00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec7MI_Geom9stride_geC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec9MI_WGroup2NL7g_hostsC56Stdlib6ZArith6BinInt1Z7div_modK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3subC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula07I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib9LiaTuning9zify_doneK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc:m_last_idxC46Stdlib6ZArith4Zdiv:Z_mod_multC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv5gbaseC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec9MI_WGroup2NL8bg_gbaseC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6MI_Inv6sstartK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3fst".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.





Definition TF (st : mstate) : Prop :=
  forall rid sh o v t, s_shadow st !! rid = Some sh -> r_cells sh !! o = Some (v, t) -> t = s_tick st -> 12 <= o mod 16.


Definition TKS (st : mstate) (T : N) : Prop :=
  forall rid sh, s_shadow st !! rid = Some sh ->
      (forall o w t, r_cells sh !! o = Some (w, t) -> 0 <= w < 256 /\ (t <= T)%N)
      /\ (forall u hl ch, r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= T)%N)
      /\ (forall pg t, r_havp sh !! pg = Some t -> (t <= T)%N).
Definition DOMS (st0 st : mstate) : Prop :=
  forall rid sh, s_shadow st !! rid = Some sh -> exists r, s_regions st0 !! rid = Some r /\ r_kind r = RKGroup.

Lemma TKS_of X st L BL LS : INVL X st L BL LS -> TKS st (s_tick st).
Proof. intros INV. exact (ish_ticks _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))))). Qed.
Lemma DOMS_of X st L BL LS : INVL X st L BL LS -> DOMS st st.
Proof. intros INV. exact (ish_dom _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))))). Qed.

Lemma TF_tick_new st t : TKS st (s_tick st) -> (s_tick st < t)%N -> TF (set_tick t st).
Proof.
  intros TK LT rid sh o v t' Hsh Ho E. cbn in E, Hsh. subst t'. destruct (TK rid sh Hsh) as (C & _ & _). destruct (C o v t Ho) as [_ LE]. exfalso. lia.
Qed.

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

Lemma TF_hdr_havoc st b : TF st -> TF (hdr_havoc b st).
Proof.
  intros H rid sh o w t. unfold hdr_havoc, upd_shadow. cbn. destruct (N.eqb_spec rid (fst b)) as [->|NE].
  - rewrite lookup_insert_eq. intros E. inversion E. subst sh. cbn. intros Ho Et.
    destruct (get_shadow_cells_some _ _ _ _ Ho) as (sh0 & Hs0 & Ho0). exact (H _ _ _ _ _ Hs0 Ho0 Et).
  - rewrite lookup_insert_ne by congruence. apply H.
Qed.

Lemma TF_ctrl st st' : s_shadow st' = s_shadow st -> s_tick st' = s_tick st -> TF st -> TF st'.
Proof. intros E1 E2 H rid sh o v t. rewrite E1, E2. apply H. Qed.

Lemma TKS_hdr_havoc st b : TKS st (s_tick st) -> TKS (hdr_havoc b st) (s_tick st).
Proof.
  intros TK rid sh. unfold hdr_havoc, upd_shadow. cbn. destruct (N.eqb_spec rid (fst b)) as [->|NE]; [| rewrite lookup_insert_ne by congruence; apply TK].
  rewrite lookup_insert_eq. intros E. inversion E. subst sh. cbn.
  assert (G : forall P : shadow -> Prop, (forall sh, s_shadow st !! fst b = Some sh -> P sh) -> P shadow0 -> P (get_shadow st (fst b))).
  { intros P H1 H0. unfold get_shadow. destruct (s_shadow st !! fst b) eqn:Es; [apply H1; reflexivity| exact H0]. }
  split; [| split].
  - apply (G (fun sh => forall o w t, r_cells sh !! o = Some (w, t) -> 0 <= w < 256 /\ (t <= s_tick st)%N)); [intros sh Hsh; exact (proj1 (TK _ _ Hsh))| intros o w t Ho; cbn in Ho; rewrite lookup_empty in Ho; discriminate].
  - intros u hl ch. destruct (Z.eq_dec u (snd b / 16)) as [->|NEu].
    + rewrite lookup_insert_eq. intros E2. inversion E2. subst hl. unfold hav_add. cbn. intros [<-|Hin]; [cbn; lia|].
      apply (proj2 (list_elem_of_In _ _)) in Hin. apply list_elem_of_filter in Hin as [_ Hin]. apply (proj1 (list_elem_of_In _ _)) in Hin.
      revert Hin. apply (G (fun sh => In ch (default [] (r_hav sh !! (snd b / 16))) -> (snd ch <= s_tick st)%N)).
      * intros sh Hsh Hin. destruct (r_hav sh !! (snd b / 16)) as [hl0|] eqn:Eh; cbn in Hin; [| destruct Hin]. exact (proj1 (proj2 (TK _ _ Hsh)) _ hl0 ch Eh Hin).
      * cbn. rewrite lookup_empty. cbn. tauto.
    + rewrite lookup_insert_ne by congruence.
      apply (G (fun sh => r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= s_tick st)%N)); [intros sh Hsh; exact (proj1 (proj2 (TK _ _ Hsh)) u hl ch)|].
      cbn. rewrite lookup_empty. discriminate.
  - apply (G (fun sh => forall pg t, r_havp sh !! pg = Some t -> (t <= s_tick st)%N)); [intros sh Hsh; exact (proj2 (proj2 (TK _ _ Hsh)))|].
    intros pg t Hp. cbn in Hp. rewrite lookup_empty in Hp. discriminate.
Qed.

Lemma DOMS_wr8 st0 st q v : DOMS st0 st -> (exists r, s_regions st0 !! fst q = Some r /\ r_kind r = RKGroup) -> DOMS st0 (wr8 q v st).
Proof. intros D Hq. unfold DOMS. apply (wr8_dom st q v (fun rid => exists r, s_regions st0 !! rid = Some r /\ r_kind r = RKGroup) D Hq). Qed.
Lemma DOMS_hdr_havoc st0 st b : DOMS st0 st -> (exists r, s_regions st0 !! fst b = Some r /\ r_kind r = RKGroup) -> DOMS st0 (hdr_havoc b st).
Proof.
  intros D Hb rid sh. unfold hdr_havoc, upd_shadow. cbn. destruct (N.eqb_spec rid (fst b)) as [->|NE]; [intros _; exact Hb|].
  rewrite lookup_insert_ne by congruence. apply D.
Qed.
Lemma TKS_wr8 st q v T : (s_tick st <= T)%N -> TKS st T -> TKS (wr8 q v st) T.
Proof. intros LE TK. exact (wr8_tks st q v T LE TK). Qed.


Lemma sh_ticks_of st rid : TKS st (s_tick st) -> sh_ticks (get_shadow st rid) (s_tick st).
Proof.
  intros TK. unfold get_shadow. destruct (s_shadow st !! rid) as [sh|] eqn:E; cbn.
  - destruct (TK _ _ E) as (_ & A & B). split; [exact A| exact B].
  - split; [intros u hl ch H; rewrite lookup_empty in H; discriminate| intros pg t H; rewrite lookup_empty in H; discriminate].
Qed.






Fixpoint wrs (l : list (aptr * Z)) (st : mstate) : mstate :=
  match l with [] => st | (q, v) :: l' => wrs l' (wr8 q v st) end.

Lemma wrs_app l1 l2 st : wrs (l1 ++ l2) st = wrs l2 (wrs l1 st).
Proof. revert st. induction l1 as [|[q v] l1 IH]; intros st; cbn; [reflexivity| apply IH]. Qed.

Section WRS.

Lemma wrs_ctrl l st : ctrl_eq st (wrs l st) /\ s_tick (wrs l st) = s_tick st.
Proof.
  revert st. induction l as [|[q v] l IH]; intros st; cbn; [split; [apply ctrl_eq_refl| reflexivity]|].
  destruct (IH (wr8 q v st)) as [C T]. split; [eapply ctrl_eq_trans; [apply ctrl_eq_wr8| exact C]| rewrite T; reflexivity].
Qed.

Lemma wrs_read_other l st q : ~ In q (map fst l) ->
  cell_read (get_shadow (wrs l st) (fst q)) (snd q) = cell_read (get_shadow st (fst q)) (snd q).
Proof.
  revert st. induction l as [|[q' v] l IH]; intros st Hn; cbn; [reflexivity|].
  rewrite IH by (cbn in Hn; tauto). apply cell_read_wr8_other. cbn in Hn. intros ->. apply Hn. left. reflexivity.
Qed.

Lemma wrs_TKS l st T : (s_tick st <= T)%N -> TKS st T -> TKS (wrs l st) T.
Proof.
  revert st. induction l as [|[q v] l IH]; intros st LE TK; cbn; [exact TK|].
  apply IH; [cbn; exact LE|]. apply TKS_wr8; assumption.
Qed.

Lemma wrs_DOMS l st0 st : DOMS st0 st -> (forall q, In q (map fst l) -> exists r, s_regions st0 !! fst q = Some r /\ r_kind r = RKGroup) -> DOMS st0 (wrs l st).
Proof.
  revert st. induction l as [|[q v] l IH]; intros st D H; cbn; [exact D|].
  apply IH; [apply DOMS_wr8; [exact D| apply H; left; reflexivity]| intros q' Hq'; apply H; right; exact Hq'].
Qed.

Lemma wrs_TF l st : TF st -> (forall q, In q (map fst l) -> 12 <= snd q mod 16) -> TF (wrs l st).
Proof.
  revert st. induction l as [|[q v] l IH]; intros st H Hl; cbn; [exact H|].
  apply IH; [apply TF_wr8; [exact H| apply Hl; left; reflexivity]| intros q' Hq'; apply Hl; right; exact Hq'].
Qed.


Lemma wrs_read_last l1 q v l2 st :
  ~ In q (map fst l2) -> TKS st (s_tick st) ->
  cell_read (get_shadow (wrs (l1 ++ (q, v) :: l2) st) (fst q)) (snd q) = Known (Z.land v 255).
Proof.
  intros Hn TK. rewrite wrs_app. cbn. rewrite wrs_read_other by exact Hn.
  destruct (wrs_ctrl l1 st) as [C T].
  apply cell_read_wr8_same. apply sh_ticks_of. rewrite T. apply wrs_TKS; [lia| exact TK].
Qed.
End WRS.





Fixpoint zlist (p : aptr) (size : Z) (i : Z) (n : nat) : list (aptr * Z) :=
  match n with O => [] | S n' => (aadd p (UNIT + i * size - 4), 0) :: zlist p size (i + 1) n' end.

Lemma zero_hdrs_wrs p size i n st : zero_hdrs p size i n st = wrs (zlist p size i n) st.
Proof. revert i st. induction n as [|n IH]; intros; cbn; [reflexivity| apply IH]. Qed.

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
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (g bg : aptr) (aig idx j size cnt : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hg : s_groups st !! bg = Some (mkGhdr (Some g) aig).
Hypothesis Hidx : 0 <= idx <= m_last_idx (MR st g).
Let p : aptr := (fst bg, sstart (MR st g) idx).
Hypothesis HP : x_pend X = Some p.
Hypothesis STR : get_stride (MR st g) = UNIT * size_class j.
Hypothesis SZ16 : size mod 16 = 0.
Hypothesis SZ0 : 16 <= size.
Hypothesis CNT : 1 <= cnt.
Hypothesis FIT : UNIT + cnt * size <= get_stride (MR st g).
Hypothesis HTF : TF st.
Let q : Z := (snd p - (snd bg + UNIT)) / UNIT.
Let st' := nest_layout st g idx j size cnt.


Definition nl_list : list (aptr * Z) :=
  [(aadd p (-2), q); (aadd (aadd p (-2)) 1, Z.shiftr q 8); (aadd p (-3), idx); (aadd p (-3), Z.land idx 31 + Z.shiftl 0 5);
   (aadd p (-3), Z.lor (Z.land idx 31) 192)] ++ zlist p size 0 (Z.to_nat (cnt + 1)).

Lemma g_hosts : hosts st bg g. Proof. exists aig. exact Hg. Qed.
Lemma p_eq : slot_start' (MR st g) idx = p. Proof. unfold p. apply (slot_start'_eq _ _ _ (proj1 (proj2 (proj2 INV))) _ _ _ g_hosts). Qed.
Lemma bg_gbase : gbase (MR st g) = bg. Proof. apply (hosts_gbase _ _ _ (proj1 (proj2 (proj2 INV))) _ _ g_hosts). Qed.

Lemma nl_eq : st' = wrs nl_list st.
Proof.
  unfold st', nest_layout, enframe_at. fold (MR st g). cbn [negb Z.eqb].
  change (aadd (default (0%N, 0) (m_mem (MR st g))) (UNIT + get_stride (MR st g) * idx)) with (slot_start' (MR st g) idx).
  rewrite p_eq. unfold set_size.
  replace (snd (aadd p (get_stride (MR st g) - IB)) - snd p - (UNIT * size_class j - IB)) with 0
    by (unfold aadd; cbn [fst snd]; rewrite STR; unfold UNIT, IB; lia).
  change (5 <=? 0) with false. change (0 =? 0) with true. cbn [negb].
  unfold nl_list. rewrite wrs_app. cbn [wrs app]. rewrite zero_hdrs_wrs. unfold wr16.
  unfold q. fold (gbase (MR st g)). rewrite bg_gbase. reflexivity.
Qed.

Lemma p_mod16 : snd p mod 16 = 0.
Proof.
  ltac2:(KReplay.run1 (kr_t_MI_WGroup ()) [] "p%1p%2p'2g0000g000NS10p,2bgQ10g001dS11g002>S12g002\S13g003<S14Q14g003YS15g0046S16Q12f0O3g004TS17O2g005jS18g006Gg007cp,2stp,1gO2S19O1S1:p,3idxO2S1;O2g0097S1<g009US1=Q1=Q1=Q1=g00::S1>O1O1S1?O1O1O1S1@O2g00:_S1AO3i201apB0120g00;=p,1Xp,2stp,2LSp,1gp,2bgp,3aigg00<Vp,1Xp,2stp,2LSg00=mg00>Hp,1Xp,2stp,2LSO3S1Bg00?aS1Cg00@<p,1Xp,2stp,2BLO3g00AUp,2stp,2BLO2O2S1Dg00BoS1Eg00CJp,2stp,2LSO2S1FQ1CQ1BQ1DO2S1GQ1Eg00Dcp,1Xp,2stp,2LSO3S1HQ1CQ1FQ1GO2S1IQ1Eg00F<S1Jp,2stO1Q1CQ1HQ1IO2S1KQ1Eg00GUp,1Xp,2stp,1LO3Q1CQ1Jp,2stO1Q1KO2p,3INVO3O3O3O3O3S1Lp,1gp,2bgp,3aigp,2HgO8O7Q1Cg00HnS1MQ1AQ15Q16Q12p,2bgO3S1NO2S1OQ11Q12Q13Q1NQ17O2S1PQ1AO3S1QO2Q1CQ1OQ1QQ11Q12Q13Q14Q14Q1NQ17O2S1RQ1;O2Q1@O2Q1AO3S1Sf0Q1OQ1Qg00IJp,1Xp,2stp,2LSQ1Lp,2bgp,1gg00JfO7Q1CQ1MQ17Q1:O2S1TQ11Q12Q13Q1:Q17O2S1UQ1AO3S1VO2Q1CQ1TQ1VQ1Sf0Q1TQ1Vg00LES1WQ1NQ1@g00LfS1XQ12g00M@S1Yg00M]S1ZQ15Q16Q12p,1pO3S1[Q1RO2S1\Q17O2S1]O2Q11Q12p,1qQ1]O3S1^eS1_Q1^g00N:S1`Q1\Q17O2S1aQ1MQ1AQ1\O2Q1MQ1AQ17O2S1bQ1MQ1AQ1]O2pB1000pB1000S1cg00NkS1dp,4sizeQ1@O2S1eQ1MQ1Ap,4sizeO2Q1MQ1AQ1@O2S1fQ1MQ1AQ13p,4sizeQ1@O2S1gO2S1hpB1000pB1000S1iQ1dQ1NQ17O2S1jQ1OQ1bQ1MQ1AQ1PO2pB1000pB1000S1kQ1dQ1:Q17O2Q1MQ1AQ1:O2S1lQ1bQ1MQ1AQ1UO2pB1000pB1000g00O\S1mg00P<S1nO1g00PhS1oQ1nO1g00QHS1pQ12O1g00QfS1qQ12O1g00RDg00RhS1rQ12O1g00SSS1sg00T2S1tQ1tg00TRS1ug00U2S1vQ1rQ12O1Q1sQ1tQ1tQ1ug00UVS1wQ12g00VAS1xQ12Q1@O2S1yg00VdS1zQ1xQ12Q1AO2S1{O4g00WKS1|O7O6S1}g00WkQ1rQ12O1Q1uO2S1~g00XMf0f2Q1Xg00Y?S20g00Y_S21O2Q11Q20g00Z?f0f2O2Q21O3dg00ZkQ12Q1Af1O3O4S22i214__ffpB2121i228__varmappB2122i235__witpB2123Q11Q12Q1@Q1AO3S23g00[JpB1000S24f0i247__arithpB2124i257__sat17pB2125S25i267__sat18pB2126i277__sat19pB2127i287__sat20pB2128i295heq_qpB2129O3Q11Q12Q1NQ14Q18Q1@Q1YQ1NQ1@O2S26O2S27Q13Q1NQ1@O2S28O2O3S29Q1WQ1:Q1@Q1_Q1^Q1aQ1cQ1eQ1iQ1jQ1kQ1dQ1NQ1@O2S2:Q1OQ1fQ1MQ1AQ28O2S2;pB1000pB1000S2<Q1`Q1NQ1@O2S2=Q1OQ1fQ1MQ1AQ26O2pB1000pB1000S2>Q25pB2126pB2127pB2128i2:7__sat21pB212:i2;7__sat22pB212;pB2129O3Q11Q12Q1:Q14Q18Q1@Q1YQ1:Q1@O2S2?O2S2@Q13Q1:Q1@O2S2AO2O3S2Bg00[gS2CQ12Q28Q12Q11Q12Q1NQ14Q27f0O2O3i2<1zpB012<f1Q1Af7O6Q11Q12Q1NQ14Q27Q1AO2O3Q2CQ12Q2AQ12Q11Q12Q1:Q14Q2@f0O2O3pB012<f1Q1Af3O6Q11Q12Q1:Q14Q2@Q1AO2O3Q1XQ12Q1YQ1ZQ1[Q14Q1NQ1@O2S2DO2S2EQ1@O2S2FO2Q11Q12p,1qQ2FO3S2GeQ2GQ2:Q2<Q1`Q2EQ1@O2Q1MQ1AQ2EO2Q1fQ1MQ1AQ2FO2pB1000pB1000Q1eQ1iQ2=Q2>Q1dQ1:Q1@O2Q1lQ1fQ1MQ1AQ2AO2S2HpB1000pB1000Q1`Q1:Q1@O2Q1lQ1fQ1MQ1AQ2?O2pB1000pB1000Q1WQ1NQ1@O2g00\CQ23O1S2IQ29pB1000g00\\S2JQ1NQ1@Q1Xg00]Cg00]iO2g00^OS2KQ1AQ1@O2eS2LO3Q1CQ2;Q2KQ28Q1@O2O2g00^kS2Mg00_GS2NQ1NQ1@O2S2OeQ2OQ1WQ1:Q1@O2Q2IQ2BpB1000Q2JQ1:Q1@Q2LO3Q1CQ2HQ2KQ2AQ1@O2O2Q2MQ2NQ1:Q1@O2S2PeQ2PQ1WQ2EQ1@O2Q2IQ11Q12Q2EQ14Q18Q1@Q2FO2Q13Q2EQ1@O2S2QO2O3pB1000Q2JQ2EQ1@Q2LO3Q1CQ1MQ1AQ2QO2Q2KQ2QQ1@O2O2Q2MQ2NQ2EQ1@O2S2ReQ2RQ1Wp,4sizeQ1@O2Q2IQ11Q12p,4sizeQ14Q18Q1@Q1Yp,4sizeQ1@O2O2Q1gO2O3pB1000Q2Jp,4sizeQ1@Q2LO3Q1CQ1hQ2KQ1gQ1@O2O2Q2MQ2Np,4sizeQ1@O2S2SeQ2Sp-0Q12Q12Q12Q12Q12Q12Q12g00`dS2TQ1ng00aDS2Ug00b0S2VQ12g00bYS2WQ12g00cBQ12g00ckS2XQ12Q1<Q1>O1O2O2S2YQ2VQ12g00dLS2ZQ12Q2XQ12g00e5Q1>O1O2S2[g00eSS2\Q12g00f<S2]Q2]Q2]Q2]g00f[S2^O1O1O1S2_O1S2`O2S2aO3Q2\Q12Q2^O2S2bO3O3Q2WQ12Q2\Q12Q2]Q2^O1O2Q2VQ12Q2ZQ12Q2[Q2\Q12Q2]Q2`O1O2O3Q2ZQ12Q2[Q2\Q12Q2_O2O3O3O3S2cO3g00g:S2dO2Q2TQ1nQ2UQ2VQ12Q2WQ12Q2YQ2VQ12Q2aQ2bO3O3Q2ZQ12Q2[Q2cO3O3Q2dO2Q1mQ1nO1O3O3Q1oQ1nO1g00gfS2eQ12Q2eQ12Q2eQ12Q1pQ12O1f4g00hDS2fQ12f7O2O4f2Q1pQ12O1O4f1Q2eQ12Q2eQ12Q2fQ12f6O2f5Q1pQ12O1O4f3Q1pQ12O1O4O4Q1qQ12O1g00hbS2gQ1rQ12O1Q1sQ1tQ1tQ1uQ2gQ1rQ12O1Q1sQ1tQ1tQ1uQ1}g00iFS2hQ1tO1Q1vQ1rQ12O1Q1sQ1tQ1tQ1uQ1wQ12g00ihS2iQ12g00jKS2jQ1=Q1>O1O1O2S2kQ1zg00k0S2lQ12g00kSS2mQ12Q1yQ2iQ12Q1=Q1>O1O2S2nO3Q2iQ12Q1=Q1=Q2jQ1>O1O1O1O2S2oO3O4Q1|O7O8Q2hQ1tO1Q2gQ1rQ12O1Q1sQ1tQ1tQ1uQ1vQ1rQ12O1Q1sQ1tQ1tQ1uQ1wQ12Q2iQ12Q1?O2S2pQ1zQ2lQ12Q2mQ12Q1yQ2iQ12Q1>O2S2qO3Q1{O3O4Q1|O7Q2hQ1tO1Q2gQ1rQ12O1Q1sQ1tQ1tQ1uQ1vQ1rQ12O1Q1sQ1tQ1tQ1uQ1wQ12Q2oQ1zQ1{O4Q1|O7Q2hQ1tO1Q2gQ1rQ12O1Q1sQ1tQ1tQ1uQ1vQ1rQ12O1Q1sQ1tQ1tQ1uQ1wQ12Q1yg00l6S2rQ2iQ12Q2jQ1?O1O2O4Q1|O7Q2hQ1tO1Q2gQ1rQ12O1Q1sQ1tQ1tQ1ug00l]Q1rQ12O1Q1sQ1tQ1tQ1uQ1vQ1rQ12O1Q1sQ1tQ1tQ1uQ1wQ12Q1{Q2rQ2iQ12Q2jQ1>O1O2S2sO4Q1|O7g00mAQ1rQ12O1Q1sQ1tQ1tQ1uf9O6O7Q2hQ1tO1Q1vQ1rQ12O1Q1sQ1tQ1tQ1uQ1wQ12Q2mQ12Q2lQ12Q2lQ12Q2qQ1xQ12Q1<Q1>O1O2O3Q2mQ12Q2nQ2sO3O3Q1yO3Q1zQ2lQ12Q2lQ12Q2pQ1yO3Q2mQ12Q2kQ2sO3O3O4Q1|O7O8O8O8O8O8Q1~Q22pB2121pB2122pB2123i2=4__x1pB012=i2>4__x2pB012>i2?4__x3pB012?i2@4__x4pB012@i2A4__x5pB012Ai2B4__x6pB012Bi2C4__x7pB012Ci2D4__p1pB012Dp-0Q12Q12Q12Q12Q12Q12Q12Q24Q11Q12f5Q14Q18Q1@f2O2f7O2O3pB1000Q11Q12f4Q14Q18Q1@f1O2Q1AO2O3Q11Q12f8Q1AO3Q1MQ1@f8O2Q1CQ1MQ1Af6O2f;O2Q11Q12Q18Q14Q14f5Q1<Q1>O1O2Q18f6f7O2O2Q1@O2Q14Q14f8Q1@O2Q18f9f7O2O2O3pB1000pB1000pB1000pB1000pB1000pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112Df0Q1Mp,3idxg00meQ19O1O2Q2Ap,4sizeQ1:Q1Np,3idxQ2?Q26f9fEfHp,3SZ0p,4HidxO=pB2124Q11Q12Q18Q14Q14Q26Q1<Q1>O1O2Q18Q2?p,3idxO2O2S2tQ1@O2S2uQ14Q2DQ1;O2S2vO3S2wei2E3H10pB212Ei2F2H9pB212Fi2G2H8pB212Gi2H2H7pB212Hi2I2H6pB212Ii2J2H5pB212Ji2K2H4pB212Ki2L2H3pB212Li2M2H2pB212Mi2N2H1pB212Ni2O2H0pB212Oi2P1HpB212PpB2125pB2126pB2127pB2128pB212:pB212;pB2129Q2wQ2CQ12Q2uQ12Q11Q12Q13f0Q1@O2Q1AO3pB012<g00oAQ2tQ1@O2Q2vf0O6pB212Pi2Q2D2pB212Qi2R2D1pB212RQ1SepB212QpB212Ri2S2SMpB012Si2T2_HpB012Tf1f0O2n2001000000121000000pB212Pi2U1ApB012UpB012Tf1f0O2n2001000000121000000pB212Pg00oaQ19O1g0118O6Q11Q12Q13g012XQ19p,3idxO2S2xQ1@O2Q1AO3eQ11Q12Q13Q15Q16Q12g0140Q16Q12g014PQ16Q12p,2bgO3Q2xO4O3Q1@O2Q1AO3eQ11Q12Q13Q1[Q1@O2Q1AO3eo").
Qed.

Lemma res16 a d : a mod 16 = 0 -> (a + d) mod 16 = d mod 16.
Proof. intros H. rewrite Z.add_mod, H, Z.add_0_l, Z.mod_mod by lia. reflexivity. Qed.

Lemma nl_residues r : In r (map fst nl_list) -> 12 <= snd r mod 16.
Proof.
  pose proof p_mod16 as PM. clearbody p. unfold nl_list. rewrite map_app, in_app_iff. unfold aadd. cbn [map fst snd In]. intros [H|H].
  - destruct H as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [snd]; rewrite <- ?Z.add_assoc, (res16 _ _ PM); cbn; lia.
  - apply in_zlist in H as (k & Hk & ->). cbn [snd]. rewrite (res16 _ _ PM). unfold UNIT.
    replace (16 + k * size - 4) with (k * size + 12) by lia. rewrite res16; [cbn; lia|].
    rewrite Z.mul_mod, SZ16, Z.mul_0_r by lia. reflexivity.
Qed.

Lemma nl_in_T r : In r (map fst nl_list) ->
  inT (fst bg) (sstart (MR st g) idx - 3) (sstart (MR st g) (idx + 1) - 4) r \/ r = (fst bg, sstart (MR st g) (idx + 1) - 4).
Proof.
  unfold nl_list. rewrite map_app, in_app_iff. rewrite sstart_succ. unfold inT, p, aadd. cbn [map fst snd In]. intros [H|H].
  - left. pose proof (stride_ge _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV))))) _ _ g_hosts) as [SG _].
    destruct H as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd]; unfold UNIT in *; lia.
  - apply in_zlist in H as (k & Hk & ->). cbn [fst snd]. unfold UNIT in *. rewrite Z2Nat.id in Hk by lia.
    destruct (Z.eq_dec (16 + k * size) (get_stride (MR st g))) as [E|NE].
    + right. unfold aadd. cbn [fst snd]. f_equal. lia.
    + left. unfold aadd. cbn [fst snd]. split; [reflexivity|]. assert (k * size <= cnt * size) by nia. lia.
Qed.
Lemma nl_regions r : In r (map fst nl_list) -> fst r = fst bg.
Proof. intros H. destruct (nl_in_T r H) as [[E _]| ->]; [exact E| reflexivity]. Qed.

Theorem nest_layout_ok :
  INVL X st' L BL LS /\ TF st' /\ ctrl_eq st st' /\ s_tick st' = s_tick st
  /\ known st' (aadd p (-3)) (Z.land (Z.lor (Z.land idx 31) 192) 255)
  /\ known st' (aadd p (-2)) (Z.land q 255) /\ known st' (aadd (aadd p (-2)) 1) (Z.land (Z.shiftr q 8) 255)
  /\ (forall k, 0 <= k <= cnt -> known st' (aadd p (UNIT + k * size - 4)) 0)
  /\ (forall r, ~ inT (fst bg) (sstart (MR st g) idx - 3) (sstart (MR st g) (idx + 1) - 4) r ->
        cell_read (get_shadow st' (fst r)) (snd r) = cell_read (get_shadow st (fst r)) (snd r)).
Proof.
  rewrite nl_eq. pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  destruct (wrs_ctrl nl_list st) as [CE TK].
  pose proof (TKS_of _ _ _ _ _ INV) as TK0. pose proof (DOMS_of _ _ _ _ _ INV) as DM0.
  assert (RD : forall r, ~ inT (fst bg) (sstart (MR st g) idx - 3) (sstart (MR st g) (idx + 1) - 4) r ->
        cell_read (get_shadow (wrs nl_list st) (fst r)) (snd r) = cell_read (get_shadow st (fst r)) (snd r)).
  { intros r Hr. destruct (in_dec aptr_eq_dec r (map fst nl_list)) as [Hin|Hn]; [| apply wrs_read_other; exact Hn].
    destruct (nl_in_T r Hin) as [HT| ->]; [exfalso; exact (Hr HT)|].
    
    pose proof (ish_hdr0 _ _ ISH bg g (idx + 1) g_hosts ltac:(unfold cnt_of; lia)) as K0. unfold known, SHd, IB in K0. cbn [fst snd] in K0 |- *. rewrite K0.
    assert (E : (fst bg, sstart (MR st g) (idx + 1) - 4) = aadd p (UNIT + cnt * size - 4) /\ UNIT + cnt * size = get_stride (MR st g)).
    { unfold nl_list in Hin. rewrite map_app in Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
      - exfalso. cbn [map fst In] in Hin. pose proof (stride_ge _ _ _ IG _ _ g_hosts) as [SG _].
        destruct Hin as [E|[E|[E|[E|[E|[]]]]]]; apply (f_equal snd) in E; unfold p, aadd in E; cbn [fst snd] in E; rewrite sstart_succ in E; unfold UNIT in *; lia.
      - apply in_zlist in Hin as (k & Hk & Ek). rewrite Z2Nat.id in Hk by lia. apply (f_equal snd) in Ek. unfold p, aadd in Ek. cbn [fst snd] in Ek.
        rewrite sstart_succ in Ek. destruct (Z.eq_dec k cnt) as [->|NEk].
        + split; [unfold p, aadd; cbn [fst snd]; rewrite sstart_succ; f_equal; unfold UNIT in *; lia| unfold UNIT in *; lia].
        + exfalso. assert (k * size <= (cnt - 1) * size) by nia. unfold UNIT in *. lia. }
    destruct E as [E1 E2]. apply (f_equal snd) in E1. cbn [snd] in E1. rewrite E1.
    destruct (zlist_split p size 0 (Z.to_nat (cnt + 1)) cnt ltac:(rewrite Z2Nat.id by lia; lia)) as (l1 & l2 & EZ & Hl2).
    change (cell_read (get_shadow (wrs nl_list st) (fst (aadd p (UNIT + cnt * size - 4)))) (snd (aadd p (UNIT + cnt * size - 4))) = Known (Z.land 0 255)).
    unfold nl_list. rewrite EZ.
    rewrite (app_assoc _ l1) || rewrite app_assoc.
    apply wrs_read_last; [| exact TK0].
    intros Hin2. destruct (Hl2 _ Hin2) as (k' & Hk' & _). rewrite Z2Nat.id in Hk' by lia. lia. }
  pose proof (is_part _ _ _ IS _ _ _ idx Hg Hidx) as P5. cbn zeta in P5. rewrite p_eq, HP in P5. unfold one5 in P5.
  assert (NH : s_groups st !! p = None).
  { destruct (s_groups st !! p) eqn:E; [| reflexivity]. exfalso. destruct P5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & nDE). apply nDE. split; [congruence| reflexivity]. }
  assert (NB : forall k, In k BL -> bslot k <> p).
  { intros k Hk E. destruct P5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & nCE & _). apply nCE. split; [| reflexivity]. rewrite <- E. apply in_map. exact Hk. }
  assert (REG : exists r, s_regions st !! fst bg = Some r /\ r_kind r = RKGroup) by exact (ig_region _ _ _ IG _ _ Hg).
  split; [| split; [| split; [exact CE| split; [exact TK|]]]].
  - split; [apply (inv_R_ctrl X st _ L CE); exact IR|]. split; [apply (inv_A_ctrl st _ CE); exact IA|].
    split; [apply (inv_M_ctrl X st _ LS CE); exact IM|]. split; [apply (inv_L_ctrl st _ LS CE); exact IL|].
    split; [apply (inv_G_ctrl X st _ LS CE); exact IG|]. split; [apply (inv_S_ctrl X st _ BL CE); exact IS|].
    apply (inv_SH_write_T X st (wrs nl_list st) BL LS IM IG IS ISH g bg idx g_hosts Hidx NH NB CE TK RD).
    + apply wrs_DOMS; [exact DM0|]. intros r Hr. rewrite (nl_regions r Hr). exact REG.
    + apply wrs_TKS; [lia| exact TK0].
  - apply wrs_TF; [exact HTF| apply nl_residues].
  - 
    assert (KN : forall l1 r v l2, nl_list = l1 ++ (r, v) :: l2 -> ~ In r (map fst l2) -> known (wrs nl_list st) r (Z.land v 255)).
    { intros l1 r v l2 E Hn. unfold known, SHd. rewrite E. apply wrs_read_last; [exact Hn| exact TK0]. }
    pose proof (stride_ge _ _ _ IG _ _ g_hosts) as [SG _].
    assert (ZL : forall r, In r (map fst (zlist p size 0 (Z.to_nat (cnt + 1)))) -> snd p + 12 <= snd r).
    { intros r Hr. apply in_zlist in Hr as (k & Hk & ->). cbn. unfold UNIT. nia. }
    split; [| split; [| split; [| split; [| exact RD]]]].
    + apply (KN [(aadd p (-2), q); (aadd (aadd p (-2)) 1, Z.shiftr q 8); (aadd p (-3), idx); (aadd p (-3), Z.land idx 31 + Z.shiftl 0 5)] (aadd p (-3)) _ (zlist p size 0 (Z.to_nat (cnt + 1))) eq_refl).
      intros Hin. pose proof (ZL _ Hin) as Z1. cbn in Z1. lia.
    + rewrite <- (Z.land_assoc q 255 255 : Z.land (Z.land q 255) 255 = Z.land q (Z.land 255 255)) || idtac.
      replace (Z.land q 255) with (Z.land (Z.land q 255) 255) by (rewrite <- Z.land_assoc; reflexivity).
      replace (Z.land (Z.land q 255) 255) with (Z.land q 255) by (rewrite <- Z.land_assoc; reflexivity).
      apply (KN [] (aadd p (-2)) q _ eq_refl).
      cbn [map fst app]. intros [E|[E|[E|[E|Hin]]]]; try (unfold aadd in E; cbn in E; apply (f_equal snd) in E; cbn in E; lia). pose proof (ZL _ Hin) as Z1. cbn in Z1. lia.
    + apply (KN [(aadd p (-2), q)] (aadd (aadd p (-2)) 1) (Z.shiftr q 8) _ eq_refl).
      cbn [map fst app]. intros [E|[E|[E|Hin]]]; try (unfold aadd in E; cbn in E; apply (f_equal snd) in E; cbn in E; lia). pose proof (ZL _ Hin) as Z1. cbn in Z1. lia.
    + intros k Hk. destruct (zlist_split p size 0 (Z.to_nat (cnt + 1)) k ltac:(rewrite Z2Nat.id by lia; lia)) as (l1 & l2 & E & Hl2).
      change (known (wrs nl_list st) (aadd p (UNIT + k * size - 4)) (Z.land 0 255)).
      apply (KN ([(aadd p (-2), q); (aadd (aadd p (-2)) 1, Z.shiftr q 8); (aadd p (-3), idx); (aadd p (-3), Z.land idx 31 + Z.shiftl 0 5); (aadd p (-3), Z.lor (Z.land idx 31) 192)] ++ l1) _ 0 l2).
      * unfold nl_list. rewrite E. rewrite <- app_assoc. reflexivity.
      * intros Hin. destruct (Hl2 _ Hin) as (k' & Hk' & E'). unfold aadd in E'. apply (f_equal snd) in E'. cbn in E'. unfold UNIT in E'. nia.
Qed.
End NL.
